import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-!
For an odd binary exponent with a fixed odd core divisible by 3, the
seed leaves a bounded allowance for simple primes that are 2 modulo 3.
If a simple prime is 1 modulo 3 and its shift has even 2-adic valuation,
an odd prime that is 2 modulo 3 divides that shift. The product of one
such prime per shift divides the core times the residue-two support.
This bounds both exceptional classes, including repetitions.

Among the remaining primes, a shift of valuation one contributes to H1.
A shift of larger odd valuation comes from a prime that is 7 modulo 8.
It cannot divide the binary seed. After removing finitely many divisors
of the core sum, it must divide another simple prime's shift, as in H2.

The fixed-length ratio proof is from R2.H2.R9.H2.R2. The reciprocity
argument is from R2.H2.R1.H3.R3.H2.R2, crediting note 227114.
-/

open scoped BigOperators ArithmeticFunction.Omega

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H1_R2

private lemma factorization_mul_apply {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply]

private lemma seed_factorization_three {a : ℕ} (ha : Odd a) :
    (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (x := 2) (y := 1) (p := 3) (by decide)
    (by decide) (by decide) ha
  have h3 : padicValNat 3 3 = 1 := by
    rw [← Nat.factorization_def _ Nat.prime_three, Nat.prime_three.factorization_self]
  simpa only [one_pow, show 2 + 1 = 3 by decide, h3,
    Nat.factorization_def _ Nat.prime_three] using h

private lemma simple_product_factorization_three {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization 3 = if 3 ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    (∑ p ∈ S, p.factorization 3) = ∑ p ∈ S, if p = 3 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hS p hp).factorization, Finsupp.single_apply]
    _ = (if 3 ∈ S then 1 else 0) := by simp

/-- The exact 3-adic constraint on any odd-exponent fixed-core balance. -/
private theorem three_adic_balance {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    1 + a.factorization 3 + (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 3) +
      (∑ p ∈ S, (1 + p).factorization 3) = c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  rw [Core42255027.sigma_power_two_times ha.pos hc hc.pos.ne'] at hbal
  let core := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let shifts := ∏ p ∈ S, (1 + p)
  let support := ∏ p ∈ S, p
  change (2 ^ a + 1) * core * shifts = 2 * (2 ^ a * c) * support at hbal
  have hcore : core ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hshifts : shifts ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hsupport : support ≠ 0 := (Finset.prod_pos (fun p hp => (hS p hp).pos)).ne'
  have hseed : (2 : ℕ) ^ a + 1 ≠ 0 := by positivity
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a two_ne_zero
  have hb := mul_ne_zero hpow hc.pos.ne'
  have htwo3 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hpow3 : ((2 : ℕ) ^ a).factorization 3 = 0 := by simp [Nat.factorization_pow, htwo3]
  have hcore3 : core.factorization 3 =
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 3 :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  have hshifts3 : shifts.factorization 3 = ∑ p ∈ S, (1 + p).factorization 3 :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  calc
    _ = ((2 ^ a + 1) * core * shifts).factorization 3 := by
      rw [factorization_mul_apply (mul_ne_zero hseed hcore) hshifts,
        factorization_mul_apply hseed hcore, seed_factorization_three ha, hcore3, hshifts3]
    _ = (2 * (2 ^ a * c) * support).factorization 3 :=
      congrArg (fun n : ℕ => n.factorization 3) hbal
    _ = _ := by
      rw [factorization_mul_apply (mul_ne_zero two_ne_zero hb) hsupport,
        factorization_mul_apply two_ne_zero hb, factorization_mul_apply hpow hc.pos.ne',
        htwo3, hpow3, zero_add, zero_add, simple_product_factorization_three hS]

/-- A natural number congruent to 2 modulo 3 has a prime factor of that class. -/
private lemma exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r ∈ n.primeFactors, r % 3 = 2 := by
  by_contra! h
  have hne : n ≠ 0 := by omega
  have hmod : n ≡ 1 [MOD 3] := by
    rw [← Nat.prod_factorization_pow_eq_self hne]
    apply Nat.ModEq.prod_one
    intro r hr
    have hdiv := Nat.dvd_of_mem_primeFactors hr
    have hnot : ¬ 3 ∣ r := fun hd => by
      have := Nat.mod_eq_zero_of_dvd (hd.trans hdiv)
      omega
    have hbase : r ≡ 1 [MOD 3] := by
      have := h r hr
      change r % 3 = 1
      omega
    simpa using hbase.pow (n.factorization r)
  change n % 3 = 1 at hmod
  omega

/-- An even valuation of the shift contributes a prime congruent to 2 modulo 3. -/
private lemma even_shift_factor {p : ℕ} (hp : p % 3 = 1)
    (he : Even ((1 + p).factorization 2)) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 1 + p := by
  let m := ordCompl[2] (1 + p)
  have heq : 2 ^ (1 + p).factorization 2 * m = 1 + p :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hpowmod : (2 ^ (1 + p).factorization 2 : ℕ) % 3 = 1 := by
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hm : m % 3 = 2 := by
    have h := congrArg (fun n : ℕ => n % 3) heq
    rw [Nat.mul_mod, hpowmod, one_mul, Nat.mod_mod] at h
    omega
  obtain ⟨r, hr, hr3⟩ := exists_prime_two_mod_three hm
  have hd := Nat.dvd_of_mem_primeFactors hr
  refine ⟨r, Nat.prime_of_mem_primeFactors hr, ?_, hr3, ?_⟩
  · rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hd
  · rw [← heq]
    exact dvd_mul_of_dvd_right hd _

private lemma count_prime_product {T : Finset ℕ} {r : ℕ → ℕ}
    (hr : ∀ p ∈ T, (r p).Prime) : Ω (∏ p ∈ T, r p) = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hprime := hr p (Finset.mem_insert_self _ _)
    have hT : ∀ q ∈ T, (r q).Prime := fun q hq => hr q (Finset.mem_insert_of_mem hq)
    have hpos := Finset.prod_ne_zero_iff.mpr fun q hq => (hT q hq).ne_zero
    rw [Finset.prod_insert hp, ArithmeticFunction.cardFactors_mul hprime.ne_zero hpos,
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hprime, ih hT,
      Finset.card_insert_of_notMem hp, add_comm]

/-- The seed's valuation and the residue-two support share the core allowance. -/
private lemma residue_two_count {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : Odd c) (h3S : 3 ∉ S) (hS : ∀ p ∈ S, p.Prime)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    1 + a.factorization 3 +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 3) +
      (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 := by
  have h := three_adic_balance ha hc hS hbal
  rw [if_neg h3S, add_zero] at h
  have hcount : (S.filter (fun p => p % 3 = 2)).card ≤
      ∑ p ∈ S, (1 + p).factorization 3 := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p _
    split_ifs with hp
    · exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    · omega
  omega

/-- Charge each even shift in residue one to the core or to a simple prime in residue two. -/
private lemma even_shift_count {a c : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hs : ∀ p ∈ S, p.Prime)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    (S.filter (fun p => p % 3 = 1 ∧ Even ((1 + p).factorization 2))).card ≤
      Ω c + (S.filter (fun p => p % 3 = 2)).card := by
  classical
  let T := S.filter (fun p => p % 3 = 1 ∧ Even ((1 + p).factorization 2))
  let U := S.filter (fun p => p % 3 = 2)
  let V := S.filter (fun p => p % 3 ≠ 2)
  have chooseFactor (p : ℕ) (hp : p ∈ T) :
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 1 + p := by
    have h := (Finset.mem_filter.mp hp).2
    exact even_shift_factor h.1 h.2
  choose! r hprime htwo hresidue hdiv using chooseFactor
  let d := ∏ p ∈ T, r p
  have hds : d ∣ ∏ p ∈ S, (1 + p) :=
    (Finset.prod_dvd_prod_of_dvd r (fun p => 1 + p) hdiv).trans
      (Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ _))
  have hd : d ∣ 2 * (2 ^ a * c) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hds _
  have hsplit : (∏ p ∈ U, p) * (∏ p ∈ V, p) = ∏ p ∈ S, p :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => p % 3 = 2) id
  rw [← hsplit] at hd
  have hc2 : d.Coprime 2 := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (hprime p hp).coprime_iff_not_dvd.mpr fun h =>
      htwo p hp ((Nat.prime_dvd_prime_iff_eq (hprime p hp) Nat.prime_two).mp h)
  have hcv : d.Coprime (∏ q ∈ V, q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqS, hres⟩ := Finset.mem_filter.mp hq
    apply (hprime p hp).coprime_iff_not_dvd.mpr
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq (hprime p hp) (hs q hqS)).mp h
    exact hres (heq ▸ hresidue p hp)
  have hdcore : d ∣ c * (∏ q ∈ U, q) := by
    have hd' : d ∣ (c * (∏ q ∈ U, q)) * (2 * (2 ^ a) * (∏ q ∈ V, q)) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hd
    exact ((hc2.mul_right (hc2.pow_right a)).mul_right hcv).dvd_of_dvd_mul_right hd'
  have hU : ∀ q ∈ U, q.Prime := fun q hq => hs q (Finset.mem_filter.mp hq).1
  have hUnz := Finset.prod_ne_zero_iff.mpr fun q hq => (hU q hq).ne_zero
  have hval : Ω d ≤ Ω (c * (∏ q ∈ U, q)) := by
    obtain ⟨k, hk⟩ := hdcore
    have hne := mul_ne_zero_iff.mp (hk ▸ mul_ne_zero hc hUnz)
    rw [hk, ArithmeticFunction.cardFactors_mul hne.1 hne.2]
    omega
  have hUcount : Ω (∏ q ∈ U, q) = U.card :=
    count_prime_product (r := fun q => q) hU
  rw [count_prime_product hprime, ArithmeticFunction.cardFactors_mul hc hUnz, hUcount] at hval
  exact hval

private lemma seed_not_seven {p a : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) : ¬ p ∣ 2 ^ a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have hs := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq := hs.pow a
  rw [hneg] at hsq
  have hm := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [ZMod.card] at hm
  omega

private lemma finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hi
  obtain ⟨g, hg, h⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨a, ha, hNa⟩ := (Set.Infinite.exists_gt hi N)
    exact ⟨a, hNa, ha⟩)
  choose v hv heq using h
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun t _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    exact add_le_add_right (one_div_le_one_div_of_le hpos hden) _
  exact (hf (hg hij)).not_ge (by simpa only [heq] using hprod)

/-- A fixed upper bound on the number of positive terms suffices.
The values of individual denominators may grow without bound. -/
private lemma finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite := by
  classical
  apply (Set.finite_iUnion (fun k : Fin (B+1) => finite_fixed_length_ratios k.val hf)).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (B+1) := ⟨S.card, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, S.orderEmbOfFin rfl, fun j => hpos _ (S.orderEmbOfFin_mem rfl j), ?_⟩
  rw [heq]
  conv_lhs => rw [← S.map_orderEmbOfFin_univ (k := S.card) rfl, Finset.prod_map]
  rfl

/-- The balance in a fixed core makes the required ratio strictly increasing with a. -/
private lemma strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

private lemma ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (pos : ∀ p ∈ S, 0 < p)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (2*(c:ℚ)/(K:ℚ))*(2:ℚ)^a/(2^a+1) = ∏ p ∈ S, (1+1/(p:ℚ)) := by
  have hcast : ((2:ℚ)^a+1)*K*(∏ p ∈ S, (1+(p:ℚ))) =
      2*(2^a*(c:ℚ))*(∏ p ∈ S, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) bal
  have hden : (∏ p ∈ S, (p:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (pos p hp).ne')
  have hpterm (p : ℕ) (hp : p ∈ S) : 1+1/(p:ℚ) = (1+p)/(p:ℚ) := by
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hpterm, Finset.prod_div_distrib]
  have hnK : (K:ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hseed : (2:ℚ)^a+1 ≠ 0 := by positivity
  field_simp [hnK, hden, hseed]
  linarith only [hcast]

/-- Bound the residue-one simple primes with shift valuation one. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → 3 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3 ^ 7 * 139 ^ 2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let D := S.filter (fun p => p % 3 = 2)
      1 + a.factorization 3 + σ.factorization 3 + D.card ≤ c.factorization 3 →
      (S.filter (fun p => p % 3 = 1 ∧ (1 + p).factorization 2 = 1)).card ≤ B

/-- Bound the residue-one primes with larger odd shift valuation that
divide another simple shift, after excluding fixed core divisors. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → 3 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3 ^ 7 * 139 ^ 2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let D := S.filter (fun p => p % 3 = 2)
      1 + a.factorization 3 + σ.factorization 3 + D.card ≤ c.factorization 3 →
      let T := S.filter (fun p => p % 3 = 1 ∧ Odd ((1 + p).factorization 2) ∧
        3 ≤ (1 + p).factorization 2 ∧ ¬ p ∣ σ)
      (∀ p ∈ T, ∃ q ∈ S, p ∣ 1 + q ∧ 2 * p - 1 ≤ q) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3.H1 := by
  classical
  intro h₁ h₂ c hc hpower hc3
  obtain ⟨B₁, hB₁⟩ := h₁ c hc hpower hc3
  obtain ⟨B₂, hB₂⟩ := h₂ c hc hpower hc3
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hσ : 0 < σ := Finset.prod_pos fun _ _ => by positivity
  let B := c.factorization 3 + (Ω c + c.factorization 3) + (B₁ + (B₂ + (σ + 1)))
  apply (finite_bounded_support_ratios B (strictMono_core_ratio hc.pos hσ)).subset
  rintro a ⟨⟨ha, hspecial⟩, ha5, S, hcard, hsub, hs, hbal⟩
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hs p hp).1
  have h3S : 3 ∉ S := fun h => (hs 3 h).2 (dvd_mul_of_dvd_right hc3 _)
  have hd := residue_two_count ha hc h3S hprime hbal
  have hcoreval : σ.factorization 3 =
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 3 :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  rw [← hcoreval] at hd
  have hscaled := hbal
  rw [Core42255027.sigma_power_two_times ha.pos hc hc.pos.ne'] at hscaled
  let D := S.filter (fun p => p % 3 = 2)
  let E := S.filter (fun p => p % 3 = 1 ∧ Even ((1 + p).factorization 2))
  let F := S.filter (fun p => p % 3 = 1 ∧ (1 + p).factorization 2 = 1)
  let T := S.filter (fun p => p % 3 = 1 ∧ Odd ((1 + p).factorization 2) ∧
    3 ≤ (1 + p).factorization 2 ∧ ¬ p ∣ σ)
  have hD : D.card ≤ c.factorization 3 := by
    change 1 + a.factorization 3 + σ.factorization 3 + D.card ≤ c.factorization 3 at hd
    omega
  have hE : E.card ≤ Ω c + c.factorization 3 :=
    (even_shift_count hc.pos.ne' hprime hbal).trans (Nat.add_le_add_left hD _)
  have hF : F.card ≤ B₁ := hB₁ a ha hspecial ha5 S hcard hsub hs hbal hd
  have hparent : ∀ p ∈ T, ∃ q ∈ S, p ∣ 1 + q ∧ 2 * p - 1 ≤ q := by
    intro p hp
    obtain ⟨hpS, _, _, hp2, hpcore⟩ := Finset.mem_filter.mp hp
    have hpprime := hprime p hpS
    have h8 : (8 : ℕ) ∣ 1 + p := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hp2
    have hnseed := seed_not_seven (a := a) hpprime (by omega : p % 8 = 7)
    have hdiv : p ∣ ((2 ^ a + 1) * σ) * ∏ q ∈ S, (1 + q) := by
      rw [hscaled]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
    rcases (Nat.Prime.dvd_mul hpprime).mp hdiv with h | h
    · rcases (Nat.Prime.dvd_mul hpprime).mp h with hs | hc'
      · exact (hnseed hs).elim
      · exact (hpcore hc').elim
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpprime.prime _).mp h
      have hq3 := (Finset.mem_Icc.mp (hsub hq)).1
      have hqodd := (hprime q hq).odd_of_ne_two (by omega)
      have hq2 : 2 ∣ 1 + q := by
        obtain ⟨k, hk⟩ := hqodd
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + q) (hcop.mul_dvd_of_dvd_of_dvd hq2 hpq)
      exact ⟨q, hq, hpq, by omega⟩
  have hT : T.card ≤ B₂ := hB₂ a ha hspecial ha5 S hcard hsub hs hbal hd hparent
  have cover : S ⊆ D ∪ (E ∪ (F ∪ (T ∪ Finset.range (σ + 1)))) := by
    intro p hp
    simp only [Finset.mem_union]
    by_cases h2 : p % 3 = 2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h2⟩)
    have hp3 : p % 3 = 1 := by
      by_contra h
      have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hprime p hp)).mp hdiv
      exact h3S (heq.symm ▸ hp)
    by_cases he : Even ((1 + p).factorization 2)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, hp3, he⟩))
    have ho := Nat.not_even_iff_odd.mp he
    by_cases h1 : (1 + p).factorization 2 = 1
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, hp3, h1⟩)))
    have hp2 : 3 ≤ (1 + p).factorization 2 := by
      obtain ⟨k, hk⟩ := ho
      omega
    by_cases hdvd : p ∣ σ
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Finset.mem_range.mpr (by have := Nat.le_of_dvd hσ hdvd; omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (Finset.mem_filter.mpr ⟨hp, hp3, ho, hp2, hdvd⟩))))
  have bound : S.card ≤ B := calc
    _ ≤ _ := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    _ ≤ D.card + (E.card + (F.card + (T.card + (σ + 1)))) := by
      have h₁ := Finset.card_union_le E (F ∪ (T ∪ Finset.range (σ + 1)))
      have h₂ := Finset.card_union_le F (T ∪ Finset.range (σ + 1))
      have h₃ := Finset.card_union_le T (Finset.range (σ + 1))
      rw [Finset.card_range] at h₃
      omega
    _ ≤ B := by dsimp [B]; omega
  exact ⟨S, bound, fun p hp => (hprime p hp).pos,
    ratio_of_balance hσ (fun p hp => (hprime p hp).pos) hscaled⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H1_R2
