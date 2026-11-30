import OMAStatements.S_oeis_a298023
import Mathlib

open PowerSeries OMA.S_oeis_a298023

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298023.main) := by
  intro h
  obtain ⟨hg, hr⟩ := h
  have r8 : a 8 = 2 * a 7 - a 6 + a 5 - 2 * a 4 + a 3 := hr 8 (by norm_num)
  ring_nf at hg
  simp only [← map_ofNat (C : ℤ →+* PowerSeries ℤ)] at hg
  have hc := congrArg (coeff 8) hg
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_C,
    coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_X, coeff_mk] at hc
  norm_num at hc
  omega
