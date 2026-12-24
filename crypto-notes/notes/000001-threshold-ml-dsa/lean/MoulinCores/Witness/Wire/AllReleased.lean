import MoulinCores.Main

/-! # The bound on messages if each attempt counts as a test

The games on messages count an attempt as a test once one honest signer calls Release. Where callers cap their own calls of Release and not the nonces,
this count can pass `2^65`. It stays under the cap on attempts. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly Finset Real MoulinCores.Join

/-- The factor at `2^67` attempts and as many tests is at most `2^0.74`. -/
theorem wide_factor {k Q T : ℕ} (hk : Scale k) (hQ : Q ≤ 2 ^ 67) (hT : T ≤ 2 ^ 67) {y a : ℝ} (hy : 0 ≤ y) :
    smoothFactor ^ (3 * Q) * exp (T * loss k 1024) * y ^ (1 - 1 / 1024 : ℝ) ≤ 2 ^ (0.74 + a / 1024) * max y (bits a) := by
  have h : (Q : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  have h' : (T : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hT
  have h1 : (T : ℝ) * loss k 1024 ≤ 0.508 :=
    calc (T : ℝ) * loss k 1024 ≤ T * (0.127 / 2 ^ 65) := mul_le_mul_of_nonneg_left (loss_le hk) (Nat.cast_nonneg _)
      _ ≤ 2 ^ 67 * (0.127 / 2 ^ 65) := by gcongr
      _ = _ := by norm_num
  have h2 : ((3 * Q : ℕ) : ℝ) / 2 ^ 108 ≤ 3 * 2 ^ 67 / 2 ^ 108 := by push_cast; gcongr
  have f : smoothFactor ^ (3 * Q) * exp (T * loss k 1024) ≤ 2 ^ (0.74 : ℝ) :=
    calc _ ≤ exp (((3 * Q : ℕ) : ℝ) / 2 ^ 108) * exp (T * loss k 1024) := by gcongr; exact smoothFactor_pow_le _
      _ ≤ _ := by
        rw [← exp_add, rpow_def_of_pos two_pos]
        have := log_two_gt_d9
        refine exp_le_exp.2 ?_
        norm_num at *; linarith
  calc _ ≤ 2 ^ (0.74 : ℝ) * (2 ^ (a / 1024) * max y (bits a)) := mul_le_mul f (power_le hy) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← rpow_add two_pos]
theorem wide_floor {T : ℕ} (hT : T ≤ 2 ^ 67) : 2 * T * bits 167 ≤ bits 99 := by
  have h : (T : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hT
  rw [bits_ofNat 167, bits_ofNat 99]
  calc _ ≤ 2 * 2 ^ 67 * (1 / 2 ^ 167 : ℝ) := by gcongr
    _ = _ := by norm_num

/-- **At `2^67` tests.** With exact noise, in both kinds, the floor is `2^-99` and the end term is raised by at most `0.74 + a/1024` bits from `2^-a` on,
which is 0.87 bit at `a = 128`. -/
theorem all_released (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (h h' m : ℕ) (ε a : ℝ) (ok : p.Ok) (sub : C ⊆ C') (size : #C' = p.f)
    (tries : N.tries ≤ 2 ^ 67) (tests : N.tests ≤ 2 ^ 67) :
    (∀ A : Player R (Bytes × Sig), R.Ok ε → A.Calls h h' m → Pr (game C C' N A) ≤ (h' + m) * ε + bits 217 + bits 99 +
      2 ^ (0.74 + a / 1024) * max (endTerm C N (translate C C' N A) (h + 4 * m) (2 * m)) (bits a)) ∧
    ∀ (panel : p.Crew → Finset p.Party) (A : First.Player R (Bytes × Sig)), First.Ok R panel ε → A.Calls h h' m →
      Pr (First.game panel C C' N A) ≤ (h' + 4 * m) * ε + bits 217 + bits 99 +
        2 ^ (0.74 + a / 1024) * max (endTerm C N (First.translate panel C C' N A) (h + 4 * m) m) (bits a) := by
  have floor := wide_floor tests
  refine ⟨fun A rings calls => ?_, fun panel A rings calls => ?_⟩
  · have e := Main.onMessages p R C C' N A h h' m ε 1024 ok rings sub size tries (by norm_num) le_rfl calls
    have f := wide_factor ok.scale tries tests (a := a) (endTerm_nonneg C N (translate C C' N A) (h + 4 * m) (2 * m))
    linarith
  · have e := Main.onMessagesFirst p R panel C C' N A h h' m ε 1024 ok rings sub size tries (by norm_num) le_rfl calls
    have f := wide_factor ok.scale tries tests (a := a) (endTerm_nonneg C N (First.translate panel C C' N A) (h + 4 * m) m)
    linarith

end MoulinCores.Wire.Witness
