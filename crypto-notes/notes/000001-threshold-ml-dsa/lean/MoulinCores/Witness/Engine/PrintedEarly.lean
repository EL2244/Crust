import MoulinCores.MainEarly
import MoulinCores.Witness.Engine.Printed

/-! # The row 17 of 25 of the specification, with weights at any time -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinCores.Run.Printed
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness Run.Witness Honest
variable (t a n : ℕ)

/-- **The bound in numbers.** The counts are those of `bound`, with `W` more calls for weights under digests of 512 bits. -/
theorem bound_anytime (D : (sized t a n).Deployment) (hD : D.Ok (Common.q ^ 11)) (C : Finset printed.Party) (C' : Sets printed.Party printed.f) (hC : #C ≤ 8)
    (e : C'.1 = Run.widen printed C) (N : MoulinCores.Counts) (P : Opened → (sized t a n).MailCaller C C' (Bytes × Sig)) (W : ℕ) (E : End)
    (hQ : N.tries ≤ 2 ^ 67) (hT : N.tests ≤ 2 ^ 65) (hW : W ≤ 2 ^ 192)
    (hP : ∀ w, CallsBeside (fun | .weights .. => true | _ => false) (P w) W W W (2 ^ 114) (2 ^ 62) W) (hE : E.Ok) :
    onMessagesAnytime chains.draw N (D.rules C C') P ≤ bits 123 + W * bits 247 + 1.005 * N.tests * bits 166 +
      1.315 * E.advantage (forger N C (earlyAdversary N (D.rules C C') fun w => labelled (P w))) := by
  obtain ⟨x, y⟩ := deploys _ _ D _ hD
  have z := ((Main.anytimeOnEngine _ _ C C' _ N chains).2 P _ _ _ _ _ _ _ _ 204 ⟨printed_ok, met.1, rfl, hQ, hT⟩ (x C C' (e ▸ (y C hC).1)) (rings_ok t a n)
    fun w => cast (congrArg (CallsBeside · (P w) W W W (2 ^ 114) (2 ^ 62) W) (funext fun x => by cases x <;> rfl)) (hP w)).1
  generalize earlyAdversary N (D.rules C C') _ = A at z ⊢
  refine z.trans ((add_le_add (add_le_add le_rfl (error_le t a n hW)) (Main.ends _ _ _ _ _ _ _ E printed_ok hQ
    (mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Join.bits_pos _).le) hE)).trans ?_)
  have s := small (W := W) (Nat.cast_nonneg _) (by exact_mod_cast hW) (c := 3433) (d := 4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have s0 := sq_nonneg ((3433 : ℝ) * W + (4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64))
  have w0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have e : ((W + 4 * 2 ^ 114 + 4 * (9218 * 2 ^ 114 + (25 + 1) * W) + 64 * (2 * (9218 * 2 ^ 114 + (25 + 1) * W) + 1) : ℕ) : ℝ) =
      3433 * W + (4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64) := by push_cast; ring
  rw [endBound, per_move, show printed.N = 25 from rfl, e, show Fintype.card (sized t a n).Dg = 2 ^ 512 from (Nine.sizes t a n ∅ C').1.digest,
    Join.bits_ofNat 123, Join.bits_ofNat 247, Join.bits_ofNat 252, Join.bits_ofNat 198, Join.bits_ofNat 511, mul_assoc 1.005]
  generalize (N.tests : ℝ) * bits 166 = x, E.advantage _ = y, ((3433 : ℝ) * W + (4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64)) ^ 2 = u at s s0 ⊢
  norm_num at s ⊢
  linarith

end MoulinCores.Run.Printed
