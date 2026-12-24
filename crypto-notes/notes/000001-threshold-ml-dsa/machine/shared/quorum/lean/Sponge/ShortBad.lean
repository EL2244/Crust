import Sponge.ShortBadD
/-! SHAKE128 on one block: the chance to stop. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
variable {N n : Nat}
theorem cap_step {P : Prop} {a b x : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) (h : P → a ≤ b + x) : a ≤ b + cap P x := by
  unfold cap
  split
  · exact h ‹_ ∧ _›.1
  · grind
theorem num_start {N f t e g : Rat} (hN : 0 ≤ N) (he : 0 ≤ e) (hf : f ≤ 2) (ht : t ≤ 1) (hg : 4 * g ≤ e * e) :
    (3 * N + f + 0) * e + (N * (N + 1 + 2 * t) + 2 * N * N) * (e * e) + (2 * N - 0) * ((N + 2) * (e * e) + 2 * N * g) ≤
      (N + 1) * (4 * e) + (N + 1) * (N + 1) * (8 * (e * e)) := by
  have h1 := Rat.mul_nonneg he he
  have h2 := Rat.mul_le_mul_of_nonneg_right hf he
  have h3 := Rat.mul_le_mul_of_nonneg_right ht (Rat.mul_nonneg hN h1)
  have h4 := Rat.mul_le_mul_of_nonneg_left hg (Rat.mul_nonneg hN hN)
  have h5 := Rat.mul_nonneg hN he
  have h6 := Rat.mul_nonneg hN h1
  have h7 := Rat.mul_nonneg hN h6
  grind
end Threshold.Sponge
