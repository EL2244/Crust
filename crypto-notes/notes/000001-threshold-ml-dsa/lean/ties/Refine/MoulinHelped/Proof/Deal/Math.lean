import Refine.MoulinHelped.Proof.Open.Math
open MoulinMajority MoulinHelped
/-! # The arithmetic of a deal, in one field at a time -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinHelped.Task G} {h : Bool} [Fact (modulus h).Prime]

theorem weighL_sum {K α : Type} [_root_.Field K] [DecidableEq α] (l : List α) (hl : l.Nodup) (f g : α → K) :
    weighL (l.map f) (l.map g) = ∑ j ∈ l.toFinset, f j * g j := by
  rw [weighL_map, List.sum_toFinset _ hl]
omit [Fact (modulus h).Prime] in
theorem half_inv (z : Twin) : half h z⁻¹ = (half h z)⁻¹ := by cases h <;> rfl
theorem half_weight (s : Finset (Party G)) (a : Party G) (e : ℕ) :
    half h (weight G.point s a e) = (Lagrange.basis s (fun j => (G.point j : ZMod (modulus h))) a).eval (e : ZMod (modulus h)) := by
  rw [weight, map_prod]
  convert weightK_eq s (fun j => (G.point j : ZMod (modulus h))) a e using 2
  · simp only [map_mul, map_sub, map_natCast, half_inv]
  · congr!
/-- The code's weights among distinct parties of one committee are the model's. -/
theorem lagrL_half (hG : G.Ok) {l : List (Party G)} (hl : l.Nodup) {ρ : ℕ} (hρ : ∀ j ∈ l, j ∈ G.members ρ) (e : ℕ) :
    lagrL (numL (l.map G.point) : List (ZMod (modulus h))) e = l.map fun a => half h (weight G.point l.toFinset a e) := by
  have hv := cast_injOn (s := l.toFinset) (x := G.point) (modulus_big h)
    (fun a ha b hb => point_injOn hG ρ (hρ a (by simpa using ha)) (hρ b (by simpa using hb))) fun a _ => (hG.1 a).2
  simp only [numL, lagrL, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  refine (wtL_eq_basis l hl _ (fun a ha b hb => hv (by simpa using ha) (by simpa using hb)) ha _).trans ?_
  rw [half_weight]; congr!
/-- A weighed column is the value of the polynomial through the points. -/
theorem through_half (hG : G.Ok) {l : List (Party G)} (hl : l.Nodup) {ρ : ℕ} (hρ : ∀ j ∈ l, j ∈ G.members ρ) (v : Party G → Vals) (e g : ℕ) :
    weighL (lagrL (numL (l.map G.point) : List (ZMod (modulus h))) e) (l.map fun a => half h (v a g)) =
      half h (through G.point l.toFinset v e g) := by
  rw [lagrL_half hG hl hρ, weighL_sum l hl]
  simp [through, Finset.sum_apply]
theorem outputs_half (P : Plan) (b : Bool) (s : List (Party G)) (got : Party G → Vals) {n : ℕ}
    (hn : n < if h then (P.count t b).2 else (P.count t b).1) : half h (P.outputs t b s got n) =
      ∑ j ∈ s.toFinset, (G.point j : ZMod (modulus h)) ^ (n % t.width) * half h (got j (n / t.width)) := by
  rw [Plan.outputs, half_cut, if_pos hn]; simp
end Refine.Helped
