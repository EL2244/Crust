import Refine.MoulinBlock.Proof.Engine.OpenCut
/-! # The maps and sides of the opening claims as elements of O -/
noncomputable section
namespace Refine.MoulinBlock.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.long.openings
variable {G : Setup} (D : Scene G)

/-- Lane l's weights on ciphertext k, and digit d of its weights on pair p. -/
def single (l : ℕ) (k : Fin 656) : O := uncell fun c => 16384 * (nth D.lane l).1.1 (.inl (k, c))
def weight (l : ℕ) (p : Fin 728) : O := uncell fun c => 16384 * (nth D.lane l).1.1 (.inr (p, c))
def digit (l d : ℕ) (p : Fin 728) : O := onCo (dg d) (weight D l p)
/-- The factors of lk and sk for pair p. -/
def both (p : Fin 728) : O := D.dot p D.s.a D.s.a
def crossed (p : Fin 728) : O := D.dot p D.ct D.s.a + D.dot p D.s.a D.ct
/-- Minus map number e: M_lk of claim e / 2 for an even e, and M_sk for an odd one. -/
def mapAt (e : ℕ) : O := ∑ p ∈ D.pairs, digit D (e / 16) (e / 2 % 8) p * (if e % 2 = 0 then both D p else crossed D p) +
  if e % 16 = 1 then ∑ k ∈ D.cts, single D (e / 16) k * D.s.a k else 0
def MapsAre (r : ring.residues.Residues) : Prop := Residues r .Q1 (48 * 16384) fun n => refl (co (mapAt D (n / 16384))) (n % 16384)
variable {D}
theorem weigh_eq (l d : ℕ) (J ph) : D.weigh l d J ph =
    Moulin.Engine.fold (∑ p ∈ D.pairs, digit D l d p * J p + if d = 0 then ∑ k ∈ D.cts, single D l k * ph k else 0) := rfl
theorem weigh_maps {c : ℕ} (lk sk : O) : D.weigh (c / 8) (c % 8) (D.J sk fun _ => lk) (fun k => -(D.s.a k * sk)) =
    Moulin.Engine.fold (-(mapAt D (2 * c) * lk + mapAt D (2 * c + 1) * sk)) := by
  rw [weigh_eq, mapAt, mapAt, show 2 * c / 16 = c / 8 by omega, show (2 * c + 1) / 16 = c / 8 by omega, show 2 * c / 2 = c by omega,
    show (2 * c + 1) / 2 = c by omega, if_neg (show ¬ 2 * c % 16 = 1 by omega), if_congr (show (2 * c + 1) % 16 = 1 ↔ c % 8 = 0 by omega) rfl rfl]
  simp only [show 2 * c % 2 = 0 by omega, show ¬ (2 * c + 1) % 2 = 0 by omega, if_true, if_false, add_zero, add_mul, sum_mul, neg_add,
    ← sum_neg_distrib, ← add_assoc, ← sum_add_distrib]
  refine congrArg Moulin.Engine.fold (congrArg₂ _ (sum_congr rfl fun p _ => ?_) ?_)
  · simp only [Scene.J, Scene.dot, Scene.quad, both, crossed]; ring
  · split_ifs
    · rw [sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
    · simp
theorem join_sum {ι : Type} (s : Finset ι) (g : ℕ) (f : ι → ℕ → ℤ) : join g (fun m => ∑ p ∈ s, f p m) = ∑ p ∈ s, join g (f p) := by
  simp only [join, sum_add_distrib, mul_sum]
/-- Sums on limbs join to the product modulo prime g. -/
theorem join_nega (x y : O) {g i : ℕ} (hi : i < 16384) :
    join g (fun m => nega 16384 (co x) (limbOf (co y) m) i) ≡ co (x * y) i [ZMOD prime g] := by
  have e : join g (fun m => nega 16384 (co x) (limbOf (co y) m) i) = nega 16384 (co x) (fun j => join g (limbOf (co y) · j)) i := by
    simp only [join, nega_add_right]
  rw [e, co_mul_one _ _ hi]
  exact nega_modEq (fun _ _ => .refl _) (fun j _ => join_limbs _ g j ▸ bmod_modEq _ _) hi
theorem co_digit (l d : ℕ) (p : Fin 728) {j : ℕ} (hj : j < 16384) : co (digit D l d p) j = dg d (co (weight D l p) j) := by
  rw [digit, co_onCo, if_pos hj]
end Refine.MoulinBlock.Engine.Op
