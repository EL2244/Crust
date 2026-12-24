import Refine.MoulinMajority.Proof.Fold.FirstProducts
import Refine.MoulinMajority.Proof.Fold.Second
open Moulin MoulinMajority.Check
/-! # What the check needs of the two folds

The check joins all relations into one claim ⟨x, y⟩ = z on elements of the check's field mod P, and shrinks it twice. Each fold reads x
and y as values of polynomials, opens their product H at enough points under masks, and evaluates all three at a coin. The
claims below state each call of fold.rs on the model's rounds P.second and P.fourth. -/
noncomputable section
namespace Refine.Moulin.Eng
open Finset Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open MoulinMajority.Check (weightAt)
open Refine.Moulin (KIs FpOk fpOf)
variable (P : MoulinMajority.Plan)

/-- k1 and k2 of a plan with this many products. -/
theorem pieces_spec (hP : Sized P) (p : Usize) (hp : p.val = P.products) :
    fold.pieces p ⦃ r => r.val.map (·.val) = [P.k1, P.k2] ⦄ :=
  spec_mono (Fold.pieces_spec p hp hP) fun _ ⟨_, _, e, a, b⟩ => by simp [e, a, b]
/-- First fold: H at the 2 k1 - 2 points past the first. -/
theorem first_products_spec (hP : Sized P) {ks : Array Usize 2#usize} (hk : ks.val.map (·.val) = [P.k1, P.k2])
    {c : relations.Claim} {w r : Kp} {M : MClaim} (hc : ClaimIs c w r M) (hn : c.y.val.length ≤ P.k1 * P.k2) :
    fold.first_products ks c ⦃ h => KsAre h.val (2 * P.k1 - 2) fun m => P.second.H M (algebraMap Fp Kp (P.second.at (m + 1))) ⦄ :=
  Fold.first_products hP le_rfl hk hc
/-- First fold: the pair and then X(ρ), and the pair's second element and then Y(ρ). -/
theorem first_fold_spec (hP : Sized P) {ks : Array Usize 2#usize} (hk : ks.val.map (·.val) = [P.k1, P.k2])
    {c : relations.Claim} {w r : Kp} {M : MClaim} (hc : ClaimIs c w r M) (hn : c.y.val.length ≤ P.k1 * P.k2)
    {rr : extension.Ext field.Fp 8#usize} {ρ : Kp} (hr : KIs rr ρ) {pair : Array (extension.Ext field.Fp 8#usize) 2#usize}
    {x₀ y₀ : Kp} (hp : KIs (pair.val[0]'(by simp)) x₀ ∧ KIs (pair.val[1]'(by simp)) y₀) :
    fold.first_fold ks rr c pair ⦃ xy =>
      KsAre (xy.val[0]'(by simp)).val (P.k2 + 1) (fun i => if i = 0 then x₀ else P.second.ext M.x ρ (i - 1)) ∧
      KsAre (xy.val[1]'(by simp)).val (P.k2 + 1) (fun i => if i = 0 then y₀ else P.second.ext M.y ρ (i - 1)) ⦄ :=
  Fold.first_fold hP hk hc hn hr hp
/-- First fold: H'(ρ), from H at all points but the first and the claim z. -/
theorem first_value_spec (hP : Sized P) (k1 : Usize) (hk : k1.val = P.k1) {rr z : extension.Ext field.Fp 8#usize} {ρ zv : Kp}
    (hr : KIs rr ρ) (hz : KIs z zv) {h : Slice (extension.Ext field.Fp 8#usize)} {hv : ℕ → Kp} (hh : KsAre h.val (2 * P.k1 - 2) hv) :
    fold.first_value k1 rr z h ⦃ v => KIs v (through (range (2 * P.k1 - 1)) P.second.at (openedOf P.second zv hv) ρ) ⦄ :=
  Fold.first_value hP k1 hk hr hz hh
/-- Second fold: H = X Y at 0 and at 2 to 2 k2, from X and Y at 0 to k2. -/
theorem second_products_spec (hP : Sized P) {x y : Slice (extension.Ext field.Fp 8#usize)} {xf yf : ℕ → Kp}
    (hx : KsAre x.val (P.k2 + 1) xf) (hy : KsAre y.val (P.k2 + 1) yf) :
    fold.second_products x y ⦃ h => KsAre h.val (2 * P.k2) fun m =>
      P.fourth.H ⟨xf, yf, 0⟩ (algebraMap Fp Kp (if m < 1 then m else m + 1 : ℕ)) ⦄ :=
  Fold.second_products (c := ⟨xf, yf, 0⟩) hP hx hy
/-- Second fold: X(ρ) or Y(ρ). -/
theorem second_fold_spec (hP : Sized P) {rr : extension.Ext field.Fp 8#usize} {ρ : Kp} (hr : KIs rr ρ)
    {x : Slice (extension.Ext field.Fp 8#usize)} {xf : ℕ → Kp} (hx : KsAre x.val (P.k2 + 1) xf) :
    fold.second_fold rr x ⦃ v => KIs v (P.fourth.ext xf ρ 0) ⦄ := Fold.second_fold hP hr hx
/-- Second fold: H'(ρ), from H at 0 and at 2 to 2 k2 and the claim z. -/
theorem second_value_spec (hP : Sized P) {rr z : extension.Ext field.Fp 8#usize} {ρ zv : Kp} (hr : KIs rr ρ) (hz : KIs z zv)
    {h : Slice (extension.Ext field.Fp 8#usize)} {hv : ℕ → Kp} (hh : KsAre h.val (2 * P.k2) hv) :
    fold.second_value rr z h ⦃ v => KIs v (through (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) (openedOf P.fourth zv hv) ρ) ⦄ :=
  Fold.second_value hP hr hz hh
/-- Whether the coin misses the points 1 to k2. -/
theorem misses_spec {rr : extension.Ext field.Fp 8#usize} {ρ : Kp} (hr : KIs rr ρ) (k2 : Usize) (hk : k2.val < 2 ^ 31) :
    fold.misses rr k2 ⦃ b => (b = true ↔ ∀ e ∈ Icc 1 k2.val, ρ ≠ algebraMap Fp Kp (e : ℕ)) ⦄ := Fold.misses_spec hr k2 hk
end Refine.Moulin.Eng
