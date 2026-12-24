-- Counterpart under static corruption: `MoulinHelped.Proof.Check.Affine`.
import Moulin.Proof.Majority.Check.Affine
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Model.CheckTerms
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Check.Aff
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums Affine)
open MoulinMajority.Check.Aff

def ClaimAffine (C : Dealt → InnerProduct) : Prop :=
  (∀ n, Check.Affine fun v => (C v).x n) ∧ (∀ n, Check.Affine fun v => (C v).y n) ∧ Check.Affine fun v => (C v).z

theorem read_affine (x : Affine) : Check.Affine fun v : Dealt => read v x :=
  ⟨x.linear, x 0, fun v => congrFun (AffineMap.decomp x) v⟩
theorem quad_affine (P : Plan) (n : ℕ) : Check.Affine fun v : Dealt => P.quad (read v) n :=
  Aff.map (Aff.pi fun _ => read_affine _) ofCoords.toLinearMap
theorem folded_affine (R : Fold) {C : Dealt → InnerProduct} {ρ : Dealt → ℕ → Kp} (hC : ClaimAffine C)
    (hρ : ∀ m, Check.Affine fun v => ρ v m) (τ : Sums) (r : Kp) : ClaimAffine fun v => R.folded (C v) (ρ v) τ r :=
  have H (m : ℕ) : Check.Affine fun v => nth τ m + ρ v m := add (const _) (hρ m)
  ⟨fun _ => Aff.ite _ (thru _ _ (fun _ => hC.1 _) r) (const 0),
    fun _ => Aff.ite _ (thru _ _ (fun _ => hC.2.1 _) r) (const 0),
    thru (F := fun n v => R.opened (C v) (ρ v) τ n) (range (2 * R.len - 1)) R.at
      (fun n => Aff.ite _ (H n) (Aff.ite _
        (sub hC.2.2 (sum _ fun m _ => H m)) (H _))) r⟩
theorem cons_affine {C : Dealt → InnerProduct} (hC : ClaimAffine C) {x y : Dealt → Kp} (hx : Check.Affine x)
    (hy : Check.Affine y) : ClaimAffine fun v => (C v).cons (x v) (y v) :=
  ⟨fun | 0 => hx | n + 1 => hC.1 n, fun | 0 => hy | n + 1 => hC.2.1 n, hC.2.2⟩

variable (P : Plan) (l : List OpenedRelation) (r₀ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
theorem claim1_affine : ClaimAffine fun v => claim1 v l r₀ :=
  ⟨fun _ => elim _ 0 fun _ => Aff.map (read_affine _) (LinearMap.toSpanSingleton Fp Kp _),
    fun _ => elim _ 0 fun _ => Aff.map (read_affine _) (Algebra.linearMap Fp Kp),
    list_sum _ fun _ => Aff.map (sub (const _) (read_affine _)) (LinearMap.toSpanSingleton Fp Kp _)⟩
theorem Plan.claim3_affine : ClaimAffine fun v => P.claim3 v l r₀ τ₂ r₁ :=
  cons_affine (folded_affine _ (claim1_affine l r₀) (fun _ => quad_affine P _) τ₂ r₁) (quad_affine P _) (quad_affine P _)
theorem Plan.claim5_affine : ClaimAffine fun v => P.claim5 v l r₀ τ₂ r₁ τ₄ r₂ :=
  folded_affine _ (P.claim3_affine l r₀ τ₂ r₁) (fun _ => quad_affine P _) τ₄ r₂
theorem Plan.ends_affine : Check.Affine fun v => P.ends v l r₀ τ₂ r₁ τ₄ r₂ := by
  have h := P.claim5_affine l r₀ τ₂ r₁ τ₄ r₂
  refine Aff.pi fun i => ?_
  fin_cases i
  exacts [h.1 0, h.2.1 0, h.2.2]
theorem Plan.coin_affine (n : ℕ) : Check.Affine fun v => P.coin v n := quad_affine P _
theorem Plan.mask2_affine (m : ℕ) : Check.Affine fun v => P.mask2 v m := quad_affine P _
theorem Plan.mask4_affine (m : ℕ) : Check.Affine fun v => P.mask4 v m := quad_affine P _

theorem sumP_eq (n : ℕ) (r : Kp × Kq) (x : ℕ → Fp) :
    sumP n r x = ofCoords (fun c => x (n + c)) + ∑ k ∈ range n, x k • r.1 ^ (k + 1) := by
  rw [sumP, fitSum, wide_narrow, Prod.fst_add]
  congr 1
def sumPL (n : ℕ) (r : Kp × Kq) : (ℕ → Fp) →ₗ[Fp] Kp :=
  ofCoords.toLinearMap ∘ₗ LinearMap.pi (fun c : Fin 8 => LinearMap.proj (n + c)) +
    ∑ k ∈ range n, LinearMap.toSpanSingleton Fp Kp (r.1 ^ (k + 1)) ∘ₗ LinearMap.proj k
theorem sumPL_apply (n : ℕ) (r : Kp × Kq) (x : ℕ → Fp) : sumPL n r x = sumP n r x := by
  rw [sumP_eq, sumPL, LinearMap.add_apply, LinearMap.sum_apply]
  rfl
theorem sumP_affine (n : ℕ) (r : Kp × Kq) (b : Bool) : Check.Affine fun v : Dealt => sumP n r (v b) :=
  ⟨sumPL n r ∘ₗ LinearMap.proj b, 0, fun v => by rw [add_zero, LinearMap.comp_apply, sumPL_apply]; rfl⟩
end MoulinHelped.Adaptive
