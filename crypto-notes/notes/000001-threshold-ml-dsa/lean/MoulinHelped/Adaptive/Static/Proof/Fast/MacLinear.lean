-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.MacLinear`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgLin
import MoulinHelped.Proof.MacField
open Common Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.MacField
open MoulinHelped.MacField
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {L L' : OutputShares → Vals}

def up : Twin →+* MoulinHelped.MacField.K × MoulinHelped.MacField.Kq := (algebraMap Fp MoulinHelped.MacField.K).prodMap (algebraMap Fq MoulinHelped.MacField.Kq)
theorem up_mul (c : Twin) (x : MoulinHelped.MacField.K × MoulinHelped.MacField.Kq) : up c * x = (c.1 • x.1, c.2 • x.2) :=
  Prod.ext (Algebra.smul_def c.1 x.1).symm (Algebra.smul_def c.2 x.2).symm
theorem wide_smul' (c : Twin) (v : Vals) : MoulinHelped.MacField.wide (c • v) = up c * MoulinHelped.MacField.wide v := by rw [MoulinHelped.MacField.wide_smul, up_mul]
theorem narrow_up (c : Twin) (x : MoulinHelped.MacField.K × MoulinHelped.MacField.Kq) : MoulinHelped.MacField.narrow (up c * x) = c • MoulinHelped.MacField.narrow x := by rw [up_mul, MoulinHelped.MacField.narrow_smul]
theorem _root_.MoulinHelped.Adaptive.Lin.wideM (h : Lin L) : Half up fun o => MoulinHelped.MacField.wide (L o) :=
  ⟨fun x y => by simp only [h.1, MoulinHelped.MacField.wide_add], fun c x => by simp only [h.2, wide_smul']⟩
theorem _root_.MoulinHelped.Adaptive.Lin.elementM (h : Lin L) (k : ℕ) : Half up fun o => MoulinHelped.MacField.element (L o) k := (h.skip _).wideM
theorem _root_.MoulinHelped.Adaptive.Lin.narrowM {φ : OutputShares → MoulinHelped.MacField.K × MoulinHelped.MacField.Kq} (h : Half up φ) : Lin fun o => MoulinHelped.MacField.narrow (φ o) :=
  ⟨fun x y => by simp only [h.1, MoulinHelped.MacField.narrow_add], fun c x => by simp only [h.2, narrow_up]⟩
theorem _root_.MoulinHelped.Adaptive.Half.leftM {φ : OutputShares → MoulinHelped.MacField.K × MoulinHelped.MacField.Kq} (h : Half up φ) : Half (fun c => algebraMap Fp MoulinHelped.MacField.K c.1) fun o => (φ o).1 :=
  ⟨fun x y => congrArg Prod.fst (h.1 x y), fun c x => congrArg Prod.fst (h.2 c x)⟩
theorem _root_.MoulinHelped.Adaptive.Half.rightM {φ : OutputShares → MoulinHelped.MacField.K × MoulinHelped.MacField.Kq} (h : Half up φ) : Half (fun c => algebraMap Fq MoulinHelped.MacField.Kq c.2) fun o => (φ o).2 :=
  ⟨fun x y => congrArg Prod.snd (h.1 x y), fun c x => congrArg Prod.snd (h.2 c x)⟩
theorem _root_.MoulinHelped.Adaptive.Half.pairM {φ : OutputShares → MoulinHelped.MacField.K} {ψ : OutputShares → MoulinHelped.MacField.Kq} (h : Half (fun c => algebraMap Fp MoulinHelped.MacField.K c.1) φ)
    (h' : Half (fun c => algebraMap Fq MoulinHelped.MacField.Kq c.2) ψ) : Half up fun o => (φ o, ψ o) :=
  ⟨fun x y => Prod.ext (h.1 x y) (h'.1 x y), fun c x => Prod.ext (h.2 c x) (h'.2 c x)⟩
theorem _root_.MoulinHelped.Adaptive.Half.elem4M {f : OutputShares → Fin 4 → Fp} (h : ∀ c, Half Prod.fst (f · c)) :
    Half (fun c => algebraMap Fp MoulinHelped.MacField.K c.1) fun o => MoulinHelped.MacField.ofCoords (f o) :=
  ⟨fun x y => by rw [← map_add]; exact congrArg _ (funext fun c => (h c).1 x y),
    fun c x => by rw [← Algebra.smul_def, ← map_smul]; exact congrArg _ (funext fun k => (h k).2 c x)⟩
theorem _root_.MoulinHelped.Adaptive.Half.smul4M (a : Fp) {φ : OutputShares → MoulinHelped.MacField.K} {π : Twin → MoulinHelped.MacField.K} (h : Half π φ) : Half π fun o => a • φ o := by
  simp only [Algebra.smul_def]; exact h.mul _
theorem byCoef_add (n : ℕ × ℕ) (x y : ℕ → MoulinHelped.MacField.K × MoulinHelped.MacField.Kq) : MoulinHelped.MacField.byCoef n (fun e => x e + y e) = MoulinHelped.MacField.byCoef n x + MoulinHelped.MacField.byCoef n y := by
  unfold MoulinHelped.MacField.byCoef; rw [← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_add]
  refine congrArg _ (funext fun k => ?_)
  simp only [Prod.fst_add, Prod.snd_add, map_add, nth_eq, Pi.add_apply]; ext <;> split_ifs <;> simp
theorem byCoef_up (n : ℕ × ℕ) (c : Twin) (x : ℕ → MoulinHelped.MacField.K × MoulinHelped.MacField.Kq) : MoulinHelped.MacField.byCoef n (fun e => up c * x e) = c • MoulinHelped.MacField.byCoef n x := by
  unfold MoulinHelped.MacField.byCoef; rw [← cutL_apply, ← cutL_apply, ← map_smul]
  refine congrArg _ (funext fun k => ?_)
  simp only [up_mul, map_smul, nth_eq, Pi.smul_apply]; ext <;> split_ifs <;> simp
theorem _root_.MoulinHelped.Adaptive.Lin.byCoefM (n : ℕ × ℕ) {x : OutputShares → ℕ → MoulinHelped.MacField.K × MoulinHelped.MacField.Kq} (h : ∀ e, Half up (x · e)) : Lin fun o => MoulinHelped.MacField.byCoef n (x o) :=
  ⟨fun a b => by rw [← byCoef_add]; exact congrArg _ (funext fun e => (h e).1 a b),
    fun c a => by rw [← byCoef_up]; exact congrArg _ (funext fun e => (h e).2 c a)⟩
end MoulinHelped.Adaptive.MacField
