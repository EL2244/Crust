import Moulin.Proof.Engine.BaseEachLaw
import Moulin.Proof.Engine.EndLaw
import MoulinUnaided.Whole.Commit.Scheme
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset Function
open _root_.Common (each gauss)
open Moulin.Engine.End (eltP belowP)
open scoped ENNReal
variable {Q ι α β : Type} {R : Q → Type} (a : (x : Q) → PMF (R x))

def rowP (n : ℕ) (μ : PMF ℤ) : PMF (Fin n → O) := each n fun _ => eltP 64 μ
def matP : PMF (Fin 142 → Fin 6 → O) := each 142 fun _ => rowP 6 (belowP p)
def Capped (e : Fin 142 → O) : Prop := ∑ i, ∑ k ∈ range 256, (co (e i) (64 * k)).natAbs ≤ 131070
def planted (A : Fin 142 → Fin 6 → O) (s : Fin 6 → O) (e : Fin 142 → O) : ComKey := (A, fun i => pos p (∑ j, A i j * s j + e i))
def keyP (plant : Prop) : PMF (ComKey × (Fin 6 → O)) := matP.bind fun A =>
  if plant then (rowP 6 (gauss 3.2 0)).bind fun s => (rowP 142 (gauss 3.2 0)).bind fun e => .pure (planted A s (if Capped e then e else 0), s)
  else (rowP 142 (belowP p)).bind fun b => .pure ((A, b), 0)

theorem lawOf_elt_eq (d : ℕ) (x : Coin.Prog Q R ℤ) : lawOf a (elt d x) = eltP d (lawOf a x) := by
  rw [elt, lawOf_map, Base.lawOf_each_eq, eltP]
theorem lawOf_below_eq (N : ℕ) : lawOf a (below N : Coin.Prog Q R ℤ) = belowP N := rfl
theorem lawOf_row (n : ℕ) (x : Coin.Prog Q R ℤ) : lawOf a (each n fun _ => elt 64 x) = rowP n (lawOf a x) := by
  simp only [Base.lawOf_each_eq, lawOf_elt_eq, rowP]
theorem lawOf_mat : lawOf a (each 142 fun _ => each 6 fun _ => elt 64 (below p) : Coin.Prog Q R _) = matP := by
  simp only [Base.lawOf_each_eq (n := 142), lawOf_row, lawOf_below_eq, matP]
attribute [local irreducible] each elt rowP matP in
theorem lawM_comKey (plant : Prop) : distM 0 (comKey plant) = keyP plant := by
  have g : lawOf (askLaw 0) (Coin.call (Ask.gauss 3.2 0)) = gauss 3.2 0 := lawOf_call _ _
  unfold comKey keyP
  rw [lawM_eq, lawOf_bind, lawOf_mat]
  refine congrArg _ (funext fun A => ?_)
  split_ifs
  · simp only [lawOf_bind, lawOf_row, g, lawOf_pure]
    exact congrArg _ (funext fun s => congrArg _ (funext fun e => congrArg (fun e => PMF.pure (planted A s e, s))
      (if_congr (show _ ↔ Capped e from Iff.rfl) rfl rfl)))
  · simp only [lawOf_bind, lawOf_row, lawOf_below_eq, lawOf_pure]
theorem in_rowP {n : ℕ} {μ : PMF ℤ} {v : Fin n → O} (h : v ∈ (rowP n μ).support) (i : Fin n) : In 64 (v i) := by
  rw [PMF.mem_support_iff, rowP, Base.each_apply, prod_ne_zero_iff] at h
  obtain ⟨w, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 (h i (mem_univ i)))
  exact e ▸ In_poly (by norm_num) _
theorem in_matP {A : Fin 142 → Fin 6 → O} (h : A ∈ matP.support) (i : Fin 142) (j : Fin 6) : In 64 (A i j) := by
  rw [PMF.mem_support_iff, matP, Base.each_apply, prod_ne_zero_iff] at h
  exact in_rowP ((PMF.mem_support_iff _ _).2 (h i (mem_univ i))) j

theorem mean_each_apart {n : ℕ} (P P' : Fin n → PMF β) (i : Fin n) (h : ∀ j ≠ i, P j = P' j) (g : (Fin n → β) → ℝ≥0∞) :
    mean (each n P) g = mean (P i) fun b => mean (each n P') fun v => g (update v i b) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    revert h
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i
    · have e : (fun k : Fin n => P k.succ) = fun k => P' k.succ := funext fun k => h _ (Fin.succ_ne_zero k)
      simp only [Base.mean_each_succ, Fin.update_cons_zero, mean_const, e]
    · simp only [Base.mean_each_succ]
      rw [mean_comm (P j.succ) (P' 0), h 0 (Fin.succ_ne_zero j).symm]
      refine congrArg _ (funext fun b => ?_)
      rw [ih (fun k => P k.succ) (fun k => P' k.succ) j fun k hk => h _ fun e => hk (Fin.succ_injective _ e)]
      simp only [← Fin.cons_update]
theorem mean_family_apart [Fintype ι] [DecidableEq ι] (x x' : ι → Coin.Prog Q R β) (i : ι) (h : ∀ j ≠ i, x j = x' j) (g : (ι → β) → ℝ≥0∞) :
    mean (lawOf a (family x)) g = mean (lawOf a (x i)) fun b => mean (lawOf a (family x')) fun v => g (update v i b) := by
  rw [Base.lawOf_family_eq, Base.lawOf_family_eq, mean_map, mean_each_apart _ (fun k => lawOf a (x' ((Fintype.equivFin ι).symm k)))
    (Fintype.equivFin ι i) fun k hk => by rw [h _ fun e => hk (by rw [← e, Equiv.apply_symm_apply])]]
  simp only [Equiv.symm_apply_apply, mean_map]
  refine congrArg _ (funext fun b => congrArg _ (funext fun w => ?_))
  rw [update_comp_equiv, Equiv.symm_apply_apply]

end MoulinUnaided.Whole.LatticeCommit
