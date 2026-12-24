import Ogive.Proof.Three.BareOnce
import Common.Ladder.Proof.Convolve
import Common.Tools.Mean
/-! # Uniform pads and masks under a shift -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
open Classical Function Common Common.Hop
variable {Γ : Setting}

/-- The first K pads, each moved by c. -/
def moved (K : ℕ) (c : Fin 64 → Γ.ρ.Half) (x : Hash × Pads Γ) : Hash × Pads Γ := (x.1, fun t => if t.val < K then (x.2 t).map (c t + ·) else x.2 t)
theorem unless_add {β : Type} [Fintype β] [AddGroup β] (out : PMF Bool) (c : β) : (unless' out (unif β)).map (Option.map (c + ·)) = unless' out (unif β) := by
  simp only [unless', PMF.monad_map_eq_map, bind, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  cases b
  · simp only [Bool.false_eq_true, if_false, PMF.map_comp]
    conv_rhs => rw [← unif_map_add c, PMF.map_comp]
    rfl
  · simp only [if_true]; exact PMF.pure_map ..
theorem commitLaw_moved (K : ℕ) (c : Fin 64 → Γ.ρ.Half) : (commitLaw Γ).map (moved K c) = commitLaw Γ := by
  have h := Ladder.each_map 64 (fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half)) fun t y => if t.val < K then y.map (c t + ·) else y
  have e : (fun t : Fin 64 => (unless' Γ.D.noPad (unif Γ.ρ.Half)).map fun y => if t.val < K then y.map (c t + ·) else y) = fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half) := by
    funext t; split_ifs
    · exact unless_add _ _
    · exact PMF.map_id _
  rw [e] at h
  simp only [commitLaw, bind, PMF.map_bind, pure, PMF.pure_map]
  refine congrArg _ (funext fun d => ?_)
  conv_rhs => rw [h]
  rw [PMF.bind_map]; rfl
theorem padsOf_moved (K : ℕ) (c : Fin 64 → Γ.ρ.Half) (x : Hash × Pads Γ) :
    padsOf K (moved K c x).2 = (padsOf K x.2).map fun pad => below K fun t => c t + pad t := by
  have : (∀ t : Fin 64, t.val < K → ((moved K c x).2 t).isSome) ↔ ∀ t : Fin 64, t.val < K → (x.2 t).isSome :=
    forall₂_congr fun t h => by simp [moved, h]
  simp only [padsOf, this]; split_ifs with h
  · refine congrArg some (funext fun t => ?_)
    by_cases k : t.val < K
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h t k); simp [below, moved, k, hy]
    · simp [below, k]
  · rfl
/-- Values that are uniform at the places of a list, and zero past it. -/
def spread {γ : Type} (l : List γ) : PMF (Counts Γ) := each 64 fun k : Fin 64 => l[k.val]?.elim (.pure 0) fun _ => unif Γ.ρ.Circle
theorem spread_add {γ : Type} (l : List γ) (c : Counts Γ) (h : ∀ k : Fin 64, l[k.val]? = none → c k = 0) : (spread (Γ := Γ) l).map (· + c) = spread l := by
  have := Ladder.each_map 64 (fun k : Fin 64 => l[k.val]?.elim (.pure 0) fun _ => unif Γ.ρ.Circle) fun k y => y + c k
  refine this.symm.trans (congrArg (each 64) (funext fun k => ?_))
  cases e : l[k.val]? with
  | none => simp [h k e, PMF.pure_map]
  | some y => simpa only [Option.elim, add_comm] using unif_map_add (c k)
end Ogive.Three.Proof.BareStep
