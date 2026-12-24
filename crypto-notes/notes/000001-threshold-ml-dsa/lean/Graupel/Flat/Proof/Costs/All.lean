import Graupel.Flat.Proof.Costs.Join
import Graupel.Flat.Proof.Costs.Signer
import Graupel.Proof.Top.KeyChain
import Graupel.Proof.Top.NumCosts
/-! # Flat Graupel: the counts of calls -/
noncomputable section
open Graupel.Flat.Count
namespace Graupel.Flat
open Classical Function Common Common.Threshold
attribute [local irreducible] Proof.Whole.Costs Law.Calls
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

attribute [local irreducible] Leaves in
theorem hinted (i) : Leaves Key.Hinted (freshBlocks F T N C A i) := by
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have keep {Q : Type} {R : Q → Type} {o : Signer.Output} (h : Key.Hinted o) : Leaves Key.Hinted (Pure.pure o : Prog Q R _) := by
    unfold Leaves; exact h
  have a := Key.leaves_run (P := fun _ => True) (toSteps F T N C) (A := A) (fun _ => Hop.leaves_true _) fun f _ _ => keep (few f)
  have b := Key.leaves_run (toSums F C) a fun _ _ h => keep h
  have c := Key.leaves_run (Sums.toSigner E caps T C F.name) b fun _ _ h => keep h
  have d := Key.leaves_run (Signer.toCore F.name) c fun _ _ h => keep h
  exact Key.leaves_run Signer.toInner d (fun _ _ h => keep h) i
theorem through : Through := fun _ F T N C A qH M b => by
  have mark {Z γ : Type} (x : Signer.Call Z γ) : x.isOra.toNat ≤ Fee.call ⟨1, 0, 0, 0, 0, 0⟩ x := by
    rcases x with _ | _ | _ | _ | _ | _ <;> exact le_rfl
  have c : (Fee.up ⟨1, 0, 0, 0, 0, 0⟩).rate.Covers 3584 := by simp [Rate.Covers, Fee.rate, Fee.up]
  refine ⟨fun i => ((steps C b ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ (k := 1792) (by simp [Rate.Covers]) i).mono (by simp)).calls ?_,
    fun i => ((steps C b ⟨0, 1, 1, 1, 1, 1, 1, 1, 1⟩ (k := 673) (by simp [Rate.Covers]) i).mono (by simp)).calls ?_,
    fun i => ((Count.tableless _ C b c i).mono (by dsimp only; omega)).calls mark,
    fun i => ((Count.freshBlocks _ C b c i).mono (by dsimp only; omega)).calls mark, hinted F T N C A⟩
  all_goals intro x; cases x <;> exact le_rfl
theorem costs : Costs := fun _ F T N C A qH M b => by
  have one {Q : Type} (_ : Q) : true.toNat ≤ 1 := le_rfl
  refine ⟨((run (pays_toPrf F T N C) (fun i => two (b i).1 (b i).2) ()).mono (by omega)).calls one,
    (Count.opening _ _ _).calls one, (Count.circular _ _ _).calls one, Count.blocks caps _,
    ((run (pays_toLast caps) (Count.freshBlocks _ C b (k := 43008) (by simp [Rate.Covers, Fee.rate, Fee.up])) ()).mono
      (by dsimp only; omega)).calls one,
    fun m => lock_asks (Signer.setting caps) _ _, (Count.unlock _ _).calls one, fun x =>
    ((run (pays_toForger caps) (Count.freshBlocks _ C b (k := 5376) (by simp [Rate.Covers, Fee.rate, Fee.up])) x).mono
      (by dsimp only; omega)).calls one⟩
end Graupel.Flat
