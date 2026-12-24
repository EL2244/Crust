import Ogive.Proof.Three.CoreTop
/-! # The last game and the core: the verdicts -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type}

theorem eval_onFips (g : Table Γ) (w : Written Γ) (p : P α) : eval (seenPub g w) (p.via fips) = eval (gB g) p := eval_via _ _ p
theorem ind_le {p : Prop} [Decidable p] {b : Bool} (h : p → b = true) : indB (decide p) ≤ (PMF.pure b) true := by
  by_cases k : p
  · rw [h k]; simp [indB, k]
  · simp [indB, k]
theorem tieEnd (Γ : Setting) : TieEnd Γ := by
  intro g a x β e w T σ o _ rel fine
  rw [verdict, if_neg fine.1, if_neg fine.2, rel.key.1]
  cases hk : β.key with
  | none => simp only [Option.elim, lsem_pure, avg_pure]; exact zero_le
  | some k =>
    have n (y : Bytes) : NoDraw (call y : P Out) := noDraw_call y
    have ea : accepts fips 55 (.of a k.2) o.1 o.2 = (accepts call 55 (.of a k.2) o.1 o.2 : P _).via (fips (f := .three) (Γ := Γ)) := by
      rw [via_accepts']; simp only [Common.via_call]
    have ed : digest fips (.of a k.2) o.1 = (digest call (.of a k.2) o.1 : P _).via (fips (f := .three) (Γ := Γ)) := by
      rw [via_digest']; simp only [Common.via_call]
    have nl : NoDraw (do
        let ok ← accepts fips 55 (.of a k.2) o.1 o.2; let mu ← digest fips (.of a k.2) o.1
        pure (decide (ok ∧ Checked (allOf k.1 (some x)) ∧ if (direct 3).mode = .plain then Unopened' β o.1 else ¬ Signed β mu)) : Three.Code Γ Bool) :=
      noDraw_bind (noDraw_accepts noDraw_fips _ _ _ _) fun _ => noDraw_bind (noDraw_digest noDraw_fips _ _) fun _ => trivial
    have nr : NoDraw (Core.forged call (.of a k.2) σ.placed o) := noDraw_bind (noDraw_accepts n _ _ _ _) fun _ => noDraw_bind (noDraw_digest n _ _) fun _ => trivial
    simp only [Option.elim, Option.map]
    rw [lsem_open _ _ _ _ nl, avg_pure, ← rel.key.2 k hk, fixed_eval _ (noDraw_map _ nr)]
    simp only [eval_bind, eval_pure, eval_map, ea, ed, eval_onFips, Core.forged]
    refine ind_le fun ⟨ok, ch, new⟩ => ?_
    have new : ¬ Signed β _ := (if_neg (c := (direct 3).mode = .plain) nofun).mp new
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨ok, fun m => new (rel.placed _ m)⟩, decide_eq_true ch⟩
end Ogive.Three.Proof.CoreTie
