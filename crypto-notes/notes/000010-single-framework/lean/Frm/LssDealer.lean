import Frm.LssMain
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Lean.Grind

section draw
variable {H B A C A' C' τ σ α : Type}
def two (a : Step σ H B) (b : Step σ A C) : Step σ (H ⊕ A) (B ⊕ C) := fun s q => match q with
  | .inl h => (a s h).map fun r => (.inl r.1, r.2)
  | .inr x => (b s x).map fun r => (.inr r.1, r.2)
theorem sys_two (Z : Res H B A C) : Z.sys.step = two Z.hon Z.adv := by funext s q; cases q <;> rfl
/-- The simulator that draws its state from D at its first call. -/
def drawStep (step : τ → A' → Prog A C (C' × τ)) (D : Dist τ) : Option τ → A' → Prog A C (C' × Option τ)
  | some t, q => (step t q).map fun r => (r.1, some r.2)
  | none, q => .coin D fun t => (step t q).map fun r => (r.1, some r.2)
def simSys (step : τ → A' → Prog A C (C' × τ)) (hon : Step σ H B) (adv : Step σ A C) : Step (τ × σ) (H ⊕ A') (B ⊕ C') :=
  two (fun s h => (hon s.2 h).map fun r => (r.1, (s.1, r.2))) (wrap step adv)
variable (step : τ → A' → Prog A C (C' × τ)) (D : Dist τ) (hon : Step σ H B) (adv : Step σ A C)
theorem after_draw (T : Prog (H ⊕ A') (B ⊕ C') α) (t : τ) (s : σ) (g : α → Rat) :
    (T.run (simSys (drawStep step D) hon adv) (some t, s)).E (fun r => g r.1) =
      (T.run (simSys step hon adv) (t, s)).E fun r => g r.1 :=
  Prog.run_map (st := simSys step hon adv) (st' := simSys (drawStep step D) hon adv) (fun x => (some x.1, x.2))
    (fun x q G => by cases q <;> simp only [simSys, two, wrap, drawStep, E_map, E_run_map]) T (t, s) _
theorem before_draw (T : Prog (H ⊕ A') (B ⊕ C') α) (s : σ) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    D.E (fun t => (T.run (simSys step hon adv) (t, s)).E fun r => g r.1) ≤
      (T.run (simSys (drawStep step D) hon adv) (none, s)).E fun r => g r.1 := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact E_le_const _ (hg x) fun _ _ => Rat.le_refl
  | coin d k ih => simp only [run, E_bind]; rw [E_comm]; exact E_mono _ fun b => ih b s
  | ask q k ih =>
    cases q with
    | inl h => simp only [run, simSys, two, E_bind, E_map]; rw [E_comm]; exact E_mono _ fun r => ih _ r.2
    | inr a =>
      simp only [run, simSys, two, wrap, drawStep, E_bind, E_map, E_run_map]
      exact E_mono _ fun t => E_mono _ fun r => le_of_eq' (after_draw step D hon adv _ _ _ g).symm
end draw

variable {Pt R K Pb X A C : Type} [CommRing K] [Mod K X]
/-- **The dealer**, a source of shares. -/
noncomputable def dealt (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (D : Dist (Vis X)) (Z : Src Pt Pb X A C) :
    Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) where
  σ := (Cache Pb X × Vis X) × Z.σ
  init := D.bind fun v => Z.init.map fun s => ((fun _ => none, v), s)
  hon := ((deal S cor x0).on Z).hon
  adv s q := ((deal S cor x0).on Z).adv s (match q with | .inl x => .inl (.peek x.1 x.2) | .inr a => .inr a)

end Frm.Lss
