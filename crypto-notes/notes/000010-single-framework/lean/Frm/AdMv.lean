import Frm.AdVBox
import Frm.AdEngAlg
namespace Frm.Ad.Mv
open Skel Skel.Prog Skel.Dist Comp
section tools
variable {σ τ D H B A C A' C' α : Type}
theorem E_plus {β : Type} (d : Dist β) {f p : β → Rat} {c : Rat} (hc : 0 ≤ c) (h : ∀ x, d.Supp x → p x ≤ c) :
    d.E (fun x => f x + p x) ≤ d.E f + c := by rw [E_add]; have := E_le_const d hc h; grind
section
variable (D : Dist τ) (step : τ → A' → Prog A C (C' × τ)) (hn : Step σ H B) (ad : Step σ A C)
def eS : Step (τ × σ) (H ⊕ A') (B ⊕ C') := fun s q => match q with
  | .inl h => ((hn s.2 h).map fun r => (r.1, (s.1, r.2))).map fun r => (.inl r.1, r.2)
  | .inr a => (wrap step ad s a).map fun r => (.inr r.1, r.2)
def dStep : Option τ → A' → Prog A C (C' × Option τ)
  | some t, q => (step t q).map fun r => (r.1, some r.2)
  | none, q => .coin D fun t => (step t q).map fun r => (r.1, some r.2)
theorem after_draw (T : Prog (H ⊕ A') (B ⊕ C') α) (t : τ) (s : σ) (g : α → Rat) :
    (T.run (eS (dStep D step) hn ad) (some t, s)).E (fun r => g r.1) = (T.run (eS step hn ad) (t, s)).E fun r => g r.1 :=
  Prog.run_map (st := eS step hn ad) (st' := eS (dStep D step) hn ad) (fun x => (some x.1, x.2))
    (fun x q G => by cases q <;> simp only [eS, wrap, dStep, E_map, E_run_map]) T (t, s) _
theorem before_draw (T : Prog (H ⊕ A') (B ⊕ C') α) (s : σ) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    D.E (fun t => (T.run (eS step hn ad) (t, s)).E fun r => g r.1) ≤ (T.run (eS (dStep D step) hn ad) (none, s)).E fun r => g r.1 := by
  induction T generalizing s with
  | ret x => simp only [Prog.run, E_pure]; exact E_le_const _ (hg x) fun _ _ => Rat.le_refl
  | coin d k ih => simp only [Prog.run, E_bind]; rw [E_comm]; exact E_mono _ fun b => ih b s
  | ask q k ih =>
    cases q with
    | inl h => simp only [Prog.run, eS, E_bind, E_map]; rw [E_comm]; exact E_mono _ fun r => ih _ r.2
    | inr a =>
      simp only [Prog.run, eS, wrap, dStep, E_bind, E_map, E_run_map]
      exact E_mono _ fun t => E_mono _ fun r => le_of_eq' (after_draw D step hn ad _ _ _ g).symm
end
def drawn (D : Dist τ) (step : τ → A' → Prog A C (C' × τ)) : Simu A' C' A C := ⟨Option τ, none, dStep D step⟩
def eager (D : Dist τ) (step : τ → A' → Prog A C (C' × τ)) (I : Res H B A C) : Res H B A' C' :=
  ⟨τ × I.σ, I.init.bind fun s => D.map (·, s), fun s h => (I.hon s.2 h).map fun r => (r.1, (s.1, r.2)), wrap step I.adv⟩
theorem draw_le (D : Dist τ) (step : τ → A' → Prog A C (C' × τ)) (I : Res H B A C) : Le 0 (eager D step I) ((drawn D step).on I) := by
  intro α T g hg
  have e1 : (eager D step I).sys.step = eS step I.hon I.adv := funext fun s => funext fun q => by cases q <;> rfl
  have e2 : ((drawn D step).on I).sys.step = eS (dStep D step) I.hon I.adv := funext fun s => funext fun q => by cases q <;> rfl
  rw [Comp.E_out, Comp.E_out, Rat.add_zero, e1, e2]
  show (I.init.bind fun s => D.map (·, s)).E (fun s : τ × I.σ => (T.run (eS step I.hon I.adv) s).E fun r => g r.1) ≤
    (I.init.map fun s => ((none : Option τ), s)).E fun s => (T.run (eS (dStep D step) I.hon I.adv) s).E fun r => g r.1
  simp only [E_bind, E_map]
  exact E_mono _ fun s => before_draw D step I.hon I.adv T s g fun x => (hg x).1
end tools

variable {Pt L X O A C : Type}
abbrev Acc (Pt L X O : Type) := List (Pt × Req Pt L X O × O)
def AllN (c : List Pt) (l : List (Pt × Req Pt L X O)) (r : Req Pt L X O) : Prop := (∀ j ∈ r.W, j ∉ c → (j, r) ∈ l) ∧ ∃ j ∈ r.W, j ∉ c

abbrev VP (Pt L X O A C α : Type) := Prog ((VN Pt L X O ⊕ A) ⊕ Unit) ((VD Pt L X O ⊕ C) ⊕ List Pt) α
def look {β : Type} (r : Req Pt L X O) (k : Option O → VP Pt L X O A C β) : VP Pt L X O A C β :=
  .ask (.inl (.inl (.look r))) fun a => match a with | .inl (.inl (.val o)) => k o | _ => Prog.fail

end Frm.Ad.Mv
