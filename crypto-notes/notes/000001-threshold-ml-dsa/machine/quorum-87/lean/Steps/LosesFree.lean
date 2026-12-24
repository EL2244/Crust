import Adaptive.LosesSide
import MoulinBinary.LosesOn
import Steps.MoreStmt
/-! Controls: where a program answers in the place of the binaries, the statements on binaries under adaptive corruption bound its static games.
No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Lang Processor Control Classical

variable {ι α : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {x : ι × Caller Entry} {W : Num → Com} {z : Size} {ν : Nat} {γ : Rat}
theorem budget_late {f : CmdOn ι → Nat} {a : Nat} : ∀ {A : Prog (CmdOn ι) Ans α} {n}, A.Budget f n → (raised A : AdvA (CmdOn ι) α).Budget (·.cost f a) n
  | .ret _, _, _ => trivial
  | .ask .., _, h => by rw [raised]; exact ⟨h.1, fun | .inl b => budget_late (h.2 b) | .inr _ => fun b _ => nomatch b⟩
  | .coin .., _, h => fun b s => budget_late (h b s)
theorem Static.withinOn {A : Prog (Cmd XQ) Ans α} (h : Static W A z ν γ) (o : A.Budget (fun c => off B code (c, x)) 0) :
    WithinOn B code W (raised (A.mapQ (·, x))) z ν γ :=
  let ⟨a, b, c, d, e1, e2, e3, e4, e5, e6⟩ := h
  ⟨⟨a, b, c, d, budget_late (budget_tag e1), budget_late (budget_tag e2), budget_late (budget_tag e3), budget_late (budget_tag e4),
    budget_late (budget_tag e5), budget_late (budget_tag e6)⟩, budget_late (budget_tag o)⟩
/-- **The statement on shares bounds the static game** of the program code' that answers in the place of the binaries. -/
theorem hiddenFree_static {φ} {code' red} (h : Free.HiddenA φ B code (fun _ => codeMachine code') red) {A} (s : Static W A z ν γ)
    (o : A.Budget (fun c => off B code (c, x)) 0) : OneOracle.Bounds φ (foundWith (fun _ => True) code' W A) (z.g * tieLoss (z.all 0) + checks z ν)
      (red W (raised (A.mapQ (·, x))) z) z ν γ := by
  have k := h W _ z ν γ (s.withinOn o)
  rw [chance, raised_case (Even.on fun _ => evenL _) _ (fin' := fun r => .ret (decide (found (codeMachine code') W r.2 r.1)))
    (fun a s o => by dsimp only; rw [left_owned o]; rfl) _ _ _ owned_start, via_tag] at k
  simp only [foundWith, true_and]
  exact k
/-- **The statement on disputes does the same.** -/
theorem heardFree_static {code' red} (h : Free.HeardA B code (fun _ => codeMachine code') red) {A : Prog (Cmd XQ) Ans (Plea × ι × Caller Entry)}
    (s : Static W A z ν γ) (o : A.Budget (fun c => off B code (c, x)) 0) :
    Below (heardOn (fun _ => codeMachine code') B code W (A.mapQ (·, x))) 0 (red W (raised (A.mapQ (·, x))) z) z 2 γ := by
  have k := h W _ z ν γ (s.withinOn o)
  rw [chance, raised_case (Even.on fun _ => even0 _) _ (fin' := fun r => (step (codeMachine code') W r.2.1 (.hear r.1.1.1 r.1.1.2.1)).map fun t =>
    decide (off B code (.hear r.1.1.1 r.1.1.2.1, r.1.2) = 0 ∧ exposed W t.2 r.1.1 t.1))
    (fun a s o => by dsimp only; rw [left_owned o]) _ _ _ owned_start, via_tag, via_unit, Orc.map_bind'] at k
  rw [heardOn, Processor.wins, via_tag]
  exact k
/-- The plays of the controls meet the premises s and o. -/
theorem plays_free (hx : x.2.Ok (B x.1) code) (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hγ : Spread γ) (modq : Bool) (p : Id) (j : Nat)
    {y pk inp c c' : Octets} (hy : y.length = 64) (hk : pk.length = 2592) (hl : inp.length ≤ 2 ^ 31 ∧ c.length ≤ 2 ^ 31 ∧ c'.length ≤ 2 ^ 31) :
    let N := (W p.1).N; let A := spy W modq p j y pk; let D := (plead W p j inp c c').map (·, x)
    (Static W A ⟨0, 2 * N + 6, N, 3, 4, 1⟩ ν γ ∧ A.Budget (fun c => off B code (c, x)) 0) ∧
      Static W D ⟨0, 2 * N + 3, N, 2, 3, 0⟩ ν γ ∧ D.Budget (fun c => off B code (c, x)) 0 :=
  let ⟨s, a, b, c, d, e1, e2, e3, e4, e5, e6⟩ := plays_static hW hγ modq p j y pk inp c c'
  ⟨⟨s, spy_off hx hy hk⟩, ⟨a, b, c, d, budget_out _ e1, budget_out _ e2, budget_out _ e3, budget_out _ e4, budget_out _ e5, budget_out _ e6⟩,
    budget_out _ (plead_off hx hl)⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.hiddenFree_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.hiddenFree_static
/-- info: 'Threshold.Moulin.Toy.heardFree_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.heardFree_static
/-- info: 'Threshold.Moulin.Toy.plays_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.plays_free
