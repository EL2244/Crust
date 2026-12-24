import Graupel.Turns.Keys.Proof.Tokens.BarredPlan
/-! # After key generation, Graupel with tokens: the games on approvals as runs, and the states before the first step -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Mask)
open Graupel.Turns.Whole.Barred (Cells Here Aim oracles)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α σ : Type}

/-- The run of a game. -/
def played (aim : Aim F Z α) (u : σ) (h : Host F Z σ) (turn : Conf F Z → σ → σ) (A : Caller F Z o α) : Here Bool :=
  play ((dealt F Z C).begun C oracles u) ((dealt F Z C).hosted o h (noting F Z Opens) turn)
    (ended false fun a s => Whole.Barred.verdict F Z aim a s.1.2.1.log) A
theorem chance_gameOf (aim : Aim F Z α) (u : σ) (h turn A) : (gameOf F Z o C aim u h turn).chance A =
    (lazy Whole.Barred.Cells.dist (played F Z o C aim u h turn A) (fun _ => none) true).toReal :=
  (dealt F Z C).chance_playing o C _ u _ turn oracles h (fun a _ s => Whole.Barred.verdict F Z aim a s.1.log) A
/-- No party has run a step, and all parties hold the table of the log and one handle. -/
def Idle (g : Conf F Z) : Prop := g.log.events = C.toList.map (Event.corrupt (S := Whole.scheme F Z)) ∧ ∃ h, ∀ i, let s : Whole.State E := g.state i
  s.secrets.id = i ∧ s.secrets.table = g.log.pub ∧ s.secrets.handle = h ∧ s.run = (fun _ => .idle) ∧ s.batch = fun _ => none
variable {F Z C}
theorem Idle.filled {g} (h : Idle F Z C g) (b) : Idle F Z C ((dealt F Z C).filled b g) :=
  ⟨h.1, h.2.imp fun _ u i => ⟨(u i).1, congrArg (IdealKeygen.fill b) (u i).2.1, (u i).2.2⟩⟩
theorem Idle.changed {g} (h : Idle F Z C g) (d κ) : Idle F Z C ((dealt F Z C).changed d κ g) :=
  let ⟨_, u⟩ := h.2
  ⟨h.1, _, fun i => ⟨(u i).1, congrArg d.table (u i).2.1,
    congrArg (fun t => d.handle.getD (F.hash (.inr (.key (d.table t).toPublished Z)))) (u i).2.1, (u i).2.2.2⟩⟩
theorem leaves_begun {Q N : Type} {R : Q → Type} (ora : (z : Whole.Oracle) → Prog Q R z.Ans) (u : σ) :
    Leaves (fun y => ∃ κ g, Idle F Z C g ∧ y.2 = (some (), none, (κ, g, u), [])) ((dealt F Z C).begun (N := N) C ora u) :=
  Proof.Text.leaves_then (P := fun y => Idle F Z C y.2.2) (Proof.Text.leaves_via (Proof.Text.leaves_then
    (P := fun y => ∃ a K b, y.2.1 = Whole.Pass.dealt F Z y.1 a K b) (leaves_bind (leaves_true _) fun _ _ _ _ _ => ⟨_, _, _, rfl⟩)
    fun _ ⟨_, _, _, e⟩ => ⟨rfl, _, fun i => by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) _) fun _ h => ⟨_, _, h, rfl⟩
theorem aware_signing (h : Host F Z σ) (x g u l) :
    aware h x (g, u, true, l) = (fun r => (r.1, r.2.1, r.2.2, true, l)) <$> (h x (g, u)).via (routed l) := by
  rcases x with (_ | _) | _ | _ | _ <;> rfl
/-- The table g as it is read through the listed points. -/
def rerouted (l : List Mask) (g : (c : Cells) → c.Ans) (c : Cells) : c.Ans := eval g (routed l c)
theorem noDraw_routed (l) (c : Cells) : NoDraw (routed l c) := by
  unfold routed; split
  · cases List.find? .. <;> exact noDraw_call _
  · exact noDraw_call _
end Graupel.Turns.Keys.WithTokens.Barred
