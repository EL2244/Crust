import Graupel.Moves.Proof.MirrorRoundsAdd
import Graupel.Moves.Proof.MirrorRoundsDeal
import Graupel.Moves.Proof.MirrorRoundsKeep
import Graupel.Moves.Proof.MirrorRoundsPlain
/-! # Across resharing: all steps outside the signing of the key are simulated -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Function Common Common.Hop Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem}
theorem action_msg {c : Core E L} {x : Input' L kem} {y} (e : action c x = some (.msg y)) : x = .inr (.inr y) := by
  unfold action at e; split at e <;> (try dsimp only at e) <;> (try split_ifs at e) <;> cases e
  rfl
/-- The message fits the stage. -/
def Takes : Stage L → Msg kem.CT → Prop
  | .greeted .., .greetings .. | .joined .., .tags _ | .joined .., .points .. | .added .., .bytes _ | .weighed .., .tags _
  | .listed .., .lists _ => True
  | _, _ => False
theorem advance_refuses {c : Core E L} {r} {y : Msg kem.CT} (h : ¬ Takes (c.runs r) y) :
    advance c r y = pure (.refused, c) ∧ lean c r y = own (advance c r y) := by
  cases e : c.runs r <;> rw [e] at h <;> cases y <;> first | exact (h trivial).elim | simp only [advance, lean, e, and_self]
theorem takes_fill {a u} {x : Stage L} {y : Msg kem.CT} (h : Takes (World.fillStage a u x) y) : Takes x y := by cases x <;> cases y <;> exact h
theorem plained : Plained := fun E L kem G Γ s t i run x z S ⟨a, b⟩ => by
  by_cases m : ∃ y, action (World.coreR s t i x) x = some (.msg y)
  swap; · exact S.commanded a b fun y e => m ⟨y, e⟩
  obtain ⟨y, m⟩ := m
  obtain rfl := action_msg m
  by_cases fits : Takes ((t.h.core i).runs run) y
  swap
  · exact S.refusing rfl (S.work_msg b) (advance_refuses fun u => fits (takes_fill (S.stage ▸ u))).1 (advance_refuses (by exact fits)).1
  cases e : (t.h.core i).runs run <;> rw [e] at fits <;> cases y <;> try exact fits.elim
  exacts [S.joining e, S.dealing' b e, S.adding' b e, S.weighing rfl (S.work_msg b) e rfl, S.listing' b e, S.keeping e]
theorem leaned : Leaned := fun E L kem G Γ s t i run x z S ⟨⟨y, m⟩, ⟨d, me⟩, n, u⟩ => by
  obtain rfl := action_msg m
  rw [S.seat.1, S.rel.alike.marks] at u
  have own (q : lean (World.coreR s t i (.inr (.inr y))) run y = own (advance (World.coreR s t i (.inr (.inr y))) run y)) :
      G.work s t i run (.inr (.inr y)) z =
      let a := go (G.chore i (rolled s.g.log s.g.roll (.inr (.inr y))).1 (s.g.marks.holds i))
        (own (Prod.map .inr id <$> advance (World.coreR s t i (.inr (.inr y))) run y)) (t.h.vault, t.m, t.b)
      ((a.1.1, a.1.2, t.h.notes), a.2) := by
    rw [S.work_lean rfl n u, q]; simp only [Moves.own, Common.Hop.via_map, go_map]; rfl
  by_cases fits : Takes ((t.h.core i).runs run) y
  swap
  · exact S.refusing rfl (own (advance_refuses (by exact fits)).2) (advance_refuses fun u => fits (takes_fill (S.stage ▸ u))).1 (advance_refuses (by exact fits)).1
  cases e : (t.h.core i).runs run <;> rw [e] at fits n <;> cases n <;> cases y <;> try exact fits.elim
  exacts [S.dealing e u, S.adding e u, S.weighing rfl (own (by simp only [lean, show (World.coreR s t i _).runs run = _ from e])) e rfl,
    S.listing e u, S.keeping e]
end Graupel.Reshare.Moves.Mirror
