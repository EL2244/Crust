import Refine.GraupelReshare.Proof.SignModel
import Refine.GraupelReshare.Proof.GameFrame
/-! # A seat's relation across a step of signing -/
noncomputable section
namespace Refine.GraupelReshare.GameSign
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel Finset Function
open Deployment (withKeys RunRel)

section
variable (G : Refine.Graupel.Deployment)
theorem step_share (X : graupel.Ext) (r : ℕ) (x : Command _root_.Graupel.types ⊕ Option Bytes) (seed : Seed) (m : G.Machine) :
    (G.step X r x seed m).2.share = m.share := by
  unfold Refine.Graupel.Deployment.step
  simp only [Refine.Graupel.Deployment.after]
  repeat' split
  all_goals rfl
/-- A machine with no share, no run and no batch refuses. -/
theorem step_empty (X : graupel.Ext) (r : ℕ) (x : Command _root_.Graupel.types ⊕ Option Bytes) (seed : Seed) (m : G.Machine)
    (h1 : m.share = none) (h2 : m.run r = .idle) (h3 : ∀ rid, m.batch rid = none) : G.step X r x seed m = ((none, []), m) := by
  unfold Refine.Graupel.Deployment.step
  simp only [h1, h2]
  split
  all_goals first | rfl | contradiction | simp_all
/-- The record after a step that the relay answers itself. -/
def quiet (u : Refine.Graupel.Deployment.Record) (i : Party) (r : ℕ) :
    Refine.Graupel.Deployment.Phase → Option Bytes → Refine.Graupel.Deployment.Record
  | .idle, _ => u
  | .requested t rid _, none | .told t rid _, none => Refine.Graupel.Deployment.Record.next
      { u with run := update u.run i (update (u.run i) r (.bound t rid)) } i r (.inr (Refine.Graupel.Deployment.decode .idle [])) .done
  | _, none => u.next i r (.inr (Refine.Graupel.Deployment.decode .idle [])) .dropped
  | _, some _ => u
theorem step_quiet {O p m s started} (hP : Parties) (u : Refine.Graupel.Deployment.Record) (i : Party)
    (h : G.PartyRel O p m s (u.run i) (u.ready i) started) (r : ℕ) (z : Option Bytes) (seed : Seed)
    (hx : u.run i r = .idle ∨ z = none ∨ ∃ y, z = some y ∧ Usize.max < y.length + 321) :
    (G.step (G.X O) r (.inr z) seed m).1 = (none, []) ∧ G.PartyRel O p (G.step (G.X O) r (.inr z) seed m).2 s
      ((quiet u i r (u.run i r) z).run i) ((quiet u i r (u.run i r) z).ready i) started := by
  have key := G.step_local O _ _ _ _ _ _ hP h r z seed u i rfl rfl hx
  cases hp : u.run i r <;> rcases z with _ | y <;> simp only [hp] at key <;> exact key
omit G in
theorem quiet_frame (u : Refine.Graupel.Deployment.Record) (i : Party) (r : ℕ) (ph z) :
    (quiet u i r ph z).file = u.file ∧ ∀ q ≠ r, (quiet u i r ph z).run i q = u.run i q := by
  unfold quiet
  split
  all_goals first
    | exact ⟨rfl, fun _ _ => rfl⟩
    | exact ⟨Refine.Graupel.Deployment.next_file .., fun q e => Refine.Graupel.Deployment.next_other _ _ _ _ _ q e⟩
    | exact ⟨Refine.Graupel.Deployment.next_file .., fun q e => (Refine.Graupel.Deployment.next_other _ _ _ _ _ q e).trans
        (by simp only [update_self]; rw [update_of_ne e])⟩
theorem party_mono {O p m s ph rd} {started started' : ℕ → Prop} (h : G.PartyRel O p m s ph rd started)
    (e : ∀ r, started r → started' r) : G.PartyRel O p m s ph rd started' :=
  { h with fresh := fun r hr => h.fresh r fun hs => hr (e r hs) }
end

variable {D : Deployment} {W : Tables} {s : Seat D.L} {m : D.Machine} {x : D.model.State} {w : D.Record} {started : ℕ → Prop}
  (h : D.SeatRel W s m x w started)
include h
theorem runs_idle {r : ℕ} (hr : w.runs s r = none) : m.runs r = .idle := by
  by_cases ha : D.Apart w.pub.2
  · have := h.runs r ha
    rw [hr] at this
    cases e : m.runs r <;> rw [e] at this <;> first | rfl | exact this.elim
  · exact (h.clash ha r).1
/-- More runs have started, and the commands differ. -/
theorem seat_mono {started' : ℕ → Prop} (e : ∀ r, started r → started' r) (cs : List (Command D.τ)) :
    D.SeatRel W s m x { w with commands := cs } started' :=
  { h with
    held := fun st hs => let ⟨a, b, c, d, f⟩ := h.held st hs; ⟨a, b, c, party_mono _ d e, f⟩
    fresh := fun r hr => h.fresh r fun hs => hr (e r hs) }
/-- The machine of signing and the model's state of signing move on. -/
theorem seat_of_party {st st' : State D.E} (hs : x.1.held = some st) {started' : ℕ → Prop} (e : ∀ r, started r → started' r)
    (cs : List (Command D.τ)) (m' : Refine.Graupel.Machine D.Eng D.Blk D.Att) (u : Refine.Graupel.Deployment.Record)
    (hp : (D.signer W w.pub.2 s.1).PartyRel W.signing (withKeys st x.2.1.held).secrets m' (withKeys st' x.2.1.held)
      (u.run s.2) (u.ready s.2) started') (hm : m'.share = m.sign.share) (hf : u.file = (w.sign s.1).file)
    (hq : ∀ q, w.runs s q ≠ none → u.run s.2 q = .idle) :
    D.SeatRel W s { m with sign := m' } ({ x.1 with held := some st' }, x.2.1, x.2.2)
      { w with commands := cs, sign := update w.sign s.1 u } started' := by
  obtain ⟨a, b, c, -, f⟩ := h.held st hs
  have es : (withKeys st' x.2.1.held).secrets = (withKeys st x.2.1.held).secrets := hp.secrets
  refine { h with
    loaded := hp.table.trans b
    file := by dsimp only; rw [update_self, hf]; exact h.file
    unheld := fun e => by cases e
    held := ?_
    fresh := fun r hr => h.fresh r fun hs => hr (e r hs)
    either := fun q hq' => by dsimp only; rw [update_self]; exact hq q hq'
    runs := fun q ha => RunRel.frame (h.runs q ha) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩ }
  · rintro _ ⟨⟩
    dsimp only
    rw [update_self, es, hm]
    exact ⟨(congrArg (·.id) es).trans a, (congrArg (·.table) es).trans b, c, hp, f⟩
  · rw [hs]; exact congrArg (·.share) es
end Refine.GraupelReshare.GameSign
