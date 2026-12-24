import Refine.GraupelReshare.Proof.GameFrame
/-! # How the relation at a seat moves -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
variable {s : Seat D.L} {m : D.Machine} {x : D.model.State} {w : D.Record} {started : ℕ → Prop} {r : ℕ}
  {y : Command D.τ ⊕ Input ⊕ Msg Capsule} {next : Output ⊕ Reply Capsule → D.Record}
theorem some'_eq {α : Type} {P : α → Prop} (h : ∃ a, P a) : ∃ a, some' P = some a ∧ P a := ⟨_, dif_pos h, h.choose_spec⟩
theorem some'_none {α : Type} {P : α → Prop} : some' P = none ↔ ∀ a, ¬ P a := by
  unfold some'; split <;> simp_all
variable {D} in
theorem after_ok {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {z : α}
    (h : call = .ok (.Ok z)) : after call f e = f z := by
  obtain ⟨a, ha, hb⟩ := some'_eq (P := fun y => call = .ok (.Ok y)) ⟨z, h⟩
  obtain rfl : a = z := by rw [h, Result.ok.injEq] at hb; cases hb; rfl
  rw [after, ha]; rfl
variable {D} in
theorem after_err {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {k : ε}
    (h : call = .ok (.Err k)) : after call f e = e := by
  rw [after, some'_none.2 fun a ha => by rw [h, Result.ok.injEq] at ha; cases ha]; rfl
variable {D W}
/-- More runs count as started, and the list of commands changes. -/
theorem SeatRel.mark (h : D.SeatRel W s m x w started) (cs : List (Command D.τ)) {started' : ℕ → Prop}
    (hs : ∀ q, started q → started' q) : D.SeatRel W s m x { w with commands := cs } started' :=
  { h with
    held := fun st hst => let ⟨a, b, c, d, e⟩ := h.held st hst
      ⟨a, b, c, { d with fresh := fun q hq => d.fresh q fun e => hq (hs q e) }, e⟩
    fresh := fun q hq => h.fresh q fun e => hq (hs q e) }
theorem started_update (q : ℕ) (h : started q) : update started r True q := by
  by_cases e : q = r
  · subst e; simp
  · simpa [e] using h
/-- Run r of resharing moves on both sides, and nothing else that the relation reads. -/
theorem SeatRel.put (h : D.SeatRel W s m x w started) (hs : started r) (k : Kept)
    (o : Option (Reshare.Request D.L × Number × Round)) (c' : Core D.E D.L) (g' : Reshare.Ring D.M.kem)
    (hc : c'.seat = x.1.seat ∧ c'.table = x.1.table ∧ c'.names = x.1.names ∧ c'.held = x.1.held)
    (hg : g'.dk = x.2.1.dk ∧ g'.hk = x.2.1.hk ∧ g'.held = x.2.1.held)
    (hq : ∀ q ≠ r, c'.runs q = x.1.runs q ∧ g'.sent q = x.2.1.sent q ∧ g'.made q = x.2.1.made q)
    (idle : o ≠ none → (w.sign s.1).run s.2 r = .idle)
    (rel : ∀ ha, RunRel (D.setting W w.pub h.valid ha) c' g' r k o) (clash : ¬ D.Apart w.pub.2 → k = .idle ∧ o = none) :
    D.SeatRel W s { m with runs := update m.runs r k } (c', g', x.2.2) (w.put s r o) started where
  seat := hc.1.trans h.seat
  table := hc.2.1.trans h.table
  names := hc.2.2.1.trans h.names
  ek := h.ek
  keys := by rw [hg.1, hg.2.1]; exact h.keys
  valid := h.valid
  matrix := h.matrix
  loaded := h.loaded
  offered := h.offered
  file := h.file
  unheld e := h.unheld (hc.2.2.2 ▸ e)
  held st hst := by rw [hg.2.2]; exact h.held st (hc.2.2.2 ▸ hst)
  fresh q hq' := by
    have e : q ≠ r := fun e => hq' (e ▸ hs)
    simpa only [Record.put, update_self, update_of_ne e, (hq q e).1] using h.fresh q hq'
  either q := by
    by_cases e : q = r
    · subst e; simpa only [Record.put, update_self] using idle
    · simpa only [Record.put, update_self, update_of_ne e] using h.either q
  runs q ha := by
    by_cases e : q = r
    · subst e; simpa only [Record.put, update_self] using rel ha
    · simp only [Record.put, update_self, update_of_ne e]
      exact (h.runs q ha).frame ⟨hc.1, (hq q e).1, hg.1, hg.2.1, (hq q e).2.1, (hq q e).2.2,
        fun e' => ⟨hg.2.2, hc.2.2.2 ▸ e', congrArg (·.elim 0 (·.secrets.share)) hc.2.2.2⟩⟩
  clash ha q := by
    by_cases e : q = r
    · subst e; simpa only [Record.put, update_self] using clash ha
    · simpa only [Record.put, update_self, update_of_ne e] using h.clash ha q
/-- The relay drops run r, and the model does not move. -/
theorem SeatRel.drop (h : D.SeatRel W s m x w started) (hr : w.runs s r ≠ none) :
    D.SeatRel W s { m with runs := update m.runs r .idle } x (w.put s r none) started :=
  h.put (by_contra fun e => hr (h.fresh r e).2.2) .idle none x.1 x.2.1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun e => (e rfl).elim) (fun _ => trivial) fun _ => ⟨rfl, rfl⟩
theorem SeatRel.apart (h : D.SeatRel W s m x w started) (hr : w.runs s r ≠ none) : D.Apart w.pub.2 :=
  by_contra fun e => hr (h.clash e r).2
end Deployment
end Refine.GraupelReshare
