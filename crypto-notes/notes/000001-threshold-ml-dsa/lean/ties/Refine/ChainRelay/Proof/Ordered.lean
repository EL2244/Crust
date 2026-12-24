import Refine.ChainRelay.Proof.OrderedTurns
/-! The order in which asks are answered. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf}

namespace Order
open Tally
variable {s : State} {now e : ℕ}

theorem bills_turns : ∀ (k : ℕ) (s : State), billsFrom C now k s = (turnsFrom C e now k s).filterMap (·.bill C)
  | 0, _ => rfl
  | k + 1, s => by
    rw [billsFrom, turnsFrom, List.filterMap_append, bills_turns k]
    cases next C s now with
    | none => rfl
    | some i => cases h : bill C s now i <;> simp [Turn.bill, h]

/-- What holds at a turn t that follows the turns a from the state s on. -/
structure Met (C : Conf) (e now : ℕ) (s : State) (a : List Turn) (t : Turn) (rest : List Turn) : Prop where
  ok : Ok C t.state
  near : Near C t.state
  time : t.now = now
  next : next C t.state now = some t.place
  rest : ∃ k, rest = turnsFrom C e now k (answer C t.state now t.place)
  rises : ∀ p, (s.peer p).cycle ≤ (t.state.peer p).cycle
  waits : ∀ q, Due s now q → (∀ u ∈ a, u.ask.peer ≠ q) → Due t.state now q ∧ cycleOf C t.state q ≤ cycleOf C s q

theorem asker_lt {i : ℕ} (ok : Ok C s) (h : next C s now = some i) : (s.ask i).peer < s.peers.length :=
  have hi := (next_lt s h).1
  (ok.waiting _ (ask_mem s hi ▸ List.getElem_mem hi)).1

theorem met : ∀ (k : ℕ) {s : State} {a t rest}, Ok C s → Near C s → turnsFrom C e now k s = a ++ t :: rest →
    Met C e now s a t rest
  | 0, _, a, _, _, _, _, h => by cases a <;> cases h
  | k + 1, s, a, t, rest, ok, near, h => by
    rw [turnsFrom, serveOne] at h
    cases c : next C s now with
    | none => rw [c] at h; exact met k ok near h
    | some i =>
      rw [c] at h
      have hp := asker_lt ok c
      cases a with
      | nil => cases h; exact ⟨ok, near, rfl, c, ⟨k, rfl⟩, fun _ => le_rfl, fun _ d _ => ⟨d, le_rfl⟩⟩
      | cons u a =>
        have h' := (List.cons.inj h).2
        obtain rfl : (⟨e, now, s, i⟩ : Turn) = u := (List.cons.inj h).1
        have m := met k (ok.answer i) (near.answer hp) h'
        refine { m with rises := fun p => (near.cycle_le hp p).trans (m.rises p), waits := fun q d ne => ?_ }
        obtain ⟨d₁, c₁⟩ := waits c hp d (ne ⟨e, now, s, i⟩ (by simp))
        obtain ⟨d₂, c₂⟩ := m.waits q d₁ fun u hu => ne u (by simp [hu])
        exact ⟨d₂, c₂.trans c₁⟩

theorem Near.serve (ok : Ok C s) (h : Near C s) : Near C (serve C s now) :=
  (iterate_keeps (P := fun t => Ok C t ∧ Near C t) (fun t g => by
    unfold serveOne; split
    · rename_i i c; exact ⟨g.1.answer i, g.2.answer (asker_lt g.1 c)⟩
    · exact g) _ _ ⟨ok, h⟩).2
theorem Near.search (h : Near C s) : Near C (search C s now) := h.of ((Stays.refl s).quiet (quiet_search s)) (.search s)

theorem near_run (f : C.Fits) (E : List Event) (h : ∀ e ∈ E, e.Small) : Near C (run C E).1 := by
  induction E using List.reverseRecOn with
  | nil =>
    intro q
    have : (start C).peer q = {} := by
      simp only [start, State.peer, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    exact (congrArg Peer.cycle this).trans_le (Nat.zero_le _)
  | append_singleton E e ih =>
    have hE : ∀ x ∈ E, x.Small := fun x hx => h x (List.mem_append_left _ hx)
    have ok := (inv_run f hE).1
    have g := ih hE
    rw [run_snoc]
    show Near C (step C (run C E).1 e)
    generalize (run C E).1 = s at *
    cases e with
    | tick now => exact g.search.serve (ok.search f)
    | broadcast now m => exact g.of (stays_broadcast m) ((Rolls.refl s).broadcast m)
    | vote now p m => exact g.of ((Stays.refl s).quiet (quiet_vote s p m)) ((Rolls.refl s).vote p m)
    | receive now p m => exact g.of (stays_receive p m) ((Rolls.refl s).receive p m)
    | block now p b => exact g.of ((Stays.refl s).quiet (quiet_block s p b)) ((Rolls.refl s).block p b)
    | unplayed now p m => exact g.of ((Stays.refl s).quiet (quiet_unplayed s p m)) ((Rolls.refl s).unplayed p m)
    | counts => exact g

/-- Each turn of a run meets a state that keeps the invariants. -/
theorem met_run (f : C.Fits) {E : List Event} (h : ∀ e ∈ E, e.Small) {i : ℕ} {a t rest}
    (c : turnsAt C E i = a ++ t :: rest) : ∃ s, Met C i t.now s a t rest := by
  have hE : ∀ x ∈ E.take i, x.Small := fun x hx => h x (List.mem_of_mem_take hx)
  unfold turnsAt at c; split at c
  · have m := met _ ((inv_run f hE).1.search f) (near_run f _ hE).search c
    exact ⟨_, m.time ▸ m⟩
  · cases a <;> cases c

/-- After a Fill, the next turn finds the peer one cycle on, and a peer that has waited no further on. -/
theorem Met.after {a t b u rest} (m : Met C e now s a t (b ++ u :: rest)) (paid : (t.bill C).isSome) :
    (∃ s', Met C e now s' b u rest) ∧ plus (cycleOf C t.state t.ask.peer) 1 ≤ cycleOf C u.state t.ask.peer ∧
    ∀ q, Due t.state now q → t.ask.peer ≠ q → (∀ v ∈ b, v.ask.peer ≠ q) →
      Due u.state now q ∧ cycleOf C u.state q ≤ cycleOf C t.state q := by
  obtain ⟨k, c⟩ := m.rest
  have hp := asker_lt m.ok m.next
  have n := met k (m.ok.answer _) (m.near.answer hp) c.symm
  refine ⟨⟨_, n⟩, le_trans ?_ ((n.rises _).trans (le_max_left ..)), fun q d ne h => ?_⟩
  · rw [answer_cycle hp, if_pos ⟨rfl, m.time ▸ paid⟩]
  · obtain ⟨d₁, c₁⟩ := Order.waits m.next hp d ne
    obtain ⟨d₂, c₂⟩ := n.waits q d₁ h
    exact ⟨d₂, c₂.trans c₁⟩
theorem three {a b r c₂ c₃ l₂ l₃ T : ℕ} (r₁ : min (max a r + 1) T ≤ c₂) (r₂ : min (c₂ + 1) T ≤ c₃) (h₂ : l₂ ≤ max b r)
    (h₃ : l₃ ≤ l₂) (last : c₃ ≤ l₃) (near : b ≤ min (r + 1) T) (h : c₃ < T) : False := by omega
end Order

open Order in
theorem ordered (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Ordered C events := by
  refine ⟨List.flatMap_congr fun i _ => ?_, fun i => ⟨fun t ht => ?_, fun a t₁ b t₂ c t₃ d e all top' x hx due ne kind => ?_⟩⟩
  · unfold turnsAt
    cases events[i]? with
    | none => rfl
    | some e => cases e <;> first | rfl | exact bills_turns ..
  · obtain ⟨a, rest, e⟩ := List.append_of_mem ht
    obtain ⟨_, m⟩ := met_run f h e
    refine ⟨(Tally.next_lt _ m.next).1, next_oldest m.next, fun out x hx due => Nat.not_lt.1 fun c => ?_⟩
    exact Nat.not_lt.2 out ((next_first m.next ⟨x, hx, rfl, due⟩).1 c)
  · by_contra none
    have none : ∀ t ∈ b ++ c, t.ask.peer ≠ x.peer := fun t ht e => none ⟨t, ht, e⟩
    simp only [List.append_assoc, List.cons_append] at e
    obtain ⟨_, m₁⟩ := met_run f h e
    obtain ⟨b₁, -⟩ := all t₁ (by simp)
    obtain ⟨b₂, p₂⟩ := all t₂ (by simp)
    obtain ⟨-, p₃⟩ := all t₃ (by simp)
    obtain ⟨⟨_, m₂⟩, r₁, w₁⟩ := m₁.after b₁
    obtain ⟨⟨_, m₃⟩, r₂, w₂⟩ := m₂.after b₂
    obtain ⟨d₂, c₂⟩ := w₁ x.peer ⟨x, hx, rfl, due⟩ ne.symm fun v hv => none v (by simp [hv])
    obtain ⟨d₃, c₃⟩ := w₂ x.peer d₂ (p₂ ▸ ne.symm) fun v hv => none v (by simp [hv])
    have last : cycleOf C t₃.state t₃.ask.peer ≤ _ := (next_first m₃.next d₃).2 (by rw [kind, ← p₃]; rfl)
    have near := m₁.near x.peer
    have same : running C t₁.state x.peer = running C t₁.state t₁.ask.peer := by simp only [running, kind]
    rw [p₂] at r₂
    rw [p₃] at last top'
    rw [cycleOf_eq (s := t₁.state)] at r₁ c₂
    rw [same] at near c₂
    exact three r₁ r₂ c₂ c₃ last near top'

end Refine.ChainRelay.Spec
