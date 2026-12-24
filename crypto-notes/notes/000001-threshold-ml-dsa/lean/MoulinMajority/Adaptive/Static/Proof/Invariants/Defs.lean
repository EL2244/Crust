-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Defs`.
import MoulinMajority.Adaptive.Static.Proof.Packed.FlowHands
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {w w' w'' : World G}

structure World.Grows (w w' : World G) : Prop where
  tables : w.tables <:+ w'.tables
  tags : w.tags <:+ w'.tags
  passed : w.committed <+: w'.committed
  runs : ∀ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a → ∃ b : PrepRun G, w'.runs[c]? = some b ∧ b.party = a.party ∧ b.transcript.task = a.transcript.task ∧
    a.transcript.past <:+ b.transcript.past ∧ a.log <:+ b.log ∧ (a.transcript.past ≠ [] → b.own.1.named = a.own.1.named) ∧
    (2 ≤ a.transcript.past.length → (a.transcript.task.slots = 0 → b.own.1.received = a.own.1.received) ∧ b.own.2 = a.own.2) ∧ (a.result.isSome → b.result = a.result) ∧ (a.wait = none → b = a)
  held : ∀ (c : ℕ) (a b : PrepRun G), w.runs[c]? = some a → w'.runs[c]? = some b → a.transcript.task.slots ≠ 0 → ∀ d j x,
    x < place a.transcript.task d (a.transcript.past.length + 1) ∨ place a.transcript.task d 11 ≤ x → b.own.1.received d j x = a.own.1.received d j x
theorem World.Grows.refl (w : World G) : w.Grows w :=
  ⟨List.suffix_refl _, List.suffix_refl _, List.prefix_refl _, fun _ a h => ⟨a, h, rfl, rfl, List.suffix_refl _,
    List.suffix_refl _, fun _ => rfl, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ _ ha hb _ _ _ _ _ => by cases ha.symm.trans hb; rfl⟩
theorem World.Grows.trans (h : w.Grows w') (h' : w'.Grows w'') : w.Grows w'' := by
  refine ⟨h.tables.trans h'.tables, h.tags.trans h'.tags, h.passed.trans h'.passed, fun c a ha => ?_,
    fun c a e ha he hk d j x hx => ?_⟩
  swap
  · obtain ⟨b, hb, -, b2, b3, -⟩ := h.runs c a ha
    refine (h'.held c b e hb he (b2 ▸ hk) d j x ?_).trans (h.held c a b ha hb hk d j x hx)
    rw [b2]; exact hx.imp_left fun l => l.trans_le (place_le_of (Nat.succ_le_succ b3.length_le))
  obtain ⟨b, hb, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h.runs c a ha
  obtain ⟨d, hd, d1, d2, d3, d4, d5, d6, d7, d8⟩ := h'.runs c b hb
  refine ⟨d, hd, d1.trans b1, d2.trans b2, b3.trans d3, b4.trans d4, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact (d5 fun e' => e (List.eq_nil_of_suffix_nil (e' ▸ b3))).trans (b5 e)
  · have := d6 (e.trans b3.length_le); exact ⟨fun hk => (this.1 (b2 ▸ hk)).trans ((b6 e).1 hk), this.2.trans (b6 e).2⟩
  · have := b7 e; rw [d7 (this ▸ e), this]
  · have := b8 e; subst this; exact d8 e
theorem World.Grows.handed (h : w.Grows w') {c : ℕ} {a b : PrepRun G} (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b)
    (hn : (if a.transcript.task.slots = 0 then 2 else 10) ≤ a.transcript.past.length) : b.own.1.received = a.own.1.received := by
  by_cases hk : a.transcript.task.slots = 0
  · obtain ⟨b', hb', -, -, -, -, -, b6, -⟩ := h.runs c a ha
    cases hb.symm.trans hb'
    exact (b6 (by rwa [if_pos hk] at hn)).1 hk
  · rw [if_neg hk] at hn
    funext d j x
    exact h.held c a b ha hb hk d j x (by rw [place_high (by omega)]; omega)
end MoulinMajority.Adaptive
