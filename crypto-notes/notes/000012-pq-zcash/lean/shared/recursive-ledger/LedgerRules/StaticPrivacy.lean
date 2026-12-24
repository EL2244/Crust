import LedgerRules.PrivacyStaticHalf
import LedgerRules.SlotNaturality
import LedgerRules.LastAnswersLemmas
/-! The static half of PrivOn on plain runs. -/
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p q : KP P Hs accts roles}
theorem old_seen (F : p.w.view.length = p.ms.length) {a} (m : a ∈ (p.seen 1).words) : Old p a := by
  rcases List.mem_append.1 m with m | m <;> obtain ⟨d, u, m⟩ := words_list.1 m
  · obtain ⟨k, u⟩ := List.mem_iff_getElem?.1 (List.append_nil _ ▸ u)
    exact ⟨k, .inr ⟨by simpa using (List.getElem?_eq_some_iff.1 u).1, by rw [inp, List.getD_eq_getElem?_getD, u]; exact m⟩⟩
  · obtain ⟨d, u', rfl⟩ := List.mem_map.1 u
    obtain ⟨i, u⟩ := List.mem_iff_getElem?.1 u'
    rw [List.getElem?_drop] at u
    have l := (List.getElem?_eq_some_iff.1 u).1
    refine ⟨p.w.view.length - 1 - (1 + i), .inl ⟨by omega, ?_⟩⟩
    rw [ent, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), show p.w.view.length - 1 - (p.w.view.length - 1 - (1 + i)) = 1 + i by omega, u]
    exact mem_wire.1 m
theorem take_one (F : p.w.view.length = p.ms.length) {k} (l : k + 1 = p.ms.length) : p.w.view.take 1 = [ent p k] := by
  unfold ent; cases e : p.w.view with
  | nil => rw [e] at F; exact absurd (F.trans l.symm) nofun
  | cons d t => rw [e] at F; have : k = t.reverse.length := by simp at F ⊢; omega
                simp [this]
variable (P Hs)
/-- what the one-world and the public lemmas give -/
structure Parts : Prop where
  one : ∀ accts roles (p : KP P Hs accts roles), p.good .fresh inPlain = true → rigid roles p.w.ev = true → Forms p ∧ Table p
  pub : ∀ accts roles (p q : KP P Hs accts roles), p.good .fresh inPlain = true → q.good .fresh inPlain = true →
    rigid roles p.w.ev = true → rigid roles q.w.ev = true → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
    Pub p q (C2 (Z (p.seen 1) (q.seen 1))) ∧ PubOrd p q (C2 (Z (p.seen 1) (q.seen 1)))
variable {P Hs}
theorem static_wide (h : Parts P Hs) {B : List Ev → Bool} (m : ∀ x, B x = true → inPlain x = true ∧ rigid roles x.reverse = true) :
    StaticAt (designH P Hs) .fresh B shapeM accts roles := by
  intro p q g g' l e
  obtain ⟨g, r⟩ := wide_good m g; obtain ⟨g', r'⟩ := wide_good m g'
  have a := h.pub _ _ p q g g' r r' e; have a' := h.pub _ _ q p g' g r' r (oeq_symm e); rw [z_flip] at a'
  obtain ⟨π, b, _, dm⟩ := shape_inv l
  obtain ⟨F, T⟩ := h.one _ _ p g r; obtain ⟨F', T'⟩ := h.one _ _ q g' r'
  have c : Cx p q π (Z (p.seen 1) (q.seen 1)) := ⟨(Bool.and_eq_true_iff.1 g).2, (Bool.and_eq_true_iff.1 g').2, F, F', T, T',
    a.1, a'.1, (oeq_iff.1 e).2.1, b, dm,
    fun _ _ s => ⟨old_seen F.len.2 (List.of_mem_zip s).1, old_seen F'.len.2 (List.of_mem_zip s).2⟩, ⟨r, r'⟩, a.2, a'.2⟩
  refine ⟨_, c.biU, fun y m => c.sup (.base m), ?_⟩
  cases n : p.ms.length with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (F.len.2.trans n), List.eq_nil_of_length_eq_zero (F'.len.2.trans (c.pub.len ▸ n))]; exact .nil
  | succ k => rw [take_one F.len.2 n.symm, take_one F'.len.2 (c.pub.len ▸ n.symm), ← n]; exact .cons (c.last n.symm) .nil
end LedgerRules.Criterion.PlanWorlds
