import LedgerRules.LastAnswerMatch
/-! The static half of PrivOn on plain rigid runs. -/
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p q : KP P Hs accts roles}
variable (P Hs)
/-- what the one-world and the public lemmas give -/
structure Parts : Prop where
  one : ∀ accts roles (p : KP P Hs accts roles), p.good .fresh inPlain = true → rigid roles p.w.ev = true → Forms p ∧ Table p
  pub : ∀ accts roles (p q : KP P Hs accts roles), p.good .fresh inPlain = true → q.good .fresh inPlain = true →
    rigid roles p.w.ev = true → rigid roles q.w.ev = true → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
    Pub p q (C2 (Z (p.seen 1) (q.seen 1))) ∧ PubOrd p q (C2 (Z (p.seen 1) (q.seen 1)))
variable {P Hs}
theorem static_wide (h : Parts P Hs) {B : List Ev → Bool} (m : ∀ x, B x = true → inPlain x = true ∧ rigid roles x.reverse = true) :
    StaticAt (designH P Hs) .fresh B (fun C x => shapeM C (x.map (foldE P x))) accts roles := by
  intro p q g g' l e
  obtain ⟨g, r⟩ := wide_good m g; obtain ⟨g', r'⟩ := wide_good m g'
  have a := h.pub _ _ p q g g' r r' e; have a' := h.pub _ _ q p g' g r' r (oeq_symm e); rw [z_flip] at a'
  obtain ⟨π, b, _, dm⟩ := shape_inv l
  obtain ⟨F, T⟩ := h.one _ _ p g r; obtain ⟨F', T'⟩ := h.one _ _ q g' r'
  have c : Cx p q π (Z (p.seen 1) (q.seen 1)) := ⟨(Bool.and_eq_true_iff.1 g).2, (Bool.and_eq_true_iff.1 g').2, F, F', T, T',
    a.1, a'.1, (oeq_iff.1 e).2.1, b, fun k _ _ u v => dm k _ _ (get_map _ u) (get_map _ v),
    fun _ _ s => ⟨old_seen F.len.2 (List.of_mem_zip s).1, old_seen F'.len.2 (List.of_mem_zip s).2⟩, ⟨r, r'⟩, a.2, a'.2⟩
  refine ⟨_, c.biU, fun y m => c.sup (.base m), ?_⟩
  cases n : p.ms.length with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (F.len.2.trans n), List.eq_nil_of_length_eq_zero (F'.len.2.trans (c.pub.len ▸ n))]; exact .nil
  | succ k => rw [take_one F.len.2 n.symm, take_one F'.len.2 (c.pub.len ▸ n.symm), ← n]; exact .cons (c.last n.symm) .nil
end LedgerRules.Criterion.PlanWorlds.ReadBack
