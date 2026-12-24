import LedgerRules.SortManyStamps
import LedgerRules.AlignedCount
/-! The sorting form when strangers merge, lift and cut, and miners gather, payments that the coalition has NOT seen. -/
namespace LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R accts roles}
theorem al_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : Al u v i ↔ Al p q i := by
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  have x := (pr_iff.1 ((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base))).2
  have y := (pr_iff.1 ((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base))).2
  have : ∀ s t, C2 (Z (u.seen i) (v.seen i)) s t ↔ C2 (Z (p.seen i) (q.seen i)) s t := fun _ _ => ⟨(·.mono fun s t => y (s, t)), (·.mono fun s t => x (s, t))⟩
  simp only [Al, AlS, TT, this, a.tx, b.tx, a.ev.1, b.ev.1, a.len.1]
theorem al_S (sim : Sim P two R) {mde} {B : List Ev → Bool} {L : Leak} (h : PrivAl (design P two R) mde B L accts roles) :
    PrivAl (designS P two R) mde B L accts roles := by
  intro p q g g' l e al
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have e := (oeq_tr a b lr_nil lr_nil).2 e
  obtain ⟨r, x1, x2, x3, x4, x5⟩ := h u v g g' l e ((al_tr a b e).2 al)
  obtain ⟨r', d⟩ := (sim accts roles).2 r
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), d.good ▸ x3,
    (oeq_tr a d lr_nil lr_nil).1 x4, (al_tr a d x4).1 x5⟩
end LedgerRules.Criterion.UnseenMerges
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat)
include d
/-- Unseen merges, hostile moves in, every coalition C (the chain alone too): the first privacy clause with alignment on the union of the four wide classes.
    loose: offers are mixed only with packs that C has seen whole. -/
theorem aligned (ow : P.own = false) (adm : List Ev → Bool) (a C) :
    PrivAl (designS P two R) .fresh (fun x => adm x && wide allowAll x && loose C x.reverse) shapeM a C :=
  UnseenMerges.al_S (UnseenMerges.sim_K d.ok d.vt d.lag) (UnseenPacks.privAl_K d.ok d.vt d.lag ow fun x h => by simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩)
theorem of_twins (ow : P.own = false) {g A} (t : Twins P two R g .fresh A) (adm : List Ev → Bool) :
    All (designS P two R) .fresh (fun x => adm x && allPre (wide allowAll) x && A x) shapeM :=
  have an := @Bool.and_eq_true_iff
  have t := t.sub (B := fun x => adm x && allPre (wide allowAll) x && A x) fun _ h => (an.1 h).2
  have h := UnseenPacks.pas_K d.ok d.vt d.lag ow t fun _ h => (an.1 (an.1 h).1).2
  all d R .fresh ⟨⟨h.1, UnseenPacks.count_pas d.ok d.vt d.lag ow t fun _ h => (an.1 (an.1 h).1).2⟩, h.2⟩
/-- Unseen merges, no hostile move: the literal privacy clauses, Count and whole runs at shapeM, for every coalition. Class: wide on every prefix
    (keys and notes may be shown, reads too) and passive: inPas, or inPend with pending lifts. NotePriv: adm = wide fun _ => false. -/
theorem unseen [Lives P two R] (ow : P.own = false) (adm : List Ev → Bool) : let L (A : List Ev → Bool) := All (designS P two R) .fresh (fun x => adm x && allPre (wide allowAll) x && A x) shapeM
    (P.pend = false → L (inPas (dialOf P two R))) ∧ L (inPend (dialOf P two R)) :=
  ⟨fun hp => of_twins d R ow (twins_K d.ok d.vt d.lag d.win hp R .fresh) adm, of_twins d R ow (twins_P R d.ok d.vt d.lag d.win .fresh) adm⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.aligned
#print axioms LedgerRules.Sort.unseen
#print axioms LedgerRules.Criterion.UnseenPacks.al_next
