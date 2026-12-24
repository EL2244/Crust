import LedgerRules.SortStrangerSteps
import LedgerRules.ExactTwins
import LedgerRules.SortRefusingCore
/-! Unseen merges and stale twins on the recursive design's model (chain observers) and on the refusing form. -/
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R accts roles}
theorem al_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : Al u v i ↔ Al p q i := by
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  have x := (pr_iff.1 ((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base))).2
  have y := (pr_iff.1 ((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base))).2
  have : ∀ s t, C2 (Z (u.seen i) (v.seen i)) s t ↔ C2 (Z (p.seen i) (q.seen i)) s t := fun _ _ => ⟨(·.mono fun s t => y (s, t)), (·.mono fun s t => x (s, t))⟩
  simp only [Al, AlS, TT, this, a.tx, b.tx, a.ev.1, b.ev.1, a.len.1]
theorem al_S (sim : Sim P two R) {mde} {B : List Ev → Bool} {L : Leak} (h : PrivAl (design P two R) mde B L accts roles) :
    PrivAl (designPS P two R none) mde (fun x => B x && dark roles x) L accts roles := by
  intro p q g g' l e al
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have e := (oeq_tr a b lr_nil lr_nil).2 e
  obtain ⟨r, x1, x2, x3, x4, x5⟩ := h u v g g' l e ((al_tr a b e).2 al)
  have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨r', d⟩ := (sim accts roles).2 r o2
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), good_and.2 ⟨d.good ▸ x3, d.ev.1 ▸ o2⟩,
    (oeq_tr a d lr_nil lr_nil).1 x4, (al_tr a d x4).1 x5⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown
namespace LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
open LedgerRules.ChainCircuits
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R em accts roles}
theorem al_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : Al u v i ↔ Al p q i := by
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  have x := (pr_iff.1 ((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base))).2
  have y := (pr_iff.1 ((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base))).2
  have : ∀ s t, C2 (Z (u.seen i) (v.seen i)) s t ↔ C2 (Z (p.seen i) (q.seen i)) s t := fun _ _ => ⟨(·.mono fun s t => y (s, t)), (·.mono fun s t => x (s, t))⟩
  simp only [Al, AlS, TT, this, a.tx, b.tx, a.ev.1, b.ev.1, a.len.1]
theorem al_S (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak} (h : PrivAl (design P two R) mde B L accts roles) :
    PrivAl (designV P two R em) mde (fun x => B x && uncut em x) L accts roles := by
  intro p q g g' l e al
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have e := (oeq_tr a b lr_nil lr_nil).2 e
  obtain ⟨r, x1, x2, x3, x4, x5⟩ := h u v g g' l e ((al_tr a b e).2 al)
  have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨r', d⟩ := (sim accts roles).2 r o2 (a.ok x4)
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), good_and.2 ⟨d.good ▸ x3, d.ev.1 ▸ o2⟩,
    (oeq_tr a d lr_nil lr_nil).1 x4, (al_tr a d x4).1 x5⟩
end LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
namespace LedgerRules.Criterion.UnseenMerges.NearestNode
open LedgerRules.ChainCircuits
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : VP P two R em accts roles} {p q : SP P two R em accts roles}
theorem al_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : Al u v i ↔ Al p q i := by
  have : p.ms.length = u.ms.length := by simpa using congrArg List.length a.inp
  simp only [Al, AlS, a.seen, b.seen, a.tx, b.tx, a.ev.1, b.ev.1, this]
theorem al_S (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak} (h : PrivAl (designV P two R em) mde B L accts roles) :
    PrivAl (designN P two R em none) mde (fun x => B x && dk em roles x) L accts roles := by
  intro p q g g' l e al
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have e := (oeq_tr a b).1 e
  obtain ⟨r, x1, x2, x3, x4, x5⟩ := h u v g g' l e ((al_tr a b e).2 al)
  have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨r', d⟩ := (sim accts roles).2 r o2
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), good_and.2 ⟨d.good ▸ x3, d.ev.1 ▸ o2⟩,
    (oeq_tr a d).2 x4, (al_tr a d x4).1 x5⟩
end LedgerRules.Criterion.UnseenMerges.NearestNode
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (em : Bool)
include d
/-- hostile moves after unseen merges: the aligned clause -/
theorem aligned_both (ow : P.own = false) (adm : List Ev → Bool) (a C) : let B x := adm x && wide allowAll x && loose C x.reverse
    PrivAl (UnseenMerges.PoolPartsShown.designPS P two R none) .fresh (chain C B) shapeM a C ∧ PrivAl (designV P two R em) .fresh (cook em B) shapeM a C ∧
    PrivAl (designN P two R em none) .fresh (chain C (cook em B)) shapeM a C :=
  have h := UnseenPacks.privAl_K (R := R) (accts := a) (roles := C) (B := fun x => adm x && wide allowAll x && loose C x.reverse) d.ok d.vt d.lag ow fun x h => by
    simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩
  ⟨UnseenMerges.PoolPartsShown.al_S (UnseenMerges.PoolPartsShown.sim d.ok d.vt d.lag) h, UnseenMerges.RefuseUnsorted.al_S (UnseenMerges.RefuseUnsorted.sim d.ok d.vt d.lag) h,
    node_eq em C _ ▸ UnseenMerges.NearestNode.al_S (UnseenMerges.NearestNode.sim d.ok d.vt d.lag) (UnseenMerges.RefuseUnsorted.al_S (UnseenMerges.RefuseUnsorted.sim d.ok d.vt d.lag) h)⟩
/-- honest runs, pend on or off, exact twins in: at shapeM -/
theorem unseen_all [Lives P two R] (ow : P.own = false) (adm : List Ev → Bool) : let B x := adm x && allPre (wide allowAll) x && inPool (dialOf P two R) x
    All (designS P two R) .fresh B shapeM ∧ Nodes P two R em .fresh B shapeM ∧ ∀ a C, AllAt (UnseenMerges.PoolPartsShown.designPS P two R none) .fresh (chain C B) shapeM a C := by
  intro B
  have an := @Bool.and_eq_true_iff
  have t := (twins_Q R d.ok d.vt d.lag d.win .fresh).sub (B := B) fun _ h => (an.1 h).2
  have h := UnseenPacks.pas_K d.ok d.vt d.lag ow t fun _ h => (an.1 (an.1 h).1).2
  have k : All (design P two R) .fresh B shapeM := ⟨⟨h.1, UnseenPacks.count_pas d.ok d.vt d.lag ow t fun _ h => (an.1 (an.1 h).1).2⟩, h.2⟩
  exact ⟨all d R .fresh k, all_rej d R em .fresh k, fun a C => all_chain d R .fresh a C (fun x b => (t.cls x b).2.2) k⟩
/-- and at leakK -/
theorem pool_all [Lives P two R] (mde) : let g := dialOf P two R
    Nodes P two R em mde (inPool g) (leakK g) ∧ ∀ a C, AllAt (UnseenMerges.PoolPartsShown.designPS P two R none) mde (chain C (inPool g)) (leakK g) a C :=
  have k := (pool_K R d.ok d.vt d.lag d.win mde {}).1
  ⟨all_rej d R em mde k, fun a C => all_chain d R mde a C (fun x b => ((twins_Q R d.ok d.vt d.lag d.win mde).cls x b).2.2) k⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.aligned_both
#print axioms LedgerRules.Sort.unseen_all
#print axioms LedgerRules.Sort.pool_all
