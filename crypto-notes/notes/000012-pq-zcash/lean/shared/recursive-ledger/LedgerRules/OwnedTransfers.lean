import LedgerRules.CoalitionKeyRuns
import LedgerRules.NearestNodeModel
/-! The transfers with the premise OwnL. -/
namespace LedgerRules.Criterion.UnseenMerges
theorem own_same {Q : Doc Term → Doc Term → Prop} {i j} (h : LR Q i j) (o : OwnL j) (k : ∀ d l, Q d (.ws l) → d = .ws l) : i = j :=
  List.ext_getElem? fun n => by
    cases e : i[n]? with
    | none => exact (List.getElem?_eq_none (h.1 ▸ List.getElem?_eq_none_iff.1 e)).symm
    | some d => obtain ⟨s, u, v⟩ := h.get e; obtain ⟨l, rfl, _⟩ := o s (List.mem_of_getElem? u); rw [u, k d l v]
theorem ti_ws {lt P d l} (h : TI lt P d (.ws l)) : d = .ws l := by
  generalize e : Doc.ws l = s at h; cases h; rfl
  all_goals cases l <;> cases e
end LedgerRules.Criterion.UnseenMerges
namespace LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u : KP P two R accts roles} {p : SP P two R accts roles}
theorem Pair.own (a : Pair u p) (o : OwnL (Criterion.ins p)) : Criterion.ins u = Criterion.ins p := own_same a.ins o fun _ _ => ti_ws
variable (sim : Sim P two R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_W (h : PrivW (design P two R) accts roles mde B L) : PrivW (designS P two R) accts roles mde B L := by
  intro p q ow g g' l
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.own ow ▸ ow) g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    obtain ⟨r', d⟩ := (sim accts roles).2 r
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.good ▸ x2, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
  · obtain ⟨n0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, t1, y1, z1⟩ := b.adm m1 f1
    rw [← z0, ← z1]
    exact Bc n0 n1 (List.all_eq_true.2 fun y m => List.all_eq_true.1 wf y (List.mem_append.2 ((List.mem_append.1 m).imp (ti_sub t0 y) (ti_sub t1 y)))) y0 y1
      ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
theorem count_W (h : CountW (design P two R) accts roles mde B L) : CountW (designS P two R) accts roles mde B L := by
  intro p q ow g g' l e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.own ow ▸ ow) g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', Fr mde B L p p d → Fr mde B L p q d' ∧ ∃ (r w : KP P two R accts roles) (r' w' : SP P two R accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ Fr mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨r, c⟩ := (sim accts roles).1 r'
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : Fr mde B L u u (r.seen 0) := ⟨r, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, y1, y2, y3, y4, y5⟩ := f1 _ fr
    obtain ⟨w', k⟩ := (sim accts roles).2 w
    exact ⟨_, fun _ => ⟨⟨w', k.ev.2.1.trans (y1.trans b.ev.2.1.symm), k.good ▸ y2, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_W (h : WholeW (design P two R) accts roles mde B L) : WholeW (designS P two R) accts roles mde B L := by
  intro p q ow g g' l n
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨r, x1, x2, x3⟩ := h u v (a.own ow ▸ ow) g g' l ((b.own (n ▸ ow)).trans (n.trans (a.own ow).symm))
  obtain ⟨r', d⟩ := (sim accts roles).2 r
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.UnseenMerges
namespace LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u : KP P two R accts roles} {p : SP P two R em accts roles}
theorem Pair.own (a : Pair u p) (o : OwnL (Criterion.ins p)) : Criterion.ins u = Criterion.ins p := own_same a.ins o fun _ l h => h.elim (ti_ws ·.1) fun ⟨_, _, _, _, _, e⟩ => by cases l <;> cases e
variable (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_W (h : PrivW (design P two R) accts roles mde B L) : PrivW (designV P two R em) accts roles mde (fun x => B x && uncut em x) L := by
  intro p q ow g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.own ow ▸ ow) g g' l
  refine ⟨fun e => ?_, b_tr a b Bc⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2 (a.ok x4)
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
theorem count_W (h : CountW (design P two R) accts roles mde B L) : CountW (designV P two R em) accts roles mde (fun x => B x && uncut em x) L := by
  intro p q ow g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.own ow ▸ ow) g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', Fr mde (fun x => B x && uncut em x) L p p d → Fr mde (fun x => B x && uncut em x) L p q d' ∧ ∃ (r w : KP P two R accts roles) (r' w' : SP P two R em accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ Fr mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : Fr mde B L u u (r.seen 0) := ⟨r, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, y1, y2, y3, y4, y5⟩ := f1 _ fr
    have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨w', k⟩ := (sim accts roles).2 w o2 (a.ok y4)
    exact ⟨_, fun _ => ⟨⟨w', k.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨k.good ▸ y2, k.ev.1 ▸ o2⟩, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_W (h : WholeW (design P two R) accts roles mde B L) : WholeW (designV P two R em) accts roles mde (fun x => B x && uncut em x) L := by
  intro p q ow g g' l n
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨r, x1, x2, x3⟩ := h u v (a.own ow ▸ ow) g g' l ((b.own (n ▸ ow)).trans (n.trans (a.own ow).symm))
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o') (a.ok x3)
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
namespace LedgerRules.Criterion.UnseenMerges.NearestNode
open LedgerRules.ChainCircuits List
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u : VP P two R em accts roles} {p : SP P two R em accts roles}
theorem Pair.own (a : Pair u p) (o : OwnL (Criterion.ins p)) : Criterion.ins u = Criterion.ins p := a.inp.symm
variable (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
theorem priv_W (h : PrivW (designV P two R em) accts roles mde B L) : PrivW (designN P two R em none) accts roles mde (fun x => B x && dk em roles x) L := by
  intro p q ow g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.own ow ▸ ow) g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b).1 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d).2 x4⟩
  · obtain ⟨n0, x0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, y1, z1⟩ := b.adm m1 f1
    replace e := (oeq_tr a b).1 e
    obtain ⟨_, z, od⟩ := oeq_iff.1 e
    have .cons i w := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
    generalize Z _ _ = S at z od i w
    have f : ∀ {d d'}, PR (C2 S) d d' → OEq u.lt v.lt (u.seen 0 [d]) (v.seen 0 [d']) := fun k => oeq_of z od (.cons (PR.app (.cons k .nil) i.init) w)
    have sb : ∀ {d s x}, TJ d s x → d.words ⊆ s.words ∧ x.words ⊆ s.words := fun h => by
      cases h; exact ⟨fun _ => id, nofun⟩; constructor <;> intro y <;> simp only [Doc.tup, Doc.list, Doc.words, mem_append] <;> grind
    have k : PR (C2 S) n0.input n1.input ∧ PR (C2 S) x0 x1 := by
      have i := i.last
      generalize n0.input = d at t0; generalize n1.input = d' at t1; generalize m0.input = s at t0 i; generalize m1.input = s' at t1 i
      cases t0 <;> cases t1
      · exact ⟨i, .nil⟩
      · next n _ _ => cases i with | cons c => cases c; exact absurd rfl (n _)
      · next n => cases i with | cons c => cases c; exact absurd rfl (n _)
      · simp only [Doc.tup, Doc.list, pr_cons] at i ⊢; exact ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
    have wf' : ∀ {a b : List Term}, a ⊆ m0.input.words → b ⊆ m1.input.words → (a ++ b).all Term.wf = true := fun s t =>
      all_eq_true.2 fun y m => all_eq_true.1 wf y (mem_append.2 ((mem_append.1 m).imp (s ·) (t ·)))
    have pw : ∀ {lt x}, (probe (P := P) (two := two) (em := em) (R := R) (lt := lt) x).input = .tup 3 [.n 0, .set .nil, .list [.tup 0 [.tup 2 [.n 0, .ws x.words], .tup 2 []]]] := rfl
    have ps : ∀ {lt x}, (probe (P := P) (two := two) (em := em) (R := R) (lt := lt) x).input.words ⊆ x.words := fun {_ x} y m => by
      rw [pw] at m; simp only [Doc.tup, Doc.list, Doc.words, mem_append, not_mem_nil, false_or, or_false] at m; exact (cl_ws (P := (· ∈ x.words))).2 (fun _ => id) y m
    rw [z0, z1, Bc n0 n1 (wf' (sb t0).1 (sb t1).1) y0 y1 (f k.1), ← probe_ok, ← probe_ok,
      Bc _ _ (wf' (ps.trans (sb t0).2) (ps.trans (sb t1).2)) rfl rfl (f ?_)]
    have lw : ∀ {d d'}, PR (C2 S) d d' → LR (C2 S) d.words d'.words := fun h => by
      induction h with | w r => exact lr_cons.2 ⟨r, lr_nil⟩ | n | nil => exact lr_nil | cons _ _ i j => exact i.app j | set _ i => exact i
    rw [pw, pw]; simp only [Doc.tup, Doc.list, pr_cons, pr_n, pr_nil, pr_set, pr_ws, lw k.2, and_self]
theorem count_W (h : CountW (designV P two R em) accts roles mde B L) : CountW (designN P two R em none) accts roles mde (fun x => B x && dk em roles x) L := by
  intro p q ow g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.own ow ▸ ow) g g' l ((oeq_tr a b).1 e)
  have k : ∀ d, Fr mde (fun x => B x && dk em roles x) L p p d → Fr mde B L u u d := fun d ⟨r', x1, x2, x3, x4, x5⟩ => by
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    exact ⟨r, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, (oeq_tr a c).1 x4, (c.seen ..).symm.trans x5⟩
  refine ⟨f, fun d x => ?_, fun d d' x y => f2 d d' (k d x) (k d' y)⟩
  obtain ⟨w, y1, y2, y3, y4, y5⟩ := f1 _ (k d x)
  have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨w', c⟩ := (sim accts roles).2 w o2
  exact ⟨w', c.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨c.good ▸ y2, c.ev.1 ▸ o2⟩, by rw [b.ev.1, c.ev.1]; exact y3, (oeq_tr a c).2 y4, (c.seen ..).trans y5⟩
theorem whole_W (h : WholeW (designV P two R em) accts roles mde B L) : WholeW (designN P two R em none) accts roles mde (fun x => B x && dk em roles x) L := by
  intro p q ow g g' l n
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨r, x1, x2, x3⟩ := h u v (a.own ow ▸ ow) g g' l ((b.own (n ▸ ow)).trans (n.trans (a.own ow).symm))
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o')
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d).2 x3⟩
end LedgerRules.Criterion.UnseenMerges.NearestNode
