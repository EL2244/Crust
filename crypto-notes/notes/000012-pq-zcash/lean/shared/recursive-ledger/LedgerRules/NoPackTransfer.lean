import LedgerRules.NoPackSimulation
/-! Transfer from the games' core to the recursive design's model while no pack is shown. -/
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R accts roles}
theorem Pair.ins (a : Pair u p) : LR (TI u.lt P) (u.ms.map Move.input) (p.ms.map Move.input) :=
  LR.map (Q := fun m n => TI u.lt P m.input n.input) ⟨a.len.1.symm, a.inp⟩ fun _ _ => id
instance : Keys (designPS P two R none) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_lr a.ins ti_nm]
variable (a : Pair u p) (b : Pair v q) {i x s x' s'} (m : LR (TI u.lt P) x s) (m' : LR (TI v.lt P) x' s')
include a b m m'
theorem seen_tr {S} (o : OrdPair u.lt v.lt (C2 S)) : PR (C2 S) (u.seen i x) (v.seen i x') ↔ PR (C2 S) (p.seen i s) (q.seen i s') := by
  have A := a.ins.app m; have B := b.ins.app m'
  simp only [Play.seen, pr_cons, pr_list, a.lt, b.lt]
  rw [← lr_tr A.1 B.1 fun j _ _ _ _ c d e f => ti_iff (A.2 j _ _ c d) (B.2 j _ _ e f)]
  refine and_congr_right fun r => lr_rev.trans (Iff.trans (lr_tr (by simp [a.len.2, lens.2]) (by simp [b.len.2, lens.2]) fun j _ _ _ _ c0 d0 e0 f0 => ?_) lr_rev.symm)
  obtain ⟨_, c, rfl⟩ := rev_get c0; obtain ⟨_, d, rfl⟩ := rev_get d0; obtain ⟨_, e, rfl⟩ := rev_get e0; obtain ⟨_, f, rfl⟩ := rev_get f0
  have g : ∀ {u : KP P two R accts roles} {y}, u.w.view.reverse[j]? = some y → y = ent u j ∧ j < u.ms.length ∧ ∃ e, u.x[j]? = some e := fun {u y} c =>
    have l : j < u.ms.length := by simpa [lens.2] using (List.getElem?_eq_some_iff.1 c).1
    ⟨by rw [ent, List.getD_eq_getElem?_getD, c]; rfl, l, _, List.getElem?_eq_getElem (lens.1 ▸ l)⟩
  obtain ⟨rfl, l, _, y⟩ := g c; obtain ⟨rfl, l', _, y'⟩ := g e
  have t := a.ent j _ _ y d; have t' := b.ent j _ _ y' f
  exact te_any v.ord o t t' (kind l y) (kind l' y') (r.2 j _ _ (by rw [List.getElem?_append_left (by simpa using l), RigidEntries.inp_get l])
    (by rw [List.getElem?_append_left (by simpa using l'), RigidEntries.inp_get l']))
theorem oeq_tr : OEq u.lt v.lt (u.seen i x) (v.seen i x') ↔ OEq p.lt q.lt (p.seen i s) (q.seen i s') := by
  rw [a.lt, b.lt]
  exact ⟨fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).1 ((oeq_pr e).mono fun _ _ _ _ => .base)),
    fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).2 ((oeq_pr e).mono fun _ _ _ _ => .base))⟩
omit a b m m'
theorem one_act {D D'} {p : Play D accts roles} {q : Play D' accts roles} (e : q.act = p.act) : dark roles q.x = dark roles p.x := by
  have : ∀ x : List Ev, dark roles x = dark roles (x.map Ev.req) := fun x => by
    rw [dark, dark, List.all_map]; refine congrArg _ (funext fun e => ?_); cases e <;> rfl
  rw [this, this p.x]; exact congrArg (dark roles ·.1) e
-- A lemma on the admissibility of moves, unrelated to the tactic of the same name.
theorem admit (hv : P.vt = .empty) (a : Pair u p) (b : Pair v q) (n : noDisk u.x = true) (n' : noDisk v.x = true) {m0 m1}
    (f0 : m0.formed (symEnv accts roles p.lt) p.w = true) (f1 : m1.formed (symEnv accts roles q.lt) q.w = true)
    (e : OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input])) (h : (step (symEnv accts roles p.lt) p.w m0).isSome = true) :
    (step (symEnv accts roles q.lt) q.w m1).isSome = true := by
  obtain ⟨n0, x0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, y1, z1⟩ := b.adm m1 f1
  obtain ⟨_, z, o⟩ := oeq_iff.1 e
  have .cons i w := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z _ _ = S at z o i w
  have o' : OrdPair u.lt v.lt (C2 S) := a.lt ▸ b.lt ▸ o
  have .cons _ w := (seen_tr a b (i := 0) lr_nil lr_nil o').2 (.cons (by rw [List.append_nil, List.append_nil]; exact i.init) w)
  have t := tw_of (sane (hv ▸ rfl) u.ok n) (sane (hv ▸ rfl) v.ok n') z o' w
  have k : PR (C2 S) n0.input n1.input ∧ PR (C2 S) x0 x1 := by
    have i := i.last
    generalize n0.input = d at t0; generalize n1.input = d' at t1; generalize m0.input = s at t0 i; generalize m1.input = s' at t1 i
    have no : ∀ {lt Q d s y z r}, TI lt P d s → ¬ PR (α := Term) (β := Term) Q s (.tup 4 [.cons y z, r]) := fun x h => by
      cases x with
      | same n => cases h with | cons c => cases c; exact (n _).2 rfl
      | forge => cases h with | cons c => cases c
      | offer => cases h with | cons _ c => cases c with | cons c => cases c
    cases t0 <;> cases t1
    · next x y => exact ⟨(ti_iff x y).2 i, .nil⟩
    · next x _ _ => exact absurd i (no x)
    · next x => exact absurd i.flip (no x)
    · simp only [Doc.tup, Doc.list, pr_cons, pr_pack, pr_pS] at i ⊢; exact ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
  rw [z0, Bool.and_eq_true] at h; obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 h.1
  rw [z1, t.admit hv k.1 y1 s, t.can k.2 h.2]; rfl
/-- alike plays have equal frames in one core iff in the other -/
theorem frame_tr (a : Pair u p) (b : Pair v q) (e : OEq u.lt v.lt (u.seen 0) (v.seen 0)) : u.seen 0 = v.seen 0 ↔ p.seen 0 = q.seen 0 := by
  have dg : ∀ {d d' : Doc Term}, d = d' → ∀ x y, C2 (Z d d') x y → x = y := fun z _ _ y => c2_eq (y.mono fun _ _ m => .base (by
    rw [← z] at m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := List.getElem?_zip_eq_some.1 m; exact Option.some.inj (this.1.symm.trans this.2)))
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  exact ⟨fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq,
    fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq⟩
/-- Whole for one set of accounts and one coalition -/
def WholeAt (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → p.ms.length = q.ms.length →
  (∀ m ∈ p.ms, m.input = .nil) → (∀ m ∈ q.ms, m.input = .nil) →
  ∃ r : Play D accts roles, r.act = q.act ∧ r.x = q.x ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0)
variable (sim : Sim P two R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_S (hv : P.vt = .empty) (nd : ∀ x, B x = true → noDisk x = true) (h : PrivAt (design P two R) mde B L accts roles) : PrivAt (designPS P two R none) mde (fun x => B x && dark roles x) L accts roles := by
  intro p q g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
  · have n := nd _ (Bool.and_eq_true_iff.1 g).2; have n' := nd _ (Bool.and_eq_true_iff.1 g').2
    exact Bool.eq_iff_iff.2 ⟨admit hv a b n n' f0 f1 e, admit hv b a n' n f1 f0 (oeq_symm e)⟩
theorem count_S (h : CountAt (design P two R) mde B L accts roles) : CountAt (designPS P two R none) mde (fun x => B x && dark roles x) L accts roles := by
  intro p q g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', Fr mde (fun x => B x && dark roles x) L p p d → Fr mde (fun x => B x && dark roles x) L p q d' ∧ ∃ (r w : KP P two R accts roles) (r' w' : SP P two R accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ Fr mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : Fr mde B L u u (r.seen 0) := ⟨r, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, y1, y2, y3, y4, y5⟩ := f1 _ fr
    have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨w', k⟩ := (sim accts roles).2 w o2
    exact ⟨_, fun _ => ⟨⟨w', k.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨k.good ▸ y2, k.ev.1 ▸ o2⟩, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_S (h : Whole (design P two R) mde B L) : WholeAt (designPS P two R none) mde (fun x => B x && dark roles x) L accts roles := by
  intro p q g g' l n i i'
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : KP P two R accts roles} {p}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun {u p} a i m h => by
    obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
    have z := List.getElem?_eq_getElem (a.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1 : k < p.ms.length)
    have t := a.inp k _ _ h z; rw [i _ (List.mem_of_getElem? z)] at t; generalize m.input = d at t; cases t; rfl
  obtain ⟨r, x1, x2, x3⟩ := h accts roles u v g g' l (a.len.1.symm.trans (n.trans b.len.1)) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o')
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown
