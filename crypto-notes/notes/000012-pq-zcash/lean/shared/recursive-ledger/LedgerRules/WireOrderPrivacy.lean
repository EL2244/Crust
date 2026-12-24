import LedgerRules.WireOrderViews
import LedgerRules.ActiveFrameClause
import LedgerRules.PassiveStaticPart
/-! PrivOn for the wire-order core from PrivOn for the games' core. -/
namespace LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R accts roles}
theorem lr_tr {α : Type} {Q : α → α → Prop} {l s l' s' : List α} (n : l.length = s.length) (n' : l'.length = s'.length)
    (h : ∀ (k : Nat) a b a' b', l[k]? = some a → s[k]? = some b → l'[k]? = some a' → s'[k]? = some b' → (Q a a' ↔ Q b b')) : LR Q l l' ↔ LR Q s s' :=
  have g : ∀ {x y : List α} {k : Nat} {a}, x.length = y.length → x[k]? = some a → ∃ b, y[k]? = some b := fun e h =>
    ⟨_, List.getElem?_eq_getElem (e ▸ (List.getElem?_eq_some_iff.1 h).1)⟩
  ⟨fun r => ⟨by rw [← n, ← n', r.1], fun k _ _ x y => let ⟨_, a⟩ := g n.symm x; let ⟨_, b⟩ := g n'.symm y; (h k _ _ _ _ a x b y).1 (r.2 k _ _ a b)⟩,
   fun r => ⟨by rw [n, n', r.1], fun k _ _ x y => let ⟨_, a⟩ := g n x; let ⟨_, b⟩ := g n' y; (h k _ _ _ _ x a y b).2 (r.2 k _ _ a b)⟩⟩
theorem lr_rev {α : Type} {Q : α → α → Prop} {l l'} : LR Q l l' ↔ LR Q l.reverse l'.reverse := ⟨LR.rev, fun h => by simpa using h.rev⟩
theorem rev_get {α β} {f : α → β} {l : List α} {i k : Nat} {y} (h : ((l.drop i).map f).reverse[k]? = some y) : ∃ d, l.reverse[k]? = some d ∧ y = f d := by
  rw [← List.map_reverse, List.reverse_drop, List.getElem?_map, List.getElem?_take] at h
  split at h
  · exact let ⟨d, a, b⟩ := Option.map_eq_some_iff.1 h; ⟨d, a, b.symm⟩
  · cases h
theorem Pair.ins (a : Pair u p) : LR (TI u.lt P) (u.ms.map Move.input) (p.ms.map Move.input) :=
  LR.map (Q := fun m n => TI u.lt P m.input n.input) ⟨a.len.1.symm, a.inp⟩ fun _ _ => id
theorem named_lr {D D'} [Keys D] [Keys D'] {u : Play D accts roles} {p : Play D' accts roles} {T} (h : LR T (u.ms.map Move.input) (p.ms.map Move.input))
    (t : ∀ f a s, T a s → nmI f s = nmI f a) (k : acctOf (D' Term symOps) (symEnv accts roles) = acctOf (D Term symOps) (symEnv accts roles) := by rfl) : p.named = u.named := by
  rw [named_iff, named_iff, k]; exact congrArg _ (h.ind (M := fun l l' => l'.all _ = l.all _) rfl fun _ _ _ _ x _ i => by rw [List.all_cons, List.all_cons, i, t _ _ _ x])
theorem named_same {D D'} [Keys D] [Keys D'] {u : Play D accts roles} {p : Play D' accts roles} (h : p.ms.map Move.input = u.ms.map Move.input)
    (k : acctOf (D' Term symOps) (symEnv accts roles) = acctOf (D Term symOps) (symEnv accts roles) := by rfl) : p.named = u.named := by rw [named_iff, named_iff, k, h]
theorem ti_nm {lt} (f a s) (h : TI lt P a s) : nmI f s = nmI f a := by cases h <;> rfl
instance : Keys (designS P two R) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_lr a.ins ti_nm]
/-- the kind of an event shows in what was written and shown -/
def Kind (i : Doc Term) (e : Ev) (d : Doc Term) : Prop := let t := ((tagD i).getD 0).toNat
  (kd e = 3 ↔ t = 3) ∧ (kd e = 4 ↔ t = 4) ∧ (kd e = 0 → ¬ Big .blk d ∧ ¬ Big .snd d)
theorem kind {j e} (l : j < u.ms.length) (y : u.x[j]? = some e) : Kind (inp u j) e (ent u j) := by
  obtain ⟨x, m, z, e', a⟩ := at_of l
  cases y.symm.trans a.ev.1
  obtain ⟨e0, d, p1, p2, c⟩ := (step_nx (run_inv a.pre) a.step).cs
  cases p1.symm.trans a.ev.2.1; cases p2.symm.trans a.view.1
  rw [Kind, inp_at a.mv, tag_eq]; generalize ent u j = d at c
  cases c with
  | other _ _ _ _ _ b t3 t4 q =>
    refine ⟨iff_of_false (fun h => ?_) t3, iff_of_false (fun h => ?_) t4, fun _ => b⟩ <;> cases e <;>
      first | (cases h; done) | (cases q; done) | (rename_i hon _ _ _ _; cases hon <;> first | (cases h; done) | cases q)
  | _ => exact ⟨by simp [kd, mtag], by simp [kd, mtag], nofun⟩
theorem te_any {S lt lt' i i' e e' d d' s s'} (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) (x : TE lt P i e d s) (y : TE lt' P i' e' d' s')
    (k : Kind i e d) (k' : Kind i' e' d') (r : PR (C2 S) i i') : PR (C2 S) (d.wire lt) (d'.wire lt') ↔ PR (C2 S) (s.wire lt) (s'.wire lt') := by
  by_cases q : kd e = kd e'; exact te_iff t o x y q r
  have tg : tagD i = tagD i' := r.tag
  simp only [Kind, tg] at k k'
  have c : ∀ {lt i e d s}, TE lt P i e d s → kd e ≠ 3 → kd e ≠ 4 → (kd e = 0 → ¬ Big .blk d ∧ ¬ Big .snd d) →
      s = d ∧ ¬ Big .blk d ∧ ¬ Big .snd d ∨ kd e = 1 ∧ Big .snd d ∧ Big .snd s ∧ ¬ Big .blk d ∧ ¬ Big .blk s ∨ kd e = 2 ∧ Big .blk d ∧ Big .blk s := fun {_ _ e _ _} x a b z => by
    cases x with
    | same h => exact .inl ⟨rfl, z (by cases e <;> first | rfl | exact h.elim)⟩
    | send => exact .inr (.inl ⟨rfl, .snd, .snd, nofun, nofun⟩)
    | mine => exact .inr (.inr ⟨rfl, .blk, .blk⟩)
    | forge | forgeNo => exact absurd rfl a
    | offer => exact absurd rfl b
    | _ => exact .inl ⟨rfl, nofun, nofun⟩
  have n3 : kd e ≠ 3 := fun h => q (h.trans (k'.1.2 (k.1.1 h)).symm)
  have n4 : kd e ≠ 4 := fun h => q (h.trans (k'.2.1.2 (k.2.1.1 h)).symm)
  have f : ∀ {b d d'}, Big b d → ¬ Big b d' → ¬ PR (C2 S) (d.wire lt) (d'.wire lt') := fun a n h => n ((unwire h).big a)
  have g : ∀ {b d d'}, ¬ Big b d → Big b d' → ¬ PR (C2 S) (d.wire lt) (d'.wire lt') := fun n a h => n ((unwire h.flip).big a)
  rcases c x n3 n4 k.2.2 with ⟨rfl, a⟩ | a | a <;>
    rcases c y (fun h => n3 (k.1.2 (k'.1.1 h))) (fun h => n4 (k.2.1.2 (k'.2.1.1 h))) k'.2.2 with ⟨rfl, b⟩ | b | b
  · rfl
  · exact iff_of_false (g a.2 b.2.1) (g a.2 b.2.2.1)
  · exact iff_of_false (g a.1 b.2.1) (g a.1 b.2.2)
  · exact iff_of_false (f a.2.1 b.2) (f a.2.2.1 b.2)
  · exact absurd (a.1.trans b.1.symm) q
  · exact iff_of_false (g a.2.2.2.1 b.2.1) (g a.2.2.2.2 b.2.2)
  · exact iff_of_false (f a.2.1 b.1) (f a.2.2 b.1)
  · exact iff_of_false (f a.2.1 b.2.2.2.1) (f a.2.2 b.2.2.2.2)
  · exact absurd (a.1.trans b.1.symm) q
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
theorem ti_sub {lt d s} (h : TI lt P d s) : ∀ y ∈ d.words, y ∈ s.words := by
  have pk : ∀ k y, y ∈ (dPack k).words → y ∈ (pS lt P k).words := fun k y h => by
    obtain ⟨_, c0, h⟩ := words_list.1 h; obtain ⟨z, c, rfl⟩ := List.mem_map.1 c0
    exact words_list.2 ⟨_, List.mem_map_of_mem c, List.mem_append_right _ h⟩
  cases h with
  | same => exact fun _ => id
  | forge t b s =>
    simp only [Doc.tup, Doc.list, Doc.words, List.mem_append]
    refine fun y => .imp_right (.imp_right (.imp_left fun h => ?_))
    obtain ⟨_, c0, h⟩ := words_list.1 h; obtain ⟨z, c, rfl⟩ := List.mem_map.1 c0
    exact words_list.2 ⟨_, List.mem_map_of_mem c, pk _ _ h⟩
  | offer k s => simp only [Doc.tup, Doc.list, Doc.words, List.mem_append]; exact fun y => .imp_right (.imp_left (pk _ _))
theorem good_and {D mde} {A B : List Ev → Bool} {p : Play D accts roles} : p.good mde (fun x => A x && B x) = true ↔ p.good mde A = true ∧ B p.x = true := by
  simp only [Play.good, Bool.and_eq_true, and_assoc]
/-- alike plays have equal frames in one core iff in the other -/
theorem frame_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : u.seen i = v.seen i ↔ p.seen i = q.seen i := by
  have dg : ∀ {d d' : Doc Term}, d = d' → ∀ x y, C2 (Z d d') x y → x = y := fun z _ _ y => c2_eq (y.mono fun _ _ m => .base (by
    rw [← z] at m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := List.getElem?_zip_eq_some.1 m; exact Option.some.inj (this.1.symm.trans this.2)))
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  exact ⟨fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq,
    fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq⟩
variable (sim : Sim P two R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_S (h : PrivAt (design P two R) mde B L accts roles) : PrivAt (designS P two R) mde B L accts roles := by
  intro p q g g' l
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    obtain ⟨r', d⟩ := (sim accts roles).2 r
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.good ▸ x2, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
  · obtain ⟨n0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, t1, y1, z1⟩ := b.adm m1 f1
    rw [← z0, ← z1]
    exact Bc n0 n1 (List.all_eq_true.2 fun y m => List.all_eq_true.1 wf y (List.mem_append.2 ((List.mem_append.1 m).imp (ti_sub t0 y) (ti_sub t1 y)))) y0 y1
      ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
theorem count_S (h : CountAt (design P two R) mde B L accts roles) : CountAt (designS P two R) mde B L accts roles := by
  intro p q g g' l e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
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
theorem whole_S (h : Whole (design P two R) mde B L) : Whole (designS P two R) mde B L := by
  intro accts roles p q g g' l n i i'
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : KP P two R accts roles} {p}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun {u p} a i m h => by
    obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
    have z := List.getElem?_eq_getElem (a.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1 : k < p.ms.length)
    have t := a.inp k _ _ h z; rw [i _ (List.mem_of_getElem? z)] at t; generalize m.input = d at t; cases t; rfl
  obtain ⟨r, x1, x2, x3⟩ := h accts roles u v g g' l (a.len.1.symm.trans (n.trans b.len.1)) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.UnseenMerges
