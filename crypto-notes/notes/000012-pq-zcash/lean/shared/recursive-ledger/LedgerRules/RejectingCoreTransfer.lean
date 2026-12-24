import LedgerRules.TxidOrderCore
/-! Transfer from the recursive design as the games model it to the recursive design that refuses unsorted blocks. -/
namespace LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R em accts roles}
section
variable {S : Term → Term → Prop} {lt lt' : Term → Term → Bool} (o : OrdPair lt lt' (C2 S))
include o
theorem rises_lr {l l'} (h : LR (C2 S) l l') : rises (symOps lt) l = rises (symOps lt') l' :=
  h.ind (M := fun l l' => rises (symOps lt) l = rises (symOps lt') l') rfl fun a b l l' x y i => by
    match l, l', y, i with
    | [], [], _, _ => rfl
    | _ :: _, _ :: _, y, i => rw [rises, rises, i]; exact congrArg (· && _) (o _ _ _ _ x (lr_cons.1 y).1)
    | [], _ :: _, y, _ => exact nomatch y.1 | _ :: _, [], y, _ => exact nomatch y.1
omit o in
theorem lr_empty {α β} {Q : α → β → Prop} {a : List α} {b : List β} (h : LR Q a b) : a.isEmpty = b.isEmpty := by
  cases a <;> cases b <;> first | rfl | exact nomatch h.1
theorem dor_lr (t : StrictTotal lt) (t' : StrictTotal lt') {k k'} (h : LR (ER (C2 S)) k k') (d : dor lt P em k = true) : dor lt' P em k' = true :=
  (dor_iff t').2 (((dor_iff t).1 d).imp (·.lr o h) fun n e z => n e (List.isEmpty_iff.1 ((lr_empty h).trans (List.isEmpty_iff.2 z))))
theorem srt_lr {b b'} (h : LR (LR (ER (C2 S))) b b') : srt lt P em b = srt lt' P em b' := by
  have i : ∀ {k k' : Pack Term}, LR (ER (C2 S)) k k' → LR (C2 S) (k.ids (symOps lt) P) (k'.ids (symOps lt') P) := fun g => g.map fun _ _ e => e.hd.m
  simp only [srt, Blk.pass, Blk.sorted]
  rw [h.ind (M := fun b b' => b.all (!·.isEmpty) = b'.all (!·.isEmpty)) rfl fun _ _ _ _ x _ j => by rw [List.all_cons, List.all_cons, j, lr_empty x],
    rises_lr o (h.filterMap fun k k' g => ?_), h.ind (M := fun b b' => (b.all (rises (symOps lt) <| Pack.ids (symOps lt) P ·)) = b'.all (rises (symOps lt') <| Pack.ids (symOps lt') P ·))
    rfl fun _ _ _ _ x _ j => by rw [List.all_cons, List.all_cons, j, rises_lr o (i x)]]
  exact (i g).ind (M := fun l l' => LR (C2 S) l.head?.toList l'.head?.toList) lr_nil fun _ _ _ _ x _ _ => lr_cons.2 ⟨x, lr_nil⟩
omit o in
theorem junk_lr : LR (ER (C2 S)) junk junk := lr_cons.2 ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, .num 0, lr_nil, lr_nil⟩, ⟨rfl, rfl, rfl⟩, .num 0, lr_nil, .num 0⟩, lr_nil⟩
theorem mix {i u b st} (x : Srt lt P em i) (n : srt lt' P em b = false) : ¬ PR (C2 S) i (.tup 3 [u, dBlk b, st]) := fun h => by
  rcases x with x | ⟨_, _, _, rfl, x⟩ | ⟨_, _, rfl, _⟩
  · cases h with | cons a => cases a; exact (x _).1 rfl
  · exact nomatch x.symm.trans ((srt_lr o (pr_dBlk.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 h).2).2).1)).trans n)
  · cases h with | cons a => cases a
theorem mix4 (t : StrictTotal lt) (t' : StrictTotal lt') {a s k st} (x : TISort lt P em a s) (h : PR (C2 S) a (.tup 4 [dPack k, st]) ∨ PR (C2 S) s (.tup 4 [pS lt' P k, st])) :
    dor lt' P em k = true := by
  rcases x with ⟨y, x⟩ | ⟨_, _, _, _, rfl, rfl⟩
  · replace h := h.elim id (ti_iff y (.offer ..)).2
    rcases x with x | ⟨_, _, _, rfl, x⟩ | ⟨_, _, rfl, x⟩
    · cases h with | cons a => cases a; exact absurd rfl (x _).2
    · cases h with | cons a => cases a
    · exact dor_lr o t t' (pr_pack.1 (pr_cons.1 (pr_cons.1 h).2).1) x
  · rcases h with h | h <;> cases h with | cons a => cases a
theorem flp : OrdPair lt' lt (C2 (flip S)) := fun _ _ _ _ x y => (o _ _ _ _ x.flip y.flip).symm
theorem ti2_iff {a s a' s'} (x : TISort lt P em a s) (y : TISort lt' P em a' s') : PR (C2 S) a a' ↔ PR (C2 S) s s' := by
  rcases x with ⟨x, z⟩ | ⟨_, _, _, x, rfl, rfl⟩ <;> rcases y with ⟨y, z'⟩ | ⟨_, _, _, y, rfl, rfl⟩
  · exact ti_iff x y
  · exact iff_of_false (mix o z (srt_junk y)) fun h => mix o z y ((ti_iff x (.forge ..)).2 h)
  · exact iff_of_false (fun h => mix (flp o) z' (srt_junk x) h.c2flip) fun h => mix (flp o) z' x ((ti_iff (.forge ..) y).2 h).c2flip
  · simp only [Doc.tup, Doc.list, pr_cons, pr_dBlk, pr_bS, lr_cons, junk_lr, true_and]
theorem te2_any {i i' e e' d d' s s'} (t : StrictTotal lt') (x : TESort lt P em i e d s) (y : TESort lt' P em i' e' d' s')
    (k : Kind i e d) (k' : Kind i' e' d') (r : PR (C2 S) i i') : PR (C2 S) (d.wire lt) (d'.wire lt') ↔ PR (C2 S) (s.wire lt) (s'.wire lt') := by
  rcases x with ⟨x, z⟩ | ⟨_, b, _, x, rfl, rfl, rfl⟩ <;> rcases y with ⟨y, z'⟩ | ⟨_, b', _, y, rfl, rfl, rfl⟩
  · exact te_any t o x y k k' r
  · exact absurd r (mix o z (srt_junk y))
  · exact absurd r.c2flip (mix (flp o) z' (srt_junk x))
  · have g : LR (PKr S) (junk :: b) (junk :: b') := (pr_dBlk.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 r).2).2).1).mono fun _ _ _ _ h => ⟨_, h, .refl _⟩
    simp only [Doc.list, Doc.wire, pr_cons, (wB (P := P) t o g (.refl _)).1, (wB (P := P) t o (lr_cons.1 g).2 (.refl _)).2]
theorem okF_tr (t : StrictTotal lt) (t' : StrictTotal lt') (z : BiU S) {a s i} (x : TISort lt P em a s) (r : PR (C2 S) a i) : okF lt' P em i := by
  refine ⟨?_, fun _ _ e => mix4 o t t' x (.inl (e ▸ r))⟩
  rintro u b st rfl
  rcases x with ⟨_, x⟩ | ⟨_, a, _, x, rfl, _⟩
  · exact .inl (Bool.of_not_eq_false fun n => mix o x n r)
  · have g := pr_dBlk.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 r).2).2).1
    cases b with
    | nil => exact nomatch g.1
    | cons k b =>
      refine .inr ⟨b, (srt_lr o (lr_cons.1 g).2).symm.trans x, congrArg (· :: b) ((Laws.pack ..).1 ?_).symm⟩
      exact ((pr_pack.2 (lr_cons.1 g).1).mono fun a m _ _ c => by cases junk_w m; exact (z _ _ _ _ (.num 0) c).1 rfl).eq
end
theorem Pair.ins (a : Pair u p) : LR (TISort u.lt P em) (u.ms.map Move.input) (p.ms.map Move.input) :=
  LR.map (Q := fun m n => TISort u.lt P em m.input n.input) ⟨a.len.1.symm, a.inp⟩ fun _ _ => id
instance : Keys (designV P two R em) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_lr a.ins fun f x s h => h.elim (ti_nm f x s ·.1) fun ⟨_, _, _, _, e, e'⟩ => e ▸ e' ▸ rfl]
variable (a : Pair u p) (b : Pair v q) {i x s x' s'} (m : LR (TISort u.lt P em) x s) (m' : LR (TISort v.lt P em) x' s')
include a b m m'
theorem seen_tr {S} (o : OrdPair u.lt v.lt (C2 S)) : PR (C2 S) (u.seen i x) (v.seen i x') ↔ PR (C2 S) (p.seen i s) (q.seen i s') := by
  have A := a.ins.app m; have B := b.ins.app m'
  simp only [Play.seen, pr_cons, pr_list, a.lt, b.lt]
  rw [← lr_tr A.1 B.1 fun j _ _ _ _ c d e f => ti2_iff o (A.2 j _ _ c d) (B.2 j _ _ e f)]
  refine and_congr_right fun r => lr_rev.trans (Iff.trans (lr_tr (by simp [a.len.2, lens.2]) (by simp [b.len.2, lens.2]) fun j _ _ _ _ c0 d0 e0 f0 => ?_) lr_rev.symm)
  obtain ⟨_, c, rfl⟩ := rev_get c0; obtain ⟨_, d, rfl⟩ := rev_get d0; obtain ⟨_, e, rfl⟩ := rev_get e0; obtain ⟨_, f, rfl⟩ := rev_get f0
  have g : ∀ {u : KP P two R accts roles} {y}, u.w.view.reverse[j]? = some y → y = ent u j ∧ j < u.ms.length ∧ ∃ e, u.x[j]? = some e := fun {u y} c =>
    have l : j < u.ms.length := by simpa [lens.2] using (List.getElem?_eq_some_iff.1 c).1
    ⟨by rw [ent, List.getD_eq_getElem?_getD, c]; rfl, l, _, List.getElem?_eq_getElem (lens.1 ▸ l)⟩
  obtain ⟨rfl, l, _, y⟩ := g c; obtain ⟨rfl, l', _, y'⟩ := g e
  have t := a.ent j _ _ y d; have t' := b.ent j _ _ y' f
  exact te2_any o v.ord t t' (kind l y) (kind l' y') (r.2 j _ _ (by rw [List.getElem?_append_left (by simpa using l), RigidEntries.inp_get l])
    (by rw [List.getElem?_append_left (by simpa using l'), RigidEntries.inp_get l']))
theorem oeq_tr : OEq u.lt v.lt (u.seen i x) (v.seen i x') ↔ OEq p.lt q.lt (p.seen i s) (q.seen i s') := by
  rw [a.lt, b.lt]
  exact ⟨fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).1 ((oeq_pr e).mono fun _ _ _ _ => .base)),
    fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).2 ((oeq_pr e).mono fun _ _ _ _ => .base))⟩
omit a b m m'
theorem ti_wf {lt d s} (h : TISort lt P em d s) (w : ∀ y ∈ s.words, Term.wf y = true) : ∀ y ∈ d.words, Term.wf y = true := by
  rcases h with ⟨h, _⟩ | ⟨u, b, st, _, rfl, rfl⟩
  · exact fun y m => w y (ti_sub h y m)
  · have := fun y m => w y (ti_sub (.forge u b st) y m)
    simp only [Doc.tup, dBlk, ChainCircuits.dl, List.map_cons, Doc.list, Doc.words, List.mem_append] at this ⊢
    rintro y (m | m | (m | m) | m); cases m; exact this y (.inr (.inl m)); rw [junk_w m]; rfl; exact this y (.inr (.inr (.inl m))); exact this y (.inr (.inr (.inr m)))
theorem one_act {D D'} {p : Play D accts roles} {q : Play D' accts roles} (e : q.act = p.act) : uncut em q.x = uncut em p.x := by
  have : ∀ x : List Ev, uncut em x = uncut em (x.map Ev.req) := fun x => by
    rw [uncut, uncut, ← List.map_reverse, List.map_map, show Cut.sgE ∘ Ev.req = Cut.sgE from funext Cut.sg_req]
  rw [this, this p.x]; exact congrArg (uncut em ·.1) e
def BAt {D} (p q : Play D accts roles) : Prop := ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
  m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
  (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
theorem b_tr (a : Pair u p) (b : Pair v q) (h : BAt u v) : BAt p q := by
  intro m0 m1 wf f0 f1 e
  have .cons i _ := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  have o := (oeq_iff.1 e).2.2; have i := i.last; generalize Z _ _ = S at o i; rw [a.lt, b.lt] at o
  rcases a.adm m0 f0 with ⟨n0, t0, y0, z0⟩ | ⟨z0, _, _, t0, y0⟩ <;> rcases b.adm m1 f1 with ⟨n1, t1, y1, z1⟩ | ⟨z1, _, _, t1, y1⟩
  · rw [← z0, ← z1]
    exact h n0 n1 (List.all_eq_true.2 fun y m => (List.mem_append.1 m).elim (ti_wf t0 (fun y m => List.all_eq_true.1 wf y (List.mem_append_left _ m)) y)
      (ti_wf t1 (fun y m => List.all_eq_true.1 wf y (List.mem_append_right _ m)) y)) y0 y1 ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
  · exact nomatch y1.symm.trans (mix4 o u.ord v.ord t0 (.inr (t1 ▸ i)))
  · exact nomatch y0.symm.trans (mix4 (flp o) v.ord u.ord t1 (.inr (t0 ▸ i.c2flip)))
  · rw [z0, z1]
theorem Pair.ok (a : Pair u p) (e : OEq u.lt v.lt (u.seen 0) (v.seen 0)) : ∀ m ∈ v.ms, okF v.lt P em m.input := fun m h => by
  obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
  have g := seen_inp ((oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base)
  have z := List.getElem?_eq_getElem (g.1 ▸ (List.getElem?_eq_some_iff.1 (get_map Move.input h)).1 : k < (u.ms.map Move.input).length)
  exact let ⟨_, _, t⟩ := a.ins.get z; okF_tr (oeq_iff.1 e).2.2 u.ord v.ord (oeq_iff.1 e).2.1 t (g.2 k _ _ z (get_map _ h))
/-- alike plays have equal frames in one core iff in the other -/
theorem frame_tr (a : Pair u p) (b : Pair v q) (e : OEq u.lt v.lt (u.seen 0) (v.seen 0)) : u.seen 0 = v.seen 0 ↔ p.seen 0 = q.seen 0 := by
  have dg : ∀ {d d' : Doc Term}, d = d' → ∀ x y, C2 (Z d d') x y → x = y := fun z _ _ y => c2_eq (y.mono fun _ _ m => .base (by
    rw [← z] at m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := List.getElem?_zip_eq_some.1 m; exact Option.some.inj (this.1.symm.trans this.2)))
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  exact ⟨fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq,
    fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq⟩
variable (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_S (h : PrivAt (design P two R) mde B L accts roles) : PrivAt (designV P two R em) mde (fun x => B x && uncut em x) L accts roles := by
  intro p q g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v g g' l
  refine ⟨fun e => ?_, b_tr a b Bc⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2 (a.ok x4)
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
theorem count_S (h : CountAt (design P two R) mde B L accts roles) : CountAt (designV P two R em) mde (fun x => B x && uncut em x) L accts roles := by
  intro p q g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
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
theorem whole_S (h : Whole (design P two R) mde B L) : Whole (designV P two R em) mde (fun x => B x && uncut em x) L := by
  intro accts roles p q g g' l n i i'
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : KP P two R accts roles} {p : SP P two R em accts roles}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun {u p} a i m h => by
    obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
    have z := List.getElem?_eq_getElem (a.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1 : k < p.ms.length)
    have t := a.inp k _ _ h z; rw [i _ (List.mem_of_getElem? z)] at t; generalize m.input = d at t
    rcases t with ⟨t, _⟩ | ⟨_, _, _, _, _, t⟩ <;> cases t; rfl
  obtain ⟨r, x1, x2, x3⟩ := h accts roles u v g g' l (a.len.1.symm.trans (n.trans b.len.1)) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o') (a.ok x3)
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
