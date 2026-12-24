import LedgerRules.SortUnseenMerges
import LedgerRules.PoolPackTransfer
/-! The tower's mempool view on honest runs: designPS none = prof (designS), coalitions that SEE pool packs, under leakK plus the row of parts. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim TwoOrders.WireForms.DroppedParts Pool List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {u v : KP P two R accts roles} {p q : SP P two R accts roles} {g : CoreLeakView.Dial}
  {mde : Mode} {A : List Ev → Bool} (sim : Sim P two R) (rr : Rerun (design P two R)) (D : DialOk g P) (dk : DOk g) (T : Twins P two R g mde A)
abbrev cls (g : CoreLeakView.Dial) (C : List LedgerRules.Role) (A : List Ev → Bool) : List Ev → Bool := fun x => A x && rooted g C x
/-- what the class gives on the games' side -/
def In (g : CoreLeakView.Dial) (mde : Mode) (A : List Ev → Bool) (u : KP P two R accts roles) : Prop := u.good mde A = true ∧ rooted g roles u.x = true
include T in
theorem In.hon (h : In g mde A u) : hon u.x = true := by
  have := T.cls _ (Bool.and_eq_true_iff.1 h.1).2; simp only [HonestTransfer.hon, this.2.1, this.2.2, Bool.and_self]
theorem Pair.in (a : Pair u p) : p.good mde (cls g roles A) = true ↔ In g mde A u := by rw [a.good, good_and]; rfl
include sim T in
theorem get (h : p.good mde (cls g roles A) = true) : ∃ u, Pair u p ∧ In g mde A u := by
  have ⟨x, y⟩ := good_and.1 h; have := T.cls _ (Bool.and_eq_true_iff.1 x).2
  obtain ⟨u, a⟩ := (sim accts roles).1 p (by simp only [hon, this.2.1, this.2.2, Bool.and_self])
  exact ⟨u, a, a.in.1 h⟩
include T in
theorem In.act {r : KP P two R accts roles} (h : In g mde A v) (e : r.act = v.act) (n : r.named = true) : r.x = v.x ∧ In g mde A r :=
  let ⟨x, y, _⟩ := T.eq _ _ v r h.1 e; ⟨x, y n, x ▸ h.2⟩
include D T in
/-- an honest named play writes no word, nor does a play of its shape -/
theorem nm_alike {D'} {r : Play D' accts roles} (h : u.good mde A = true) (e : LR (PR fun _ _ => True) (u.ms.map Move.input) (r.ms.map Move.input)) : r.named = true := by
  have c := T.cls _ (good_fair h).2.2.2; have n := Bool.and_eq_true_iff.1 (named_iff u ▸ (good_fair h).2.2.1 :)
  refine Bool.and_eq_true_iff.2 ⟨n.1, all_eq_true.2 fun m q => ?_⟩
  obtain ⟨k, q⟩ := mem_iff_getElem?.1 q; obtain ⟨d, s, t⟩ := e.swap.get (get_map Move.input q)
  obtain ⟨⟨l, z⟩, y⟩ := (PaymentKeys.pkO_K (by rw [D.lay.2.2]; rfl) _ _ u c.1 c.2.1).2.2 k
  rw [show inp u k = d by rw [inp, getD_eq_getElem?_getD, s]; rfl] at z y; subst z
  cases l with
  | nil => have : m.input = .nil := by generalize m.input = i at t; cases t; rfl
           cases m <;> first | rfl | (dsimp only; rw [this]; rfl)
  | cons x l =>
    obtain ⟨⟨a, ma, v⟩, _⟩ := y x (.head _); cases v
    have := Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 n.2 _ (mem_of_getElem? s))).1
    exact absurd (beq_self_eq_true _) (find?_eq_none.1 this a ma)
/-- the words of two proving steps whose releases are matched -/
def Bp (x0 y0 : List Ev) (S : Term → Term → Prop) (x y : Term) : Prop :=
  ∃ t t', x = .coin (3 * t) 63 ∧ y = .coin (3 * t') 63 ∧ Idle (x0.map prvE) (3 * t) 63 ∧ Idle (y0.map prvE) (3 * t') 63 ∧ C2 S (rw_ t) (rw_ t')
include sim rr D T in
theorem lift' (a : Pair u p) (i : In g mde A u) (j : In g mde A v) (w : Rows g roles u.x v.x) {S} (z : BiU S) (o : OrdPair u.lt v.lt (C2 S)) (pr : PR S (u.seen 0) (v.seen 0))
    (n : ∀ x y, S x y → No (Idle (u.x.map prvE)) x ∧ No (Idle (v.x.map prvE)) y) : BiU (fun x y => S x y ∨ Bp u.x v.x S x y) ∧
    ∃ (r : KP P two R accts roles) (r' : SP P two R accts roles), Pair r r' ∧ r.act = v.act ∧ r.seen 0 = v.seen 0 ∧
      OrdPair p.lt r'.lt (C2 fun x y => S x y ∨ Bp u.x v.x S x y) ∧ PR (C2 fun x y => S x y ∨ Bp u.x v.x S x y) (p.seen 0) (r'.seen 0) := by
  let B := Bp u.x v.x S
  have f : ∀ {x y x' y'}, B x y → B x' y' → (x = x' ↔ y = y') := by
    rintro _ _ _ _ ⟨t, s, rfl, rfl, _, _, c⟩ ⟨t', s', rfl, rfl, _, _, c'⟩
    have := z _ _ _ _ c c'; simp only [Term.coin.injEq, and_true] at this ⊢; omega
  have z' : BiU fun x y => S x y ∨ B x y := fun x y _ _ c c' =>
    ⟨fun e => half2 (S := S) (A := B) (fun _ _ _ c c' => (z _ _ _ _ c c').1 rfl) (fun x y m => (n x y m).1) (fun _ _ ⟨_, _, e, _, h, _⟩ => ⟨_, _, e, h⟩) (fun _ _ _ c c' => (f c c').1 rfl)
      _ x (Nat.lt_succ_self _) _ _ c (e ▸ c'),
     fun e => half2 (S := flip S) (A := flip B) (fun _ _ _ c c' => (z _ _ _ _ c.flip c'.flip).2 rfl) (fun x y m => (n y x m).2) (fun _ _ ⟨_, _, _, e, _, h, _⟩ => ⟨_, _, e, h⟩)
      (fun _ _ _ c c' => (f c c').2 rfl) _ y (Nat.lt_succ_self _) _ _ c.flip (e ▸ c'.flip)⟩
  have o' := pull_ord2 (lt := u.lt) z'
  have up : ∀ {x y}, C2 S x y → C2 (fun x y => S x y ∨ B x y) x y := Cl.mono fun _ _ h => .base (.inl h)
  have ag : ∀ x y, Der (· ∈ (v.seen 0).words) x → Der (· ∈ (v.seen 0).words) y → pull u.lt (back fun x y => S x y ∨ B x y) x y = v.lt x y := fun x y c c' => by
    have l : ∀ {x}, Der (· ∈ (v.seen 0).words) x → ∃ y, C2 (flip S) x y := Cl.lift fun x m => let ⟨y, _, h⟩ := pr.flip.left x m; ⟨y, .base h⟩
    obtain ⟨_, c⟩ := l c; obtain ⟨_, c'⟩ := l c'
    exact (o' _ _ _ _ (up c.flip) (up c'.flip)).symm.trans (o _ _ _ _ c.flip c'.flip)
  have vw : ∀ {d x}, d ∈ v.w.view → x ∈ (d.wire v.lt).words → x ∈ (v.seen 0).words := fun m y => mem_append_right _ (words_list.2 ⟨_, mem_map_of_mem m, y⟩)
  have sub : ∀ x, x ∈ (v.seen 1).words → Der (· ∈ (v.seen 0).words) x := fun x m => .base ((mem_append.1 m).elim (mem_append_left _) fun m => by
    obtain ⟨_, s0, y⟩ := words_list.1 m; obtain ⟨d, s, rfl⟩ := mem_map.1 s0; exact vw (mem_of_mem_drop s) y)
  obtain ⟨r, r1, r2, r3, r4, _, _, r5⟩ := rr accts roles v _ (calm_disk (T.cls _ (Bool.and_eq_true_iff.1 j.1).2).1) (pull_ord u.ord _)
    fun x y c c' => ag x y ((der_of_known c).mono sub) ((der_of_known c').mono sub)
  have s : r.seen 0 = v.seen 0 := by
    rw [Play.seen, Play.seen, r4, drop_zero, drop_zero, r5 _ r.ord, r1]
    exact congrArg (fun l => Doc.cons _ (.list l)) (map_congr_left fun d m => wire_congr fun x c y c' => ag x y (.base (vw m (mem_wire.2 c))) (.base (vw m (mem_wire.2 c'))))
  have k := (j.act T r2 (named_of j.1 r4)).2
  obtain ⟨r', c⟩ := (sim accts roles).2 r (k.hon T)
  refine ⟨z', r, r', c, r2, s, ?_⟩
  rw [← r1] at o'
  have := up' a c o' (r3 ▸ w) (keeps D a (T.fol _ _ u i.1)) (keeps D c (T.fol _ _ r k.1)) i.2 k.2
    (fun _ t _ t' _ _ _ x y h => .base (.inr ⟨t, t', rfl, rfl, x, r3 ▸ y, cl_down (N := Idle (u.x.map prvE)) (fun _ _ ⟨_, _, e, _, h, _⟩ => e ▸ fun z => z h) h
      fun h => by have := h.1; omega⟩)) (s ▸ pr.mono fun _ _ _ _ h => .base (.inl h))
  rw [a.lt, c.lt]; exact ⟨o', this⟩
include sim rr D T in
/-- a play of the sorting form that is alike lifts, with its frame, to an alike play with parts -/
theorem lift (a : Pair u p) (i : In g mde A u) (j : In g mde A v) (w : Rows g roles u.x v.x) (e : OEq u.lt v.lt (u.seen 0) (v.seen 0)) :
    ∃ (r : KP P two R accts roles) (r' : SP P two R accts roles), Pair r r' ∧ r.act = v.act ∧ r.seen 0 = v.seen 0 ∧ OEq p.lt r'.lt (p.seen 0) (r'.seen 0) := by
  obtain ⟨_, b⟩ := (sim accts roles).2 v (j.hon T)
  obtain ⟨_, z, o⟩ := oeq_iff.1 e
  obtain ⟨z', r, r', c, x, y, o', k⟩ := lift' sim rr D T a i j w z o (oeq_pr e) fun x y m => ⟨a.no x (of_mem_zip m).1, b.no y (of_mem_zip m).2⟩
  exact ⟨r, r', c, x, y, oeq_of z' o' k⟩
include D T in
theorem frame_tr (a : Pair u p) (b : Pair v q) (i : In g mde A u) (j : In g mde A v) (x : v.x = u.x) (e : OEq p.lt q.lt (p.seen 0) (q.seen 0)) :
    u.seen 0 = v.seen 0 ↔ p.seen 0 = q.seen 0 := by
  have w : Rows g roles u.x v.x := fun _ _ _ s t => by rw [x] at t ⊢; cases s.symm.trans t; rfl
  rw [a.lt, b.lt] at e; obtain ⟨_, z, o⟩ := oeq_iff.1 e
  have pr : PR (C2 _) _ _ := (oeq_pr e).mono fun _ _ _ _ => .base
  have dn := down a b o w.sn pr
  have dg : ∀ {d d' : Doc Term}, d = d' → ∀ y ∈ d.words.zip d'.words, y.1 = y.2 := fun z _ m => by
    rw [← z] at m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := List.getElem?_zip_eq_some.1 m; exact Option.some.inj (this.1.symm.trans this.2)
  refine ⟨fun h => ?_, fun h => (dn.mono fun _ _ _ _ c => c2_eq (c.mono fun x y m => .base (dg h (x, y) m))).eq⟩
  generalize Z _ _ = S at z o pr dn
  have m : ∀ {x y}, C2 (fun x y => C2 S x y ∧ x = y) x y → C2 S x y ∧ x = y := fun c => ⟨c.mono fun _ _ => (·.1), c2_eq (c.mono fun _ _ h => .base h.2)⟩
  refine ((up' a b (S := fun x y => C2 S x y ∧ x = y) (fun _ _ _ _ c c' => o _ _ _ _ (m c).1 (m c').1) w (keeps D a (T.fol _ _ u i.1)) (keeps D b (T.fol _ _ v j.1)) i.2 j.2
    (fun k t _ t' _ ⟨_, _, _, s⟩ ⟨_, _, _, s'⟩ _ _ c => .base ⟨?_, ?_⟩) (pr_iff.2 ⟨(pr_iff.1 dn).1, fun y q => .base ⟨(pr_iff.1 dn).2 y q, dg h y q⟩⟩)).mono fun _ _ _ _ c => (m c).2).eq
  · have := ((seen_iff a b).2.1 pr).2 k _ _ (by have := (List.getElem?_eq_some_iff.1 s).1; simpa [a.len] using this) s s'
    obtain ⟨_, n1, n2⟩ := unwireL (f := id) (g := id) (l := [_]) (l' := [_]) (pr_cons.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 this).2).2).2).1).2
    cases perm_singleton.1 n2; exact pr_w.1 (pr_cons.1 (lr_cons.1 n1).1).1
  · have := (m c).2; simp only [Term.coin.injEq, and_true] at this ⊢; omega
include sim rr D dk T
theorem law (hv : P.vt = .empty) : LawAt (designPS P two R none) mde (cls g roles A) (leakP g) accts roles ∧ WholeAt (designPS P two R none) mde (cls g roles A) (leakP g) accts roles := by
  have hk := fun C x y (_ : A x = true) (_ : A y = true) (_ : x.length = y.length) (l : LeakEq (leakP g C x) (leakP g C y)) => (leak_inv dk l).1
  have L := T.law D hk
  have fin : ∀ {u v r : KP P two R accts roles} {p q}, Pair u p → Pair v q → In g mde A u → In g mde A v → LeakEq (leakP g roles u.x) (leakP g roles v.x) → r.act = v.act →
      OEq u.lt r.lt (u.seen 0) (r.seen 0) → ∃ (w : KP P two R accts roles) (w' : SP P two R accts roles), Pair w w' ∧ In g mde A w ∧ w.x = v.x ∧ w.seen 0 = r.seen 0 ∧ w'.act = q.act ∧
        w'.x = q.x ∧ OEq p.lt w'.lt (p.seen 0) (w'.seen 0) := fun a b i j l x e => by
    have sk := (oeq_pr e).mono (R' := fun _ _ => True) fun _ _ _ _ _ => trivial
    obtain ⟨y, k⟩ := j.act T x (nm_alike D T i.1 (seen_inp sk))
    obtain ⟨w, w', c, s1, s2, s3⟩ := lift sim rr D T a i k (y ▸ (leak_inv dk l).2) e
    obtain ⟨y', k'⟩ := j.act T (s1.trans x) (nm_alike D T i.1 (seen_inp (s2 ▸ sk)))
    exact ⟨w, w', c, k', y', s2, c.ev.2.1.trans ((s1.trans x).trans b.ev.2.1.symm), c.ev.1.trans (y'.trans b.ev.1.symm), s3⟩
  refine ⟨⟨fun p q h h' l0 => ?_, fun p q h h' l0 e => ?_⟩, fun p q h h' l0 n x x' => ?_⟩
  all_goals obtain ⟨u, a, i⟩ := get sim T h; obtain ⟨v, b, j⟩ := get sim T h'; have l := l0; rw [a.ev.1, b.ev.1] at l; have w := (leak_inv dk l).2
  · refine ⟨fun e => ?_, fun m0 m1 _ f0 f1 e => ?_⟩
    · obtain ⟨r, x1, _, _, x4⟩ := (L.1 _ _ u v i.1 j.1 l).1 (oeq_down a b w.sn e)
      obtain ⟨_, r', c, k, _, _, y1, y2, y3⟩ := fin a b i j l x1 x4
      exact ⟨r', y1, c.in.2 k, y2 ▸ l0, y3⟩
    · have nd : ∀ {u : KP P two R accts roles}, In g mde A u → noDisk u.x = true := fun i => calm_disk (T.cls _ (Bool.and_eq_true_iff.1 i.1).2).1
      exact Bool.eq_iff_iff.2 ⟨admit a b hv w.sn (nd i) (nd j) f0 f1 e, admit b a hv (fun k _ _ s t => (w.sn k _ _ t s).symm) (nd j) (nd i) f1 f0 (oeq_symm e)⟩
  · obtain ⟨f, f1, f2⟩ := L.2 _ _ u v i.1 j.1 l (oeq_down a b w.sn e)
    have : ∀ d, ∃ d', Fr mde (cls g roles A) (leakP g) p p d → Fr mde (cls g roles A) (leakP g) p q d' ∧ ∃ (r w : KP P two R accts roles) (r' w' : SP P two R accts roles),
        (Pair r r' ∧ In g mde A r ∧ r.x = u.x) ∧ (Pair w w' ∧ In g mde A w ∧ w.x = v.x) ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ Fr mde A (leakP g) u u (r.seen 0) ∧
        OEq p.lt r'.lt (p.seen 0) (r'.seen 0) ∧ OEq p.lt w'.lt (p.seen 0) (w'.seen 0) := fun d => by
      refine (Classical.em _).elim (fun ⟨r', x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
      obtain ⟨r, c, k⟩ := get sim T x2
      have ac := c.ev.2.1.symm.trans (x1.trans a.ev.2.1); rw [a.ev.1, c.ev.1] at x3
      have fr : Fr mde A (leakP g) u u (r.seen 0) := ⟨r, ac, k.1, x3, oeq_down a c (fun _ _ _ s t => by rw [(i.act T ac (good_fair k.1).2.2.1).1] at t; cases s.symm.trans t; rfl) x4, rfl⟩
      obtain ⟨s, y1, _, _, y4, y5⟩ := f1 _ fr
      obtain ⟨w, w', c', k', z0, z1, z2, z3, z4⟩ := fin a b i j l y1 y4
      exact ⟨_, fun _ => ⟨⟨w', z2, c'.in.2 k', by rw [z3], z4, rfl⟩, r, w, r', w', ⟨c, k, (i.act T ac (good_fair k.1).2.2.1).1⟩, ⟨c', k', z0⟩, x5, rfl, z1.trans y5, fr, x4, z4⟩⟩
    obtain ⟨F, k⟩ := Classical.axiomOfChoice this
    refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
    obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
    exact (frame_tr D T a1.1 b1.1 a1.2.1 b1.2.1 (b1.2.2.trans a1.2.2.symm) (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
      (((frame_tr D T a2.1 b2.1 a2.2.1 b2.2.1 (b2.2.2.trans a2.2.2.symm) (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
  · have nl : ∀ {u : KP P two R accts roles} {p}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun a i m h =>
      let ⟨y, s, e⟩ := mem_map.1 (a.inp ▸ mem_map_of_mem h :); e ▸ i y s
    have ln : ∀ {u : KP P two R accts roles} {p}, Pair u p → p.ms.length = u.ms.length := fun a => by simpa using congrArg length a.inp
    obtain ⟨r, x1, _, x3⟩ := T.whole D hk _ _ u v i.1 j.1 l ((ln a).symm.trans (n.trans (ln b))) (nl a x) (nl b x')
    obtain ⟨_, r', _, _, _, _, y⟩ := fin a b i j l x1 x3
    exact ⟨r', y⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion
/-- The mempool view, tower profile, honest runs (inPool: re-proofs, bumps, refusals, jobs, cuts, reorgs, exact twins; pend on or off), every coalition C:
    both privacy clauses, Count and whole runs under leakK plus the row of parts. Each part of a shown pack is also shown alone (rooted). -/
theorem pool_view {P : Par} {two : Bool} (d : Dials P two) (R : Nat) [Lives P two R] (mde : Mode) (adm : List Ev → Bool) (a C) : let g := dialOf P two R
    AllAt (UnseenMerges.PoolPartsShown.designPS P two R none) mde (fun x => (adm x && inPool g x) && Pool.rooted g C x) (Pool.leakP g) a C :=
  UnseenMerges.PoolPartsShown.HonestTransfer.law (UnseenMerges.PoolPartsShown.HonestTransfer.sim d.ok d.vt d.lag) (rerun_K d.ok d.vt d.lag R) (dial_ok d.ok d.vt R) ⟨rfl, rfl, fun _ => rfl⟩
    ((twins_Q R d.ok d.vt d.lag d.win mde).sub fun _ h => (Bool.and_eq_true_iff.1 h).2) d.vt
end LedgerRules.Sort
#print axioms LedgerRules.Sort.pool_view
