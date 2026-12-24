import Model.AB.TrA
import Model.AB.CorruptionA
/-! An adaptive corruption. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex hk hidK hidB liveOf)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
namespace Fl
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} {pl : List (Nat × Id)} {ps : List Party}
  {C D : Nat → List Id} {sh : Nat → Id → Sec} {got : Got}

/-- What the corruptions on the sharings leave. -/
structure After (c : Cx) (σ : SE) (z : c.Z) (pl : List (Nat × Id)) (C D : Nat → List Id) (sh : Nat → Id → Sec) (got : Got) : Prop where
  eq : ∀ m, (∃ n, σ.ix n = some m) → C m = D m ∧ (C m).Nodup
  mem : ∀ m x, x ∈ C m ↔ x ∈ σ.C m ∨ ∃ y ∈ pl, Asked σ y m x
  val : ∀ m x, if ∃ y ∈ pl, Asked σ y m x then sh m x = tru c.k z m x ∧ got m x = ans c.k z m x else sh m x = σ.sh m x ∧ got m x = σ.got m x
theorem moved {X T l} {n : Nat} {r : VS} (e : l[n]? = some r) : ∃ b, (moves X T pl l).2[n]? = some (b, r.2) ∧ b.R = more pl n r.1.R ∧
    b.cs = r.1.cs ∧ b.md = r.1.md := by
  have g := moves_get (X := X) T pl l
  have a := List.getElem?_eq_getElem (l := (moves X T pl l).2) (i := n) (g.1 ▸ (List.getElem?_eq_some_iff.1 e).1)
  obtain ⟨r', b, c1, c2, c3, c4, -⟩ := g.2 n _ a
  cases e.symm.trans b
  exact ⟨_, by rw [a, ← c1], c2, c3, c4⟩
theorem moved_none {X T} {l : List VS} {n : Nat} (e : l[n]? = none) : (moves X T pl l).2[n]? = none := by
  rw [List.getElem?_eq_none_iff] at e ⊢; rw [(moves_get T pl l).1]; exact e
theorem moved_count {X T} (l : List VS) : (moves X T pl l).2.countP (·.1.cs.isSome) = l.countP (·.1.cs.isSome) := by
  have : (moves X T pl l).2.map (·.1.cs) = l.map (·.1.cs) := List.ext_getElem? fun n => by
    rw [List.getElem?_map, List.getElem?_map]
    cases e : l[n]? with
    | none => rw [moved_none e]
    | some r => obtain ⟨b, a, -, q, -⟩ := moved (X := X) (T := T) (pl := pl) e; rw [a]; exact congrArg some q
  have w := congrArg (List.countP Option.isSome) this
  rwa [List.countP_map, List.countP_map] at w
theorem more_t {n : Nat} {R : Par} {i : Id} : (more pl n R).C i = true ↔ R.C i = true ∨ (n, i) ∈ pl := by simp [more]
variable (A : At c h s σ z τ)
include A
theorem shr {n m} {r : VS} (ix : σ.ix n = some m) (e : s.runs[n]? = some r) : Shr c.k σ z m r := by
  obtain ⟨-, ⟨r', e', sh⟩, -⟩ := A.r.ix n m ix
  cases e.symm.trans e'; exact sh
theorem asked_iff {n m} {r : VS} (ix : σ.ix n = some m) (e : s.runs[n]? = some r) {y x} : Asked σ y m x ↔ x.val < 128 ∧ y = (n, upS r.1.R x) := by
  obtain ⟨w, e'⟩ := fst_get A.r.blind.1 e
  refine ⟨fun ⟨a, r', b, d, f⟩ => ?_, fun ⟨a, b⟩ => b ▸ ⟨ix, _, e', (down_up r.1.R a).1, (down_up r.1.R a).2⟩⟩
  have q := (A.r.ix n m ix).2.2 _ a
  rw [q] at b; cases e'.symm.trans b
  subst f
  exact ⟨(up_down d).1, Prod.ext q (up_down d).2.symm⟩
theorem side_iff {n m} {r : VS} (ix : σ.ix n = some m) (e : s.runs[n]? = some r) {x} :
    (x ∈ σ.C m ∨ ∃ y ∈ pl, Asked σ y m x) ↔ x.val < 128 ∧ (more pl n r.1.R).C (upS r.1.R x) = true := by
  rw [(shr A ix e).C.2.2, more_t, and_or_left]
  exact or_congr_right ⟨fun ⟨_, a, b⟩ => let q := (asked_iff A ix e).1 b; ⟨q.1, q.2 ▸ a⟩, fun q => ⟨_, q.2, (asked_iff A ix e).2 ⟨q.1, rfl⟩⟩⟩
theorem After.at (F : After c σ z pl C D sh got) {n m} {r : VS} (ix : σ.ix n = some m) (e : s.runs[n]? = some r) {x : Id} (l : x.val < 128)
    (p : (n, upS r.1.R x) ∈ pl) : sh m x = tru c.k z m x ∧ got m x = ans c.k z m x := by
  have := F.val m x
  rwa [if_pos ⟨_, p, (asked_iff A ix e).2 ⟨l, rfl⟩⟩] at this
variable (L : LegalCorruption c.cap (flat h) (sizesOf h) pl ps)
include L
theorem can {n i} {r : VS} (p : (n, i) ∈ pl) (e : s.runs[n]? = some r) : r.1.R.C i = false ∧ (more pl n r.1.R).Ok := by
  obtain ⟨R, _, a, -, b, -, d⟩ := L.can _ p
  cases (A.par e).symm.trans a; exact ⟨b, d⟩
theorem after : ∃ C sh got D, (∀ G, exF c.E c.k c.cap.blk (SE.asks pl σ) z τ G = G (on σ C sh got) (onZ z D) τ) ∧ After c σ z pl C D sh got := by
  obtain ⟨C, sh, got, D, a, b, d, e⟩ := run_asks (E := c.E) (k := c.k) (n := c.cap.blk) (τ := τ) σ z
    (fun b q => (A.r.rd b).2 (A.r.len.2.1 ▸ q)) (fun m => ∃ n, σ.ix n = some m) pl σ.C σ.sh σ.got z.1.C
    (fun m ⟨n, ix⟩ => let ⟨_, ⟨_, _, q⟩, _⟩ := A.r.ix n m ix; ⟨q.C.1, q.C.2.1⟩) (fun x hx m y a => by
      obtain ⟨-, ⟨r, e, q⟩, -⟩ := A.r.ix _ m a.1
      obtain ⟨l, w⟩ := (asked_iff A a.1 e).1 a
      have k := can A L (w ▸ hx) e
      obtain ⟨F, f1, f2⟩ := q.fam
      refine ⟨⟨_, a.1⟩, l, fun v => ?_, F, f1, fun u nu hu => f2 ▸ side_len k.2 nu fun d hd => (side_iff A a.1 e).1 (hu d hd)⟩
      rw [((q.C.2.2 y).1 v).2] at k; cases k.1)
    (L.nodup.imp fun {x y} ne m u a b => by
      obtain ⟨-, ⟨r, e, -⟩, -⟩ := A.r.ix _ m a.1
      exact ne (((asked_iff A a.1 e).1 a).2.trans ((asked_iff A a.1 e).1 b).2.symm))
  exact ⟨C, sh, got, D, a, b, d, e⟩
variable (F : After c σ z pl C D sh got)
include F
/-- The place is also corrupted on the sharing from which the run loads. -/
theorem parent {n i} {r : VS} (p : (n, i) ∈ pl) (hn : n ∈ σ.lin) (e : s.runs[n]? = some r) (nk : r.1.R.kind ≠ .keygen) (l : i.val < 128) :
    sh (σ.par n).1 i = tru c.k z (σ.par n).1 i ∧ got (σ.par n).1 i = ans c.k z (σ.par n).1 i := by
  obtain ⟨m, rm, k', x, a, ix, em, -, fo, -⟩ := A.loads hn e nk
  have f1 : r.1.R.C i = rm.1.R.C (upS rm.1.R i) := fo.2.2.2 i l
  have f2 : (more pl n r.1.R).C i = (more pl m rm.1.R).C (upS rm.1.R i) := (L.follows n m _ _ _ _ a (A.par e) (A.par em)).2.2.2 i l
  refine F.at A ix em l ((more_t.1 (f2 ▸ more_t.2 (.inr p))).resolve_left fun v => ?_)
  rw [← f1, (can A L p e).1] at v; cases v
theorem same : (moves c.X (on σ C sh got).seen pl σ.c.runs).1 = (moves c.X trueT pl s.runs).1 ∧
    (moves c.X (on σ C sh got).seen pl σ.c.runs).2.map (·.1) = (moves c.X trueT pl s.runs).2.map (·.1) := by
  refine moves_eq pl _ _ A.r.blind.1 fun ⟨n, i⟩ p r r' e e' b k1 k2 k3 => ?_
  dsimp only at e e' ⊢
  unfold SE.seen
  by_cases hn : n ∈ σ.lin
  case neg => rw [if_pos (show n ∉ (on σ C sh got).lin from hn)]; cases e'.symm.trans ((A.r.off n hn).1.trans e); rfl
  rw [if_neg (not_not_intro (show n ∈ (on σ C sh got).lin from hn))]
  refine corruption_congr fun mv lo => ?_
  obtain ⟨-, h2, h3⟩ := A.r.has n hn r e
  unfold LR.Moves at mv
  simp only [trueT, tgt, on, SE.disk, k1, k2, k3] at mv lo ⊢
  cases q : r.1.R.kind with
  | keygen =>
    simp only [q, reduceCtorEq, if_false, false_or, false_and, false_imp_iff, and_true] at mv lo h2 ⊢
    obtain ⟨m, ix⟩ := Option.isSome_iff_exists.1 (h2 mv)
    have w := shr A ix e
    have u : upS r.1.R i = i := if_neg (by rw [q]; decide)
    obtain rfl : m = 0 := byContradiction fun v => by have := w.kind; rw [q, kindOf, if_neg v] at this; cases this
    rw [(F.at A ix e lo (u.symm ▸ p)).1, ← w.O i lo, u]
  | batch =>
    simp only [q, reduceCtorEq, if_false, if_true, false_or, false_and, true_imp_iff] at mv lo h2 ⊢
    obtain ⟨a, bk⟩ := Option.isSome_iff_exists.1 (h2 mv)
    obtain ⟨-, ⟨r1, c0, B, V, e1, w⟩, -⟩ := A.r.blk n a bk
    cases e.symm.trans e1
    obtain ⟨V0, v1, v2⟩ := w.rd
    rw [(parent A L F p hn e (by rw [q]; decide) lo).2, bk, ← (w.out i lo).2, v2, ← w.dim.2.2.1]
    simp only [ans, Option.getD_some, w.bat, v1, if_true, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, Option.map_some,
      Nat.zero_add, and_self]
  | reshare =>
    simp only [q, reduceCtorEq, if_false, if_true, true_and, false_imp_iff, and_true] at mv h2 ⊢
    split
    · next lo =>
      obtain ⟨x, -, -, w⟩ := h3 mv.1
      rw [(parent A L F p hn e (by rw [q]; decide) lo).1, w i lo]; rfl
    · next lo =>
      obtain ⟨m, ix⟩ := Option.isSome_iff_exists.1 (h2 (mv.2.resolve_left lo))
      have u := up_down (R := r.1.R) (i := i) (iff_of_true q (by omega))
      rw [show down r.1.R i = i - 128 from if_pos q] at u
      rw [ix, Option.getD_some, (F.at A ix e u.1 (u.2.symm ▸ p)).1, ← (shr A ix e).O _ u.1, u.2]
theorem disks {p} (hp : p ∈ ps) : (match σ.own p with | some o => (on σ C sh got).disk o.1 o.2 | none => σ.c.v.disk p) = s.v.disk p := by
  split
  · next o e =>
    obtain ⟨m, j, k', d, st, mem⟩ := L.disks p hp
    obtain ⟨m', i, k2, st', ix, q⟩ := (A.r.own p o).1 e
    obtain ⟨rfl, rfl, -, -⟩ := A.hs.sto1 _ _ _ _ _ _ _ _ _ st st'
    obtain ⟨-, ⟨r, er, -⟩, -⟩ := A.r.ix _ _ ix
    obtain ⟨a1, a2, a3, a4⟩ := A.disk er ix st'
    have w : o.2 = down r.1.R j := by
      rw [q, down]; split
      · rw [if_neg fun v => by have := a2.1 v; omega]
      · rw [if_pos (a2.2 (by omega))]
    rw [a4, ← (F.at A ix er a1 (a3.symm ▸ mem)).1, ← w]; rfl
  · next e => exact A.r.disk p e
theorem linkR : LinkR c.E c.k c.j (remark pl (flat h)) { s with runs := (moves c.X trueT pl s.runs).2 }
    { on σ C sh got with c := { σ.c with runs := (moves c.X (on σ C sh got).seen pl σ.c.runs).2 } } (onZ z D) := by
  have sm := (same A L F).2
  have R := A.r
  refine ⟨⟨sm, R.blind.2⟩, fun n hn => ⟨?_, (R.off n hn).2⟩, R.disk, fun n => by simp only [remark_firsts, remark_root]; exact R.lin n,
    fun p o => by simp only [remark_stored]; exact R.own p o, fun n hn m k' d q => R.par n hn m k' d (remark_parent.1 q), fun n m ix => ?_,
    fun n b bk => ?_, fun n hn r' e' => ?_, fun n m r' i p k' d ix e' st => ?_, R.sd,
    ⟨R.len.1, R.len.2.1, by dsimp only; rw [moved_count]; exact R.len.2.2.1, R.len.2.2.2⟩, R.rd, by rw [remark_blocks]; exact R.bsum⟩
  · have o := (R.off n hn).1
    dsimp only
    cases e : s.runs[n]? with
    | none => rw [moved_none e, moved_none (o.trans e)]
    | some r =>
      obtain ⟨b, a, -⟩ := moved (X := c.X) (T := trueT) (pl := pl) e
      obtain ⟨b', a', -⟩ := moved (X := c.X) (T := (on σ C sh got).seen) (pl := pl) (o.trans e)
      obtain ⟨y, w⟩ := fst_get sm a
      rw [a, a']; cases a'.symm.trans w; rfl
  · obtain ⟨a1, ⟨r, e, w⟩, a2⟩ := R.ix n m ix
    obtain ⟨b, a, b1, b2, -⟩ := moved (X := c.X) (T := trueT) (pl := pl) e
    refine ⟨a1, ⟨_, a, by rw [b1]; exact w.kind, b2 ▸ w.cs, by rw [b1]; exact w.fam, by rw [b1]; exact w.O,
      ⟨(F.eq m ⟨n, ix⟩).1, (F.eq m ⟨n, ix⟩).2, fun x => by rw [b1]; exact (F.mem m x).trans (side_iff A ix e)⟩, fun x hx => ?_,
      by rw [b1]; exact w.key⟩, a2⟩
    have v := F.val m x
    split at v
    · exact v.1
    · next u => exact v.1.trans (w.sh x (((F.mem m x).1 hx).resolve_right u))
  · obtain ⟨a1, ⟨r, c0, B, V, e, w⟩, a2⟩ := R.blk n b bk
    obtain ⟨y, a, b1, b2, -⟩ := moved (X := c.X) (T := trueT) (pl := pl) e
    refine ⟨a1, ⟨_, c0, B, V, a, by rw [b1]; exact w.kind, b2.trans w.cs, w.bat, w.rd,
      by rw [b1]; exact ⟨w.dim.1, w.dim.2.1, w.dim.2.2.1, fun i hi => w.dim.2.2.2 i (hon_more hi)⟩, ?_,
      by unfold outV; rw [b1]; exact w.out, by rw [b1]; exact w.fit⟩, a2⟩
    rw [b1]
    refine ⟨w.pub.1, w.pub.2.1, w.pub.2.2.1.trans ?_, w.pub.2.2.2⟩
    unfold liveOf; rw [show (more pl n r.1.R).cand = r.1.R.cand from wc_cand]
  · obtain ⟨r, e, c1, c2, c3, c4, -⟩ := (moves_get trueT pl s.runs).2 n r' e'
    rw [c1, c2, c3, c4]; exact R.has n hn r e
  · obtain ⟨r, e, -, c2, -⟩ := (moves_get trueT pl s.runs).2 n r' e'
    rw [c2]; exact R.key n m r i p k' d ix e (remark_stored.1 st)
end Fl

theorem step_corruption (c : Cx) : StepCorruption c := fun h s σ z τ pl ps A L => by
  obtain ⟨C, sh, got, D, a, F⟩ := Fl.after A L
  exact ⟨_, _, a, (Fl.same A L F).1, fun p hp => Fl.disks A L F hp, fun _ => ⟨(Fl.linkR A L F :),
    A.f.frame (PB.Rf.Ext.refl τ) (fun _ _ _ _ => remark_formed) (remark_gen L.gen).1 (fun x _ m => .inl ((mem_remark (q := .hash x) nofun).1 m))
      ⟨rfl, rfl, rfl, .inr rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ A.f.kr ⟨fun _ m => m, fun _ m => .inl m⟩ ⟨fun _ _ m => m, fun _ _ m => .inl m⟩⟩⟩

end E2E.AB
