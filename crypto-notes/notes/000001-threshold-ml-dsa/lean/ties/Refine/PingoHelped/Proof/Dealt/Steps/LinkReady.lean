import Refine.PingoHelped.Proof.Dealt.Steps.LinkBase
import Refine.PingoHelped.Proof.Dealt.Points
/-! # The loops of Ready -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)

namespace Lk
theorem zero_k : IsK fp.Ext.ZERO 0 := by
  have z : IsFp fp.Fp.ZERO 0 := ⟨by simp [fp.Fp.ZERO, p], by simp [fpOf, fp.Fp.ZERO]⟩
  exact ⟨[0, 0, 0], by simp only [fp.Ext.ZERO]; exact .cons z (.cons z (.cons z .nil)), by simp [kAt, ofK]⟩
theorem zero_l : IsL gf.Big.ZERO 0 := by
  have e : nats (show Std.Array U64 5#usize from gf.Big.ZERO).val = [0, 0, 0, 0, 0] := by simp only [gf.Big.ZERO]; rfl
  unfold IsL
  rw [e]
  exact ⟨by simp, by simp [ofL, Nat.ofDigits]⟩
theorem pure_then {α δ : Type} (a : α) (f : α → P δ) (s : Bytes) : ((StateT.pure a : P α) >>= f) s = f a s := rfl
/-- A body is read to its end. -/
theorem body_rest {s h e f b y r} (x : (body s h e f b).run = some (.ok (y, r))) : r = [] := by
  simp only [body, run_bind, run_get, Option.bind_eq_bind, Option.bind_some] at x
  iterate 4
    obtain ⟨_ | _, -, x⟩ := Option.bind_eq_some_iff.1 x
    · cases x
    dsimp only at x
  rw [run_done] at x
  split_ifs at x with c
  swap
  · cases x
  simp only [Option.bind_some, run_orElse, run_need] at x
  generalize getBits _ _ = z at x
  cases z
  · cases x
  dsimp only [Option.elim] at x
  split_ifs at x <;> cases x
  exact c
theorem zip_fold {α β : Type} (l : List α) (g : β → α × ℕ → Dr β) (b : β) (i : ℕ) :
    (l.zipIdx.foldlM g b : Dr β) i = l.zipIdx.foldlM (fun (t : β × ℕ) z => g t.1 z t.2) (b, i) := by
  generalize l.zipIdx = l
  induction l generalizing b i with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons, List.foldlM_cons, dr_bind]; exact Option.bind_congr fun y _ => ih y.1 y.2

variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
  {r : dealt.session.Rooted} {x : Pool} {k : dealt.session.Linked} {tr message own}
  (h : StageIs S O live (.Linked r k) (.linked x tr message own))
include c h

/-- The messages of Link with their parts. -/
def Links (a : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) (m : List (Bytes × Bytes)) : Prop :=
  owned a.1.val = m.map (·.1) ∧ owned a.2.val = m.map (·.2) ∧ ∀ y ∈ m, 64 ≤ y.1.length ∧ y.1.length < 2 ^ 40

theorem read_links_reads {z s} (l : Left z s) : Reading (fun a m => Links a m ∧ m.length = 25) (dealt.session.read_links key ℓ r k z) z
    ((List.range 25).mapM fun q => if q = S.j then pure (message, []) else S.dealt (S.linkDeal x.pid q) S.linkedLength) s := by
  obtain ⟨⟨p1, -⟩, -, k2, k3, k4, -⟩ := h
  have t : key.group.val.d.row.t.val = 25 := t_val c
  have big := c.words.max
  unfold dealt.session.read_links dealt.session.read_links_loop
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← t]
  refine mapM_loop _ _ (fun ys s (y : pingo.wire.Reader × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    y.1.b = z.b ∧ Left y.1 s ∧ Links y.2 ys) _ _ _ s ⟨rfl, l, rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨r1, a, b⟩ ys s hi e hl ⟨h1, h2, h3, h4, h5⟩
    have la : a.val.length = i.val := by simpa [hl] using congrArg List.length h3
    have lb : b.val.length = i.val := by simpa [hl] using congrArg List.length h4
    have one : Reading (fun a y => bytes a.1.val = y.1 ∧ bytes a.2.val = y.2 ∧ 64 ≤ y.1.length ∧ y.1.length < 2 ^ 40)
        (dealt.session.read_link key ℓ r k i r1) r1
        (if i.val = S.j then pure (message, []) else S.dealt (S.linkDeal x.pid i.val) S.linkedLength) s := by
      unfold dealt.session.read_link
      refine Runs.step (spec_mono (party_spec c) fun me hme => ?_)
      by_cases q : i = me
      · rw [if_pos q, if_pos (q ▸ hme), vec_clone, bind_tc_ok]
        exact Runs.ok (y := Except.ok _) ⟨rfl, ⟨k2, rfl, k3, k4⟩, h2⟩
      rw [if_neg q, if_neg fun e => q (UScalar.eq_of_val_eq (e.trans hme.symm))]
      have n := names' c.words _ _ _ c.isKey.group c.layout
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      refine Runs.step (spec_mono (n.2.2.2.2.2.2.2.1 r.pid i i (by omega)).2.1 fun d hd => ?_)
      refine Runs.step (spec_mono n.2.2.1 fun len hlen => ?_)
      refine Runs.step (spec_mono (party_spec c) fun me' hme' => ?_)
      rw [← hlen, ← p1]
      refine Reading.mono (R' := fun a y => bytes a.1.val = y.1 ∧ bytes a.2.val = y.2 ∧ 64 ≤ y.1.length ∧ y.1.length < 2 ^ 40)
        (read_dealt_reads c hd h2 len me' hme') fun u v _ _ g => ⟨g.1, g.2.1, ?_⟩
      have := (sizes (twins_lt c)).2.2
      rw [g.2.2.1, hlen]; unfold Group.linkedLength; omega
    simp only [dealt.session.read_links_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := ExceptT.run _)]
    refine one.map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · obtain ⟨u1, u2⟩ := u
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o1, ho1⟩
      step as ⟨o2, ho2⟩
      refine ⟨_, rfl, b1.trans h1, b3, by rw [ho1, owned_snoc, List.map_append, ← h3, b2.1]; rfl,
        by rw [ho2, owned_snoc, List.map_append, ← h4, b2.2.1]; rfl, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with m | m
      exacts [h5 y m, List.mem_singleton.1 m ▸ b2.2.2]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, a, b⟩ ys s e hl ⟨h1, h2, h3⟩
    simp only [dealt.session.read_links_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl⟩, h2⟩

theorem link_point_runs (q : dealt.session.Pool) (hk : q.key.val = key) (hl : q.layout = ℓ) (i : Usize) (hi : i.val < 25) (m part : Slice U8)
    (hm : 64 ≤ m.length) {b y} (hb : IsLinkBody S.twins b y) {δ : Type} (s : Bytes) (f : K → P δ) {γ : Type}
    (g : core.result.Result fp.Ext Abort → Result γ) (Q : γ → Except Abort (δ × Bytes) → Prop)
    (ok : ∀ a v, IsK a v → Runs (g (.Ok a)) (f v s).run Q) (err : ∀ e, Runs (g (.Err e)) (some (.error e)) Q) :
    Runs (dealt.session.link_point q r k i m part b >>= g) ((do
      let μ ← if i.val = S.j then pure own else (·.1) <$> S.pointsIn O (S.linkDeal x.pid i.val) ((bytes m.val).take 64) (bytes part.val)
      let v ← ends (linkPoint (S.linkOf x tr i.val ((bytes m.val).take 64)) S.twins y μ (x.pooled[i.val]!.take 128) (x.pooled[i.val]!.drop 128))
      f v : P δ) s).run Q := by
  obtain ⟨⟨p1, -, p3, p4, p5, p6, p7, p8, -⟩, k1, -, -, -, k5, k6⟩ := h
  have lc : r.common.val.length = 25 := by rw [← p4, ← p3]; simp
  have lp : r.pooled.val.length = 25 := p6.length_eq.trans p7
  have kap := KAPPA_val
  unfold dealt.session.link_point
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, hk, hl, bind_assoc]
  refine Runs.step (spec_mono (digest_at_spec m 0#usize (by simpa using hm)) fun root hroot => ?_)
  have hroot : bytes root.val = (bytes m.val).take 64 := hroot
  refine Runs.step ?_; step as ⟨v, hv⟩
  have g : x.common[i.val]! = bytes v.val := by rw [← p3, owned_get _ _ (by omega), hv]
  have lv : v.val.length = S.rootedLength := by
    rw [← p5 _ (by rw [← p3]; exact List.mem_map_of_mem (List.getElem_mem (l := r.common.val) (n := i.val) (by omega))), hv]
    exact (bytes_length _).symm
  refine Runs.step (spec_mono (pooled_bytes_spec c v.deref (by simpa using lv)) fun sent ⟨hs1, hs2⟩ => ?_)
  have a := get₂ p6 i.val (by omega)
  have la : x.pooled[i.val]!.length = 288 + S.twins := p8 _ (by rw [getElem!_pos x.pooled _ (by omega)]; exact List.getElem_mem _)
  have la' := are_length a
  refine Runs.step ?_; step as ⟨v1, hv1⟩
  refine Runs.step ?_; step as ⟨ka, hka, _⟩
  refine Runs.step ?_; step as ⟨v2, hv2⟩
  refine Runs.step ?_; step as ⟨bits, hbits, _⟩
  have a1 : AreFp ka.val (x.pooled[i.val]!.take 128) := by rw [hka, kap, hv1]; simpa [List.slice] using are_take a 128
  have a2 : AreFp bits.val (x.pooled[i.val]!.drop 128) := by rw [hbits, kap, hv2]; exact are_drop a 128
  have pt (μ : Slice fp.Fp) (u) (hu : AreFp μ.val u) (lu : u.length = sharings S.twins) :=
    (points c.words μ ka bits u _ _ hu a1 a2 (by rw [List.length_take]; omega)).2 (S.linkOf x tr i.val ((bytes m.val).take 64)) S.twins ⟨k.tr, i, root, sent⟩ b y
      (twins_lt c) ⟨k1, rfl, hroot, by rw [hs1, deref_val, ← g]; rfl, by scalar_tac⟩ hb lu (by rw [List.length_drop]; omega)
  refine Runs.step (spec_mono (party_spec c) fun me hme => ?_)
  by_cases e : i = me
  · rw [if_pos e, if_pos (e ▸ hme), pure_then]
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, bind_assoc, run_bind, run_ends, Option.map_eq_bind,
      Option.bind_eq_bind, Option.bind_assoc, Function.comp_def, Option.bind_some]
    exact Runs.bind (pt _ _ ((deref_val k.points.val).symm ▸ k5) k6) fun a v _ hv => ok a v hv
  have ne : i.val ≠ S.j := fun e' => e (UScalar.eq_of_val_eq (e'.trans hme.symm))
  rw [if_neg e, if_neg ne]
  simp only [bind_assoc]
  refine Runs.step (spec_mono ((names' c.words _ _ _ c.isKey.group c.layout).2.2.2.2.2.2.2.1 r.pid i i hi).2.1 fun d hd => ?_)
  rw [p1] at hd
  rw [run_bind, run_map, ← hroot, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (points_runs c hd rfl ne root part s) ?_
  rintro (a | a) (w | ⟨w, s'⟩) - hw <;> first | exact hw.elim | skip
  · obtain ⟨w1, rfl, w2, -⟩ := hw
    simp only [branch_ok, bind_tc_ok, bind_assoc, run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc, Function.comp_def,
      Option.bind_some, hroot]
    exact Runs.bind (pt _ _ (by simpa using w1.1) w2) fun a v _ hv => ok a v hv
  · obtain rfl : a = w := hw
    simp only [branch_err, bind_tc_ok, residual_err]
    exact err a

/-- The loop over the links: it reads each body, draws its weight and adds its point. -/
theorem weigh_runs (q : dealt.session.Pool) (hk : q.key.val = key) (hl : q.layout = ℓ) {a} {m : List (Bytes × Bytes)} (ha : Links a m) (lm : m.length = 25) {w f}
    (hw : Gives w f 64) (n : Usize) (s : Bytes) :
    Runs (dealt.session.weigh_links q r k (a.1.deref, a.2.deref) w fp.Ext.ZERO (alloc.vec.Vec.with_capacity _ n))
      (m.zipIdx.foldlM (fun (y : K × List Body × ℕ) (r : (Bytes × Bytes) × ℕ) => do
        let body ← within (r.1.1.drop 64) (linkBody S.twins)
        let w ← ends (drawK f y.2.2)
        let μ ← if r.2 = S.j then pure own else (fun d : Drafts => d.1) <$> S.pointsIn O (S.linkDeal x.pid r.2) (r.1.1.take 64) r.1.2
        let v ← ends (linkPoint (S.linkOf x tr r.2 (r.1.1.take 64)) S.twins body μ (x.pooled[r.2]!.take 128) (x.pooled[r.2]!.drop 128))
        pure (y.1 + w.1 * v, y.2.1 ++ [body], w.2)) (0, [], 64) s).run fun z y => match z.1, y with
      | .Ok _, .ok y => y.2 = s ∧ Gives z.2.1 f y.1.2.2 ∧ IsK z.2.2.1 y.1.1 ∧ List.Forall₂ (IsLinkBody S.twins) z.2.2.2.val y.1.2.1 ∧ y.1.2.1.length = 25
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  obtain ⟨a1, a2, a3⟩ := ha
  have l1 : a.1.val.length = 25 := by simpa [lm] using congrArg List.length a1
  have l2 : a.2.val.length = 25 := by simpa [lm] using congrArg List.length a2
  have big := c.words.max
  have el := elements c.words
  unfold dealt.session.weigh_links dealt.session.weigh_links_loop
  simp only [uncurry_apply_pair]
  refine Runs.list_loop m _ _ (fun i (z : mldsa.keccak.Stream × fp.Ext × alloc.vec.Vec link.Body) (y : K × List Body × ℕ) =>
    Gives z.1 f y.2.2 ∧ IsK z.2.1 y.1 ∧ List.Forall₂ (IsLinkBody S.twins) z.2.2.val y.2.1 ∧ y.2.1.length = i) _ _ (by simp [l1, lm]) _ _ s
    ⟨hw, zero_k, .nil, rfl⟩ ?_ ?_
  · rintro i it it' ⟨w, v, bs⟩ ⟨y1, y2, y3⟩ hi e ⟨g1, g2, g3, g4⟩
    have lb : bs.val.length = i.val := g3.length_eq.trans g4
    have e1 : bytes (a.1.val[i.val]).val = m[i.val].1 := by simpa [owned] using List.getElem_of_eq a1 (i := i.val) (by simp; omega)
    have e2 : bytes (a.2.val[i.val]).val = m[i.val].2 := by simpa [owned] using List.getElem_of_eq a2 (i := i.val) (by simp; omega)
    have b64 : 64 ≤ (a.1.val[i.val]).val.length := by rw [← bytes_length, e1]; exact (a3 _ (List.getElem_mem _)).1
    simp only [dealt.session.weigh_links_loop.body, e, bind_tc_ok, uncurry_apply_pair, hl]
    refine Runs.step (spec_mono (twins_spec c) fun tw htw => ?_)
    have dl1 : a.1.deref.length = 25 := by simpa using l1
    have dl2 : a.2.deref.length = 25 := by simpa using l2
    refine Runs.step ?_; step as ⟨u, hu⟩
    have hu : u = a.1.val[i.val] := by simpa using hu
    refine Runs.step ?_; step as ⟨s1, hs1, _⟩
    have rd := (bodies c.words s1).2 tw (htw ▸ twins_lt c)
    rw [htw, hs1, bytes_drop, hu, e1] at rd
    rw [run_bind, run_within, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc, ← Option.bind_fun_some (Option.bind _ _), Option.bind_assoc]
    refine Runs.bind rd ?_
    rintro (b | b) (y | ⟨y, rest⟩) hy hb <;> first | exact hb.elim | skip
    swap
    · obtain rfl : b = y := hb
      simp only [branch_err, bind_tc_ok, residual_err]
      exact Runs.ok (y := Except.error _) ⟨_, rfl, rfl⟩
    obtain rfl := body_rest hy
    simp only [branch_ok, bind_tc_ok, Function.comp_def, Option.bind_some, if_true, run_bind (ends (drawK _ _)), run_ends, Option.map_eq_bind,
      Option.bind_eq_bind, Option.bind_assoc, Option.bind_fun_some]
    refine Runs.bind (el.2.2.2.2 w f y3 g1) ?_
    rintro ⟨ex, w1⟩ ⟨wt, j⟩ - ⟨d1, d2⟩
    simp only [uncurry_apply_pair]
    refine Runs.step ?_; step as ⟨u1, hu1⟩
    refine Runs.step ?_; step as ⟨u2, hu2⟩
    have hu1 : u1 = a.1.val[i.val] := by simpa using hu1
    have hu2 : u2 = a.2.val[i.val] := by simpa using hu2
    have := fun g Q => link_point_runs c h q hk hl i (by omega) u1.deref u2.deref (by simpa [hu1] using b64) hb s
      (fun v => pure (y1 + wt * v, y2 ++ [y], j)) (γ := ControlFlow (Span × mldsa.keccak.Stream × fp.Ext × alloc.vec.Vec link.Body)
        (core.result.Result Unit Abort × mldsa.keccak.Stream × fp.Ext × alloc.vec.Vec link.Body)) g Q
    rw [deref_val, deref_val, hu1, hu2, e1, e2, ← hu1, ← hu2] at this
    refine this _ _ (fun p v hv => Runs.some ?_) fun e => ?_
    · simp only [branch_ok, bind_tc_ok]
      step with (el.1 ex p wt v d1 hv).2.2.1 as ⟨e1, he1⟩
      step with (el.1 _ e1 y1 _ g2 he1).1 as ⟨e2, he2⟩
      step as ⟨bs', hbs⟩
      exact ⟨_, rfl, d2, he2, hbs ▸ List.rel_append g3 (.cons hb .nil), by simp [← g4]⟩
    · simp only [branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨_, rfl, rfl⟩
  · rintro it it' ⟨w, v, bs⟩ y e ⟨g1, g2, g3, g4⟩
    simp only [dealt.session.weigh_links_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, g1, g2, g3, g4.trans lm⟩

set_option maxRecDepth 20000 in
/-- The loop over the bodies, for the pool value in L. -/
theorem small_runs {w f j} (hw : Gives w f j) (bs : alloc.vec.Vec link.Body) {ys} (hb : List.Forall₂ (IsLinkBody S.twins) bs.val ys) (ly : ys.length = 25)
    (a : Usize) (ha : a.val = S.first) (v : zeroize.Zeroizing (fp.Ext × gf.Big)) (hv : IsL v.val.2 0) :
    Runs (dealt.session.Pool.ready_loop0 ⟨0#usize, bs.len⟩ r k.tr w v bs a) ((ys.zipIdx.foldlM (fun a r => do
      pure (a + (← linkSmall tr r.2 S.twins r.1 (x.passed.points[r.2]!.drop S.first) f))) 0 : Dr L) j) fun z y =>
      z.1 = r ∧ z.2.val.1 = v.val.1 ∧ IsL z.2.val.2 y.1 := by
  obtain ⟨⟨-, ⟨-, -, -, q4, -, -, -, q8, q9⟩, -⟩, k1, -⟩ := h
  have lb : bs.val.length = 25 := hb.length_eq.trans ly
  have lp : r.passed.points.val.length = 25 := by simpa [q8] using congrArg List.length q4
  rw [zip_fold]
  unfold dealt.session.Pool.ready_loop0
  refine Runs.zip_loop ys _ _ (fun _ (z : mldsa.keccak.Stream × zeroize.Zeroizing (fp.Ext × gf.Big)) (y : L × ℕ) =>
    Gives z.1 f y.2 ∧ z.2.val.1 = v.val.1 ∧ IsL z.2.val.2 y.1) _ _ (by simp [lb, ly]) _ _ ⟨hw, rfl, hv⟩ ?_ ?_
  · rintro i it it' ⟨w, ⟨ex, bg⟩⟩ ⟨y1, y2⟩ hi e ⟨g1, g2, g3⟩
    have e1 : nats (r.passed.points.val[i.val]).val = x.passed.points[i.val]! := by
      rw [getElem!_pos x.passed.points _ (by omega)]; simp only [← q4, List.getElem_map]
    have l1 : (r.passed.points.val[i.val]).val.length = S.first + (S.twins + 160) := by
      rw [← nats_length, e1, q9 _ (by rw [getElem!_pos x.passed.points _ (by omega)]; exact List.getElem_mem _)]
      unfold Signer.first Group.twins; ring
    simp only [dealt.session.Pool.ready_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine Runs.step ?_; step as ⟨u, hu⟩
    refine Runs.step ?_; step as ⟨s1, hs1, ls1⟩
    refine Runs.step ?_; step as ⟨b, hb'⟩
    have := (smallPoints c.words w f y2 s1 s1 g1).2 S.twins k.tr i b ys[i.val] (twins_lt c) (by rw [hb']; exact hb.get (by omega) hi) (by scalar_tac)
    rw [k1, show nats s1.val = x.passed.points[i.val]!.drop S.first by rw [hs1, ha, ← e1, hu, nats, nats, List.map_drop]] at this
    rw [dr_bind]
    refine Runs.bind this ?_
    rintro ⟨b2, w1⟩ ⟨z1, z2⟩ - ⟨d1, d2⟩
    refine Runs.some ?_
    simp only [uncurry_apply_pair]
    step with (((binary c.words).2.2.1 bg b2 y1 z1 g3 d1).1) as ⟨b3, hb3⟩
    exact ⟨_, rfl, d2, g2, hb3⟩
  · rintro it it' ⟨w, z⟩ y e ⟨-, g2, g3⟩
    simp only [dealt.session.Pool.ready_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, g2, g3⟩

end Lk

end Refine.PingoHelped.Dealt
