import Refine.PingoHelped.Proof.Dealt.Steps.AnswerTests
import Refine.PingoHelped.Proof.Dealt.Small
/-! # Answer on dealt masks: reading the proofs and adding them up -/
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
open AdjoinRoot (of)
open dealt.session.block
namespace An
open Refine.Pingo.An hiding input_length

/-- A loop on the places of a list whose turns read nothing and may refuse. -/
theorem fold_loop {σ τ α γ : Type} [Inhabited α] (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (l : List α) (g : τ → α × ℕ → P τ) (s : Bytes)
    (R : ℕ → σ → τ → Prop) (post : γ → Except Abort (τ × Bytes) → Prop) (n : Usize) (hn : n.val = l.length) (x : σ) (t : τ) (h0 : R 0 x t)
    (hs : ∀ (k : Usize) it it' x t, k.val < n.val → nextOf it = ok (some k, it') → R k.val x t →
      Runs (body (it, x)) (g t (l[k.val]!, k.val) s).run fun r q => match q with
        | .ok v => v.2 = s ∧ ∃ x', r = .cont (it', x') ∧ R (k.val + 1) x' v.1
        | .error e => ∃ y, r = .done y ∧ post y (.error e))
    (hd : ∀ it it' x t, nextOf it = ok (none, it') → R n.val x t → body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y (.ok (t, s)) ⦄) :
    Runs (loop body (⟨0#usize, n⟩, x)) (l.zipIdx.foldlM g t s).run post := by
  have key : ∀ m (it : Span) x t, it.end = n → it.start.val + m = n.val → R it.start.val x t →
      Runs (loop body (it, x)) (((l.drop it.start.val).zipIdx it.start.val).foldlM g t s).run post := by
    intro m
    induction m with
    | zero =>
      intro it x t h1 h3 h5
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn, List.drop_of_length_le (by omega)]
      refine Runs.step (spec_mono (hd it it' x t e (by rwa [show it.start.val = n.val by omega] at h5)) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Runs.ok (y := Except.ok (t, s)) h
    | succ m ih =>
      intro it x t h1 h3 h5
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Glaze.loop_turn, List.drop_eq_getElem_cons (by omega), List.zipIdx_cons, List.foldlM_cons, run_bind, ← getElem!_pos l _ (by omega)]
      refine Runs.bind (hs _ it it' x t (by omega) e h5) ?_
      rintro _ (e | ⟨v, s'⟩) - h
      · obtain ⟨y, rfl, h⟩ := h
        exact Runs.ok h
      · obtain ⟨rfl, x', rfl, h⟩ := h
        have := ih it' x' v (e2.trans h1) (by omega) (e1 ▸ h)
        rwa [e1] at this
  exact key n.val ⟨0#usize, n⟩ x t rfl (by simp) h0

/-- One turn of the sum. -/
def turn (S : Signer) (O : Outside) (x : Pool) (tr : Bytes) (b : ℕ) (y : Proved) (k : ℕ) (o : List ℕ) (f : Flow) (a : (K × L) × List (K × L) × ℕ)
    (r : (Bytes × Bytes) × ℕ) : P ((K × L) × List (K × L) × ℕ) := do
  let c ← S.check O x tr b y r.2 o[r.2]! r.1.1 r.1.2
  let w ← ends (drawK f a.2.2)
  let s ← ends (smallOf c.2.1 (x.passed.points[r.2]!.drop (13 * (b * S.size + k))) (x.passed.points[r.2]!.drop (S.first + 13 * b)) f w.2)
  pure (a.1 + (w.1 * c.1, s.1), a.2.1 ++ (if r.2 ≤ 12 then [(kAt c.2.2.1 462, lOf c.2.2.2)] else []), s.2)
/-- What the call holds before place q. -/
def Holding (S : Signer) (O : Outside) (pid : Bytes) (b : ℕ) (o : List ℕ) (m : List (Bytes × Bytes)) (f : Flow) (q : ℕ) (z : Call × mldsa.keccak.Stream) (a : (K × L) × List (K × L) × ℕ) : Prop :=
  CallIs z.1 b o m ∧ AheadAt S O pid b q z.1.ahead.val ∧ IsKL z.1.delta.val a.1 ∧ AreKL z.1.blinds.val.val a.2.1 ∧ a.2.1.length ≤ q ∧ Gives z.2 f a.2.2

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
  {pool ready mine x tr b y} (hs : Scene S O pool ready mine x tr b y)
include c hs
theorem add_proof_runs {call o m f a w} (q : Usize) (hq : q.val < 25) (h : Holding S O x.pid b o m f q.val (call, w) a) (s : Bytes) :
    Runs (add_proof key ℓ (pool, ready) mine call q w) (turn S O x tr b y y.k o f a (m[q.val]!, q.val) s).run fun r z => match r.1, z with
      | .Ok _, .ok v => v.2 = s ∧ Holding S O x.pid b o m f (q.val + 1) r.2 v.1
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  obtain ⟨hc, ha, hd, hbl, bll, hw⟩ := h
  dsimp only at hc ha hd hbl hw
  have big := c.words.max
  obtain ⟨l1, l2, l3, l4, -, l6⟩ := c.layout
  obtain ⟨-, -, -, q4, -, -, -, q8, q9⟩ := hs.passed
  dsimp only at q9
  have hb := hs.hb
  have hk := hs.hk
  have p2 := hs.own.2.1
  have s13 := SCORE_BITS_val
  have ml := hc.count
  have pl : call.proofs.val.length = 25 := by rw [← ml]; simpa [owned] using congrArg List.length hc.proofs
  unfold add_proof turn
  simp only [alloc.vec.Vec.index_slice_index, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    uncurry_apply_pair]
  refine rs (vat call.proofs q (by omega)) fun v hv => ?_
  have ev : m[q.val]!.1 = bytes v.deref.val := by
    rw [deref_val, hv, ← bang_owned _ _ (by omega), hc.proofs, getElem!_pos m _ (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_map]
  rw [check_eq, ev, bind_assoc, run_bind]
  refine doing_bind (decode_does c v.deref) s (fun pr r hpr => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok]
  rw [run_bind]
  refine Runs.bind (check_runs c hs hc hbl (by omega) q hq ha pr r hpr s) ?_
  rintro ⟨e | e, call1⟩ (e' | ⟨⟨u, chi, dr⟩, s'⟩) - h <;> dsimp only at h
  swap
  · subst h
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨he, rfl, rfl, m1, m2, m3⟩ := h
  have ed : call1.delta = call.delta := by rw [m1]
  have eb : call1.b.val = b := by rw [m1]; exact hc.hb
  rcases e0 : call.delta.val with ⟨d1, d2⟩
  rw [e0] at hd
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ed, e0]
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (kdraw c.words hw) ?_
  rintro ⟨g, w1⟩ ⟨γ, j⟩ - ⟨g1, g2⟩
  simp only [uncurry_apply_pair, Function.comp, Option.bind_some]
  refine rs (kmul c.words g1 he) fun e2 h2 => rs (kadd c.words hd.1 h2) fun e3 h3 => ?_
  have at1 : b * S.size + y.k < S.blocks * S.size := (Nat.add_lt_add_left hk _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hb)
  refine rs (Usize.mul_spec (x := call1.b) (y := ℓ.attempts) (by rw [eb, l2]; omega)) fun i hi => ?_
  rw [eb, l2] at hi
  refine rs (Usize.add_spec (x := i) (y := mine.k) (by omega)) fun i1 h1 => ?_
  refine rs (Usize.mul_spec (x := pingo.params.SCORE_BITS) (y := i1) (by rw [s13]; omega)) fun i2 hi2 => rs (first_twin_spec c) fun i3 hi3 => ?_
  refine rs (Usize.mul_spec (x := pingo.params.SCORE_BITS) (y := call1.b) (by rw [s13]; omega)) fun i4 hi4 => ?_
  rw [s13] at hi2 hi4
  have ft : S.first = 13 * (S.blocks * S.size) := rfl
  refine rs (Usize.add_spec (x := i3) (y := i4) (by omega)) fun i5 hi5 => ?_
  have tl : pool.passed.points.val.length = 25 := by rw [← q8, ← q4]; simp
  refine rs (vat pool.passed.points q (by omega)) fun pts hp => ?_
  have ep : x.passed.points[q.val]! = nats pts.val := by rw [← q4, getElem!_pos _ _ (by simp; omega), List.getElem_map, hp]
  have lp : pts.val.length = 13 * (S.blocks * S.size + S.blocks) + 160 := by
    rw [← nats_length, ← ep, getElem!_pos _ _ (by omega)]; exact q9 _ (List.getElem_mem _)
  refine Runs.step ?_; step as ⟨i6, h6⟩
  replace h6 : i6.val = 13 * (b * S.size + y.k) := by rw [h6]; simp; omega
  refine Runs.step ?_; step as ⟨s1, hs1, ls1⟩
  refine Runs.step ?_; step as ⟨i7, h7⟩
  replace h7 : i7.val = S.first + 13 * b := by rw [h7]; simp; omega
  refine Runs.step ?_; step as ⟨s2, hs2, ls2⟩
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc, ep, ← h6, ← h7,
    show (nats pts.val).drop i6.val = nats s1.val by rw [hs1]; simp [nats, List.map_drop],
    show (nats pts.val).drop i7.val = nats s2.val by rw [hs2]; simp [nats, List.map_drop]]
  refine Runs.bind ((smallPoints c.words w1 f j s1 s2 g2).1 pr.chi (by rw [ls1]; show _ ≤ pts.val.length - _; omega)
    (by rw [ls2]; show _ ≤ pts.val.length - _; omega)) ?_
  rintro ⟨gp, w2⟩ ⟨σ, j'⟩ - ⟨r1, r2⟩
  simp only [uncurry_apply_pair, Function.comp, Option.bind_some]
  refine rs (lplus c.words hd.2 r1) fun b2 hb2 => Runs.ok ⟨rfl, ?_, by rw [← hc.hb]; exact m2, ⟨h3, hb2⟩, m3, ?_, r2⟩
  · rw [m1]; exact ⟨hc.hb, hc.scores, hc.len, hc.proofs, hc.parts, hc.count⟩
  · dsimp only; rw [List.length_append]; split <;> simp <;> omega
theorem add_proofs_runs {call o m f a w} (h : Holding S O x.pid b o m f 0 (call, w) a) (s : Bytes) :
    Runs (add_proofs key ℓ (pool, ready) mine call w) (m.zipIdx.foldlM (turn S O x tr b y y.k o f) a s).run fun r z => match r.1, z with
      | .Ok _, .ok v => v.2 = s ∧ Holding S O x.pid b o m f 25 r.2 v.1
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  have ml := h.1.count
  have pl : call.proofs.len.val = 25 := by rw [← ml]; simpa [owned] using congrArg List.length h.1.proofs
  unfold add_proofs add_proofs_loop
  refine fold_loop _ m _ s (Holding S O x.pid b o m f) _ _ (pl.trans ml.symm) (call, w) a h ?_ ?_
  · rintro k it it' ⟨z, u⟩ t hk e h
    simp only [add_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← bind_some (turn S O x tr b y y.k o f t _ s).run]
    refine Runs.bind (add_proof_runs c hs k (by omega) h s) ?_
    rintro ⟨_ | e, z', u'⟩ (e' | v) - h <;> dsimp only at h
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]; exact Runs.ok ⟨h.1, _, rfl, h.2⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, h⟩
  · rintro it it' ⟨z, u⟩ t e h
    simp only [add_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, pl ▸ h⟩

theorem read_proofs_runs (call : Call) (hb : call.b.val = b) (h1 : call.proofs.val = []) (h2 : call.parts.val = []) {r s} (h : Left r s) :
    Runs (read_proofs key ℓ pool.pid mine call r)
      ((List.range 25).mapM (fun q => if q = S.j then pure (y.proof, []) else S.dealt (S.blockDeal x.pid b q) S.proofLength : ℕ → P _) s).run
      fun a z => match a.1, z with
      | .Ok _, .ok v => Left a.2.2 v.2 ∧ a.2.1 = { call with proofs := a.2.1.proofs, parts := a.2.1.parts } ∧ owned a.2.1.proofs.val = v.1.map (·.1) ∧
          owned a.2.1.parts.val = v.1.map (·.2) ∧ v.1.length = 25 ∧ ∀ u ∈ v.1, u.1.length < 2 ^ 32
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  have rt := row_t c
  have nms := names' c.words _ ℓ _ c.isKey.group c.layout
  have := depth_le c
  obtain ⟨-, -, -, -, -, p6, p7, -⟩ := hs.own
  unfold read_proofs read_proofs_loop
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← rt.1]
  refine mapM_loop _ _ (fun ys s (z : Call × pingo.wire.Reader) => Left z.2 s ∧ z.1 = { call with proofs := z.1.proofs, parts := z.1.parts } ∧
    owned z.1.proofs.val = ys.map (·.1) ∧ owned z.1.parts.val = ys.map (·.2) ∧ ∀ u ∈ ys, u.1.length < 2 ^ 32) _ _ _ s
    ⟨h, rfl, by simp [h1, owned], by simp [h2, owned], by simp⟩ ?_ ?_
  · rintro k it it' ⟨z, r1⟩ ys s1 hk e hl ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4
    have zb : z.b.val = b := by rw [g2]; exact hb
    have z1 : z.proofs.val.length = k.val := by rw [← hl]; simpa [owned] using congrArg List.length g3
    have z2 : z.parts.val.length = k.val := by rw [← hl]; simpa [owned] using congrArg List.length g4
    have rd : Reading (fun a u => bytes a.1.val = u.1 ∧ bytes a.2.val = u.2 ∧ u.1.length < 2 ^ 32) (read_proof key ℓ pool.pid mine z.b k r1) r1
        (if k.val = S.j then pure (y.proof, []) else S.dealt (S.blockDeal x.pid b k.val) S.proofLength) s1 := by
      unfold read_proof Reading
      refine rs (party_spec c) fun me hme => ?_
      by_cases own : k.val = S.j
      · rw [if_pos (UScalar.eq_of_val_eq (own.trans hme.symm)), if_pos own]
        rw [vec_clone, bind_tc_ok]
        exact Runs.ok (y := Except.ok _) ⟨rfl, ⟨p6, rfl, p7⟩, g1⟩
      · rw [if_neg (fun e => own ((congrArg UScalar.val e).trans hme)), if_neg own]
        simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
        refine rs (nms.2.2.2.2.2.2.2.1 pool.pid z.b k (by omega)).2.2 fun d hd => rs nms.2.2.2.1 fun n hn => rs (party_spec c) fun me' hme' => ?_
        rw [hs.pid, zb] at hd
        rw [← hn]
        exact (read_dealt_reads c hd g1 n me' hme').mono (R' := fun a u => bytes a.1.val = u.1 ∧ bytes a.2.val = u.2 ∧ u.1.length < 2 ^ 32)
          fun a u _ _ h => ⟨h.1, h.2.1, by
          rw [h.2.2.1, hn, Group.proofLength]; unfold Signer.depth at this; omega⟩
    simp only [read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := ((if k.val = S.j then _ else _ : P _) s1).run)]
    refine rd.map (fun u r' v s' _ b2 b3 _ => ?_) fun e r' _ => ?_
    · obtain ⟨u1, u2⟩ := u
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨v1, hv1⟩
      step as ⟨v2, hv2⟩
      refine ⟨_, rfl, b3, by rw [g2], by rw [hv1, List.map_append, ← g3]; simp [owned, b2.1], by rw [hv2, List.map_append, ← g4]; simp [owned, b2.2.1],
        fun w hw => ?_⟩
      rcases List.mem_append.1 hw with m | m
      exacts [g5 w m, List.mem_singleton.1 m ▸ b2.2.2]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, rfl⟩
  · rintro it it' ⟨z, r1⟩ ys s1 e hl ⟨g1, g2, g3, g4, g5⟩
    simp only [read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g1, g2, g3, g4, hl, g5⟩

end An

end Refine.PingoHelped.Dealt
