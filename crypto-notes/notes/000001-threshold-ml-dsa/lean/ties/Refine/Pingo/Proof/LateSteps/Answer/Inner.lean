import Refine.Pingo.Proof.LateSteps.Answer.Tests
/-! # Answer under late binding, on the inner pool -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open _root_.Pingo.Relation (Entry)
namespace Late.As
open An
variable {Γ : Family}
attribute [local instance] wide

/-- The step after the state of the block is known. -/
def rest (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ) (ct : Bytes) (own : Option Proved) : P (Bytes × Block) := do
  let request ← get
  let k ← K.attempt
  let hash ← take 48
  let o ← many Γ.row.active score'
  let proofs ← (List.finRange _).mapM (As.listed K own b k hash o)
  done
  need (K.Window x b k o) .Refused
  let view := folds Γ.row.active (.view (ct :: request.take (50 + 2 * Γ.row.active) :: proofs))
  let vw := List.ofFn view.1
  let Δ ← (List.finRange _).mapM fun a => check K O x tr m b own ct k hash o[a.val]! a proofs[a.val]!
  let key (a : Slot Γ) (U : Sets Γ.row.T Γ.row.f) := drawF (K.ofSet "pingo/key" vw U) (32 * a)
  let parts := ((List.finRange _).filter fun a => Pingo.Keeps a).flatMap fun a => putF (Seeds.part Γ.places (Γ.seat K.j b a) (key a)
    (fun U => drawF (K.ofSet "pingo/blind" vw U) (32 * a)) (across K.j fun p => drawF (K.ofPair "pingo/pad" vw p) (32 * a)) K.j
    (Folding.total view.2 fun a => Δ[a.val]!))
  match own with
  | none => pure (parts, .used)
  | some p => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let lock := (K.slot b).elim 0 fun s => vector (lockOf vw (K.party K.j) (value (without K.j (key s)))) 0
    let z := Seeds.response (Γ.actives b) (Γ.keepers b) (across K.j fun l => vector (K.ofPair "pingo/mask" vw l) 0) lock
      (p.nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) part.1) K.j
    pure (parts ++ putBits (.replicate 1280 23) (List.ofFn fun i => (z i).val), .used)
theorem rest_approved (K : Signer Γ) (O x tr m b ct) : answered K O x tr m b (.approved ct) = rest K O x tr m b ct none := rfl
theorem rest_proved (K : Signer Γ) (O x tr m b y) : answered K O x tr m b (.proved y) = rest K O x tr m b y.ct (some y) := rfl
theorem loops [Keys] : session.bound.late.answer_loop0 = session.Pool.answer_loop0 ∧ session.bound.late.answer_loop1 = session.Pool.answer_loop1 ∧
    session.bound.late.answer_loop2 = session.Pool.answer_loop2 ∧ session.bound.late.answer_loop3 = session.Pool.answer_loop3 ∧
    session.bound.late.answer_loop4 = session.Pool.answer_loop4 ∧ session.bound.late.answer_loop5 = session.Pool.answer_loop5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h

set_option maxHeartbeats 800000 in
theorem inner_step (req : Slice U8) :
    Runs (session.bound.late.answer p req) (blocking (answered K O) (bytes req.val) s) (Pingo.Gave (Stands K O live key)) := by
  have h0 := h
  obtain ⟨hk, hl, hst⟩ := h
  have big := c.words.max
  have fc := c.facts
  have tp := c.turns
  have := c.most
  have hact := c.row.1.active
  unfold session.bound.late.answer
  simp only [loops.1, loops.2.1, loops.2.2.1, loops.2.2.2.1, loops.2.2.2.2.1, loops.2.2.2.2.2, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, hk]
  rcases e : p.stage with _ | _ | _ | _ | ⟨pool, ready⟩ | _ <;> rw [e] at hst <;> rcases s with _ | _ | _ | _ | ⟨x, tr, m⟩ | _ <;>
    first | exact hst.elim | exact Glaze.Runs.ok ⟨rfl, h0⟩ | skip
  obtain ⟨hr, htr, hls⟩ := hst
  have xb : x.blocks.length = K.blocks := hr.2.2.2.2.2.1
  dsimp only
  refine Glaze.Runs.step (spec_mono (reader_new_spec req) ?_)
  rintro r ⟨-, hr0⟩
  refine Glaze.Runs.step (spec_mono (take_block c hr hr0) ?_)
  rintro ⟨y, pool1, r2⟩ ⟨-, hy⟩
  unfold blocking
  dsimp only at hy ⊢
  rw [xb]
  simp only [uncurry_apply_pair]
  split_ifs at hy ⊢ with c1 c2
  · obtain ⟨rfl, rfl⟩ := hy
    simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, hk, hl, hr, htr, hls⟩
  · obtain ⟨rfl, rfl⟩ := hy
    simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, hk, hl, hr, htr, hls⟩
  obtain ⟨b, u, rfl, hb, h3, h4, h5, -, -, h8, h9⟩ := hy
  rw [← hb] at c2 ⊢
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine runs_map (Q := fun r y => Res (fun a v => bytes a.val = v.1.1 ∧ v.1.2 = .used) r.1 y ∧
    Stands K O live key r.2 (.ready { x with blocks := x.blocks.set b.val .used } tr m)) ?_ ?_
  swap
  · rintro ⟨a | a, p'⟩ (y | y) - ⟨g1, g2⟩ <;> first | exact g1.elim | exact ⟨g1, g2⟩ | exact ⟨g1.1, g1.2 ▸ g2⟩
  generalize hblk : x.blocks[b.val]! = blk at h4 h9
  rcases u with _ | ct1 | _ | _ | _ | _ | pr | _ <;> rcases blk with _ | ct | _ | _ | _ | _ | y | _ <;>
    first | exact h4.elim | exact Glaze.Runs.ok ⟨rfl, hk, hl, h5, htr, listing_move hls h8 rfl⟩ | skip
  on_goal 1 =>
    have ho : OwnIs K O x.pid b.val none none := h4.1
    have hct := h4.2
    have hown : ∀ y ∈ (none : Option Proved), ct = y.ct := by simp
    have hu : Block.approved ct ≠ .used := by simp
    rw [As.rest_approved]
  on_goal 2 =>
    have ho : OwnIs K O x.pid b.val (some pr) (some y) := h4
    have hct := h4.2.1
    have hown : ∀ z ∈ some y, y.ct = z.ct := fun _ q => by cases q; rfl
    have hu : Block.proved y ≠ .used := by simp
    rw [As.rest_proved]
  all_goals
    dsimp only
    have hb' : b.val < K.blocks := by omega
    have keep : Stands K O live key { p with stage := .Ready pool1 ready } (.ready { x with blocks := x.blocks.set b.val .used } tr m) :=
      ⟨hk, hl, h5, htr, listing_move hls h8 rfl⟩
    unfold As.rest
    rw [run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [run_bind]
    refine (attempt_reads c h3 hl).bind (fun k r4 k' s4 _ q4 l4 e4 => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    obtain ⟨rfl, hk4⟩ := q4
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [run_bind]
    refine (array_reads l4 48#usize).bind (fun hs r6 hash s6 _ q6 l6 e6 => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (challenge_spec hs.to_slice (by simp)) ?_)
    rintro ⟨_, ch⟩ ⟨-, -, hch⟩
    rw [to_slice_val, q6, List.take_of_length_le (by rw [← q6]; simp)] at hch
    simp only [uncurry_apply_pair]
    rw [run_bind]
    have rd := scores_reads l6 key.group.val.d.row.active
    rw [hact] at rd
    refine rd.bind (fun sc r8 o s8 _ q8 l8 e8 => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_slice_index]
    have al : b.val < pool1.ahead.val.length := by have := h5.2.2.2.2.2.2.1; scalar_tac
    refine Glaze.Runs.step (spec_mono (alloc.vec.Vec.index_mut_usize_spec pool1.ahead b al) ?_)
    rintro ⟨v, back⟩ ⟨hv, hback⟩
    have ha := h9 hu v (by rw [hv]; simp)
    simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    generalize hz : back (alloc.vec.Vec.new _) = v5
    have keep : Stands K O live key { p with stage := .Ready { pool1 with ahead := v5 } ready }
        (.ready { x with blocks := x.blocks.set b.val .used } tr m) :=
      ⟨hk, hl, rooted_clear h5 b.val (by rw [Nm.bang_set _ _ _ _ (by omega), if_pos rfl]) v5 (alloc.vec.Vec.new _) (by rw [← hz, hback]; simp), htr,
        listing_move hls h8 rfl⟩
    refine Glaze.Runs.step (spec_mono c.turns_spec fun n hn => ?_)
    refine Glaze.Runs.step (spec_mono (Usize.rem_spec b (y := n) (by omega)) fun turn ht => ?_)
    rw [hn] at ht
    refine Glaze.Runs.step (spec_mono (actives_at c b.val turn ht) fun act hacts => ?_)
    have actl : act.val.length = Γ.row.active := by simpa using congrArg List.length hacts
    have hc : CallIs Γ ⟨b, k, _, hs, ch, sc, ⟨v⟩⟩ b.val k.val _ hash o := ⟨rfl, rfl, hct, q6, hch, q8.1, q8.2.1, q8.2.2⟩
    rw [run_bind]
    refine (As.proofs_read c hl hc ho l8 act.deref (by rw [deref_val]; exact hacts)).bind (fun pf r10 ps s10 _ q10 l10 _ => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (done_spec l10) ?_)
    rintro _ rfl
    rw [run_bind, run_done]
    by_cases emp : s10 = []
    swap
    · simp only [if_neg emp, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    simp only [if_pos emp, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
    have at1 : b.val * K.size + k.val < K.blocks * K.size :=
      (Nat.add_lt_add_left hk4 _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hb')
    refine Glaze.Runs.step (spec_mono (Usize.mul_spec (x := b) (y := p.layout.attempts) (by rw [hl.2]; omega)) fun i2 h2 => ?_)
    rw [hl.2] at h2
    refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := i2) (y := k) (by omega)) fun i3 h3' => ?_)
    have cl : i3.val < pool1.coins.masked.val.length := by
      have := congrArg List.length h5.2.2.1; have := h5.2.2.2.1; simp at *; omega
    refine Glaze.Runs.step (spec_mono (alloc.vec.Vec.index_usize_spec _ i3 cl) fun coin hcoin => ?_)
    refine Glaze.Runs.step (spec_mono (passes_at c x b.val k.val o coin (by
      rw [hcoin, show x.coins = nats pool1.coins.masked.val from h5.2.2.1.symm, ← h2, ← h3', getElem!_pos _ _ (by simpa using cl)]; simp [nats])
      sc.deref (by rw [deref_val]; exact q8.1) q8.2.1) fun win hwin => ?_)
    rw [run_bind, run_need]
    by_cases w : win = true
    swap
    · rw [if_neg w, if_neg (mt hwin.2 w)]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    rw [if_pos w, if_pos (hwin.1 w), Option.bind_eq_bind, Option.bind_some]
    dsimp only
    have hh : names.HASH.val = 48 := by simp [names.HASH]
    refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := 4#usize) (y := names.HASH) (by rw [hh]; simp; omega)) fun i5 h5' => ?_)
    refine Glaze.Runs.step (spec_mono (Usize.mul_spec (x := 2#usize) (y := act.len) (by simp; omega)) fun i7 h7' => ?_)
    have v8 : i5.val = 52 ∧ i7.val = 2 * Γ.row.active := ⟨by rw [h5', hh]; rfl, by rw [h7']; simp [actl]⟩
    refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := i5) (y := i7) (by omega)) fun i8 h8' => ?_)
    have rl : i8.val ≤ req.val.length := by
      have a1 := eats_num _ (fun _ => eats_test _ _ _) _ _ _ e4
      have a2 := take_length e6
      have a3 := eats_many _ 2 (eats_num _ fun _ => eats_test _ _ _) _ _ _ _ e8
      have a4 := congrArg List.length a2.2.2.1
      simp at a1 a2 a4; omega
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) req ⟨2#usize, i8⟩ ⦃ s3 =>
        bytes s3.val = ((bytes req.val).drop 2).take (50 + 2 * Γ.row.active) ∧ Short s3 ⦄ := by
      step as ⟨s3, g1, g2⟩
      refine ⟨?_, by simp only [Short]; scalar_tac⟩
      rw [g1, ← bytes_drop, ← bytes_take, List.slice]; congr 2; omega
    refine Glaze.Runs.step (spec_mono cut fun s3 hs3 => ?_)
    refine Glaze.Runs.step (spec_mono (view_at c _ pf.deref ps (by rw [deref_val]; exact q10.1) _ q10.2.1 q10.2.2.1 s3 hs3.2) ?_)
    rintro ⟨vw, ws⟩ ⟨hvw, hws⟩
    rw [hct, hs3.1] at hvw hws
    dsimp only at hvw hws
    simp only [uncurry_apply_pair]
    have pid1 : bytes pool1.pid.val = x.pid := h5.1
    have lp : x.pid.length = 64 := by rw [← pid1]; simp
    refine Glaze.Runs.step (spec_mono (input_spec c.words pool1.pid _ (by simp)) fun inp hinp => ?_)
    refine Glaze.Runs.step (spec_mono (sums_at c x.pid b.val inp.deref (by rw [deref_val, hinp, pid1]; simp [nats]) lp act.deref
      (by rw [deref_val]; exact hacts) k hk4) fun sums hsums => ?_)
    have scene : Scene K { pool1 with ahead := v5 } ready x tr m b.val :=
      ⟨pid1, htr, listing_move hls h8 rfl, hb', h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1⟩
    rw [← hvw, run_bind]
    refine Glaze.Runs.bind (As.check_all_does c hl hc hk4 scene ho (fun y hy => ⟨q10.2.2.2 y hy, hown y hy⟩) ha pf.deref ps
      (by rw [deref_val]; exact q10.1) q10.2.1 ws.deref _ (by rw [deref_val]; exact hws) sums.deref (by simpa using hsums) _) ?_
    rintro ⟨_ | e, dl⟩ (e' | ⟨Δ, _⟩) - hr
    · exact hr.elim
    rotate_left
    · cases (show e = e' from hr)
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    · exact hr.elim
    obtain ⟨hdl, rfl⟩ := hr
    dsimp only at hdl
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have hf := c.row.1.f
    refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := key.group.val.d.row.f) (y := 1#usize) (by simp; omega)) fun i9 h9' => ?_)
    have cut2 : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Usize) act ⟨i9⟩ ⦃ kp =>
        kp.val = act.val.take (Γ.row.f + 1) ⦄ := by
      step as ⟨kp, g1, _⟩
      rw [g1, h9', hf]; simp
    refine Glaze.Runs.step (spec_mono cut2 fun kp hkp => ?_)
    have kl : kp.len.val = Γ.row.f + 1 := by simp [hkp]; omega
    refine Glaze.Runs.step (spec_mono (locks_at c b.val vw act.val hacts kp hkp) ?_)
    rintro lks ⟨k1, k2, k3, k4⟩
    refine Glaze.Runs.step (spec_mono (Sd.lagrange_spec c.isKey.row.2 _ c.row.1.T (by omega)) fun lg hlg => ?_)
    have pl := c.isKey.set.2
    have jl : key.place.val < lg.val.length := by rw [hlg.length, pl]; simp
    refine Glaze.Runs.step (spec_mono (alloc.vec.Vec.index_usize_spec _ _ jl) fun wt hwt => ?_)
    have hw : Is wt (Γ.places.weight K.j) := by rw [hwt, ← ofFn_bang Γ.places.weight K.j, ← pl]; exact hlg.get _ jl
    obtain ⟨f0, f3⟩ := first_loop dl lks wt _ _ _ _ kp.len (kl ▸ k1) (kl ▸ k2) hdl hw (by omega)
      ⟨alloc.vec.Vec.with_capacity field.Fe kp.len⟩ rfl
    obtain ⟨_, wipe⟩ := wipe_spec dl
    have resp : names.RESPONSE ⦃ i => i.val = 3680 ⦄ := by unfold names.RESPONSE; step*
    first
      | (refine Glaze.Runs.step (spec_mono f0 fun p1 hp1 => ?_))
      | (refine Glaze.Runs.step (spec_mono f3 ?_); rintro ⟨_, p1⟩ ⟨rfl, hp1⟩; simp only [uncurry_apply_pair])
    rw [wipe, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (pads_loop c vw kp p1 _ hp1) fun p2 hp2 => ?_)
    refine Glaze.Runs.step (spec_mono (Usize.mul_spec (x := 32#usize) (y := kp.len) (by rw [kl]; simp; omega)) fun i13 h13 => ?_)
    refine Glaze.Runs.step (spec_mono resp fun i14 h14 => ?_)
    refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := i13) (y := i14) (by rw [h13, h14, kl]; simp; omega)) fun i15 _ => ?_)
    refine Glaze.Runs.step (spec_mono (encode_loop c.words kp.len (by omega) p2 _ hp2 _ rfl) fun out hout => ?_)
    have ol : out.length < 2 ^ 40 := by
      rw [alloc.vec.Vec.length, ← bytes_length, hout, Nm.flat_length _ 32 fun _ => by simp [putF], kl]; simp; omega
    rw [kl, flat_keepers fc.1 _ (fun a => putF (Seeds.part Γ.places (Γ.seat K.j b.val a) (fun U => drawF (K.ofSet "pingo/key" (bytes vw.val) U) (32 * a))
      (fun U => drawF (K.ofSet "pingo/blind" (bytes vw.val) U) (32 * a)) (across K.j fun p => drawF (K.ofPair "pingo/pad" (bytes vw.val) p) (32 * a))
      K.j _)) fun a _ => by simp only [a.2, dif_pos]; rfl] at hout
  · exact Glaze.Runs.ok ⟨⟨hout, rfl⟩, keep⟩
  · refine Glaze.Runs.step (spec_mono (respond_spec c hc pr y.nonce h4.2.2.2.2.2.2.2.2.2.2.2.2 vw _ k3 out ol) ?_)
    rintro ⟨r13, out2⟩ hres
    rw [run_bind, run_orElse]
    rcases e' : K.part (b.val % Γ.turns) with _ | part <;> rw [e'] at hres <;> dsimp only at hres
    · subst hres
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨rfl, keep⟩
    · obtain ⟨rfl, hres⟩ := hres
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      rw [hout, k4] at hres
      exact Glaze.Runs.ok ⟨⟨hres, rfl⟩, keep⟩

end Late.As
end Refine.Pingo
