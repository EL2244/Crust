import Refine.PingoHelped.Proof.Ahead.Tested
/-! # Helpers ahead: a call, the rotations and the second part -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Refine.Pingo.An (ball_small eats_num eats_test eats_many)
variable {Γ : Family}

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {z : Sizes} (hz : IsSizes z Γ H.Z)
  {r : Ready} {q} (hq : ReadyIs key H O z r q)
include c hz hq
theorem called_reads (b : Usize) (hb : b.val < H.Z.series * H.Z.blocks) {own y} (ho : KeptIs H O r b.val own y) {rd s} (h : Left rd s) :
    Reading (fun a v => SeenIs H O r b.val a.1 v.1 ∧ owned a.2.val = v.2 ∧ v.2.length = Γ.row.active ∧ (∀ x ∈ a.2.val, x.length < 2 ^ 56) ∧
      50 + 2 * Γ.row.active ≤ s.length) (blocks.called key z q b own rd) rd (H.called O r b.val y) s := by
  have hw := c.c.words; have big := hw.max; have f := c.c.facts
  obtain ⟨-, zs, zb, za, -, zn, f1, f2, f3, f4, f5, f6⟩ := id hz
  obtain ⟨sg, ⟨-, -, cm, cl, -⟩, -⟩ := id hq
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := ho
  have sg' : H.K.j.val < Γ.row.active := sg
  have pl : H.Z.proofLength Γ < 2 ^ 16 := by obtain ⟨n, -, h1, h2⟩ := spec_imp_exists (sizes_spec hw c.row hz).2.2.2.2.2.2.2.1; omega
  have lo : own.proof.val.length = H.Z.proofLength Γ := by rw [← o7, ← o6]; simp
  unfold blocks.called Holder.called Reading
  refine Runs.step (spec_mono (sizes_spec hw c.row hz).2.2.2.2.2.1 fun ℓ hℓ => ?_)
  rw [run_bind]
  refine (attempt_reads c.c h (ℓ := ℓ) hℓ).bind (fun k r4 k' s4 b4 q4 l4 e4 => ?_) fun e _ b => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨b, rfl⟩
  obtain ⟨rfl, hk4⟩ := q4
  replace hk4 : k.val < H.Z.attempts := hk4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  refine (array_reads l4 48#usize).bind (fun hs r6 ct s6 b6 q6 l6 e6 => ?_) fun e _ b => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨b.trans b4, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  have rd' := PingoHelped.scores_reads l6 z.signers
  rw [zn] at rd'
  refine rd'.bind (fun sc r8 o s8 b8 q8 l8 e8 => ?_) fun e _ b => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨(b.trans b6).trans b4, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  have rl := listed_reads hw c.row hz H key.place c.place sg own.proof.deref (by simp [lo]; omega) l8
  rw [deref_val, o6] at rl
  refine rl.bind (fun all r9 l s9 b9 q9 l9 _ => ?_) fun e _ b => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨((b.trans b8).trans b6).trans b4, rfl⟩
  have bb : r9.b = rd.b := ((b9.trans b8).trans b6).trans b4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (done_spec l9) ?_)
  rintro _ rfl
  rw [run_bind, run_done]
  by_cases emp : s9 = []
  swap
  · simp only [if_neg emp, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨bb, rfl⟩
  simp only [if_pos emp, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, alloc.vec.Vec.index_slice_index]
  have at1 : b.val * H.Z.attempts + k.val < H.Z.series * H.Z.blocks * H.Z.attempts :=
    (Nat.add_lt_add_left hk4 _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hb)
  refine Runs.step (spec_mono (Usize.mul_spec (x := b) (y := z.attempts) (by rw [za]; omega)) fun i2 h2 => ?_)
  rw [za] at h2
  refine Runs.step (spec_mono (Usize.add_spec (x := i2) (y := k) (by omega)) fun i3 h3 => ?_)
  have ci : i3.val < q.pool.coins.masked.val.length := by
    have := congrArg List.length cm; simp only [Form.count] at cl; simp at this; omega
  refine Runs.step (spec_mono (alloc.vec.Vec.index_usize_spec _ i3 ci) fun coin hcoin => ?_)
  rw [run_bind, run_need]
  by_cases k1 : k.val = y.k
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; exact k1 (by rw [e, o2])), if_neg fun e => k1 e.1]
    exact Runs.ok ⟨bb, rfl⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [o2, k1]))]
  have full (x : Std.Array U8 48#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) x () =
    ok x.to_slice := rfl
  rw [full, bind_tc_ok, full, bind_tc_ok, ne_of_eq _ (slice_eq _ _), bind_tc_ok]
  have eqv : hs.val = own.hash.val ↔ ct = y.hash := by rw [← q6, ← o4, bytes_inj]
  by_cases k2 : ct = y.hash
  swap
  · rw [if_pos (by simpa [eqv] using k2), if_neg fun e => k2 e.2.1]
    exact Runs.ok ⟨bb, rfl⟩
  rw [if_neg (by simpa [eqv] using k2)]
  have sl : sc.val.length = Γ.row.active := by rw [← q8.2.1, ← q8.1]; simp
  have pl' := c.place
  refine Runs.step (spec_mono (alloc.vec.Vec.index_usize_spec sc key.place (by show _ < sc.val.length; omega)) fun mine hm => ?_)
  have em : o[H.K.j.val]! = mine.val := by rw [← q8.1, hm, ← pl', getElem!_pos _ _ (by simp; omega)]; simp [nats]
  by_cases k3 : o[H.K.j.val]! = y.sent
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; exact k3 (by rw [em, e, o5])), if_neg fun e => k3 e.2.2.1]
    exact Runs.ok ⟨bb, rfl⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [← em, o5, k3]))]
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift]
  refine Runs.step (spec_mono (An.passes_at c.c ⟨r.x.pid, r.x.digest, r.x.coins, [], []⟩ b.val k.val o coin (by
    show _ = r.x.coins[b.val * H.Z.attempts + k.val]!
    rw [hcoin, ← cm, ← h2, ← h3, getElem!_pos _ _ (by simpa using ci)]; simp [nats]) sc.deref (by rw [deref_val]; exact q8.1) q8.2.1) fun win hwin => ?_)
  by_cases w : win = true
  swap
  · rw [if_neg w, if_neg fun e => w (hwin.2 e.2.2.2)]; exact Runs.ok ⟨bb, rfl⟩
  rw [if_pos w, if_pos ⟨k1, k2, k3, hwin.1 w⟩]
  refine Runs.step (spec_mono (challenge_spec hs.to_slice (by simp)) ?_)
  rintro ⟨_, ch⟩ ⟨-, -, hch⟩
  rw [to_slice_val, q6, List.take_of_length_le (by rw [← q6]; simp)] at hch
  simp only [uncurry_apply_pair, Option.bind_eq_bind, Option.bind_some]
  have la : all.val.length = Γ.row.active := by rw [← q9.2.1, ← q9.1]; simp [owned]
  have run := test_all_runs c hz hq ⟨⟨b, k, own.ct, hs, ch, sc⟩, alloc.vec.Vec.new _, Array.repeat 64#usize 0#u8, field.Fe.ZERO, alloc.vec.Vec.new _⟩
    hb hk4 rfl all.deref (by rw [deref_val, la]) s9
  rw [deref_val, q9.1] at run
  rw [run_bind]
  refine Runs.bind run ?_
  rintro ⟨a | a, sn⟩ (v | v) - ha <;> first | exact ha.elim | skip
  · obtain ⟨g1, g2, g3, w, rfl, g5⟩ := ha
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have zero : bytes (Array.repeat 64#usize 0#u8).val = .replicate 64 0 := by rw [Array.repeat_val, bytes, List.map_replicate]; rfl
    have cl : IsCall Γ ⟨b, k, own.ct, hs, ch, sc⟩ ⟨b.val, k.val, y.ct, ct, Common.sampleInBall fun i => Fips204.real.H ct i.val, o⟩ := by
      unfold IsCall; dsimp only; exact ⟨rfl, rfl, o1, q6, hch, q8.1, ball_small _, q8.2.1, q8.2.2⟩
    refine Runs.ok ⟨bb, ⟨⟨cl, rfl, hk4, g5, g2, zero, zero_is, rfl, g3⟩, q9.1, q9.2.1, fun x hx => ?_, ?_⟩, (show v.2 = s9 from g1) ▸ l9⟩
    · have := q9.2.2 (bytes x.val) (q9.1 ▸ List.mem_map_of_mem hx)
      simp [lo] at this; show x.val.length < _; omega
    · have a1 := eats_num _ (fun _ => eats_test _ _ _) _ _ _ e4
      have a2 := take_length e6
      have a3 := eats_many _ 2 (eats_num _ fun _ => eats_test _ _ _) _ _ _ _ e8
      have a4 := congrArg List.length a2.2.2.1
      simp at a1 a2 a4; omega
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨bb, ha⟩
/-- The rotations of the call: the own one from Prove, and those that passed (D9). -/
theorem twists_runs {b} {own y} (ho : TwistIs O own.twist y) {seen w} (hs : SeenIs H O r b seen w) (s : Bytes) :
    Runs (blocks.twists key q.tr seen.call own) ((H.K.active.zipIdx.mapM fun (i, a) =>
      if a = H.K.j then pure y else ends (O.twist r.tr b w.call.k i) : P _) s).run fun o v => ∃ l, v = .ok (l, s) ∧ l.length = Γ.row.active ∧
        List.Forall₂ (TwistIs O) o.1.val l ∧ o.2.hash = own.hash ∧ o.2.nonce = own.nonce := by
  have f := c.c.facts; have a := c.active; have big := @usize_big
  have la : key.active.val.length = Γ.row.active := by rw [← a.2.1, ← a.1]; simp
  obtain ⟨⟨c1, c2, -⟩, c3, -, -, -, -, -, -, snd⟩ := hs
  unfold blocks.twists blocks.twists_loop
  rw [mapM_zipIdx, show H.K.active.length = key.active.len.val by simp [la, a.2.1]]
  refine mapM_loop _ _ (fun ys s' (x : blocks.Proved × alloc.vec.Vec (U64 × alloc.vec.Vec I32)) => s' = s ∧ List.Forall₂ (TwistIs O) x.2.val ys ∧
    (ys.length ≤ H.K.j → x.1.twist = own.twist) ∧ x.1.hash = own.hash ∧ x.1.nonce = own.nonce) _ _ _ _ ⟨rfl, .nil, fun _ => rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ ys s hi e ly ⟨rfl, h1, h2, h3⟩
    have hi : i.val < Γ.row.active := by simpa [la] using hi
    have lv : v.val.length = i.val := h1.length_eq.trans ly
    dsimp only at h2 h3
    simp only [blocks.twists_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    by_cases me : i = key.place
    · have ej : i.val = H.K.j := by rw [me, c.place]
      rw [if_pos me, if_pos ej]
      simp only [core.mem.take, Pair.Insts.CoreDefaultDefault.default, core.default.DefaultU64, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
        uncurry_apply_pair]
      refine Runs.step ?_; step as ⟨x, hx⟩
      exact Runs.ok ⟨_, rfl, rfl, by rw [hx, h2 (by omega)]; exact List.rel_append h1 (.cons ho .nil), fun l => by simp at l; omega, h3⟩
    have ne : i.val ≠ H.K.j := fun e => me (UScalar.eq_of_val_eq (by rw [e, c.place]))
    rw [if_neg me, if_neg ne]
    refine Runs.step (spec_mono (active_at c i hi) fun pa hpa => ?_)
    obtain ⟨t, ht, vo⟩ := snd i.val hi ne
    have tw := c.c.meets.twist q.tr seen.call.b seen.call.k pa
    rw [hq.2.2.1, c1, c3, c2, hpa, ht] at tw
    rw [run_ends, ht]
    refine Runs.some (spec_bind tw ?_)
    rintro _ ⟨rfl, -, -, hmat⟩
    step with hmat vo as ⟨mat, g1, g2⟩
    step as ⟨x, hx⟩
    exact ⟨_, rfl, by rw [hx]; exact List.rel_append h1 (.cons ⟨rfl, g1, g2⟩ .nil), fun l => h2 (by simp at l; omega), h3⟩
  · rintro it it' ⟨u, v⟩ ys s e ly ⟨rfl, h1, -, h3⟩
    simp only [blocks.twists_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ys, rfl, by simpa [la] using ly, h1, h3⟩

end Refine.PingoHelped.Ahead
