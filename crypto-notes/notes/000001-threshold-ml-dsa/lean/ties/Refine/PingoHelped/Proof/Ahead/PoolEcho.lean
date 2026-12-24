import Refine.PingoHelped.Proof.Ahead.PoolToss
/-! # Helpers ahead: Echo and the deposits -/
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
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live)
include c

omit [glaze_helped.Ext] c in
theorem horner_spec (l : Slice field.Fe) {v} (h : Holds l.val v) (x : U64) : pool.horner l x ⦃ r => Is r (v.mapIdx fun i a => a * (x.val : F) ^ i).sum ⦄ := by
  have len := h.length
  have cons (a : F) (w : List F) : ((a :: w).mapIdx fun i a => a * (x.val : F) ^ i).sum = (w.mapIdx fun i a => a * (x.val : F) ^ i).sum * x.val + a := by
    have : (w.mapIdx fun i a => a * (x.val : F) ^ (i + 1)) = (w.mapIdx fun i a => a * (x.val : F) ^ i).map (· * (x.val : F)) :=
      List.ext_getElem (by simp) fun i _ _ => by simp; ring
    rw [List.mapIdx_cons, List.sum_cons, this, List.sum_map_mul_right, add_comm]; simp
  unfold pool.horner pool.horner_loop
  refine index_loop _ (fun k (y : field.Fe) => Is y ((v.drop (v.length - k)).mapIdx fun i a => a * (x.val : F) ^ i).sum) _ _ _ _ (by simp)
    (by simpa using zero_is) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < l.val.length := by simpa using hi
    simp only [pool.horner_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pingo.small_spec x) fun f hf => ?_
    refine spec_bind (mul_is hy hf) fun g hg => ?_
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    have eb : b.val = v.length - (i.val + 1) := by simp at ha; omega
    have g1 := h.get b.val (by omega)
    rw [← hu, getElem!_pos v _ (by omega)] at g1
    refine spec_bind (add_is hg g1) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [← eb, List.drop_eq_getElem_cons (by omega), cons, show b.val + 1 = v.length - i.val by omega]
  · intro it it' y e hy
    simp only [pool.horner_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [len] using hy⟩

omit [glaze_helped.Ext] c in
theorem tops_spec (l : alloc.vec.Vec glaze_helped.ahead.Roots) : pool.tops l ⦃ r => r.val = l.val.map (·.roots) ⦄ := by
  have big : l.val.length ≤ Usize.max := l.property
  unfold pool.tops pool.tops_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec glaze_helped.ahead.Roots × alloc.vec.Vec (alloc.vec.Vec Digest)) => x.1.val.length = l.val.length ∧
    x.1.val.drop k = l.val.drop k ∧ x.2.val = (l.val.take k).map (·.roots)) _ _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < l.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    have lb : b.val.length = i.val := by rw [h3]; simp; omega
    simp only [pool.tops_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨r, back, hr, hb⟩
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    step as ⟨o, ho⟩
    have same : a.val[i.val] = l.val[i.val] := by
      have := List.getElem_of_eq h2 (i := 0) (by simp; omega)
      simpa using this
    refine ⟨_, rfl, by simp [hb, h1], ?_, by rw [List.take_succ_eq_append_getElem hi, List.map_append, ← h3, ho, hr, same]; rfl⟩
    have := congrArg (List.drop 1) h2
    simp only [List.drop_drop] at this
    simpa [hb, List.drop_set_of_lt] using this
  · rintro it it' ⟨a, b⟩ e ⟨-, -, h3⟩
    simp only [pool.tops_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by simpa using h3⟩

omit [glaze_helped.Ext] c in
theorem put_length (τ : Tower) (v : List τ.E) : (v.flatMap τ.put).length = 32 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.flatMap_cons, List.length_append, ih, Tower.put, le_length, List.length_cons]; ring
omit [glaze_helped.Ext] c in
theorem putFs_length (v : List F) : (v.flatMap putF).length = 32 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.flatMap_cons, List.length_append, ih, putF, le_length, List.length_cons]; ring

/-- Values of both fields are appended. -/
theorem both_spec {δ : Type} (x) {v} (h : HoldBoth H.τ x v) (out : alloc.vec.Vec U8) (ho : out.val.length + 32 * (v.1.length + v.2.length) < 2 ^ 40)
    (f : alloc.vec.Vec U8 → Result δ) (Q : δ → Prop) (hf : ∀ o, bytes o.val = bytes out.val ++ H.both v →
      o.val.length = out.val.length + 32 * (v.1.length + v.2.length) → f o ⦃ Q ⦄) : (do
      let v1 ← values.write (alloc.vec.Vec.deref x.1.val)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (alloc.vec.Vec.deref v1)
      let out2 ← pool.write_big (alloc.vec.Vec.deref x.2.val) out1
      f out2) ⦃ Q ⦄ := by
  have mx := c.c.words.max
  refine spec_bind (write_spec c.c.words _ (by rw [deref_val]; exact h.1) (by omega)) fun w hw => ?_
  have lw : w.val.length = 32 * v.1.length := by rw [← putFs_length, ← hw, bytes_length]
  have : out.val.length + (alloc.vec.Vec.deref w).val.length ≤ Usize.max := by rw [deref_val]; omega
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => o.val = out.val ++ w.val) ?_ fun o ho' => ?_
  · step as ⟨o, ho'⟩; simpa using ho'
  refine spec_bind (write_big_spec c.c.words H.τ _ (by rw [deref_val]; exact h.2) o (by simp [ho']; omega)) fun o2 h2 => hf o2 ?_ ?_
  · rw [h2, ho', bytes_append, hw, Holder.both, List.append_assoc]
  · have := congrArg List.length h2
    rw [List.length_append, put_length, bytes_length, bytes_length, ho', List.length_append] at this
    omega

theorem add_deposits_spec {z} (hz : IsSizes z Γ H.Z) {held pid μ} (k : Keeps H.rig (partsOf key) H.Z z held pid μ) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 20) :
    pool.add_deposits (partsOf key) z held out ⦃ r => bytes r.val = bytes out.val ++ (range H.Z.series).flatMap (fun s => H.both (ofSeries H.rig H.Z pid μ s)) ++
      (range H.key.blocks).flatMap fun b => (ofBlock H.rig pid b H.Z.attempts).flatMap H.τ.put ⦄ := by
  have mx := c.c.words.max
  have f := c.c.facts
  obtain ⟨n1, n2, n3, n4, -, -⟩ := c.fine
  obtain ⟨-, z1, z2, z3, -⟩ := id hz
  have big : H.Z.ofSeries Γ ≤ 17 * 344 := Nat.mul_le_mul (by omega) (by unfold Form.places; split <;> omega)
  unfold pool.add_deposits
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => o.val.length < 2 ^ 36 ∧
    bytes o.val = bytes out.val ++ (range H.Z.series).flatMap fun s => H.both (ofSeries H.rig H.Z pid μ s)) ?_ fun o ⟨l1, e1⟩ => ?_
  · unfold pool.add_deposits_loop0
    refine index_loop _ (fun n (o : alloc.vec.Vec U8) => o.val.length ≤ 2 ^ 20 + 2 ^ 18 * n ∧
      bytes o.val = bytes out.val ++ (range n).flatMap fun s => H.both (ofSeries H.rig H.Z pid μ s)) _ _ _ _ (by simp) ⟨by simp; omega, by simp⟩ ?_ ?_
    · intro s it it' o hs e ⟨h1, h2⟩
      simp only [pool.add_deposits_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (screens_spec (c.rigged hz) k s) fun a ha => ?_
      refine spec_bind (of_series_spec (c.rigged hz) k s (by omega) a ha) fun x hx => ?_
      obtain ⟨-, -, -, -, g1, g2, -⟩ := lengths_of H.rig f.2.1 H.Z pid μ s.val 0 0
      refine both_spec c x hx o (by omega) _ _ fun o2 q1 q2 => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [q1, h2, List.range_succ, List.flatMap_append, List.append_assoc]; simp
    · intro it it' o e ⟨h1, h2⟩
      simp only [pool.add_deposits_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by omega, z1 ▸ h2⟩
  have : z.series.val * z.blocks.val ≤ Usize.max := by rw [z1, z2]; omega
  step as ⟨m, hm⟩
  rw [z1, z2] at hm
  unfold pool.add_deposits_loop1
  refine index_loop _ (fun n (o2 : alloc.vec.Vec U8) => o2.val.length ≤ 2 ^ 36 + 2 ^ 21 * n ∧
    bytes o2.val = bytes o.val ++ (range n).flatMap fun b => (ofBlock H.rig pid b H.Z.attempts).flatMap H.τ.put) _ _ _ _ (by simp) ⟨by simp; omega, by simp⟩ ?_ ?_
  · intro b it it' o2 hb e ⟨h1, h2⟩
    simp only [pool.add_deposits_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (of_block_spec (c.rigged hz) k b z.attempts z3.le) fun x hx => ?_
    obtain ⟨-, -, -, -, -, -, g⟩ := lengths_of H.rig f.2.1 H.Z pid μ 0 b.val H.Z.attempts
    rw [z3] at hx
    refine spec_bind (write_big_spec c.c.words H.τ _ (by rw [deref_val]; exact hx) o2 (by simp; omega)) fun o3 q => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length q
      rw [List.length_append, put_length, bytes_length, bytes_length] at this
      omega
    · rw [q, h2, List.range_succ, List.flatMap_append, List.append_assoc]; simp
  · intro it it' o2 e ⟨h1, h2⟩
    simp only [pool.add_deposits_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h2, e1, hm]⟩

variable {p s} (h : Stands key H O live p s)
include h
theorem echo_step (x : Slice U8) : Runs (pool.Pool.echo p x) (Holder.pooling H.echo (bytes x.val) s) (Gave (Stands key H O live)) := by
  obtain ⟨hk, hz, hs⟩ := h
  have en : Stands key H O live { p with stage := .Ended } .ended := ⟨hk, hz, trivial⟩
  have f := c.c.facts
  have mx := c.c.words.max
  have n := hz.2.2.2.2.2.1
  have pl : (partsOf key).place.val = H.K.j := c.place
  have jT := H.K.j.2
  unfold pool.Pool.echo
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at hs <;> cases s <;>
    first | exact hs.elim | exact gave_err en _ | skip
  rename_i q t roots y _ pt m
  obtain ⟨a, pt'⟩ := t
  obtain ⟨hr, rfl, hp, hm, lm⟩ := hs
  obtain ⟨r1, r2, r3, r4, kp, -⟩ := hr [] []
  dsimp only at r1 r2 r3 r4 kp hp
  simp only [arc_deref, bind_tc_ok, hk, Holder.pooling, Holder.echo, run_bind, run_get, run_sure, Option.bind_eq_bind, Option.bind_some, parts_eq', lift]
  refine Runs.step (spec_mono (read_spec c.c.words x p.z.signers (by omega)) fun r hr' => ?_)
  rw [n] at hr'
  have xl : ∀ v, getAll Γ.row.active (bytes x.val) = .ok v → x.val.length = 32 * Γ.row.active := fun v hv => by
    unfold getAll at hv
    by_contra q
    rw [if_neg (by rwa [bytes_length])] at hv
    cases hv
  generalize getAll Γ.row.active (bytes x.val) = g at hr' xl
  rcases r with u | u <;> rcases g with v | v <;> first | exact hr'.elim | skip
  swap
  · cases (show u = v from hr')
    simp only [branch_err, bind_tc_ok, residual_err]; exact gave_err en _
  have xl := xl v rfl
  simp only [branch_ok, bind_tc_ok, Except.map, run_need]
  have ec : (UScalar.cast .U64 (partsOf key).place).val = H.K.j := by rw [UScalar.cast_val_eq, pl]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  refine Runs.step ?_
  step as ⟨i, hi⟩
  refine Runs.step (spec_mono (horner_spec (alloc.vec.Vec.deref u) (by rw [deref_val]; exact hr'.1) i) fun val hv => ?_)
  rw [hi, ec, Nat.cast_add, Nat.cast_one] at hv
  have ne : core.cmp.PartialEq.ne.trait_default field.Fe.Insts.CoreCmpPartialEqFe val pt' ⦃ b => (b = true ↔ fe val ≠ fe pt') ⦄ := by
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    step with eq_spec val pt' hv.1 hp.1 as ⟨b, hb⟩
    rw [Ne, ← hb]; simp
  refine Runs.step (spec_mono ne fun b hb => ?_)
  rw [hv.2, hp.2] at hb
  split
  · rw [if_neg (hb.1 ‹_›)]; exact gave_err en _
  rw [if_pos (not_not.1 fun a => ‹¬ _› (hb.2 a))]
  have cl : q.coins.masked.length ≤ 2 ^ 16 := by rw [alloc.vec.Vec.length, ← nats_length, r3, r4]; exact c.fine.2.2.2.2.2
  refine Runs.step (spec_mono (turn_name_spec c.c.laws c.c.words a q.coins x (by omega) (by show x.val.length < _; omega)) fun tr ht => ?_)
  rw [r2, r3] at ht
  refine Runs.step (spec_mono (show _ ⦃ fun _ => True ⦄ from ?_) fun i2 _ => ?_)
  · unfold pool.Pool.echo_len
    rw [signs_spec c (q := { p with stage := .Ended }) hk hz, bind_tc_ok]
    split
    · step
    · step as ⟨j, hj⟩
      refine spec_bind (sizes_spec c.c.words c.row hz).2.2.2.2.2.2.2.2 fun d hd => ?_
      step
  refine Runs.step (spec_mono (add_tags_spec c hz q.pid tr _ rfl) fun out ⟨lo, eo⟩ => ?_)
  rw [r1, ht] at eo
  refine Runs.step ?_; step
  refine Runs.step (spec_mono (of_pool_spec (c.rigged hz) kp) ?_)
  rintro ⟨one, tw⟩ hb'
  obtain ⟨g1, g2, -⟩ := lengths_of H.rig f.2.1 H.Z y.pid y.μ 0 0 0
  simp only [uncurry_apply_pair, signs_spec c (q := { p with stage := .Ended }) hk hz, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, Option.bind_some]
  by_cases g : Signs H.rig
  · simp only [g, decide_true, if_true]
    refine Runs.some (y := (Except.ok _, _)) ?_
    refine spec_bind (kappas_spec c.c.words (alloc.vec.Vec.deref roots) (by rw [deref_val]; exact hm) (by rw [lm g]; omega) (alloc.vec.Vec.deref one.val)
      (by rw [deref_val]; exact hb'.1) (by rw [g1, lm g])) fun ka hka => ?_
    have l1 : 0 < one.val.val.length := by rw [hb'.1.length, g1]; omega
    step as ⟨f1, hf1⟩
    refine spec_bind (tops_spec roots) fun v3 hv3 => (spec_ok _).2 ⟨eo, hk, hz, g, hr _ _, ht, ?_, lm g, fun w hw => ?_, ?_, hb'.2, hka⟩
    · rw [hv3, List.map_map]
      exact List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (hm.imp fun _ _ h => h.2.1)))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact (hm.get (hm.length_eq ▸ hi) hi).2.2
    · have := hb'.1.get 0 l1
      rw [← hf1] at this
      exact ⟨by simpa [alloc.slice.Slice.into_vec] using this.1, by simpa [alloc.slice.Slice.into_vec] using this.2⟩
  · simp only [g, decide_false, Bool.false_eq_true, if_false]
    refine Runs.some (y := (Except.ok _, _)) ?_
    have lo : out.val.length ≤ 2 ^ 10 := lo
    refine both_spec c (one, tw) hb' out (by omega) _ _ fun o q1 q2 => ?_
    refine spec_bind (add_deposits_spec c hz kp o (by omega)) fun o4 h4 => (spec_ok _).2 ⟨?_, en⟩
    show bytes o4.val = _
    rw [h4, q1, eo]

end Refine.PingoHelped.Ahead
