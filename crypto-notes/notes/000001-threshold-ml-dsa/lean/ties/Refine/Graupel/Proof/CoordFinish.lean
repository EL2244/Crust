import Refine.Graupel.Proof.CoordReturn
import Refine.Graupel.Proof.CoordOpen
import Refine.Graupel.Proof.Shares
/-! # The coordinator forms z and the signatures -/
noncomputable section
namespace Refine.Graupel.Coord
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
set_option maxRecDepth 20000
variable (C : Setting)
theorem centred_int (y : ℤ) : ((y : Fq)).valMinAbs = (y + 4190208) % 8380417 - 4190208 := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨(ZMod.intCast_eq_intCast_iff' _ _ _).2 ?_, ?_⟩
  · show y % (8380417 : ℕ) = _ % (8380417 : ℕ); omega
  · show _ ∈ Set.Ioc (-((8380417 : ℕ) : ℤ)) (8380417 : ℕ); constructor <;> omega
theorem rem_spec (x y : I64) (h : y.val = 8380417) : core.num.I64.rem_euclid x y ⦃ r => r.val = x.val % 8380417 ⦄ := by
  unfold core.num.I64.rem_euclid
  rw [if_neg (by omega), h]
  have := IScalar.tryMk_eq .I64 (x.val % 8380417)
  cases e : IScalar.tryMk .I64 (x.val % 8380417) <;> rw [e] at this <;> simp_all [IScalar.inBounds] <;> omega
theorem nats_get {n m : ℕ} {ty} {l : List (UScalar ty)} {v : Fin n → ZMod m} (h : nats l = vals v) (i : Fin n)
    (hi : i.val < l.length) : l[i.val].val = (v i).val := by
  have := congrArg (·[i.val]?) h
  simpa only [nats, vals, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_ofFn, i.2, dif_pos, Option.map_some,
    Option.some.injEq] using this
theorem ints_get {n : ℕ} {ty} {l : List (IScalar ty)} {v : Fin n → ℤ} (h : IntsAre l v) (i : Fin n)
    (hi : i.val < l.length) : l[i.val].val = v i := by
  have := congrArg (·[i.val]?) h
  simpa only [ints, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_ofFn, i.2, dif_pos, Option.map_some,
    Option.some.injEq] using this
instance : NeZero (2 ^ 8 * q) := ⟨by decide⟩
theorem hcast_val (x : U64) (h : x.val < 2 ^ 62) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp) (by simp; omega)

theorem centred_spec (z : Slice U64) (off : Slice I64) (u : ResponseShare) (k : Fin 8192) (hz : nats z.val = vals u)
    (ho : IntsAre off.val (shift k)) : coordinator.centred z off ⦃ r =>
      IntsAre r.val (centred (fun i => (((u i).val + 128) / 256 : ℕ) + shift k i : Vec 5 Fq)) ⦄ := by
  have := usize_big
  have lz : z.val.length = 1280 := by rw [← Rust.nats_length, hz, vals_length]
  have lo : off.val.length = 1280 := ho.length
  have e8 : session.GUARD.val = 8 := by simp [session.GUARD]
  unfold coordinator.centred
  step with q_spec as ⟨i, hi⟩
  step as ⟨qq, hq⟩
  have eq : qq.val = 8380417 := by rw [hq, hcast_val _ (by rw [hi]; decide), hi]; rfl
  step with len_l_spec as ⟨i1, hi1⟩
  step with len_l_spec as ⟨i2, hi2⟩
  unfold coordinator.centred_loop
  refine index_loop _ (fun n r => ints r.val = (List.ofFn (centred (fun i => (((u i).val + 128) / 256 : ℕ) + shift k i :
    Vec 5 Fq))).take n) _ _ _ _ (by simp) (by simp [ints, alloc.vec.Vec.with_capacity, -List.ofFn_succ]) ?_ ?_
  · intro n it it' out hn' hn e
    have l0 : out.val.length = n.val := by
      rw [← ints_length, e, List.length_take, List.length_ofFn]; omega
    have b1 := nats_get hz ⟨n.val, by omega⟩ (by dsimp only; omega)
    have b2 := ints_get ho ⟨n.val, by omega⟩ (by dsimp only; omega)
    have b3 : (u ⟨n.val, by omega⟩).val < 2 ^ 8 * 8380417 := ZMod.val_lt _
    have b4 : |shift k ⟨n.val, by omega⟩| ≤ 1 := by unfold shift; split_ifs <;> simp
    rw [abs_le] at b4
    dsimp only at b1 b2
    simp only [coordinator.centred_loop.body, hn, bind_tc_ok]
    step as ⟨j1, h1⟩
    step as ⟨j2, h2⟩
    step as ⟨j3, h3, _⟩
    have e3 : j3.val = 128 := by rw [h3, h2, e8]; simp [U64.size, U64.numBits]
    step as ⟨j4, h4⟩
    step as ⟨j5, h5, _⟩
    have e5 : j5.val = ((u ⟨n.val, by omega⟩).val + 128) / 256 := by
      rw [h5, h4, h1, b1, e3, e8, Nat.shiftRight_eq_div_pow]
    step as ⟨rd, hr⟩
    have er : rd.val = j5.val := by rw [hr, hcast_val _ (by omega)]
    step as ⟨j6, h6⟩
    step as ⟨j7, h7⟩
    step as ⟨j8, h8⟩
    have e8 : j8.val = 4190208 := by rw [h8, eq]; decide
    step as ⟨j9, h9⟩
    refine spec_bind (rem_spec _ _ eq) fun j10 h10 => ?_
    step as ⟨j11, h11⟩
    have e11 : j11.val = 4190208 := by rw [h11, eq]; decide
    step as ⟨j12, h12⟩
    step as ⟨o, ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', ints, List.map_append, ← ints, e, List.take_add_one, List.getElem?_ofFn, dif_pos (by omega)]
    refine congrArg (fun v => _ ++ [v]) (?_ : j12.val = ZMod.valMinAbs _)
    rw [h12, h10, h9, h7, e11, e8, er, e5, h6, b2, ← centred_int]; push_cast; rfl
  · intro it it' out hn e
    simp only [coordinator.centred_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, e.trans (List.take_of_length_le (by rw [List.length_ofFn]; omega))⟩

theorem unmask_z_spec (n : Usize) (z : alloc.vec.Vec U64) (mask : zeroize.Zeroizing (alloc.vec.Vec U64)) (u v : ResponseShare)
    (hn : n.val = 1280) (hz : nats z.val = vals u) (hm : nats mask.val.val = vals v) :
    coordinator.Returned.response_loop0_loop0 ⟨0#usize, n⟩ z mask ⦃ r => nats r.val = vals (u - v) ⦄ := by
  have lm : mask.val.val.length = 1280 := by rw [← Rust.nats_length, hm, vals_length]
  unfold coordinator.Returned.response_loop0_loop0
  refine index_loop _ (fun k r => nats r.val = vals (fun i => if i.val < k then u i - v i else u i : ResponseShare))
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro k it it' w hk hn' e
    have lw : w.val.length = 1280 := by rw [← Rust.nats_length, e, vals_length]
    have b1 := nats_get e ⟨k.val, by omega⟩ (by dsimp only; omega)
    have b2 := nats_get hm ⟨k.val, by omega⟩ (by dsimp only; omega)
    simp only [lt_irrefl, if_false] at b1 b2
    simp only [coordinator.Returned.response_loop0_loop0.body, hn', bind_tc_ok,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with z_share_spec as ⟨i3, h3⟩
    refine spec_bind (sub_mod_spec i1 i2 i3 (by rw [h3]; unfold Fit; decide) (by rw [h1, b1, h3]; exact ZMod.val_lt _)
      (by rw [h2, b2, h3]; exact (ZMod.val_lt _).le)) fun i4 h4 => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb]
    refine List.ext_getElem (by simp [lw, vals_length]) fun i l1 l2 => ?_
    have hi : i < 1280 := by rwa [vals_length] at l2
    simp only [nats, vals, alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_set, List.getElem_ofFn]
    split <;> rename_i h
    · subst h
      rw [if_pos (by omega), h4, h1, h2, b1, b2, h3, sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', Nat.add_mod_mod,
        Nat.add_sub_assoc (ZMod.val_lt _).le]
    · rw [nats_get e ⟨i, hi⟩ (by dsimp only; omega)]
      simp only [show i < k.val + 1 ↔ i < k.val by omega]
  · intro it it' w hn' e
    simp only [coordinator.Returned.response_loop0_loop0.body, hn', bind_tc_ok]
    refine ⟨_, rfl, e.trans (congrArg vals (funext fun i => if_pos (by have := i.2; omega)))⟩

theorem unmask_all_z_spec (n : Usize) (rid : Str 64#usize) (live : coordinator.Live) (signers : alloc.vec.Vec U8)
    (l : lock.Layout) (lk z : alloc.vec.Vec U64) (t : Task) (a : Attempt) (v : LockShare) (u : ResponseShare)
    (hn : n.val = #t.signers) (hs : bytes signers.val = numbers t.signers) (hl : IsLayout l #t.signers)
    (ha : live.number.val = a.val) (hv : nats lk.val = (vals v).take (lockPlaces #t.signers)) (hz : nats z.val = vals u) :
    @coordinator.Returned.response_loop0 C.X ⟨0#usize, n⟩ rid live signers l.bits l.own l.count lk z ⦃ r => r.1 = live ∧
      nats r.2.val = vals (u - ∑ j ∈ t.signers, C.O (.zMask (dig rid) a j (readString t j v))) ⦄ := by
  have ls : signers.val.length = #t.signers := by rw [← bytes_length, hs, numbers_length]
  unfold coordinator.Returned.response_loop0
  refine index_loop _ (fun k r => nats r.val = vals (u - ∑ j ∈ t.signers with place t.signers j < k,
    C.O (.zMask (dig rid) a j (readString t j v)))) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro k it it' w hk hn' e
    obtain ⟨j, hj, hp⟩ := exists_place (S := t.signers) (k := k.val) (by omega)
    simp only [coordinator.Returned.response_loop0.body, hn', bind_tc_ok]
    step as ⟨i3, h3⟩
    refine spec_bind (read_key_spec _ k _ t j v hl hj hp.symm (by rwa [Rust.deref_val])) fun key hkey => ?_
    refine spec_bind (z_mask_spec C rid _ i3 _ a j _ ha (h3 ▸ names_at hs hj hp _) (by rw [Rust.deref_val]; exact hkey))
      fun mask hm => ?_
    step with len_l_spec as ⟨i4, h4⟩
    refine spec_bind (unmask_z_spec i4 w mask _ _ h4 e hm) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, ← hp, filter_succ hj, sum_insert (by simp), sub_sub, add_comm]
  · intro it it' w hn' e
    simp only [coordinator.Returned.response_loop0.body, hn', bind_tc_ok]
    exact ⟨_, rfl, rfl, by rw [e, hn, filter_all]⟩

/-- The bytes of the shares of the lock and of z, for this many signers. -/
abbrev encR (n : ℕ) (v : LockShare × ResponseShare) : Bytes :=
  pack (2 ^ 11) ((vals v.1).take (lockPlaces n)) ++ pack (2 ^ 8 * q) (vals v.2)
abbrev lockLength (n : ℕ) : ℕ := (lockPlaces n * 11 + 7) / 8
theorem size11 : (2 ^ 11 - 1 : ℕ).size = 11 := by decide +kernel
theorem sizeZ : (2 ^ 8 * q - 1).size = 31 := by decide +kernel
theorem lockPlaces_le {n : ℕ} (h : n ≤ 128) : lockPlaces n ≤ 64 * 256 := by unfold lockPlaces; split_ifs <;> omega
theorem lock_length {n : ℕ} (h : n ≤ 128) (v : LockShare) :
    (pack (2 ^ 11) ((vals v).take (lockPlaces n))).length = lockLength n := by
  rw [pack_length, size11, List.length_take, vals_length, min_eq_left (lockPlaces_le h)]
theorem encR_length {n : ℕ} (h : n ≤ 128) (v : LockShare × ResponseShare) : (encR n v).length = lockLength n + 4960 := by
  rw [List.length_append, lock_length h, pack_length, sizeZ, vals_length]
theorem split_part {u v z : Bytes} {a b c : ℕ} (h : u.length = b) :
    u ++ v = part z a (b + c) ↔ u = part z a b ∧ v = part z (a + b) c := by
  refine ⟨fun e => ⟨?_, ?_⟩, fun ⟨e1, e2⟩ => by rw [e1, e2, part, part, part, List.take_add, List.drop_drop]⟩
  · rw [← List.take_left' (l₂ := v) h, e, part, List.take_take, min_eq_left (by omega)]
  · rw [← List.drop_left' (l₁ := u) (l₂ := v) h, e, part, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

theorem response_spec (st : coordinator.Returned) (x : Replies) (k each len : Usize) (t : Task) (a : Attempt) (o : Fin 8192)
    (n : ℕ) (ht : C.HoldsTask st.picked.batch.task t) (hk : k.val < st.picked.live.val.length) (hn : k.val < n) (hn' : n ≤ 56)
    (ha : st.picked.live.val[k.val].number.val = a.val) (ho : st.picked.live.val[k.val].pick.offset.val = o.val)
    (hl : len.val = lockLength #t.signers) (he : each.val = lockLength #t.signers + 4960)
    (hs : Sized x t.signers (each.val * n)) : @coordinator.Returned.response C.X st x k each len ⦃ out =>
      (∀ y : Party → LockShare × ResponseShare, (∀ j ∈ t.signers,
        encR #t.signers (y j) = part (msg x t.signers j) (each.val * k.val) each.val) →
        ∃ z, out = .Ok z ∧ IntsAre z.val (centred (response C.O t (dig st.picked.id) a o y))) ∧
      ((¬ ∀ j ∈ t.signers, ∃ v, encR #t.signers v = part (msg x t.signers j) (each.val * k.val) each.val) →
        out = .Err .Malformed) ⦄ := by
  have := usize_big; have hc := card_le t.signers; have ls := ht.length
  have := lockPlaces_le hc
  have b1 : each.val * (k.val + 1) ≤ each.val * n := Nat.mul_le_mul_left _ hn
  have b2 : each.val * n ≤ 30000 * 56 := Nat.mul_le_mul (by simp only [lockLength] at he; omega) hn'
  rw [Nat.mul_succ] at b1
  have sp (j : Party) (v : LockShare × ResponseShare) :
      encR #t.signers v = part (msg x t.signers j) (each.val * k.val) each.val ↔
      pack (2 ^ 11) ((vals v.1).take (lockPlaces #t.signers)) =
        part (msg x t.signers j) (each.val * k.val) (lockLength #t.signers) ∧ pack (2 ^ 8 * q) (vals v.2) =
        part (msg x t.signers j) (each.val * k.val + lockLength #t.signers) 4960 := by
    rw [← split_part (lock_length hc v.1), ← he]
  unfold coordinator.Returned.response
  step as ⟨live, hlive⟩
  refine spec_bind (layout_of_spec _ (by scalar_tac)) fun lay hlay => ?_
  rw [show st.picked.batch.task.signers.len.val = #t.signers by scalar_tac] at hlay
  step as ⟨i1, h1⟩
  step with modulus_spec as ⟨i2, h2⟩
  refine spec_bind (sum_spec x i1 lay.count i2 t.signers (64 * 256) (2 ^ 11) _ h2 (by simp [Fit]) (by omega)
    (by rw [hlay.2.2]; omega) (by rw [hlay.2.2]; omega) hs (by rw [size11, hlay.2.2, h1]; simp only [lockLength] at he; omega))
    fun r hr => ?_
  simp only [size11, hlay.2.2, h1] at hr
  by_cases g1 : ∀ j ∈ t.signers, ∃ v : LockShare, pack (2 ^ 11) ((vals v).take (lockPlaces #t.signers)) =
      part (msg x t.signers j) (each.val * k.val) (lockLength #t.signers)
  swap
  · obtain rfl := hr.2 g1
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun y hy => absurd (fun j hj => ⟨_, ((sp j _).1 (hy j hj)).1⟩) g1, fun _ => rfl⟩
  choose! u hu using g1
  obtain ⟨lk, rfl, -⟩ := hr.1 u hu
  simp only [branch_ok, bind_tc_ok]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step with len_l_spec as ⟨i5, h5⟩
  step with z_share_spec as ⟨i6, h6⟩
  refine spec_bind (sum_spec x i4 i5 i6 t.signers (5 * 256) (2 ^ 8 * q) _ h6 (by unfold Fit; decide) (by decide)
    (by omega) (by omega) hs (by rw [sizeZ]; omega)) fun r1 hr1 => ?_
  simp only [sizeZ, h5, h4, h3, hl, List.take_of_length_le (le_of_eq (vals_length (n := 5 * 256) _)),
    show (1280 * 31 + 7) / 8 = 4960 by norm_num] at hr1
  by_cases g2 : ∀ j ∈ t.signers, ∃ v : ResponseShare, pack (2 ^ 8 * q) (vals v) =
      part (msg x t.signers j) (each.val * k.val + lockLength #t.signers) 4960
  swap
  · obtain rfl := hr1.2 g2
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun y hy => absurd (fun j hj => ⟨_, ((sp j _).1 (hy j hj)).2⟩) g2, fun _ => rfl⟩
  choose! v hv using g2
  obtain ⟨z, rfl, -⟩ := hr1.1 v hv
  simp only [branch_ok, bind_tc_ok]
  have good j hj := (sp j (u j, v j)).2 ⟨hu j hj, hv j hj⟩
  refine spec_mono (spec_forall ⟨fun j => (u j, v j), good⟩ fun y hy => ?_)
    fun out h => ⟨h, fun h => absurd (fun j hj => ⟨_, good j hj⟩) h⟩
  obtain ⟨_, e1, hlk⟩ := hr.1 (fun j => (y j).1) fun j hj => ((sp j _).1 (hy j hj)).1
  obtain ⟨_, e2, hz⟩ := hr1.1 (fun j => (y j).2) fun j hj => ((sp j _).1 (hy j hj)).2
  cases e1; cases e2
  refine spec_bind (unmask_all_z_spec C _ _ live _ lay lk z t a _ _ (by simpa using ls) ht.2.1 hlay (hlive ▸ ha) hlk hz) ?_
  rintro ⟨lv, z'⟩ ⟨e, hz'⟩
  simp only [Std.uncurry]
  refine spec_bind (shift_spec _ o (by rw [show lv = live from e, hlive]; exact ho)) fun s hs' => ?_
  refine spec_bind (centred_spec _ _ _ o (by rw [Rust.deref_val]; exact hz') (by rwa [Rust.deref_val])) fun r hr =>
    (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [← Finset.sum_sub_distrib] at hr
  exact hr

theorem bestOffset_val {x : pick.Pick} {μ : Bytes} {w : Rounded} {j : Fin 16} (h : C.HoldsPick x μ w j) :
    x.offset.val = (bestOffset C.p.table.A w j).val := h.1
/-- The value z of a live attempt. -/
def zOf (rid : Digest) (t : Task) (live : Setting.Picks) (y : Party → ByAttempt (LockShare × ResponseShare)) (a : Attempt) :
    Option (List ℤ) := (live a).map fun (w, j) =>
  List.ofFn (centred (response C.O t rid a (bestOffset C.p.table.A w j) fun i => (y i a).getD 0))

theorem responses_loop_spec (st : coordinator.Returned) (t : Task) (bodies : Bodies) (U : Finset Attempt) (live : Setting.Picks)
    (x : Replies) (len each : Usize) (base : alloc.vec.Vec (alloc.vec.Vec I64)) (h : C.Picked st.picked t bodies U live)
    (hb : base.val = []) (hl : len.val = lockLength #t.signers) (he : each.val = lockLength #t.signers + 4960)
    (hs : Sized x t.signers (each.val * #(support live))) :
    @coordinator.Returned.responses_loop C.X ⟨0#usize, st.picked.live.len⟩ st.picked.batch.task.id st.picked.batch.task.blocks
      st.picked.batch.task.signers st.picked.batch.id st.picked.batch.key st.picked.batch.offsets st.picked.batch.reply
      st.picked.batch.unused st.picked.id st.picked.mu st.picked.live x len each base true ⦃ r =>
      (r.2 ↔ ∀ a ∈ support live, ∀ j ∈ t.signers,
        ∃ v, encR #t.signers v = part (msg x t.signers j) (each.val * place (support live) a) each.val) ∧
      ∀ y : Party → ByAttempt (LockShare × ResponseShare), (∀ a ∈ support live, ∀ j ∈ t.signers,
        encR #t.signers ((y j a).getD 0) = part (msg x t.signers j) (each.val * place (support live) a) each.val) →
        r.1.val.map (ints ·.val) = entries (zOf C (dig st.picked.id) t live y) ⦄ := by
  have ll := live_length C h
  have := usize_big; have := card_attempts (support live)
  unfold coordinator.Returned.responses_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec I64) × Bool) => r.1.val.length ≤ k ∧
      (r.2 ↔ ∀ a ∈ support live, place (support live) a < k → ∀ j ∈ t.signers,
        ∃ v, encR #t.signers v = part (msg x t.signers j) (each.val * place (support live) a) each.val) ∧
      ∀ y : Party → ByAttempt (LockShare × ResponseShare), (∀ a ∈ support live, ∀ j ∈ t.signers,
        encR #t.signers ((y j a).getD 0) = part (msg x t.signers j) (each.val * place (support live) a) each.val) →
        r.1.val.map (ints ·.val) = ((support live).sort.take k).filterMap (zOf C (dig st.picked.id) t live y))
      _ _ _ _ (by simp) (by simp [hb]) ?_ ?_
  · rintro k it it' ⟨out, read⟩ hi hn ⟨el, e1, e2⟩
    dsimp only at el e1 e2
    have hk : k.val < st.picked.live.val.length := by scalar_tac
    obtain ⟨a, ha, hp, w, j, hv, hnum, hpick⟩ := live_at C h hk
    simp only [coordinator.Returned.responses_loop.body, hn, bind_tc_ok]
    refine spec_bind (response_spec C st x k each len t a _ _ h.1.1 hk (ll ▸ hk) (by omega) hnum (bestOffset_val C hpick)
      hl he hs) fun z hz => ?_
    rw [← hp] at hz
    by_cases hg : ∀ j ∈ t.signers,
        ∃ v, encR #t.signers v = part (msg x t.signers j) (each.val * place (support live) a) each.val
    · have en := step_all ha hp e1 (iff_of_true rfl hg)
      choose! u hu using hg
      obtain ⟨z, rfl, -⟩ := hz.1 u hu
      refine spec_bind (Pₘ := fun b => b = (read && true)) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by dsimp only; rw [ho]; simp; omega, en, fun y hy => ?_⟩
      obtain ⟨_, e3, ez⟩ := hz.1 (fun i => (y i a).getD 0) (hy a ha)
      cases e3
      dsimp only
      rw [ho, List.map_append, e2 y hy, ← hp, take_succ ha, List.filterMap_append]
      congr 1
      rw [List.filterMap_cons_some (f := zOf C (dig st.picked.id) t live y) (by rw [zOf, hv]; rfl)]
      exact congrArg (fun v => [v]) ez
    · have en := step_all (c := false) ha hp e1 (iff_of_false (by simp) hg)
      obtain rfl := hz.2 hg
      refine spec_bind (Pₘ := fun b => b = (read && false)) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, en, fun y hy => absurd (fun j hj => ⟨_, hy a ha j hj⟩) hg⟩
  · rintro it it' ⟨out, read⟩ hn ⟨-, e1, e2⟩
    simp only [coordinator.Returned.responses_loop.body, hn, bind_tc_ok]
    rw [show st.picked.live.len.val = #(support live) by scalar_tac] at e1 e2
    refine ⟨_, rfl, e1.trans ⟨fun h a ha => h a ha (place_lt ha), fun h a ha _ => h a ha⟩, fun y hy => ?_⟩
    rw [e2 y hy, take_all, entries_eq_sort (S := support live) fun a ha => by
      rw [zOf, Option.not_isSome_iff_eq_none.1 ((on_support live a).not.2 ha)]; rfl]

theorem responses_spec (st : coordinator.Returned) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (live : Setting.Picks)
    (x : Replies) (h : C.Picked st.picked t bodies unused live) : @coordinator.Returned.responses C.X st x ⦃ out =>
    let Fits (y : Party → ByAttempt (LockShare × ResponseShare)) := (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply #t.signers (.responseShares (y j))
    ((∀ y, ¬ Fits y) → out = .Err .Malformed) ∧ ∀ y, Fits y →
      ∃ l, out = .Ok l ∧ l.val.map (ints ·.val) = entries (zOf C (dig st.picked.id) t live y) ⦄ := by
  have ll := live_length C h
  have := usize_big; have := card_attempts (support live); have hc := card_le t.signers; have := lockPlaces_le hc
  have ls := h.1.1.length
  unfold coordinator.Returned.responses
  refine spec_bind (Pₘ := fun l => l.val = lockLength #t.signers) ?_ fun len hl => ?_
  · unfold session.lock_bytes
    refine spec_bind (layout_of_spec _ (by scalar_tac)) fun lay hlay => ?_
    rw [show st.picked.batch.task.signers.len.val = #t.signers by scalar_tac] at hlay
    step with modulus_spec as ⟨i, hi⟩
    refine spec_mono (length_spec _ _ (by omega) (by rw [hlay.2.2]; omega)) fun r hr => ?_
    rw [hr, hi, size11, hlay.2.2]
  have : len.val ≤ 25000 := by simp only [lockLength] at hl; omega
  step with z_bytes_spec as ⟨i1, h1⟩
  step as ⟨each, he⟩
  have he : each.val = lockLength #t.signers + 4960 := by omega
  have : each.val * st.picked.live.len.val ≤ 30000 * 56 := Nat.mul_le_mul (by omega) (by scalar_tac)
  step as ⟨i4, h4⟩
  have fits (y : Party → ByAttempt (LockShare × ResponseShare)) (hy : ∀ j, On (fun a => (live a).isSome) (y j))
      (hx : Sent x t.signers fun j => reply #t.signers (.responseShares (y j))) :
      Sized x t.signers (each.val * #(support live)) ∧ ∀ a ∈ support live, ∀ j ∈ t.signers,
        encR #t.signers ((y j a).getD 0) = part (msg x t.signers j) (each.val * place (support live) a) each.val := by
    have p j hj := Option.some.inj ((sent_iff.1 hx).2 j hj) ▸
      parts_of_fits (on_live.1 (hy j)) (encR #t.signers) each.val (fun v => he ▸ encR_length hc v) 0
    exact ⟨sized_iff.2 ⟨(sent_iff.1 hx).1, fun j hj => (p j hj).1⟩, fun a ha j hj => (p j hj).2 a ha⟩
  refine spec_bind (replies_of_spec x _ _ t.signers (by simpa using ls)) ?_
  rintro _ rfl
  rw [show i4.val = each.val * #(support live) by rw [h4, ← ll]; rfl]
  by_cases hs : Sized x t.signers (each.val * #(support live))
  swap
  · rw [if_neg hs]
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun y hy hx => absurd (fits y hy hx).1 hs⟩
  rw [if_pos hs]
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (responses_loop_spec C st t bodies unused live x len each _ h rfl hl he hs) ?_
  rintro ⟨out, read⟩ ⟨e1, e2⟩
  cases read
  · exact (spec_ok _).2 ⟨fun _ => rfl, fun y hy hx => absurd (e1.2 fun a ha j hj => ⟨_, (fits y hy hx).2 a ha j hj⟩) (by simp)⟩
  refine (spec_ok _).2 ⟨fun hn => ?_, fun y hy hx => ⟨_, rfl, e2 y (fits y hy hx).2⟩⟩
  obtain ⟨y, hy, ey⟩ := exists_fits (encR #t.signers) each.val 0 hs (e1.1 rfl)
  exact absurd ⟨fun j => on_live.2 (hy j), sent_iff.2 ⟨hs.1, fun j hj => congrArg some (ey j hj)⟩⟩ (hn y)

variable (V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes)
/-- The signature of a live attempt, if any. -/
def sigOf (rid : Digest) (μ : Bytes) (t : Task) (live : Setting.Picks) (y : Party → ByAttempt (LockShare × ResponseShare))
    (a : Attempt) : Option Bytes := (live a).bind fun (w, j) =>
  let k := bestOffset C.p.table.A w j
  V C.p.table.pk.encode μ (fix 48 (take 48 (C.O (.H (rankedPoints C.p.table.A μ w j)))))
    (centred (response C.O t rid a k fun i => (y i a).getD 0)) (roundedHigh (offsetPoint C.p.table.A w k))
theorem finish_loop_spec (st : coordinator.Picked) (t : Task) (bodies : Bodies) (U : Finset Attempt) (live : Setting.Picks)
    (l : alloc.vec.Vec (alloc.vec.Vec I64)) (y : Party → ByAttempt (LockShare × ResponseShare)) (hV : Stock C.X V)
    (h : C.Picked st t bodies U live) (hl : l.val.map (ints ·.val) = entries (zOf C (dig st.id) t live y)) :
    @coordinator.Returned.finish_loop C.X ⟨0#usize, st.live.len⟩ l st.batch st.mu st.live (alloc.vec.Vec.new _) ⦃ r =>
      r.1 = st.batch ∧ r.2.val.map (bytes ·.val) = entries (sigOf C V (dig st.id) (bytes st.mu.val) t live y) ⦄ := by
  have ll := live_length C h
  have := usize_big; have := card_attempts (support live)
  have on : On (· ∈ support live) (zOf C (dig st.id) t live y) := fun a => by simp only [zOf, Option.isSome_map]; exact on_support live a
  have lz : l.val.length = #(support live) := by rw [← entries_length on, ← hl, List.length_map]
  unfold coordinator.Returned.finish_loop
  refine index_loop _ (fun k r => r.val.length ≤ k ∧ r.val.map (bytes ·.val) =
    ((support live).sort.take k).filterMap (sigOf C V (dig st.id) (bytes st.mu.val) t live y)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hi hn ⟨el, e⟩
    have hk : k.val < st.live.val.length := by scalar_tac
    obtain ⟨a, ha, hp, w, j, hv, -, hpick⟩ := live_at C h hk
    simp only [coordinator.Returned.finish_loop.body, hn, bind_tc_ok, fips.PublicKey.impl.bytes]
    step as ⟨lv, hlv⟩
    step as ⟨z, hz⟩
    have ez := entries_place on ha
    rw [← hl, hp, List.getElem?_map, List.getElem?_eq_getElem (by omega), zOf, hv, ← hz] at ez
    subst hlv
    refine spec_bind (hV _ st.mu _ _ _ _ _ (by rw [Rust.deref_val]; exact Option.some.inj ez)
      (by rw [Rust.deref_val]; exact hpick.2.1)) fun o ho => ?_
    have es : sigOf C V (dig st.id) (bytes st.mu.val) t live y a = o.map (bytes ·.val) := by
      rw [ho, sigOf, hv, h.1.2.1.1, Rust.fixed, hpick.2.2.1]; rfl
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [e, ← hp, take_succ ha, List.filterMap_append, List.filterMap_cons_none es]; simp
    | some s =>
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by rw [ho]; simp; omega, ?_⟩
      rw [ho, List.map_append, e, ← hp, take_succ ha, List.filterMap_append, List.filterMap_cons_some es]; rfl
  · rintro it it' out hn ⟨-, e⟩
    simp only [coordinator.Returned.finish_loop.body, hn, bind_tc_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [e, show st.live.len.val = #(support live) by scalar_tac, take_all, entries_eq_sort (S := support live) fun a ha => by
      rw [sigOf, Option.not_isSome_iff_eq_none.1 ((on_support live a).not.2 ha)]; rfl]

theorem finish_spec (st : coordinator.Returned) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (live : Setting.Picks)
    (x : Replies) (hV : Stock C.X V) (h : C.Picked st.picked t bodies unused live) :
    @coordinator.Returned.finish C.X st x ⦃ out =>
    let Fits (y : Party → ByAttempt (LockShare × ResponseShare)) := (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply #t.signers (.responseShares (y j))
    ((∀ y, ¬ Fits y) → out = .Err .Malformed) ∧ ∀ y, Fits y → ∃ l, out = .Ok (st.picked.batch, l) ∧
      l.val.map (bytes ·.val) = entries (sigOf C V (dig st.picked.id) (bytes st.picked.mu.val) t live y) ⦄ := by
  unfold coordinator.Returned.finish
  refine spec_bind (responses_spec C st t bodies unused live x h) fun r hr => ?_
  by_cases hy : ∃ y : Party → ByAttempt (LockShare × ResponseShare), (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply #t.signers (.responseShares (y j))
  · refine spec_mono (spec_forall hy fun y hy => ?_) fun out h => ⟨fun hn => absurd hy (not_exists.2 hn), h⟩
    obtain ⟨l, rfl, hl⟩ := hr.2 y hy
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (finish_loop_spec C V st.picked t bodies unused live l y hV h hl) ?_
    rintro ⟨_, s⟩ ⟨rfl, e⟩
    exact (spec_ok _).2 ⟨_, rfl, e⟩
  · obtain rfl := hr.1 (not_exists.1 hy)
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun y h => absurd ⟨y, h⟩ hy⟩
end Refine.Graupel.Coord
