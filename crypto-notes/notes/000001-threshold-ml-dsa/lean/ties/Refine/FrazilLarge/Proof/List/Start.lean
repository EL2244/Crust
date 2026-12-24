import Refine.FrazilLarge.Proof.List.Put
/-! # The entry List -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)
open Finset Refine.LargeEngine.Proof

theorem rank_spec [G : Given] (me : Usize) (S : alloc.vec.Vec Usize) (h : me.val ∈ nats S.val) :
    list.List.start_loop0 me S 0#usize ⦃ r => r.val = (nats S.val).idxOf me.val ⦄ := by
  have lt : (nats S.val).idxOf me.val < S.val.length := by simpa using List.idxOf_lt_length_of_mem h
  have := umax
  unfold list.List.start_loop0
  refine loop.spec_decr_nat (fun r => S.val.length - r.val) (fun r => r.val ≤ (nats S.val).idxOf me.val) _ _ _ (fun r hr => ?_) (by simp)
  have hl : r.val < S.val.length := by omega
  have get : (nats S.val)[r.val]'(by simpa using hl) = S.val[r.val].val := by simp [nats]
  simp only [list.List.start_loop0.body, index_eq _ r hl, bind_tc_ok]
  split <;> rename_i c
  · have c : S.val[r.val].val ≠ me.val := by scalar_tac
    have := S.property
    step as ⟨r', e⟩
    refine ⟨?_, by omega⟩
    rcases hr.lt_or_eq with k | k
    · omega
    · exact absurd (get.symm.trans (by simp only [k]; exact List.getElem_idxOf _)) c
  · have c : S.val[r.val].val = me.val := by scalar_tac
    refine (spec_ok _).2 (le_antisymm hr ?_)
    by_contra k
    have := List.not_of_lt_findIdx (p := (· == me.val)) (xs := nats S.val) (not_le.1 k)
    simp [get, c] at this

theorem byte_spec (a : Element) {y : Pt .Bit} (h : IsElem .Bit a y) :
    list.List.start_loop1 ⟨0#usize, 8#usize⟩ a 0#u8 ⦃ r => IsE 8 r (intoK y) ⦄ := by
  unfold list.List.start_loop1
  refine index_loop _ (fun k (r : U8) => r.val < 2 ^ k ∧ inE 8 r.val = ∑ c ∈ range k, (coord .Bit y c : K) * zeta 8 ^ c) _ _ _ _ (by simp)
    (by simp [inE]) ?_ ?_
  · rintro c it it' r hc e ⟨h1, h2⟩
    have hc : c.val < 8 := by simpa using hc
    obtain ⟨good, val⟩ := elem_at h hc
    rw [getElem!_pos a.val _ (by simpa using hc)] at good val
    simp only [list.List.start_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨x, ex⟩
    rw [← ex] at good val
    have good : x.val ≤ 1 := good
    have val : coord .Bit y c.val = x.val := by
      have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 val
      have l1 := coord_nonneg y c.val
      have l2 := coord_lt y c.val
      simp only [pub, scalar] at this l2
      omega
    step as ⟨z, ez, _⟩
    have p : 2 ^ c.val * 2 ≤ 2 ^ 8 := Nat.pow_le_pow_right (n := 2) two_pos hc
    have ez : z.val = x.val * 2 ^ c.val := by
      rw [ez, show (UScalar.cast .U8 x).val = x.val by scalar_tac, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      have := Nat.mul_le_mul_right (2 ^ c.val) good
      simp only [U8.size, U8.numBits, UScalarTy.numBits]; omega
    refine ⟨_, rfl, ?_, ?_⟩ <;> rw [Scalar.or_high h1 ez]
    · have := Nat.mul_le_mul_right (2 ^ c.val) good
      omega
    · rw [sum_range_succ, ← h2, val, inE, inE, mul_comm, digits_add _ h1, mul_comm]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 good with k | k <;> simp [k]
  · rintro it it' r e h
    simp only [list.List.start_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable [G : Given]
theorem named_spec (l : alloc.vec.Vec Position) (v : alloc.vec.Vec (Digest × view.Name)) (hv : v.val = []) (h : l.val.length ≤ 16) :
    list.List.start_loop2 ⟨0#usize, l.len⟩ l v ⦃ r =>
      r.val.map (fun x => (bytes x.1.val, ident x.2)) = l.val.map fun x => (bytes x.attempt.d.val, kitName x) ⦄ := by
  unfold list.List.start_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec (Digest × view.Name)) => r.val.length = k ∧ r.val.map (fun x => (bytes x.1.val, ident x.2)) =
    (l.val.take k).map fun x => (bytes x.attempt.d.val, kitName x)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [list.List.start_loop2.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi]
    step as ⟨n, en⟩
    refine spec_bind (push_at _ _ (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw, h1], ?_⟩
    rw [hw, List.map_append, h2, List.take_succ_eq_append_getElem hi, List.map_append, en]
    simp [kitName]
  · rintro it it' r e h
    simp only [list.List.start_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h.2⟩

theorem start_spec [X : frazil.Ext] : Starts := by
  intro hX s hs S μ x₀ coin l out p hS h1 h16 hp ho x
  have := umax
  have sz := hs.sizes
  have pt := point_val
  unfold list.List.start
  simp only [uncurry_apply_pair, rules, holds_eq, bind_tc_ok, if_true, lift]
  refine spec_bind (rank_spec _ S hS.2.2) fun rank hr => ?_
  refine spec_bind ((G.weights large_engine.base.Bit.Insts.Large_engineBaseBaseU64 .Bit (by simp) _ (seated hs.row) S.deref
    fun y hy => hS.1.2 _ (List.mem_map_of_mem (by simpa using hy))).2 s.share.me 1#usize (by omega) (by simp)) fun v hv => ?_
  have lv : v.val.length = 1 := by simpa using hv.length_eq
  rw [index_eq _ _ (by simp [lv]), bind_tc_ok]
  have one := elems_at hv (i := 0) (by simp)
  rw [getElem!_pos v.val 0 (by omega)] at one
  refine spec_bind (byte_spec _ one) fun byte hb => spec_bind (named_spec l _ rfl h16) fun named hn => ?_
  refine spec_bind (((G.sets G.words).2 _ (seated hs.row)).2.1 _) fun set hset => ?_
  have ln : named.val.length = l.val.length := by simpa using congrArg List.length hn
  refine spec_bind ((G.digests G.words).2.2.2.1 _ _ μ x₀ _ (by simp; omega)) fun d hd => ?_
  refine spec_bind (embedK_spec _ byte (by unfold stock.E; exact ⟨eight, rfl, rfl⟩) hb) fun w hw => ?_
  step as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨a, ha⟩
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  generalize el : (⟨x₀, coin, l, S, rank, w, μ, d, _, _, _, _, _, _⟩ : list.List) = o
  have e : opened o = x.1 := by
    simp only [deref_val] at hset hd hw
    simp only [← el, opened, hr, hw, hd, hset, hn, zero_bytes]
    simp [x, starts, keyList]
  refine spec_bind (put_spec s hs o view.LIST 0#usize _ out (el ▸ hS.1.2) (by simp) (by omega)) fun ⟨_, r⟩ hr' => (spec_ok _).2 ⟨e, ?_, ?_, ?_⟩
  · rw [hr', e, show view.LIST.val = 0 by unfold view.LIST; rfl]
    simp only [deref_val] at hw
    simp [elsK, ha, hw, x, starts]
  · simp [x, starts, padded_length]
  · exact ⟨⟨hS, rfl⟩, ⟨h1, h16, hp⟩, ⟨.inl rfl, by simp [x, starts], rfl⟩, .inl ⟨rfl, rfl⟩⟩

end Refine.FrazilLarge.Lists
