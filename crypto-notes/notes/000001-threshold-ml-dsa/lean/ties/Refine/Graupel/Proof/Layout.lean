import Refine.Graupel.Proof.Weighted
import Refine.Graupel.Proof.Replies
/-! # The places of the lock -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting)

theorem number_ofFn : ∀ {n : ℕ} (u : Fin n → Fin 256), number (List.ofFn u) = ∑ b, (u b).val * 256 ^ b.val
  | 0, _ => rfl
  | n + 1, u => by
    rw [List.ofFn_succ, number_cons, number_ofFn, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
theorem number_drop (x : Bytes) (a : ℕ) : number (x.drop a) = number x / 256 ^ a := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    cases x with
    | nil => simp [number]
    | cons u x => rw [List.drop_succ_cons, ih, number_cons, pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega
theorem number_two (x : Bytes) : number x % 65536 = (x.getD 0 0).val + 256 * (x.getD 1 0).val := by
  match x with
  | [] => rfl
  | [u] => have := u.2; simp [number]; omega
  | u :: v :: x => have := u.2; have := v.2; simp only [number_cons, List.getD_cons_zero, List.getD_cons_succ]; omega
theorem bits_at (x : Bytes) (t b : ℕ) (hb : b ≤ 8) : number x / 2 ^ t % 2 ^ b =
    ((x.getD (t / 8) 0).val + 256 * (x.getD (t / 8 + 1) 0).val) / 2 ^ (t % 8) % 2 ^ b := by
  have e := number_two (x.drop (t / 8))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at e ⊢
  rw [← e, number_drop]
  conv_lhs => rw [← Nat.div_add_mod t 8, pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  generalize number x / 256 ^ (t / 8) = M
  have h : t % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize t % 8 = s at h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add, show 65536 = 2 ^ 16 from rfl,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

/-- The layout for this many signers. -/
def IsLayout (x : lock.Layout) (n : ℕ) : Prop :=
  x.bits.val = (if n ≤ 8 then 4 else if n ≤ 32 then 3 else 2) ∧ x.own.val = (255 + x.bits.val) / x.bits.val ∧
  x.count.val = lockPlaces n
@[step] theorem layout_of_spec (n : Usize) (h : n.val ≤ 128) : lock.Layout.of n ⦃ x => IsLayout x n.val ⦄ := by
  have := usize_big
  unfold lock.Layout.of lock.UNLOCK_KEY IsLayout lockPlaces
  split
  · simp only [bind_tc_ok]; step*
  · have a : ¬ n.val ≤ 8 := by scalar_tac
    split
    · simp only [bind_tc_ok]; step*
    · simp only [bind_tc_ok]; step*

theorem IsLayout.cases {x : lock.Layout} {n : ℕ} (h : IsLayout x n) : 2 ≤ x.bits.val ∧ x.bits.val ≤ 4 ∧ 0 < x.own.val ∧
    x.own.val ≤ 128 ∧ x.bits.val * (x.own.val - 1) < 256 ∧ 256 ≤ x.bits.val * x.own.val ∧ lockPlaces n = x.own.val * n := by
  obtain ⟨h1, h2, -⟩ := h
  unfold lockPlaces
  split_ifs at h1 ⊢ <;> rw [h1] at h2 <;> rw [h1, h2] <;> omega

theorem symbol_spec (x : lock.Layout) (k : Slice U8) (n : Usize) (hb : 2 ≤ x.bits.val ∧ x.bits.val ≤ 4)
    (hk : k.length = 32) (hn : x.bits.val * n.val < 256) :
    lock.Layout.symbol x k n ⦃ r => r.val = number (bytes k.val) / 2 ^ (x.bits.val * n.val) % 2 ^ x.bits.val ⦄ := by
  have := usize_big
  rw [bits_at _ _ _ (by omega)]
  unfold lock.Layout.symbol
  step as ⟨i, hi⟩
  have hi' : i.val = x.bits.val := by scalar_tac
  step as ⟨t, ht⟩
  rw [hi'] at ht
  rw [← ht] at hn ⊢
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have next : (if i2 < k.len then do let i4 ← t / 8#usize; let i5 ← i4 + 1#usize; k.index_usize i5 else ok 0#u8) ⦃ y =>
      y.val = ((bytes k.val).getD (t.val / 8 + 1) 0).val ⦄ := by
    split
    · step*
      rw [bytes_getD (by scalar_tac), y_post]; congr 2; scalar_tac
    · simp only [spec_ok]
      rw [List.getD_eq_default _ _ (by rw [bytes_length]; scalar_tac)]; rfl
  step with next as ⟨y, hy⟩
  have p2 : 2 ^ x.bits.val ≤ 16 := (Nat.pow_le_pow_right (by decide) hb.2)
  have p1 : 0 < 2 ^ x.bits.val := by positivity
  step*
  have e12 : i12.val = 2 ^ x.bits.val := by
    rw [i12_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; simp
  rw [UScalar.val_and, show i13.val = 2 ^ x.bits.val - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, i11_post,
    Nat.shiftRight_eq_div_pow, ← hy, bytes_getD (by scalar_tac)]
  congr 2
  · have : i5 = k.val[t.val / 8]'(by scalar_tac) := by rw [i5_post]; congr 1
    scalar_tac
  · scalar_tac

theorem nats_take_get {ty : UScalarTy} {l : List (UScalar ty)} {n m k : ℕ} {v : Fin n → ZMod m} (h : nats l = (vals v).take k)
    (hk : k ≤ n) : l.length = k ∧ ∀ i (hi : i < k), l[i]!.val = (v ⟨i, by omega⟩).val := by
  have e : l.length = k := by
    have := congrArg List.length h
    rwa [nats_length, List.length_take, vals, List.length_ofFn, min_eq_left hk] at this
  refine ⟨e, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [nats, vals, List.getElem?_map, List.getElem?_take, if_pos hi, List.getElem?_ofFn, dif_pos (show i < n by omega)] at this
  rw [List.getElem?_eq_getElem (by omega)] at this
  rw [getElem!_pos l i (by omega)]
  simpa using this
theorem nats_take_ext {ty : UScalarTy} {l : List (UScalar ty)} {n m k : ℕ} {v : Fin n → ZMod m} (hk : k ≤ n) (e : l.length = k)
    (h : ∀ i (hi : i < k), l[i]!.val = (v ⟨i, by omega⟩).val) : nats l = (vals v).take k := by
  refine List.ext_getElem (by rw [nats_length, List.length_take, vals, List.length_ofFn, min_eq_left hk, e]) fun i h1 h2 => ?_
  rw [nats_length] at h1
  have := h i (by omega)
  rw [getElem!_pos l i h1] at this
  simp only [nats, vals, List.getElem_map, List.getElem_take, List.getElem_ofFn, this]
theorem lockPlaces_le (S : Finset Party) : lockPlaces #S ≤ 64 * 256 := by
  have := card_le S
  unfold lockPlaces; split_ifs <;> omega

@[step] theorem add_key_spec (x : lock.Layout) (place : Usize) (k : Slice U8) (values : Slice U64) (S : Finset Party)
    (j : Party) (uk : Key) (v : LockShare) (hx : IsLayout x #S) (h : j ∈ S) (hp : place.val = #{i ∈ S | i < j})
    (hk : Are k.val uk) (hv : nats values.val = (vals v).take (lockPlaces #S)) :
    lock.Layout.add_key x place k values ⦃ r =>
      nats r.val = (vals (fun π => v π + (encodeString S j uk π : ZMod (2 ^ 11)) : LockShare)).take (lockPlaces #S) ⦄ := by
  obtain ⟨b1, b2, o1, o2, o3, -, e⟩ := hx.cases
  have hL := lockPlaces_le S
  obtain ⟨hl, hg⟩ := nats_take_get hv hL
  have hpl : place.val < #S := hp ▸ place_lt h
  have hc := card_le S
  have := usize_big
  have top : x.own.val * place.val + x.own.val ≤ lockPlaces #S := by rw [e, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hpl
  have kl : k.length = 32 := by have := congrArg List.length hk; simpa using this
  unfold lock.Layout.add_key
  step as ⟨first, hf⟩
  step with Coord.modulus_spec as ⟨m, hm⟩
  step as ⟨st, hst⟩
  have est : st.val = 2 ^ (11 - x.bits.val) := by
    rw [hst, hm, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
  have lst : st.val ≤ 2 ^ 11 := est ▸ Nat.pow_le_pow_right (by decide) (by omega)
  unfold lock.Layout.add_key_loop
  refine index_loop _ (fun n (z : Slice U64) => z.val.length = lockPlaces #S ∧ ∀ π (hπ : π < lockPlaces #S), z.val[π]!.val =
    if first.val ≤ π ∧ π < first.val + n then ((v ⟨π, by omega⟩).val +
      number (bytes k.val) / 2 ^ (x.bits.val * (π - first.val)) % 2 ^ x.bits.val * st.val) % 2 ^ 11
    else (v ⟨π, by omega⟩).val) _ _ _ _ (by simp) ⟨hl, fun π hπ => by rw [if_neg (by simp), hg π hπ]⟩ ?_ ?_
  · rintro n it it' z hn en ⟨h1, h2⟩
    unfold lock.Layout.add_key_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with symbol_spec ⟨x.bits, x.own, x.count⟩ k n ⟨b1, b2⟩ kl
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) o3) as ⟨i5, hi5⟩
    have l5 : i5.val < 16 := hi5 ▸ (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) b2)
    have e4 := h2 i3.val (by omega)
    rw [if_neg (by omega), getElem!_pos z.val _ (by omega), ← hi4] at e4
    have l4 : i4.val < 2 ^ 11 := e4 ▸ ZMod.val_lt _
    have l6 : i5.val * st.val ≤ 16 * 2 ^ 11 := Nat.mul_le_mul l5.le lst
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step with Coord.modulus_spec as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step as ⟨s, hs⟩
    have e6 : i6.val = i5.val * st.val := by rw [hi6]; simp; exact Nat.mod_eq_of_lt (by scalar_tac)
    have e7 : i7.val = i4.val + i6.val := by rw [hi7]; simp; exact Nat.mod_eq_of_lt (by scalar_tac)
    have e11 : i11.val = (i4.val + i5.val * st.val) % 2 ^ 11 := by
      rw [hi11, UScalar.val_and, show i9.val = 2 ^ 11 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, e7, e6]
    refine ⟨_, rfl, by rw [hs]; simpa using h1, fun π hπ => ?_⟩
    by_cases a : π = i10.val
    · have a3 : π = i3.val := by omega
      rw [if_pos (by omega), hs, show π - first.val = n.val by omega, ← hi5]
      subst a3
      rw [← e4, ← e11, a]
      simp_lists
    · have := h2 π hπ
      rw [hs]
      simp_lists
      rw [getElem!_pos _ _ (by scalar_tac)] at this
      simpa only [show π < first.val + (n.val + 1) ↔ π < first.val + n.val by omega] using this
  · rintro it it' z en ⟨h1, h2⟩
    unfold lock.Layout.add_key_loop.body
    simp only [en, bind_tc_ok]
    step*
    refine ⟨_, rfl, nats_take_ext hL h1 fun π hπ => ?_⟩
    rw [h2 π hπ, encodeString]
    simp only [← hx.1, ← hx.2.1, ← hp]
    have iff : π / x.own.val = place.val ↔ first.val ≤ π ∧ π < first.val + x.own.val := by
      rw [Nat.div_eq_iff o1, hf, mul_comm place.val]; omega
    by_cases a : π / x.own.val = place.val
    · have b : π % x.own.val = π - first.val := by
        have := Nat.div_add_mod π x.own.val; rw [a] at this; omega
      rw [if_pos (iff.1 a), if_pos a, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, b, hk, number_ofFn, est]
    · rw [if_neg (mt iff.2 a), if_neg a]; simp

@[step] theorem read_key_spec (x : lock.Layout) (place : Usize) (sum : Slice U64) (t : Task) (j : Party) (v : LockShare)
    (hx : IsLayout x #t.signers) (h : j ∈ t.signers) (hp : place.val = #{i ∈ t.signers | i < j})
    (hv : nats sum.val = (vals v).take (lockPlaces #t.signers)) :
    lock.Layout.read_key x place sum ⦃ r => Are r.val (readString t j v) ⦄ := by
  obtain ⟨b1, b2, o1, o2, -, o3, e⟩ := hx.cases
  have hL := lockPlaces_le t.signers
  obtain ⟨hl, hg⟩ := nats_take_get hv hL
  have hpl : place.val < #t.signers := hp ▸ place_lt h
  have := usize_big
  have top : x.own.val * place.val + x.own.val ≤ lockPlaces #t.signers := by
    rw [e, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hpl
  unfold lock.Layout.read_key
  step with Coord.modulus_spec as ⟨m, hm⟩
  step as ⟨st, hst⟩
  have est : st.val = 2 ^ (11 - x.bits.val) := by
    rw [hst, hm, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
  have lst : st.val ≤ 2 ^ 11 := est ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have half : st.val / 2 = 2 ^ (10 - x.bits.val) := by
    rw [est, show 11 - x.bits.val = 10 - x.bits.val + 1 by omega, pow_succ]; omega
  have pos : 0 < st.val := est ▸ by positivity
  set g : ℕ → ℕ := fun n => ((v (.ofNat _ (x.own.val * place.val + n))).val + 2 ^ (10 - x.bits.val)) % 2 ^ 11 /
    2 ^ (11 - x.bits.val) with hg'
  have loop : lock.Layout.read_key_loop ⟨0#usize, x.own⟩ x.own place sum st (alloc.vec.Vec.with_capacity U64 x.own) ⦃ z =>
      nats z.val = (List.range x.own.val).map g ⦄ := by
    unfold lock.Layout.read_key_loop
    refine index_loop _ (fun n (z : alloc.vec.Vec U64) => nats z.val = (List.range n).map g) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
    · rintro n it it' z hn en h1
      have zl : z.val.length = n.val := by simpa using congrArg List.length h1
      unfold lock.Layout.read_key_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have e3 := hg i2.val (by omega)
      rw [getElem!_pos sum.val _ (by omega), ← hi3] at e3
      have l3 : i3.val < 2 ^ 11 := e3 ▸ ZMod.val_lt _
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step with Coord.modulus_spec as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨z', hz'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hz', nats_append, h1, List.range_succ, List.map_append]
      rw [half] at hi4
      simp only [nats, List.map_cons, List.map_nil, hg', hi8, hi7, hi6, hi5, hi4, est, e3]
      congr 7
      exact Fin.ext (by simp only [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rintro it it' z en h1
      unfold lock.Layout.read_key_loop.body
      simp only [en, bind_tc_ok]
      step*
  step with loop as ⟨z, hz⟩
  have zl : z.val.length = x.own.val := by simpa using congrArg List.length hz
  have p2 : 2 ^ x.bits.val ≤ 16 := (Nat.pow_le_pow_right (by decide) b2)
  have p1 : 2 ^ 2 ≤ 2 ^ x.bits.val := (Nat.pow_le_pow_right (by decide) b1)
  step as ⟨i1, hi1⟩
  have e1 : i1.val = 2 ^ x.bits.val := by rw [hi1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; simp
  step with write_spec (alloc.vec.Vec.new U8) z.deref i1 (by omega) (fun y hy => by
      rw [vec_deref_val] at hy
      obtain ⟨n, -, hn⟩ := List.mem_map.1 (hz ▸ List.mem_map_of_mem hy : y.val ∈ (List.range x.own.val).map g)
      rw [← hn, e1, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show x.bits.val + (11 - x.bits.val) = 11 by omega]
      exact Nat.mod_lt _ (by decide)) (by simp [Slice.length]; omega) as ⟨key, hkey⟩
  unfold lock.UNLOCK_KEY
  step as ⟨r, hr⟩
  rw [vec_deref_val, hz, e1] at hkey
  have len : 32 ≤ (pack (2 ^ x.bits.val) ((List.range x.own.val).map g)).length := by
    have : (2 ^ x.bits.val - 1).size = x.bits.val := by
      rcases (show x.bits.val = 2 ∨ x.bits.val = 3 ∨ x.bits.val = 4 by omega) with a | a | a <;> rw [a] <;> decide
    rw [pack_length, List.length_map, List.length_range, this, mul_comm]
    omega
  rw [Are, hr, bytes_take, hkey, readString]
  simp only [← hx.1, ← hx.2.1, ← hp, ← hg']
  generalize pack _ _ = y at len
  refine List.ext_getElem (by simp [-List.ofFn_succ]; omega) fun i h1 h2 => ?_
  rw [List.length_ofFn] at h2
  simp [-List.ofFn_succ, fix, show i < y.length by omega]

@[step] theorem difference_spec (c : graupel_fhe.opening.Ciphertext) (v : U64) (ct : Ciphertext) (v' : Fin P4)
    (hc : HoldsCiphertext c ct) (hv : v.val = v'.val) :
    lock.difference C.table.ring c v ⦃ r => HoldsCiphertext r (minusValue ct v') ⦄ := by
  have lt : v'.val < 349707832321 := v'.2
  have e4 : P4 = 349707832321 := by decide
  unfold lock.difference
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨v2, h2⟩
  step as ⟨v4, h4⟩
  step with Coord.p4_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with Coord.p4_spec as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with Coord.p4_spec as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with Coord.p4_spec as ⟨i6, hi6⟩
  refine spec_mono (Ring.add_constant_spec C.ring ⟨⟨v2⟩, ⟨v4⟩⟩ i5 i6 ct.1 (by omega) (by rw [hi6]; decide +kernel)
    (by have := hc.1; rw [← vec_deref_val, h2] at this; exact this)) fun r ⟨a, b⟩ => ⟨?_, ?_⟩
  · rw [hi6, show i5.val = (P4 - v'.val) % P4 by rw [hi5, hi4, hi3, hi2, hi1, hi, hv, Nat.mod_eq_of_lt v'.2]] at a
    exact a
  · rw [b]; have := hc.2; rw [← vec_deref_val, h4] at this; exact this
end Refine.Graupel
