import Refine.GlazeLasting.Proof.Arith.Words
/-! # pack -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)
open Common (Bytes)
theorem idx0 {α} (p q r : α) : (Array.make 3#usize [p, q, r]).index_usize 0#usize = ok p := rfl
theorem idx1 {α} (p q r : α) : (Array.make 3#usize [p, q, r]).index_usize 1#usize = ok q := rfl
theorem idx2 {α} (p q r : α) : (Array.make 3#usize [p, q, r]).index_usize 2#usize = ok r := rfl
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem put16 (w : alloc.vec.Vec U8) (x : U128) (h : w.val.length + 16 ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w (core.num.U128.to_le_bytes x).to_slice ⦃ r => bytes r.val = bytes w.val ++ le 16 x.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, bytes_append, Array.val_to_slice, u128_to_le]
theorem put1 (w : alloc.vec.Vec U8) (x : U8) (h : w.val.length + 1 ≤ Usize.max) : alloc.vec.Vec.push w x ⦃ r => bytes r.val = bytes w.val ++ le 1 x.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, bytes_append, le_one]; rfl
theorem pack_turn (x : Slice zq.Zq) (w : alloc.vec.Vec U8) (i : Usize) (it it') (e : nextOf it = ok (some i, it')) (hi : 2 * i.val < x.val.length)
    (hw : w.val.length + 33 ≤ Usize.max) {u u'} (hu : IsZ x.val[2 * i.val] u) (hu' : ∀ h : 2 * i.val + 1 < x.val.length, IsZ x.val[2 * i.val + 1] u') :
    zq.pack_loop.body x it w ⦃ r => ∃ w', r = .cont (it', w') ∧ bytes w'.val = bytes w.val ++ packZ (if 2 * i.val + 1 < x.val.length then [u, u'] else [u]) ⦄ := by
  simp only [zq.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  have := limb_val
  have mx : x.val.length ≤ Usize.max := by scalar_tac
  step as ⟨j, hj⟩
  step as ⟨z, hz⟩
  obtain ⟨a, b, c, rfl, ha, hb, hc, ez, -⟩ := IsZ.parts (show IsZ z u by simpa only [hz, hj] using hu)
  clear hz hu
  simp only [idx0, idx1, idx2, lift, bind_tc_ok]
  step as ⟨p, hp, _⟩
  step as ⟨q, hq, _⟩
  refine spec_bind (put16 _ _ (by omega)) fun w1 first => ?_
  replace first : bytes w1.val = bytes w.val ++ le 16 u.val := by
    rw [first, ← ez]
    congr 1; refine le_congr _ ?_
    rw [UScalar.val_or, UScalar.val_or, hp, hq, to128, to128, to128, limb_val, Nat.shiftLeft_eq, Nat.shiftLeft_eq, size128,
      mod128 (a := b.val * 2 ^ 44) (by omega), or_up ha, show c.val * 2 ^ 88 % 2 ^ 128 = c.val % 2 ^ 40 * 2 ^ 88 by omega, or_up (by omega)]
    omega
  have l1 : w1.val.length = w.val.length + 16 := by simpa using congrArg List.length first
  clear hp hq
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  split
  · have hi' : 2 * i.val + 1 < x.val.length := by scalar_tac
    step as ⟨j3, hj3⟩
    step as ⟨j4, hj4⟩
    step as ⟨z, hz⟩
    obtain ⟨a', b', c', rfl, ha', hb', hc', ez', -⟩ := IsZ.parts (show IsZ z u' by simpa only [hz, hj4, hj3] using hu' hi')
    clear hz hu'
    simp only [idx0, idx1, idx2, bind_tc_ok]
    step as ⟨p1, hp1, _⟩
    step as ⟨p2, hp2, _⟩
    refine spec_bind (put1 _ _ (by omega)) fun w2 second => ?_
    have l2 : w2.val.length = w1.val.length + 1 := by simpa using congrArg List.length second
    step as ⟨p3, hp3, _⟩
    step as ⟨p4, hp4, _⟩
    step as ⟨p5, hp5, _⟩
    refine spec_bind (put16 _ _ (by omega)) fun w3 third => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [if_pos hi', packZ_two, third, second, first, ← ez, ← ez']
    simp only [List.append_assoc]
    congr 3
    · refine le_congr _ ?_
      rw [to8, UScalar.val_or, hp1, hp2, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, size64, mod64 (by omega), or_up (by omega)]
      clear * - ha hb hc; omega
    · congr 1
      rw [UScalar.val_or, UScalar.val_or, hp4, hp5, to128, to128, to128, hp3, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, size128,
        mod128 (by omega), mod128 (by omega), or_up (lo := a'.val / 2 ^ 4) (by omega), or_up (by omega)]
      clear * -; omega
  · have hi' : ¬ 2 * i.val + 1 < x.val.length := by scalar_tac
    step as ⟨p1, hp1, _⟩
    refine spec_bind (put1 _ _ (by omega)) fun w2 second => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [if_neg hi', packZ_one, second, first, ← ez, List.append_assoc]
    congr 2; refine le_congr _ ?_
    rw [to8, hp1, Nat.shiftRight_eq_div_pow]
    clear * - ha hb hc; omega
theorem pack_spec {v} (x : Slice zq.Zq) (out : alloc.vec.Vec U8) (hx : AreZ x.val v) (h : out.length + 132 * x.length ≤ Usize.max) :
    zq.pack x out ⦃ r => bytes r.val = bytes out.val ++ packZ v ⦄ := by
  have hl := List.Forall₂.length_eq hx
  unfold zq.pack
  step with size_spec as ⟨n, hn⟩
  step as ⟨o, ho⟩
  step as ⟨k, hk⟩
  subst ho
  unfold zq.pack_loop
  have len {w : alloc.vec.Vec U8} {m} (e : bytes w.val = bytes o.val ++ packZ (v.take (2 * m))) : w.val.length ≤ o.val.length + 33 * m := by
    have := congrArg List.length e
    simp only [bytes_length, List.length_append, packZ, le_length, List.length_take] at this; omega
  refine index_loop _ (fun m (w : alloc.vec.Vec U8) => bytes w.val = bytes o.val ++ packZ (v.take (2 * m))) _ _ _ _ (by simp) (by simp [packZ, le]) ?_ ?_
  · intro i it it' w hi e hw
    have hi : 2 * i.val < x.val.length := by scalar_tac
    have lw := len hw
    refine spec_mono (pack_turn x w i it it' e hi (by scalar_tac) (get_z hx hi) fun h => get_z hx h) ?_
    rintro _ ⟨w', rfl, h'⟩
    refine ⟨_, rfl, ?_⟩
    rw [Nat.mul_succ, List.take_add, packZ_append _ _ (m := i.val) (by rw [List.length_take]; omega), ← List.append_assoc, ← hw, h',
      List.drop_eq_getElem_cons (by omega), getElem!_pos v _ (by omega)]
    split
    · rw [List.drop_eq_getElem_cons (by omega), getElem!_pos v _ (by omega)]; rfl
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · intro it it' w e hw
    simp only [zq.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, List.take_of_length_le (by scalar_tac)]⟩

/-! ## unpack -/
theorem wordsZ_succ (n b) : wordsZ (n + 1) b = wordsZ n b ++ [number b / 2 ^ (132 * n) % 2 ^ 132] := by simp [wordsZ, List.range_succ]
theorem split_word (M : ℕ) : M % 2 ^ 128 + 2 ^ 128 * (M / 2 ^ 128 % 256 % 16) = M % 2 ^ 132 ∧
    M / 2 ^ 136 % 2 ^ 128 % 2 ^ 124 * 2 ^ 4 + M / 2 ^ 128 % 256 / 2 ^ 4 + 2 ^ 128 * (M / 2 ^ 136 % 2 ^ 128 / 2 ^ 124) = M / 2 ^ 132 % 2 ^ 132 := by
  constructor <;> omega
theorem unpack_turn (b : Slice U8) (n i : Usize) (it it') (e : nextOf it = ok (some i, it')) (hb : b.val.length = (132 * n.val + 7) / 8) (hi : 2 * i.val < n.val)
    (w : alloc.vec.Vec zq.Zq) (hw : w.val.length = 2 * i.val) (off : U64) :
    zq.unpack_masked_loop.body b n it w off ⦃ r => let M := number (bytes b.val) / 2 ^ (264 * i.val)
      ∃ w' off' x, r = .cont (it', w', off') ∧ Holds x (M % 2 ^ 132) ∧ if 2 * i.val + 1 < n.val then ∃ y, Holds y (M / 2 ^ 132 % 2 ^ 132) ∧ w'.val = w.val ++ [x] ++ [y] ∧
          (off'.val = 0 ↔ off.val = 0 ∧ M % 2 ^ 132 < Q ∧ M / 2 ^ 132 % 2 ^ 132 < Q)
        else w'.val = w.val ++ [x] ∧ (off'.val = 0 ↔ off.val = 0 ∧ M % 2 ^ 132 < Q ∧ M / 2 ^ 128 % 256 / 2 ^ 4 = 0) ⦄ := by
  simp only [zq.unpack_masked_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
  have mx : b.val.length ≤ Usize.max := by scalar_tac
  have at' (k) : number (bytes b.val) / 256 ^ (33 * i.val + k) = number (bytes b.val) / 2 ^ (264 * i.val) / 2 ^ (8 * k) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 256 = 2 ^ 8 by norm_num, ← pow_mul]; congr 2; omega
  have a0 := at' 0; have a16 := at' 16; have a17 := at' 17
  clear at'
  generalize number (bytes b.val) / 2 ^ (264 * i.val) = M at *
  obtain ⟨s1, s2⟩ := split_word M
  step as ⟨j, hj⟩
  step as ⟨j1, hj1⟩
  step as ⟨m, hm⟩
  replace hm : (UScalar.cast .U64 m).val = M / 2 ^ 128 % 256 := by rw [to64, hm, number_get, hj1, hj, a16, mod64 (by omega)]
  generalize UScalar.cast .U64 m = mid at *
  step as ⟨j2, hj2⟩
  refine spec_bind (word_spec _ _ (by scalar_tac)) fun lo hlo => ?_
  rw [hj2, ← Nat.add_zero (33 * i.val), a0, Nat.mul_zero, pow_zero, Nat.div_one] at hlo
  have h15 : (mid &&& 15#u64).val = mid.val % 16 := Scalar.and_low (k := 4) rfl
  refine spec_bind (limbs_spec _ _ (by omega)) fun x hx => ?_
  rw [h15, hlo, hm, s1] at hx
  refine spec_bind (above_spec hx) fun o1 ho1 => ?_
  step as ⟨w1, hw1⟩
  step as ⟨j3, hj3⟩
  step as ⟨j4, hj4⟩
  split
  · have hi' : 2 * i.val + 1 < n.val := by scalar_tac
    step as ⟨j5, hj5⟩
    step as ⟨j6, hj6⟩
    refine spec_bind (word_spec _ _ (by scalar_tac)) fun hi2 hhi => ?_
    rw [hj6, hj5, a17] at hhi
    step as ⟨p1, hp1, _⟩
    step as ⟨p2, hp2, _⟩
    step as ⟨p3, hp3, _⟩
    rw [Nat.shiftRight_eq_div_pow] at hp2 hp3
    have t3 : (UScalar.cast .U64 p3).val = p3.val := by rw [to64, mod64 (by omega)]
    refine spec_bind (limbs_spec _ _ (by omega)) fun y hy => ?_
    rw [t3, UScalar.val_or, to128, hp1, hp2, hp3, Nat.shiftLeft_eq, size128, show hi2.val * 2 ^ 4 % 2 ^ 128 = hi2.val % 2 ^ 124 * 2 ^ 4 by clear * -; omega,
      MoulinUnaided.Ring.or_add (by omega), hhi, hm, s2] at hy
    refine spec_bind (above_spec hy) fun o2 ho2 => ?_
    step as ⟨w2, hw2⟩
    · rw [hw1, List.length_append, hw, List.length_singleton]; clear * - hi'; scalar_tac
    refine ⟨_, _, x, rfl, hx, ?_⟩
    rw [if_pos hi']
    refine ⟨y, hy, by rw [hw2, hw1], ?_⟩
    rw [UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, ho1, ho2, and_assoc]
    simp
  · have hi' : ¬ 2 * i.val + 1 < n.val := by scalar_tac
    step as ⟨p2, hp2, _⟩
    refine ⟨_, _, x, rfl, hx, ?_⟩
    rw [if_neg hi']
    refine ⟨hw1, ?_⟩
    rw [UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, ho1, hp2, Nat.shiftRight_eq_div_pow, hm, and_assoc]
    simp
theorem holds_areZ {x y} (h : List.Forall₂ Holds x y) (lt : ∀ z ∈ y, z < Q) : AreZ x (y.map Nat.cast) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.isZ (lt _ (by simp))) (ih fun z hz => lt z (by simp [hz]))
theorem unpack_masked_spec (b : Slice U8) (n : Usize) (hb : b.length = (132 * n.val + 7) / 8) : zq.unpack_masked b n ⦃ r off =>
    List.Forall₂ (fun (x : zq.Zq) y => (∀ w ∈ x.val, w.val < 2 ^ 44) ∧ limbs x = y) r.val (wordsZ n.val (bytes b.val)) ∧
    (off.val = 0 ↔ (unpackZ n.val (bytes b.val)).isSome) ∧ ∀ v ∈ unpackZ n.val (bytes b.val), AreZ r.val v ⦄ := by
  unfold zq.unpack_masked
  step as ⟨k, hk⟩
  unfold zq.unpack_masked_loop
  have top : number (bytes b.val) < 2 ^ (8 * b.val.length) := by have := number_lt (bytes b.val); rwa [bytes_length, show 256 = 2 ^ 8 by norm_num, ← pow_mul] at this
  let I (m : ℕ) (s : alloc.vec.Vec zq.Zq × U64) : Prop := List.Forall₂ Holds s.1.val (wordsZ (min (2 * m) n.val) (bytes b.val)) ∧
    (s.2.val = 0 ↔ (n.val < 2 * m → number (bytes b.val) < 2 ^ (132 * n.val)) ∧ ∀ y ∈ wordsZ (min (2 * m) n.val) (bytes b.val), y < Q)
  refine spec_mono (index_loop _ I (I k.val) _ _ _ (by simp) ⟨by simp [wordsZ, alloc.vec.Vec.with_capacity], by simp [wordsZ]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨w, off⟩ hi e ⟨h1, h2⟩
    have hi : 2 * i.val < n.val := by scalar_tac
    rw [min_eq_left hi.le] at h1 h2
    refine spec_mono (unpack_turn b n i it it' e hb hi w (by simpa [wordsZ] using h1.length_eq) off) ?_
    rintro _ ⟨w', off', x, rfl, hx, h⟩
    refine ⟨_, rfl, ?_⟩
    have e0 : 132 * (2 * i.val) = 264 * i.val := by omega
    have e1 : number (bytes b.val) / 2 ^ (132 * (2 * i.val + 1)) = number (bytes b.val) / 2 ^ (264 * i.val) / 2 ^ 132 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    simp only [I]
    split at h
    · obtain ⟨y, hy, hw, ho⟩ := h
      rw [min_eq_left (by omega), Nat.mul_succ, wordsZ_succ, wordsZ_succ, e0, e1, hw, ho, h2]
      refine ⟨List.rel_append (List.rel_append h1 (.cons hx .nil)) (.cons hy .nil), ?_⟩
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, show ¬ n.val < 2 * i.val by omega, show ¬ n.val < 2 * i.val + 2 by omega,
        false_imp_iff, true_and, and_assoc]
    · obtain ⟨hw, ho⟩ := h
      have nn : n.val = 2 * i.val + 1 := by omega
      have : number (bytes b.val) / 2 ^ (264 * i.val) / 2 ^ 128 % 256 / 2 ^ 4 = 0 ↔ number (bytes b.val) < 2 ^ (132 * n.val) := by
        have t : number (bytes b.val) / 2 ^ (264 * i.val) < 2 ^ 136 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact top.trans_eq (by congr 1; scalar_tac)
        rw [← Nat.div_eq_zero_iff_lt (x := number _) (k := 2 ^ (132 * n.val)) (by positivity), nn, e1]
        generalize number (bytes b.val) / 2 ^ (264 * i.val) = M at *
        clear * - t; omega
      rw [min_eq_right (by omega), hw, ho, h2, this]
      conv => enter [1, 3, 1]; rw [nn]
      conv => enter [2, 2, 2]; rw [nn]
      rw [wordsZ_succ, e0]
      refine ⟨List.rel_append h1 (.cons hx .nil), ?_⟩
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, show ¬ n.val < 2 * i.val by omega, show n.val < 2 * (i.val + 1) by omega,
        false_imp_iff, true_and, true_imp_iff]
      tauto
  · rintro it it' ⟨w, off⟩ e h
    simp only [zq.unpack_masked_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨w, off⟩ ⟨h1, h2⟩
    rw [min_eq_right (by scalar_tac)] at h1 h2
    have : (n.val < 2 * k.val → number (bytes b.val) < 2 ^ (132 * n.val)) ↔ number (bytes b.val) < 2 ^ (132 * n.val) :=
      ⟨fun h => if c : n.val < 2 * k.val then h c else top.trans_eq (by congr 1; scalar_tac), fun h _ => h⟩
    rw [this] at h2
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, unpackZ]; simp [hb]
    · intro v hv
      unfold unpackZ at hv; split at hv
      · next c => cases hv; exact holds_areZ h1 c.2.2
      · cases hv
theorem unpack_spec (b : Slice U8) (n : Usize) (h : 132 * n.val ≤ Usize.max) : zq.unpack b n ⦃ r =>
    Option.Rel (fun (x : alloc.vec.Vec zq.Zq) v => AreZ x.val v) r (unpackZ n.val (bytes b.val)) ⦄ := by
  unfold zq.unpack
  step with size_spec as ⟨k, hk⟩
  split
  · rw [unpackZ, if_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 .none
  · step with unpack_masked_spec as ⟨w, off, _, h2, h3⟩
    simp only [ct.open, bind_tc_ok]
    cases e : unpackZ n.val (bytes b.val) with
    | none => rw [e] at h2; rw [if_neg fun c => by simp [c] at h2]; exact (spec_ok _).2 .none
    | some v => rw [e] at h2; rw [if_pos (UScalar.eq_of_val_eq (h2.2 rfl))]; exact (spec_ok _).2 (.some (h3 v e))
end Refine.GlazeLasting.Arith.Own
