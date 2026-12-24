import Refine.Ogive.Proof.Halves.Digits
/-! # Values in digits: reading -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}

omit X in
theorem nibble (l : List U8) (p : ℕ) (h : p / 2 < l.length) (y : U8) (hy : y.val = (l[p / 2]).val >>> (4 * (p % 2))) :
    (y &&& 15#u8).val = field (bytes l) (4 * p) 4 := by
  rw [and_low (k := 4) (m := 15#u8) rfl, hy]
  refine Nat.eq_of_testBit_eq fun e => ?_
  rw [Nat.testBit_mod_two_pow, field_testBit, Nat.testBit_shiftRight]
  by_cases c : e < 4
  · rw [bitAt, show (4 * p + e) / 8 = p / 2 by omega, show (4 * p + e) % 8 = 4 * (p % 2) + e by omega, bytes_getD h]
  · simp [c]
theorem take_group (l : U32) (b : Slice U8) (n : Usize) (out : alloc.vec.Vec U16) (y : U64) {a : ℕ} {F : ℕ → ℕ} (h1 : 1 < l.val)
    (h24 : l.val ≤ 24) (hb : 384 ≤ b.val.length) (ha : a + n.val ≤ 768) (ho : nats out.val = upTo a F)
    (hF : ∀ j < n.val, F (a + j) = l.val * field (bytes b.val) (4 * (a + j)) 4 + y.val / l.val ^ j % l.val) :
    digits.take_loop0_loop0 ⟨0#usize, n⟩ l b out y ⦃ o z => nats o.val = upTo (a + n.val) F ∧ z.val = y.val / l.val ^ n.val ⦄ := by
  have := usize_big
  unfold digits.take_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec U16 × U64) => nats s.1.val = upTo (a + k) F ∧ s.2.val = y.val / l.val ^ k) _ _ _ _
    (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, z⟩ hi e ⟨ho, hz⟩
    dsimp only at ho hz
    have lo : o.val.length = a + i.val := by simpa using congrArg List.length ho
    have lp : (alloc.vec.Vec.len o).val = a + i.val := by rw [vec_len_val, lo]
    simp only [digits.take_loop0_loop0.body, e, bind_tc_ok, lift]
    generalize alloc.vec.Vec.len o = p at lp
    have c : (core.convert.num.FromU64U32.from l).val = l.val := by simp
    have c16 : (UScalar.cast .U16 l).val = l.val := by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step as ⟨v, hv⟩
    have nb := nibble b.val p.val (by omega) v (by rw [hv, hu, hk', hk]; simp [hj])
    have lt := field_lt (bytes b.val) (4 * p.val) 4
    have c8 : (core.convert.num.FromU16U8.from (v &&& 15#u8)).val = field (bytes b.val) (4 * p.val) 4 := by rw [← nb]; simp
    have pr : l.val * field (bytes b.val) (4 * p.val) 4 ≤ 24 * 16 := Nat.mul_le_mul h24 lt.le
    refine spec_bind (U16.mul_spec (by rw [c16, c8]; scalar_tac)) fun w hw => ?_
    refine spec_bind (U64.rem_spec _ (by rw [c]; omega)) fun d hd => ?_
    have ld : d.val < l.val := by rw [hd, c]; exact Nat.mod_lt _ (by omega)
    have cd : (UScalar.cast .U16 d).val = d.val := by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]
    refine spec_bind (U16.add_spec (by rw [hw, c16, c8, cd]; scalar_tac)) fun t ht => ?_
    step as ⟨o', ho'⟩
    refine spec_bind (U64.div_spec _ (by rw [c]; omega)) fun z' hz' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ho', nats_append, ho, ← Nat.add_assoc, upTo_succ, hF _ hi, ← hz, ← lp]
      simp only [nats, List.map_cons, List.map_nil]
      rw [ht, hw, c16, c8, cd, hd, c]
    · rw [hz', c, hz, pow_succ, Nat.div_div_eq_div_mul]
  · rintro it it' ⟨o, z⟩ e h
    simp only [digits.take_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The number that group n of the digits holds, and value p of a string. -/
def Row.groupAt (ρ : Row) (b : Bytes) (n : ℕ) : ℕ := field (b.drop 384) (ρ.span ρ.full * n) (ρ.span (ρ.digits n))
def Row.valueAt (ρ : Row) (b : Bytes) (p : ℕ) : ℕ := ρ.L * field b (4 * p) 4 + ρ.groupAt b (p / ρ.full) / ρ.L ^ (p % ρ.full) % ρ.L
theorem take_groups (hr : IsRow x ρ) (he : ¬ ρ.Even) (b : Slice U8) (hb : b.val.length = ρ.h) (out : alloc.vec.Vec U16) (ho : out.val = []) :
    digits.take_loop0 x.grid b out 0#usize true ⦃ o fine => nats o.val = upTo 768 (ρ.valueAt (bytes b.val)) ∧
      (fine = true ↔ ∀ n < ρ.groups, ρ.groupAt (bytes b.val) n < ρ.L ^ ρ.digits n) ⦄ := by
  have g := hr.grid_val
  have := usize_big
  obtain ⟨l1, l2, f0, top, -, gr, eh, db, all⟩ := Row.group_facts (Row.odd hr.1 he)
  unfold digits.take_loop0
  refine loop.spec_decr_nat (fun s => 768 - s.1.val.length) (fun s => ∃ n ≤ ρ.groups,
    nats s.1.val = upTo (min 768 (ρ.full * n)) (ρ.valueAt (bytes b.val)) ∧ (n < ρ.groups → s.2.1.val = ρ.span ρ.full * n) ∧
    (s.2.2 = true ↔ ∀ m < n, ρ.groupAt (bytes b.val) m < ρ.L ^ ρ.digits m)) _ _ _ ?_ ⟨0, by omega, by simp [ho, nats, upTo], by simp, by simp⟩
  rintro ⟨o, a, fine⟩ ⟨n, hn, ho, ha, hf⟩
  dsimp only at ho ha hf
  have lo : o.val.length = min 768 (ρ.full * n) := by simpa using congrArg List.length ho
  have lp : (alloc.vec.Vec.len o).val = o.val.length := vec_len_val o
  simp only [digits.take_loop0.body, half_w, high_eq, bind_tc_ok]
  generalize alloc.vec.Vec.len o = p at lp
  split
  · rename_i k
    have k : p.val < 768 := k
    have lt : n < ρ.groups := (gr n).2 (by omega)
    obtain ⟨s1, s2, -, s4⟩ := all n lt
    have ha := ha lt
    refine spec_bind (digit_group_spec hr) fun f hf' => ?_
    step as ⟨r, hr'⟩
    refine spec_bind (min_spec _ _) fun c hc => ?_
    have hc : c.val = ρ.digits n := by rw [hc, hf', hr', Row.digits]; omega
    have cf : c.val ≤ ρ.full := by rw [hc, Row.digits]; omega
    have ca : ρ.full * n + c.val ≤ 768 := by rw [hc, Row.digits]; omega
    have pos : 0 < c.val := by rw [hc, Row.digits]; omega
    step as ⟨s, hs, hs'⟩
    refine spec_bind (digit_width_spec hr he c cf) fun w hw => ?_
    rw [hc] at hw
    refine spec_bind (bits_at_spec s a w (by omega) (by rw [hs']; simp; omega) (by omega)) fun y hy => ?_
    have hy : y.val = ρ.groupAt (bytes b.val) n := by rw [hy, hs, bytes_drop, ha, hw]; rfl
    refine spec_bind (digit_width_spec hr he c cf) fun w' hw' => ?_
    rw [hc] at hw'
    step as ⟨a', ha'⟩
    refine spec_bind (take_group _ b c o y (a := ρ.full * n) (F := ρ.valueAt (bytes b.val)) (by omega) (by omega) (by omega) ca
      (by rw [ho, min_eq_right (by omega)]) fun j hj => ?_) ?_
    · rw [Row.valueAt, g, hy, Nat.mul_add_div f0, Nat.div_eq_of_lt (a := j) (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j < _), Nat.add_zero]
    rintro ⟨o', z⟩ ⟨ho', hz⟩
    have lo' : o'.val.length = ρ.full * n + c.val := by simpa using congrArg List.length ho'
    refine (spec_ok _).2 ⟨⟨n + 1, lt, ?_, fun k => ?_, ?_⟩, by dsimp only; omega⟩
    · rw [ho', hc, Row.digits, Nat.mul_succ]; congr 1; omega
    · dsimp only; rw [ha', ha, hw', s4 k, Nat.mul_succ]
    · dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq, hf, Nat.forall_lt_succ_right, UScalar.eq_equiv, hz, hy, g, hc]
      exact and_congr_right fun _ => Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))
  · rename_i k
    have k : ¬ p.val < 768 := k
    have : n = ρ.groups := by have := (gr n).1; omega
    subst this
    exact (spec_ok _).2 ⟨by rw [ho, min_eq_left (by omega)], hf⟩
theorem digits_take_spec (hr : IsRow x ρ) (he : ¬ ρ.Even) (b : Slice U8) :
    digits.take x.grid b ⦃ r => Gave (fun v l => nats v.val = l) r (must .malformed (ρ.dec (bytes b.val))) ⦄ := by
  have hb := (Row.h_bounds hr.1).1
  unfold digits.take
  refine spec_bind (digit_len_spec hr he) fun n hn => ?_
  simp only [Row.dec, bytes_length, if_neg he]
  by_cases k : b.val.length = ρ.h
  · rw [if_neg (by simp [UScalar.eq_equiv, hn, k]), if_neg (not_not.2 k), high_eq, bind_tc_ok]
    step as ⟨s, hs, hs'⟩
    refine spec_bind (digit_bits_spec hr he) fun m hm => spec_bind (holds_bits_spec s m) fun c hc => ?_
    rw [hs, bytes_drop, hm] at hc
    by_cases k' : HoldsBits ((bytes b.val).drop 384) ρ.digitBits
    · rw [if_pos (hc.trans (decide_eq_true k')), half_w, bind_tc_ok]
      refine spec_bind (take_groups hr he b k _ rfl) ?_
      rintro ⟨o, fine⟩ ⟨ho, hf⟩
      show spec (if fine = true then ok (core.result.Result.Ok o) else ok (core.result.Result.Err Abort.Malformed)) _
      by_cases f : fine = true
      · rw [if_pos f, if_pos ⟨k', hf.1 f⟩]; exact (spec_ok _).2 ho
      · rw [if_neg f, if_neg fun c => f (hf.2 c.2)]; exact (spec_ok _).2 rfl
    · rw [if_neg (by rw [hc]; simpa using k'), if_neg fun c => k' c.1]; exact (spec_ok _).2 rfl
  · rw [if_pos (by simp [UScalar.eq_equiv, hn, k]), if_pos k]; exact (spec_ok _).2 rfl

/-! ## Pads -/
/-- The digits that the bytes b give. -/
def keptDigits (L : ℕ) (b : Bytes) : List ℕ := (b.filter (·.val < 256 / L * L)).map (·.val % L)
theorem digits_spec (l : U32) (hl : l.val = 22 ∨ l.val = 24) (b : Slice U8) (out : Slice U16) {base : ℕ → ℕ}
    (ho : Filled out.val 768 768 base) (small : ∀ p, base p ≤ 1024) : digits.digits l b out ⦃ fine o => o.val.length = 768 ∧
      (fine = true ↔ 768 ≤ (keptDigits l.val (bytes b.val)).length) ∧
      (fine = true → nats o.val = upTo 768 fun p => base p + (keptDigits l.val (bytes b.val))[p]!) ⦄ := by
  have := usize_big
  have l0 : l.val ≠ 0 := by omega
  unfold digits.digits digits.digits_loop
  step as ⟨i, hi⟩
  have i12 : i.val ≤ 11 := by rcases hl with k | k <;> rw [hi, k] <;> decide
  refine spec_bind (U32.mul_spec (by rcases hl with k | k <;> rw [k] <;> scalar_tac)) fun top ht => ?_
  step as ⟨j, hj⟩
  have j12 : j.val ≤ 3000 := by rcases hl with k | k <;> rw [hj, k] <;> decide
  step as ⟨inv, hinv⟩
  have quot : ∀ y < 256, y * inv.val % 2 ^ 32 / 2 ^ 16 = y / l.val := by
    rcases hl with k | k <;> rw [hinv, hj, k] <;> decide +kernel
  have ht : top.val = 256 / l.val * l.val := by rw [ht, hi]
  have t256 : top.val ≤ 256 := ht ▸ Nat.div_mul_le_self _ _
  let I (k : ℕ) (s : Slice U16 × Usize) := s.2.val = min 768 (keptDigits l.val ((bytes b.val).take k)).length ∧
    Filled s.1.val 768 768 fun p => base p + if p < s.2.val then (keptDigits l.val ((bytes b.val).take k))[p]! else 0
  refine spec_bind (index_loop _ I (I b.val.length) _ _ _ (by simp) ⟨by simp [keptDigits], ho.1, by simpa using ho.2⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, a⟩ hk e ⟨ha, hs⟩
    dsimp only at ha hs
    have hk : k.val < b.val.length := by simpa using hk
    have lo := hs.1
    simp only [digits.digits_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    have y8 : y.val < 256 := y.hBounds
    have c : (core.convert.num.FromU32U8.from y).val = y.val := by simp
    generalize core.convert.num.FromU32U8.from y = z at c
    have next : keptDigits l.val ((bytes b.val).take (k.val + 1)) =
        keptDigits l.val ((bytes b.val).take k.val) ++ if y.val < top.val then [y.val % l.val] else [] := by
      rw [List.take_succ, List.getElem?_eq_getElem (by simpa using hk), keptDigits, List.filter_append, List.map_append, ht]
      congr 1
      simp only [bytes, List.getElem_map, ← hy, Option.toList_some, List.filter_cons, List.filter_nil, byte_val, decide_eq_true_eq]
      by_cases c' : y.val < 256 / l.val * l.val <;> simp [c']
    step as ⟨s, hs'⟩
    have hs' : s.val = if y.val < top.val then 1 else 0 := by
      rw [hs', core.num.U32.wrapping_sub_val_eq, size_eq, c, Nat.shiftRight_eq_div_pow]
      show (y.val + (2 ^ 32 - top.val)) % 2 ^ 32 / 2 ^ 31 = _
      split <;> omega
    refine spec_bind (ct.open_spec _ s) ?_
    rintro _ rfl
    by_cases k1 : y.val < top.val
    · rw [if_pos k1] at hs' next
      rw [if_pos (by scalar_tac)]
      by_cases k2 : a.val < 768
      · rw [if_pos (by scalar_tac)]
        step as ⟨u, hu⟩
        have hu : u.val = y.val / l.val := by
          rw [hu, core.num.U32.wrapping_mul_val_eq, size_eq, c, Nat.shiftRight_eq_div_pow]; exact quot _ y8
        have dm := Nat.div_add_mod' y.val l.val
        have dg : (core.num.U32.wrapping_sub z (core.num.U32.wrapping_mul u l)).val = y.val % l.val := by
          rw [core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_mul_val_eq, size_eq, c, hu]
          show (y.val + (2 ^ 32 - y.val / l.val * l.val % 2 ^ 32)) % 2 ^ 32 = _
          omega
        step as ⟨w, hw⟩
        step as ⟨o', ho'⟩
        step as ⟨a', ha'⟩
        have ew : w.val = base a.val := by
          have := hs.2 a.val k2
          rw [getElem!_pos _ _ (by omega), ← hw] at this; simpa using this
        have len : (keptDigits l.val ((bytes b.val).take k.val)).length = a.val := by omega
        refine ⟨_, rfl, by dsimp only; rw [next, List.length_append, ha']; simp; omega, ?_⟩
        dsimp only
        rw [ho', Slice.set_val_eq]
        refine ⟨by simp [lo], fun p hp => ?_⟩
        by_cases pc : p = a.val
        · subst pc
          have := small a.val
          have g : (keptDigits l.val ((bytes b.val).take (k.val + 1)))[a.val]! = y.val % l.val := by
            rw [next, ← len]; simp
          dsimp only
          rw [g, if_pos (by omega)]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show a.val < o.val.length by omega), Option.getD_some]
          rw [core.num.U16.wrapping_add_val_eq, size_eq, UScalar.cast_val_eq, dg, ew]
          show (base a.val + y.val % l.val % 2 ^ 16) % 2 ^ 16 = _
          omega
        · have := hs.2 p hp
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm pc)] at this ⊢
          rw [this, next]
          by_cases pl : p < a.val
          · rw [if_pos pl, if_pos (by omega), List.getElem?_append_left (by omega)]
          · rw [if_neg pl, if_neg (by omega)]
      · rw [if_neg (by scalar_tac)]
        refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [next, List.length_append]; omega, lo, fun p hp => ?_⟩
        have := hs.2 p hp
        dsimp only at this ⊢
        rw [this, next, if_pos (by omega), if_pos (by omega), List.getElem!_eq_getElem?_getD (l := _ ++ _),
          List.getElem?_append_left (by omega), List.getElem!_eq_getElem?_getD]
    · rw [if_neg k1] at hs' next
      rw [if_neg (by scalar_tac)]
      rw [List.append_nil] at next
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [next]; exact ha, by dsimp only; rw [next]; exact hs⟩
  · rintro it it' ⟨o, a⟩ e h
    simp only [digits.digits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨o, a⟩ ⟨ha, hs⟩
  rw [List.take_of_length_le (by simp)] at ha hs
  dsimp only at ha hs
  have lo := hs.1
  have e : decide (a = Slice.len o) = true ↔ a.val = 768 := by rw [decide_eq_true_eq, UScalar.eq_equiv]; simp [lo]
  refine (spec_ok _).2 ⟨lo, e.trans (by omega), fun f => Filled.nats ⟨lo, fun p hp => ?_⟩⟩
  exact (hs.2 p hp).trans (by dsimp only; rw [if_pos (by have := e.1 f; omega)])
theorem digits_pad_spec (hr : IsRow x ρ) (he : ¬ ρ.Even) (s : mldsa.keccak.Stream) {f : Stream} {a : ℕ} (hs : Gives s f a)
    (out : Slice U16) (ho : out.val.length = 768) : digits.pad x.grid s out ⦃ fine t o => Gives t f (a + 1484) ∧ o.val.length = 768 ∧
      ρ.pad (read f a 1484) = if fine then some (nats o.val) else none ⦄ := by
  have g := hr.grid_val
  have od := Row.odd hr.1 he
  have := usize_big
  have room : digits.ROOM.val = 1100 := by unfold digits.ROOM; rfl
  have c16 : (UScalar.cast .U16 x.grid).val = ρ.L := by rw [UScalar.cast_val_eq, g, Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]
  unfold digits.pad digits.pad_loop
  simp only [high_eq, half_w, bind_tc_ok, wiped_new, lift, alloc.vec.Vec.deref_mut]
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  have lz : z.val.length = 1484 := by rw [show z.val.length = n.val from lz, hn, room]
  refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, h3⟩
  replace h1 : y.val.length = 1484 := h1.trans lz
  replace h2 : bytes y.val = read f a 1484 := lz ▸ h2
  replace h3 : Gives t f (a + 1484) := lz ▸ h3
  refine spec_bind (index_loop _ (fun k (o : Slice U16) => Filled o.val 768 k fun p => ρ.L * field (bytes y.val) (4 * p) 4)
    (fun o : Slice U16 => Filled o.val 768 768 fun p => ρ.L * field (bytes y.val) (4 * p) 4) _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_) fun o h => ?_
  · intro i it it' o hi e h
    have hi : i.val < 768 := hi
    have lo := h.1
    simp only [digits.pad_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    have ly : (⟨y⟩ : alloc.vec.Vec U8).val.length = 1484 := h1
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step as ⟨v, hv⟩
    have nb := nibble y.val i.val (by omega) v (by rw [hv, hu, hk', hk]; simp [hj])
    have lt := field_lt (bytes y.val) (4 * i.val) 4
    have pr : field (bytes y.val) (4 * i.val) 4 * ρ.L ≤ 16 * 24 := Nat.mul_le_mul lt.le (by omega)
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', Slice.set_val_eq]
    refine h.set hi ?_
    rw [core.num.U16.wrapping_mul_val_eq, size_eq, c16, show (core.convert.num.FromU16U8.from (v &&& 15#u8)).val = field (bytes y.val) (4 * i.val) 4 by rw [← nb]; simp,
      Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega), mul_comm]
  · intro it it' o e h
    simp only [digits.pad_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  have ly : (⟨y⟩ : alloc.vec.Vec U8).val.length = 1484 := h1
  step as ⟨r, hr', _⟩
  refine spec_bind (digits_spec _ (by omega) r o h fun p => ?_) ?_
  · exact (Nat.mul_le_mul (show ρ.L ≤ 24 by omega) (field_lt (bytes y.val) (4 * p) 4).le).trans (by decide)
  rintro ⟨fine, o'⟩ ⟨k1, k2, k3⟩
  have er : bytes r.val = (read f a 1484).drop 384 := by rw [hr', ← h2, ← bytes_drop]; rfl
  rw [er, g] at k2 k3
  rw [h2] at k3
  refine (spec_ok _).2 ⟨h3, k1, ?_⟩
  simp only [Row.pad, if_neg he]
  by_cases c : fine = true
  · rw [if_pos c, k3 c]; exact if_pos (k2.1 c)
  · rw [if_neg c]; exact if_neg fun d => c (k2.2 d)
end Refine.Ogive
