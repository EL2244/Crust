import Proof.X86.Routines.FrodoShakeRows4Avx2Laid
import Proof.X86.Routines.FrodoShakeRows8Lists

/-!
# `frodo_shake_rows4_avx2`: `_CORRECT` and `_SAFE`

The four states are in the frame, from the address `p` in `r10`: field `r` of 64 bits of the 32
bytes at an offset is a lane of state `r`. A round goes from one copy of the states to the other,
and the vector registers 0 to 4 have the parities of the columns before it and after it.
-/

namespace FrodoAsm.X86

open Frodo Keccak Wide trace_event

/-! ## Fields of 64 bits of the low half of a register -/

/-- The mask of a rotation by one byte. -/
def rows4a_mask8 : BitVec 256 :=
  0x0e0d0c0b0a09080f06050403020100070e0d0c0b0a09080f0605040302010007#256

/-- The mask of a rotation by seven bytes. -/
def rows4a_mask56 : BitVec 256 :=
  0x080f0e0d0c0b0a090007060504030201080f0e0d0c0b0a090007060504030201#256

section fields
variable {r : Nat} (h : r < 4) (x y : BitVec 512)
include h

/-- A field of a function of two lanes. -/
theorem rows4a_map2 (f : BitVec 128 → BitVec 128 → BitVec 128) :
    field 64 (wmap2 V256 f x y) r =
      field 64 (f (zlane x (r / 2)) (zlane y (r / 2))) (r % 2) := by
  rw [field_eq_zlane (k := 2) rfl, zlane_wmap2 (Nat.div_lt_of_lt_mul h)]

theorem rows4a_xor : field 64 (wmap2 V256 pxor x y) r = field 64 x r ^^^ field 64 y r := by
  simp only [rows4a_map2 h, field_pxor, ← field_eq_zlane (k := 2) (v := 64) rfl]

theorem rows4a_or : field 64 (wmap2 V256 por x y) r = field 64 x r ||| field 64 y r := by
  simp only [rows4a_map2 h, field_por, ← field_eq_zlane (k := 2) (v := 64) rfl]

/-- A field of the conjunction with a complement. -/
theorem rows4a_andn :
    field 64 (wmap2 V256 pandn x y) r = ~~~field 64 x r &&& field 64 y r := by
  simp only [rows4a_map2 h, field_pandn (w := 64) (j := r % 2) (by omega),
    ← field_eq_zlane (k := 2) (v := 64) rfl]

theorem rows4a_shl (k : Nat) : field 64 (wmap1 V256 (psllq k) x) r = field 64 x r <<< k := by
  rw [field_eq_zlane (k := 2) rfl, zlane_wmap1 (Nat.div_lt_of_lt_mul h), field_psllq (by omega),
    ← field_eq_zlane rfl]

theorem rows4a_shr (k : Nat) : field 64 (wmap1 V256 (psrlq k) x) r = field 64 x r >>> k := by
  rw [field_eq_zlane (k := 2) rfl, zlane_wmap1 (Nat.div_lt_of_lt_mul h), field_psrlq (by omega),
    ← field_eq_zlane rfl]

theorem rows4a_dup : field 64 (wdup V256 (pdup 64) x) r = field 64 x 0 := by
  rw [field_eq_zlane (k := 2) rfl, zlane_wdup (Nat.div_lt_of_lt_mul h), field_pdup (by omega),
    field_zlane (k := 2) rfl _ _ (by decide)]

/-- A field of the shuffle by the first mask. -/
theorem rows4a_rol8 : field 64 (wmap2 V256 pshufb x (zero_ext rows4a_mask8)) r =
    BitVec.rotateLeft (field 64 x r) 8 := by
  rw [rows4a_map2 h, field_pshufb_rol (k := 1) (by decide) (by omega)
    (by revert r; decide +kernel), ← field_eq_zlane rfl]

/-- A field of the shuffle by the second mask. -/
theorem rows4a_rol56 : field 64 (wmap2 V256 pshufb x (zero_ext rows4a_mask56)) r =
    BitVec.rotateLeft (field 64 x r) 56 := by
  rw [rows4a_map2 h, field_pshufb_rol (k := 7) (by decide) (by omega)
    (by revert r; decide +kernel), ← field_eq_zlane rfl]

/-- A field of what a store writes. -/
theorem rows4a_low : field 64 (zero_ext x : BitVec 256) r = field 64 x r := field_zx x (by omega)

/-- A field of what a load reads. -/
theorem rows4a_zx (u : BitVec 256) : field 64 (zero_ext u : BitVec 512) r = field 64 u r :=
  field_zx u (by omega)

/-- A parity, with the last lane as the second operand. -/
theorem rows4a_five (a b c : BitVec 512) : field 64 (wmap2 V256 pxor (wmap2 V256 pxor b
      (wmap2 V256 pxor a (wmap2 V256 pxor y x))) c) r =
    field 64 x r ^^^ field 64 y r ^^^ field 64 a r ^^^ field 64 b r ^^^ field 64 c r := by
  simp only [rows4a_xor h]
  ac_rfl

/-- A parity, with the last lane as the first operand. -/
theorem rows4a_five' (a b c : BitVec 512) : field 64 (wmap2 V256 pxor c (wmap2 V256 pxor b
      (wmap2 V256 pxor a (wmap2 V256 pxor y x)))) r =
    field 64 x r ^^^ field 64 y r ^^^ field 64 a r ^^^ field 64 b r ^^^ field 64 c r := by
  simp only [rows4a_xor h]
  ac_rfl

end fields

/-! ## The rounds -/

/-- The offsets of the lanes before an even round. -/
def rows4a_home : List (BitVec 64) :=
  [0#64, 32#64, 64#64, 96#64, 128#64, 160#64, 192#64, 224#64, 256#64, 288#64, 320#64, 352#64,
    384#64, 416#64, 448#64, 480#64, 512#64, 544#64, 576#64, 608#64, 640#64, 672#64, 704#64, 736#64,
    768#64]

/-- The offsets of the lanes before an odd round. -/
def rows4a_away : List (BitVec 64) :=
  [800#64, 832#64, 864#64, 896#64, 928#64, 960#64, 992#64, 1024#64, 1056#64, 1088#64, 1120#64,
    1152#64, 1184#64, 1216#64, 1248#64, 1280#64, 1312#64, 1344#64, 1376#64, 1408#64, 1440#64,
    1472#64, 1504#64, 1536#64, 1568#64]

/-- State `r`, whose lanes are at the offsets `q` from `p`. -/
def rows4a_state (q : List (BitVec 64)) (p : BitVec 64) (m : Memory) (r : Nat) : List (BitVec 64) :=
  q.map fun d => field 64 (load256 (p + d) m) r

/-- The parities of the columns of a state. -/
def rows4a_parities : List (BitVec 64) → List (BitVec 64)
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21, a22, a23, a24] =>
    [a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20, a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21,
      a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22, a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23,
      a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24]
  | _ => []

/-- State `r` is `S`, and the registers 0 to 4 have its parities. -/
def rows4a_holds (q : List (BitVec 64)) (p : BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory)
    (r : Nat) (S : List (BitVec 64)) : Prop :=
  rows4a_state q p m r = S ∧ [field 64 (z 0#5) r, field 64 (z 1#5) r, field 64 (z 2#5) r,
    field 64 (z 3#5) r, field 64 (z 4#5) r] = rows4a_parities (rows4a_state q p m r)

/-- The frame has the two masks. -/
def rows4a_masks (p : BitVec 64) (m : Memory) : Prop :=
  load256 (p + 1600#64) m = rows4a_mask8 ∧ load256 (p + 1632#64) m = rows4a_mask56

/-- The list `is` loads the constant at offset `d`, and is a round of each state from the offsets
`q` to the offsets `q'`. -/
def rows4a_round (is : List instruction) (d : BitVec 64) (q q' : List (BitVec 64)) : Prop :=
  ∀ (v : wide_state) (rr ws : List (BitVec 64 × Nat)), (v.regs 10#4, 1664) ∈ rr →
    (v.regs 10#4, 1664) ∈ ws → inside (v.regs 2#4 + (v.regs 0#4 + d)) 8 rr →
    rows4a_masks (v.regs 10#4) v.mem →
    (wide_run is v).regs = v.regs ∧ rows4a_masks (v.regs 10#4) (wide_run is v).mem ∧
    frodo_added rr ws v.ev (wide_run is v).ev ∧
    ∀ ir r S, r < 4 → rows4a_holds q (v.regs 10#4) v.zmm v.mem r S →
      load64 (v.regs 2#4 + (v.regs 0#4 + d)) v.mem = round_constant ir →
      rows4a_holds q' (v.regs 10#4) (wide_run is v).zmm (wide_run is v).mem r (keccak_round S ir)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The two lists of the inner loop are rounds. -/
theorem rows4a_rounds : rows4a_round frodo_rows4a_even 0#64 rows4a_home rows4a_away ∧
    rows4a_round frodo_rows4a_odd 8#64 rows4a_away rows4a_home := by
  have hk : ∀ (x : BitVec 64) (j k : Nat), k + j = 64 → k < 64 →
      x >>> j ||| x <<< k = BitVec.rotateLeft x k := fun x j k h hlt => by
    rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hlt, show 64 - k = j by omega,
      BitVec.or_comm]
  have hd : ∀ c e : BitVec 64, c >>> 63 ^^^ e ^^^ c <<< 1 = e ^^^ BitVec.rotateLeft c 1 := fun c e => by
    rw [← hk c 63 1 rfl (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i = 0
    · simp [h, Bool.xor_comm]
    · simp [BitVec.getLsbD_of_ge c (63 + i) (by omega)]
  have hd' : ∀ c e : BitVec 64, c <<< 1 ^^^ (c >>> 63 ^^^ e) = e ^^^ BitVec.rotateLeft c 1 := fun c e =>
    (BitVec.xor_comm _ _).trans (hd c e)
  have ha : ∀ (c e : BitVec 64) (u : BitVec 256) (r : Nat),
      e ^^^ BitVec.rotateLeft c 1 ^^^ field 64 u r = field 64 u r ^^^ (e ^^^ BitVec.rotateLeft c 1) :=
    fun _ _ _ _ => BitVec.xor_comm _ _
  have hx : ∀ a b c : BitVec 64, (~~~a &&& b) ^^^ c = c ^^^ (~~~a &&& b) := fun _ _ _ =>
    BitVec.xor_comm _ _
  have h0 : ∀ x : BitVec 64, BitVec.rotateLeft x 0 = x := fun x => by
    rw [op_rol_eq x (by decide), ite_eq_left rfl]
  have hi : ∀ (ir : Nat) (x : BitVec 64), round_constant ir ^^^ x = x ^^^ round_constant ir :=
    fun _ _ => BitVec.xor_comm _ _
  constructor <;> rintro ⟨g, z, zf, m, ev⟩ rr ws hr hw hc hm <;> dsimp only at hr hw hc hm <;>
    rw [file16_eta g, file32_eta z] <;> try rw [BitVec.add_zero] at hc
  · wide_eval frodo_rows4a_even [rows4a_masks, load_store, hm.1, hm.2, true_and]
    refine ⟨?_, fun ir r S hr ⟨hS, hP⟩ hrc => ?_⟩
    · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (inside_offset hw (by decide)) ?_
      | refine frodo_added_load (inside_offset hr (by decide)) ?_
      | refine frodo_added_store (inside_start hw (by decide)) ?_
      | refine frodo_added_load (inside_start hr (by decide)) ?_
      | refine frodo_added_load hc ?_
    subst hS
    simp only [rows4a_holds, rows4a_state, rows4a_parities, rows4a_home, rows4a_away, List.map_cons,
      List.map_nil, file32_read, BitVec.add_zero, load_store, List.cons.injEq, and_true,
      rows4a_low hr] at hP ⊢
    refine ⟨?_, rows4a_five hr .., rows4a_five hr .., rows4a_five hr .., rows4a_five' hr ..,
      rows4a_five' hr ..⟩
    simp only [keccak_round_lanes, rows4a_xor hr, rows4a_or hr, rows4a_andn hr, rows4a_shl hr,
      rows4a_shr hr, rows4a_dup hr, rows4a_rol8 hr, rows4a_rol56 hr, rows4a_zx hr, rows8_low_dup,
      hP, hrc, hd, hd', ha, hk, hx, h0, hi, Nat.reduceAdd, Nat.reduceLT]
  · wide_eval frodo_rows4a_odd [rows4a_masks, load_store, hm.1, hm.2, true_and]
    refine ⟨?_, fun ir r S hr ⟨hS, hP⟩ hrc => ?_⟩
    · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (inside_offset hw (by decide)) ?_
      | refine frodo_added_load (inside_offset hr (by decide)) ?_
      | refine frodo_added_store (inside_start hw (by decide)) ?_
      | refine frodo_added_load (inside_start hr (by decide)) ?_
      | refine frodo_added_load hc ?_
    subst hS
    simp only [rows4a_holds, rows4a_state, rows4a_parities, rows4a_home, rows4a_away, List.map_cons,
      List.map_nil, file32_read, BitVec.add_zero, load_store, List.cons.injEq, and_true,
      rows4a_low hr] at hP ⊢
    refine ⟨?_, rows4a_five hr .., rows4a_five hr .., rows4a_five hr .., rows4a_five' hr ..,
      rows4a_five' hr ..⟩
    simp only [keccak_round_lanes, rows4a_xor hr, rows4a_or hr, rows4a_andn hr, rows4a_shl hr,
      rows4a_shr hr, rows4a_dup hr, rows4a_rol8 hr, rows4a_rol56 hr, rows4a_zx hr, rows8_low_dup,
      hP, hrc, hd, hd', ha, hk, hx, h0, hi, Nat.reduceAdd, Nat.reduceLT]

/-- The inner loop permutes each state. -/
theorem rows4a_permute {c : Nat} {sp rc p : BitVec 64} {rr : List (BitVec 64 × Nat)} {o1 o2 : Nat}
    (hr : (rc, 192) ∈ rr) (hp : (p, 1664) ∈ rr) (hno : no_overlap (rc, 192) (p, 1664))
    (v : wide_state) (h0 : v.regs 0#4 = 0#64) (h2 : v.regs 2#4 = rc) (h10 : v.regs 10#4 = p)
    (hm : rows4a_masks p v.mem) :
    reaches ⟨c, sp, 0⟩ rr [(p, 1664)] (.loop o1 o2 <| .seq (.run frodo_rows4a_even) <|
        .seq (.run frodo_rows4a_odd) (.run frodo_rows8_count)) v fun w =>
      rows4a_masks p w.mem ∧ (memory_words rc 24 v.mem = round_constants → ∀ r S, r < 4 →
        rows4a_holds rows4a_home p v.zmm v.mem r S →
          rows4a_holds rows4a_home p w.zmm w.mem r (keccak_f S)) := by
  simp only [keccak_f_eq]
  refine reaches_imp (reaches_loop (n := 12) (fun u g z m => g 0#4 = BitVec.ofNat 64 (16 * u) ∧
    g 2#4 = rc ∧ g 10#4 = p ∧ agrees_outside [(p, 1664)] v.mem m ∧ rows4a_masks p m ∧
    (memory_words rc 24 v.mem = round_constants → ∀ r S, r < 4 →
      rows4a_holds rows4a_home p v.zmm v.mem r S →
        rows4a_holds rows4a_home p z m r (keccak (2 * u) S))) (by decide)
    ?_ ⟨h0, h2, h10, agrees_outside_refl _ _, hm, fun _ _ _ _ h => h⟩) fun _ _ h => h.2.2.2.2
  rintro u x hu ⟨i0, i2, i10, im, ik, iz⟩
  have hfr : ∀ r ∈ [(p, 1664)], no_overlap (sp, 8 * 0) r := fun _ _ => no_overlap_empty _ _
  have hc : ∀ i d m, i < 24 → d = 8 * i → agrees_outside [(p, 1664)] v.mem m →
      memory_words rc 24 v.mem = round_constants →
      load64 (rc + BitVec.ofNat 64 d) m = round_constant i := fun i d m hi hd ha h => by
    rw [round_constant_eq i hi, ← h, ← memory_words_of_agrees_outside ha rc 24 fun q hq =>
      List.mem_singleton.1 hq ▸ hno, nth_memory_words _ _ hi, hd]
  have h1 := rows4a_rounds.1 x rr [(p, 1664)]
  rw [i0, i2, i10, ← BitVec.ofNat_add] at h1
  obtain ⟨g1, k1, e1, z1⟩ := h1 hp List.mem_cons_self (inside_offset hr (by omega)) ik
  refine reaches_seq (M := (· = wide_run frodo_rows4a_even x)) (frodo_reaches hfr ⟨e1, rfl⟩)
    fun y ry hy => ?_
  rw [← hy] at g1 k1 z1
  have h2 := rows4a_rounds.2 y rr [(p, 1664)]
  rw [g1, i0, i2, i10, ← BitVec.ofNat_add] at h2
  obtain ⟨g2, k2, e2, z2⟩ := h2 hp List.mem_cons_self (inside_offset hr (by omega)) k1
  refine reaches_seq (M := (· = wide_run frodo_rows4a_odd y)) (frodo_reaches hfr ⟨e2, rfl⟩)
    fun w rw' hw => ?_
  rw [← hw] at g2 k2 z2
  have ay := agrees_outside_trans im (runs_agrees ry)
  have aw := agrees_outside_trans ay (runs_agrees rw')
  refine reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
    ⟨⟨?_, (congrFun g2 2#4).trans i2, (congrFun g2 10#4).trans i10, aw, k2,
      fun h r S hr hS => ?_⟩, ?_⟩
  · show w.regs 0#4 + 16#64 = _
    rw [g2, i0, ← BitVec.ofNat_add, Nat.mul_succ]
  · exact z2 (2 * u + 1) r _ hr (z1 (2 * u) r _ hr (iz h r S hr hS)
      (hc _ _ _ (by omega) (by omega) im h)) (hc _ _ _ (by omega) (by omega) ay h)
  · show some (decide (w.regs 0#4 + 16#64 = 192#64)) = _
    rw [g2, i0]
    exact (by decide : ∀ u, u < 12 → some (decide (BitVec.ofNat 64 (16 * u) + 16#64 = 192#64)) =
      some (decide (u + 1 = 12))) u hu

/-! ## The frame and the first states -/

/-- An address rounded up to a multiple of 32. -/
theorem rows4a_align (x : BitVec 64) :
    ∃ d, d < 32 ∧ (x + 31#64) >>> 5 <<< 5 = x + BitVec.ofNat 64 d := by
  refine ⟨31 - (x.toNat + 31) % 32, by omega, BitVec.eq_of_toNat_eq ?_⟩
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The frame, with the masks. -/
theorem rows4a_enter {rr ws : List (BitVec 64 × Nat)} {p : BitVec 64} (hw : (p, 1664) ∈ ws)
    (v : wide_state) (hp : (v.regs 4#4 - 1696#64 + 31#64) >>> 5 <<< 5 = p) :
    frodo_added rr ws v.ev (wide_run frodo_shake_rows4_avx2_0 v).ev ∧
      (wide_run frodo_shake_rows4_avx2_0 v).regs 4#4 = v.regs 4#4 - 1696#64 ∧
      (wide_run frodo_shake_rows4_avx2_0 v).regs 10#4 = p ∧
      rows4a_masks p (wide_run frodo_shake_rows4_avx2_0 v).mem := by
  rw [frodo_state_eta v]
  wide_eval frodo_shake_rows4_avx2_0 [hp, true_and]
  refine ⟨?_, ?_, ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (inside_offset hw (by decide)) ?_
  all_goals
    refine eq_of_field (w := 64) (k := 4) rfl fun j hj => ?_
    rw [field64_read256 hj, Arm.add_ofNat_add_ofNat]
    revert j
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceMul, Nat.reduceAdd, load_store, true_and]
    decide +kernel

/-- The padded inputs of the four rows. -/
theorem rows4a_head {rr ws : List (BitVec 64 × Nat)} {p seed : BitVec 64} {first : Nat}
    (hw : (p, 1664) ∈ ws) (hr : (p, 1664) ∈ rr) (hs : (seed, 16) ∈ rr)
    (hno : no_overlap (seed, 16) (p, 1664)) (hf : first + 4 ≤ 65536) (v : wide_state)
    (h10 : v.regs 10#4 = p) (h6 : v.regs 6#4 = seed) (h1 : v.regs 1#4 = BitVec.ofNat 64 first)
    (hm : rows4a_masks p v.mem) :
    frodo_added rr ws v.ev (wide_run frodo_rows4a_lanes v).ev ∧
      (wide_run frodo_rows4a_lanes v).regs 1#4 = 0#64 ∧
      rows4a_masks p (wide_run frodo_rows4a_lanes v).mem ∧
      ∀ r, r < 4 → rows4a_holds rows4a_home p (wide_run frodo_rows4a_lanes v).zmm
        (wide_run frodo_rows4a_lanes v).mem r (row_state (load64 seed v.mem)
          (load64 (seed + 8#64) v.mem) (first + r)) := by
  rw [frodo_state_eta v, h10, h6, h1]
  wide_eval frodo_rows4a_lanes [rows4a_masks, load_store, Arm.add_ofNat_add_ofNat, hm.1, hm.2,
    true_and]
  refine ⟨?_, fun r hr => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (inside_offset hw (by decide)) ?_
      | refine frodo_added_store (inside_start hw (by decide)) ?_
      | refine frodo_added_load (inside_offset hs (by decide)) ?_
      | refine frodo_added_load (inside_start hs (by decide)) ?_
      | refine frodo_added_load (inside_start hr (by decide)) ?_
  · have hz : field 64 0#512 r = 0#64 := by simp [field, bits_at]
    have hq : ∀ x : BitVec 64, field 64 (wmap1 V128 (plow 64) (zero_ext x)) 0 = x := fun x => by
      rw [field_eq_zlane (k := 2) rfl, zlane_wmap1 (by decide), field_plow_zero (by decide),
        field_zlane (k := 2) rfl _ _ (by decide), rows8_low_zx]
    simp only [rows4a_holds, rows4a_state, rows4a_parities, rows4a_home, List.map_cons,
      List.map_nil, file32_read, BitVec.add_zero, load_store, rows4a_low hr, rows4a_dup hr,
      rows4a_xor hr, rows4a_zx hr, rows8_low_dup, hq, hz, rows8_middle, rows8_pad, row_state,
      BitVec.xor_zero, ← rows8_number _ (show first + r < 65536 by omega)]
    refine ⟨congrArg (· :: _) ?_, congrArg (· :: _) (BitVec.xor_comm _ _)⟩
    rw [field64_read256 hr]
    clear hz
    revert r
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceMul, BitVec.add_zero, load_store, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd,
      and_self]

/-! ## The stores -/

/-- Lane `l` of the four states at home. -/
abbrev rows4a_lane (p : BitVec 64) (m : Memory) (l : Nat) : BitVec 256 :=
  load256 (p + BitVec.ofNat 64 (32 * l)) m

/-- Stores to the rows keep the frame. -/
theorem rows4a_kept {p : BitVec 64} {q : BitVec 64 × Nat} {m m' : Memory}
    (hno : no_overlap (p, 1664) q) (h : agrees_outside [q] m m') {d : Nat}
    (hd : d + 32 ≤ 1664) :
    load256 (p + BitVec.ofNat 64 d) m' = load256 (p + BitVec.ofNat 64 d) m :=
  congrArg (BitVec.ofNat 256) (load_nat_of_agrees_outside h _ 32 fun _ hq =>
    List.mem_singleton.1 hq ▸ no_overlap_offset hno d 32 hd)

/-- Stores to the rows keep a state, where the registers of the parities are kept. -/
theorem rows4a_holds_kept {p : BitVec 64} {q : BitVec 64 × Nat} {m m' : Memory}
    {z z' : BitVec 5 → BitVec 512} {r : Nat} {S : List (BitVec 64)}
    (hno : no_overlap (p, 1664) q) (h : agrees_outside [q] m m')
    (hz : ∀ j : BitVec 5, j.toNat < 5 → z' j = z j) (hS : rows4a_holds rows4a_home p z m r S) :
    rows4a_holds rows4a_home p z' m' r S := by
  have hst : rows4a_state rows4a_home p m' r = rows4a_state rows4a_home p m r := by
    have e : rows4a_home = (List.range 25).map fun l => BitVec.ofNat 64 (32 * l) := by
      decide +kernel
    rw [e, rows4a_state, rows4a_state, List.map_map, List.map_map]
    refine List.map_congr_left fun l hl => congrArg (field 64 · r) (rows4a_kept hno h ?_)
    have := List.mem_range.1 hl
    omega
  unfold rows4a_holds at hS ⊢
  rwa [hst, hz _ (by decide), hz _ (by decide), hz _ (by decide), hz _ (by decide),
    hz _ (by decide)]

/-- The stores of the lanes at the offsets `a` and `b` at offset `d` of each row. -/
def rows4a_pair (a b d : BitVec 64) : List instruction := [
  VMOVDQU (Y 5) (InMem M256 (A 10 a)), VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 b)),
  VMOVDQU (InMem M128 (A 7 d)) (X 6), VEXTRACTI128 (InMem M128 (AX 7 9 1 d)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 b)), VMOVDQU (InMem M128 (A 6 d)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 d)) (Y 7) (Imm8 1)]

/-- The first `k` groups of stores. -/
def rows4a_pairs (k : Nat) : List instruction :=
  (List.range k).flatMap fun i => rows4a_pair (BitVec.ofNat 64 (32 * (2 * i)))
    (BitVec.ofNat 64 (32 * (2 * i + 1))) (BitVec.ofNat 64 (16 * i))

/-- The lane of the interleaving that has field `r` of two loads. -/
theorem rows4a_unpack {r j : Nat} (h : r < 4) (hj : j < 2) (x y : BitVec 256) :
    field 64 (zlane (wmap2 V256 (punpckqdq (64 * (r % 2))) (wlow V256 (zero_ext x))
      (zero_ext y)) (r / 2)) j = field 64 (if j = 0 then x else y) r := by
  have hl : r / 2 < wlanes V256 := Nat.div_lt_of_lt_mul h
  rw [zlane_wmap2 hl, zlane_wlow hl, ← rows4a_zx h, field_eq_zlane (k := 2) (v := 64) rfl _ r]
  rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e]
  · rw [field_punpcklqdq hj]
    split <;> rfl
  · rw [field_punpckhqdq hj]
    split <;> rfl

/-- The groups of stores: the words `n` to `n + 2 k - 1` of each row are the lanes from 0 on. -/
theorem rows4a_pairs_run {rr : List (BitVec 64 × Nat)} {out p : BitVec 64} {stride n : Nat}
    (hst : stride ≤ 4096) (hn : 8 * n + 176 ≤ stride) (hp : (p, 1664) ∈ rr)
    (hno : no_overlap (p, 1664) (out, 4 * stride)) (v : wide_state)
    (p7 : v.regs 7#4 = out + BitVec.ofNat 64 (8 * n))
    (p6 : v.regs 6#4 = out + BitVec.ofNat 64 (stride + 8 * n))
    (p9 : v.regs 9#4 = BitVec.ofNat 64 stride) (p10 : v.regs 10#4 = p) (k : Nat) (hk : k ≤ 11) :
    frodo_added rr [(out, 4 * stride)] v.ev (wide_run (rows4a_pairs k) v).ev ∧
      (wide_run (rows4a_pairs k) v).regs = v.regs ∧
      ∀ r t, r < 4 → t < n + 2 * k → rows8_word out stride (wide_run (rows4a_pairs k) v).mem r t =
        if t < n then rows8_word out stride v.mem r t
        else field 64 (rows4a_lane p v.mem (t - n)) r := by
  induction k with
  | zero => exact ⟨frodo_added_nil, rfl, fun r t _ ht => (ite_eq_left ht).symm⟩
  | succ k ih =>
    obtain ⟨he, hg, hm⟩ := ih (by omega)
    have hag := he.elim fun _ h => wide_run_agrees h.1 h.2
    rw [rows4a_pairs, List.range_succ, List.flatMap_append, wide_run_append, List.flatMap_singleton,
      ← rows4a_pairs]
    generalize wide_run (rows4a_pairs k) v = x at he hg hm hag
    obtain ⟨g, z, zf, m, ev⟩ := x
    dsimp only at he hg hm hag
    subst hg
    have at1 : ∀ c s, c + 16 * k = s * stride + 8 * (n + 2 * k) →
        out + BitVec.ofNat 64 c + BitVec.ofNat 64 (16 * k) =
          out + BitVec.ofNat 64 (s * stride + 8 * (n + 2 * k)) := fun c s e => by
      rw [Arm.add_ofNat_add_ofNat, e]
    have at2 : ∀ c s, c + (2 * stride + 16 * k) = s * stride + 8 * (n + 2 * k) →
        out + BitVec.ofNat 64 c + (2#64 * BitVec.ofNat 64 stride + BitVec.ofNat 64 (16 * k)) =
          out + BitVec.ofNat 64 (s * stride + 8 * (n + 2 * k)) := fun c s e => by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Arm.add_ofNat_add_ofNat, e]
    have past : ∀ a, a + 16 ≤ 4 * stride → ∀ (x : BitVec 128) (m : Memory),
        load256 (p + BitVec.ofNat 64 (32 * (2 * k + 1)))
          (store128 (out + BitVec.ofNat 64 a) x m) = rows4a_lane p m (2 * k + 1) :=
      fun a ha x m => congrArg (BitVec.ofNat 256) (load_store_nat_of_no_overlap _ _ 32 16 _ m
        (no_overlap_of_regions hno rfl rfl (by omega) ha))
    rw [file32_eta z]
    wide_eval rows4a_pair [p7, p6, p9, p10, zlane_wextract, at1 (8 * n) 0 (by omega),
      at2 (8 * n) 2 (by omega), at1 (stride + 8 * n) 1 (by omega),
      at2 (stride + 8 * n) 3 (by omega), past (2 * stride + 8 * (n + 2 * k)) (by omega),
      past (0 * stride + 8 * (n + 2 * k)) (by omega),
      rows4a_kept hno hag (d := 32 * (2 * k)) (by omega),
      rows4a_kept hno hag (d := 32 * (2 * k + 1)) (by omega), true_and]
    refine ⟨?_, fun r t hr ht => ?_⟩
    · repeat first
        | exact he
        | refine frodo_added_store (inside_offset List.mem_cons_self (by omega)) ?_
        | refine frodo_added_load (inside_offset hp (by omega)) ?_
    · have hw := fun s hs => rows8_word_write (out := out) (n := n + 2 * k) (r := r) (s := s)
        (t := t) hst (by omega) (by omega) hs (by omega)
      rw [hw 3 (by decide), hw 1 (by decide), hw 2 (by decide), hw 0 (by decide)]
      by_cases hlo : n + 2 * k ≤ t
      · have hu := rows4a_unpack hr (j := t - (n + 2 * k)) (by omega) (rows4a_lane p v.mem (2 * k))
          (rows4a_lane p v.mem (2 * k + 1))
        have e : (if t - (n + 2 * k) = 0 then rows4a_lane p v.mem (2 * k)
            else rows4a_lane p v.mem (2 * k + 1)) = rows4a_lane p v.mem (t - n) := by
          split <;> exact congrArg (rows4a_lane p v.mem) (by omega)
        rw [ite_eq_right (show ¬t < n by omega), ← e, ← hu]
        clear hu hw
        revert r
        simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, hlo,
          and_true, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceMod, Nat.reduceDiv,
          Nat.reduceMul]
      · simp only [hlo, and_false, ite_false]
        exact hm r t hr (by omega)

/-- The last list of a block: a pointer, the groups and the counts. -/
theorem rows4a_tail_eq : frodo_shake_rows4_avx2_6 =
    LEA (R 6) (AX 7 9 0 0) :: (rows4a_pairs 11 ++ rows8_add) := by
  decide +kernel

/-- The stores of a block from word `n` of each row, and the counts. -/
theorem rows4a_block {rr : List (BitVec 64 × Nat)} {out p : BitVec 64} {stride n : Nat}
    (hst : stride ≤ 4096) (hn : 8 * n + 176 ≤ stride) (hp : (p, 1664) ∈ rr)
    (hno : no_overlap (p, 1664) (out, 4 * stride)) (v : wide_state)
    (h7 : v.regs 7#4 = out + BitVec.ofNat 64 (8 * n)) (h9 : v.regs 9#4 = BitVec.ofNat 64 stride)
    (h10 : v.regs 10#4 = p) :
    frodo_added rr [(out, 4 * stride)] v.ev (wide_run frodo_shake_rows4_avx2_6 v).ev ∧
      (wide_run frodo_shake_rows4_avx2_6 v).regs 7#4 = out + BitVec.ofNat 64 (8 * (n + 21)) ∧
      (wide_run frodo_shake_rows4_avx2_6 v).regs 1#4 = v.regs 1#4 + 1#64 ∧
      (wide_run frodo_shake_rows4_avx2_6 v).zf = some (decide (v.regs 1#4 + 1#64 = v.regs 8#4)) ∧
      ∀ r t, r < 4 → t < n + 21 →
        rows8_word out stride (wide_run frodo_shake_rows4_avx2_6 v).mem r t =
          if t < n then rows8_word out stride v.mem r t
          else nth (t - n) (rows4a_state rows4a_home p v.mem r) := by
  rw [rows4a_tail_eq, wide_run, wide_run_append]
  have h6 : v.regs 7#4 + (1#64 * v.regs 9#4 + 0#64) = out + BitVec.ofNat 64 (stride + 8 * n) := by
    rw [h7, h9, BitVec.one_mul, BitVec.add_zero, Arm.add_ofNat_add_ofNat, Nat.add_comm]
  obtain ⟨he, hg, hm⟩ := rows4a_pairs_run hst hn hp hno (wide_step (LEA (R 6) (AX 7 9 0 0)) v) h7
    h6 h9 h10 11 (by decide)
  simp only [rows8_counts, hg]
  refine ⟨he, ?_, rfl, rfl, fun r t hr ht => (hm r t hr (by omega)).trans ?_⟩
  · show v.regs 7#4 + 168#64 = _
    rw [h7, Arm.add_ofNat_add_ofNat, Nat.mul_add]
  · exact ite_congr rfl (fun _ => rfl) fun _ =>
      (nth_map_range (n := 25) (fun l => field 64 (rows4a_lane p v.mem l) r) (by omega)).symm

/-! ## The call -/

/-- What a call leaves: the blocks of each row, by their words. -/
def rows4a_post (out seed rc : BitVec 64) (first blocks stride : Nat) (m : Memory)
    (_ : BitVec 5 → BitVec 512) (m' : Memory) : Prop :=
  memory_words rc 24 m = round_constants → ∀ r t, r < 4 → t < 21 * blocks →
    rows8_word out stride m' r t = nth (t % 21) (iter_p (row_state (load64 seed m)
      (load64 (seed + 8#64) m) (first + r)) (t / 21 + 1))

theorem rows4a_run {out seed rc sp : BitVec 64} {first blocks stride pc len : Nat}
    (hb : 1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧
      first + 4 ≤ 0x10000)
    (hs : separate pc len sp [(seed, 16), (rc, 192)] [(out, 4 * stride), (sp - 1696#64, 1696)])
    (v : wide_state) (hc : called [out, seed, rc, BitVec.ofNat 64 first, BitVec.ofNat 64 blocks,
      BitVec.ofNat 64 stride] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩ [(seed, 16), (rc, 192), (out, 4 * stride), (sp - 1696#64, 1696)]
      [(out, 4 * stride), (sp - 1696#64, 1696)] frodo_shake_rows4_avx2_prog v fun w =>
        abi_kept v w ∧ rows4a_post out seed rc first blocks stride v.mem w.zmm w.mem := by
  obtain ⟨h7, h6, h2, h1, h8, h9⟩ : v.regs 7#4 = out ∧ v.regs 6#4 = seed ∧ v.regs 2#4 = rc ∧
      v.regs 1#4 = BitVec.ofNat 64 first ∧ v.regs 8#4 = BitVec.ofNat 64 blocks ∧
      v.regs 9#4 = BitVec.ofNat 64 stride := by
    simpa [arg_regs] using hc.2
  obtain ⟨d, hd, hp⟩ := rows4a_align (sp - 1696#64)
  have hin := FrodoAsm.inside_offset (sp - 1696#64) d 1664 1696 (by omega)
  have part : ∀ q, no_overlap q (sp - 1696#64, 1696) →
      no_overlap q (sp - 1696#64 + BitVec.ofNat 64 d, 1664) := fun q h =>
    no_overlap_part_right h d 1664 (by omega)
  have nsp := part (seed, 16) (hs.2.2 _ (by simp) _ (by simp))
  have ncp := part (rc, 192) (hs.2.2 _ (by simp) _ (by simp))
  have nop := part (out, 4 * stride) (by simpa using hs.2.1)
  have nco : no_overlap (rc, 192) (out, 4 * stride) := hs.2.2 _ (by simp) _ (by simp)
  clear part
  generalize sp - 1696#64 + BitVec.ofNat 64 d = p at hp hin nsp ncp nop
  -- The run is inside the rows and the 1664 bytes from `p`.
  refine reaches_imp (reaches_within (rr' := [(seed, 16), (rc, 192), (p, 1664)])
    (ws' := [(out, 4 * stride), (p, 1664)])
    (M := fun w => w.regs 4#4 = v.regs 4#4 ∧
      rows4a_post out seed rc first blocks stride v.mem w.zmm w.mem)
    (fun _ h => Arm.trace_within_within h ?_ ?_) ?_) fun w hw h => ⟨fun i hi => ?_, h.1.2⟩
  · simp [Arm.regions_within, inside_refl, hin, -BitVec.toNat_sub]
  · simp [Arm.regions_within, inside_refl, hin, -BitVec.toNat_sub]
  rotate_left
  · rcases hi with rfl | hi
    · exact h.1.1
    · exact runs_keeps_gpr hw (by revert i; decide +kernel)
  have hfr : ∀ ws : List (BitVec 64 × Nat), ∀ r ∈ ws, no_overlap (sp, 8 * 0) r := fun _ _ _ =>
    no_overlap_empty _ _
  have lift : ∀ q ∈ [(out, 4 * stride), (p, 1664)], ∀ evs,
      trace_within evs [(seed, 16), (rc, 192), (p, 1664)] [q] →
      trace_within evs [(seed, 16), (rc, 192), (p, 1664)] [(out, 4 * stride), (p, 1664)] :=
    fun q hq _ h => Arm.trace_within_within h (fun r h => ⟨r, h, inside_refl _ _⟩)
      fun r h => ⟨q, hq, List.mem_singleton.1 h ▸ inside_refl _ _⟩
  let S (r : Nat) : List (BitVec 64) :=
    row_state (load64 seed v.mem) (load64 (seed + 8#64) v.mem) (first + r)
  -- After `b` passes each state has had `b` permutations, and `b` blocks of it are stored.
  let I (b : Nat) (g : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    g 7#4 = out + BitVec.ofNat 64 (8 * (21 * b)) ∧ g 1#4 = BitVec.ofNat 64 b ∧ g 10#4 = p ∧
      (∀ i, i = 2#4 ∨ i = 8#4 ∨ i = 9#4 → g i = v.regs i) ∧
      agrees_outside [(out, 4 * stride), (p, 1664)] v.mem m ∧ rows4a_masks p m ∧
      (memory_words rc 24 v.mem = round_constants → ∀ r, r < 4 →
        rows4a_holds rows4a_home p z m r (iter_p (S r) b) ∧ ∀ t, t < 21 * b →
          rows8_word out stride m r t = nth (t % 21) (iter_p (S r) (t / 21 + 1)))
  obtain ⟨e0, g4, g10, k0⟩ := rows4a_enter (rr := [(seed, 16), (rc, 192), (p, 1664)])
    (ws := [(p, 1664)]) List.mem_cons_self v (hc.1 ▸ hp)
  refine reaches_seq (reaches_within (M := (· = wide_run frodo_shake_rows4_avx2_0 v))
    (lift _ (by simp)) (frodo_reaches (hfr _) ⟨e0, rfl⟩)) fun x0 r0 ⟨e, a0⟩ => ?_
  rw [← e] at g4 g10 k0
  obtain ⟨e1, g1, k1, z1⟩ := rows4a_head (rr := [(seed, 16), (rc, 192), (p, 1664)])
    (ws := [(out, 4 * stride), (p, 1664)]) (by simp) (by simp) (by simp) nsp hb.2.2.2.2 x0 g10
    ((runs_keeps_gpr r0 (by decide)).trans h6) ((runs_keeps_gpr r0 (by decide)).trans h1) k0
  have hseed := load64_of_agrees_outside_offset a0 fun q hq => List.mem_singleton.1 hq ▸ nsp
  have hs0 := hseed 0 (by decide)
  rw [BitVec.add_zero] at hs0
  rw [hs0, hseed 8 (by decide)] at z1
  refine reaches_seq (M := (· = wide_run frodo_rows4a_lanes x0)) (frodo_reaches (hfr _) ⟨e1, rfl⟩)
    fun y hy e => reaches_seq (reaches_loop (n := blocks) I hb.1 ?_
      ⟨(runs_keeps_gpr (.seq r0 hy) (by decide)).trans (h7.trans (BitVec.add_zero _).symm), e ▸ g1,
        (runs_keeps_gpr hy (by decide)).trans g10,
        fun i hi => runs_keeps_gpr (.seq r0 hy) (by revert i; decide), runs_agrees (.seq r0 hy),
        e ▸ k1, fun _ r hr => ⟨e ▸ z1 r hr, nofun⟩⟩) fun w rw' hw =>
      reaches_seq (M := (· = wide_run frodo_shake_rows4_avx2_7 w))
        (frodo_reaches (hfr _) ⟨frodo_added_nil, rfl⟩) fun _ _ e' =>
          reaches_imp (leave_vex_run _ _ _ _) fun _ _ h =>
            ⟨?_, fun hc r t hr ht => h.2 ▸ e' ▸ (hw.2.2.2.2.2.2 hc r hr).2 t ht⟩
  rotate_left
  · rw [h.1, e']
    show w.regs 4#4 + 1696#64 = _
    rw [runs_keeps_gpr (.seq hy rw') (by decide +kernel), g4, BitVec.sub_add_cancel]
  rintro b x hlt ⟨i7, i1, i10, ig, im, ik, iz⟩
  refine reaches_seq (M := fun w => w.regs 0#4 = 0#64 ∧ w.zmm = x.zmm ∧ w.mem = x.mem)
    (frodo_reaches (hfr _) ⟨frodo_added_nil, rfl, rfl, rfl⟩) fun x1 r1 ⟨g0, ez, em⟩ => ?_
  refine reaches_seq (reaches_within (lift _ (by simp)) (rows4a_permute (by simp) (by simp) ncp _
    g0 ((runs_keeps_gpr r1 (by decide)).trans ((ig _ (.inl rfl)).trans h2))
    ((runs_keeps_gpr r1 (by decide)).trans i10) (em ▸ ik))) fun x2 r2 ⟨⟨k2, z2⟩, a2⟩ => ?_
  rw [ez, em] at z2
  rw [em] at a2
  have g2 : ∀ i, i ≠ 0#4 → x2.regs i = x.regs i := fun i hi =>
    runs_keeps_gpr (.seq r1 r2) (by revert i; decide +kernel)
  obtain ⟨e3, g7, g1, zf, m3⟩ := rows4a_block (rr := [(seed, 16), (rc, 192), (p, 1664)])
    (n := 21 * b) hb.2.2.2.1 (by omega) (by simp) (no_overlap_symm nop) x2
    ((g2 _ (by decide)).trans i7) ((g2 _ (by decide)).trans ((ig _ (by decide)).trans h9))
    ((g2 _ (by decide)).trans i10)
  rw [g2 1#4 (by decide), i1, ← BitVec.ofNat_add] at g1 zf
  refine reaches_imp (reaches_within (M := (· = wide_run frodo_shake_rows4_avx2_6 x2))
    (lift _ (by simp)) (frodo_reaches (hfr _) ⟨e3, rfl⟩)) fun x3 r3 ⟨e, a3⟩ => ?_
  rw [← e] at g7 g1 zf m3
  have kept := fun d => rows4a_kept (no_overlap_symm nop) a3 (d := d)
  have g3 : ∀ i, i = 10#4 ∨ i = 2#4 ∨ i = 8#4 ∨ i = 9#4 → x3.regs i = x.regs i := fun i hi =>
    runs_keeps_gpr (.seq r1 (.seq r2 r3)) (by revert i; decide +kernel)
  refine ⟨⟨g7, g1, (g3 _ (.inl rfl)).trans i10, fun i hi => (g3 i (.inr hi)).trans (ig i hi),
    agrees_outside_trans im (runs_agrees (.seq r1 (.seq r2 r3))),
    ⟨(kept 1600 (by decide)).trans k2.1, (kept 1632 (by decide)).trans k2.2⟩, fun h r hr => ?_⟩, ?_⟩
  · have hz := z2 ((memory_words_of_agrees_outside im rc 24 (by simpa using ⟨nco, ncp⟩)).trans h)
      r _ hr (iz h r hr).1
    rw [← iter_p] at hz
    refine ⟨rows4a_holds_kept (no_overlap_symm nop) a3
      (fun j hj => runs_keeps_vec r3 (by revert j; decide +kernel)) hz,
      fun t ht => (m3 r t hr ht).trans ?_⟩
    · split
      · next hlo =>
        have hup : (r + 1) * stride ≤ 4 * stride := Nat.mul_le_mul_right _ hr
        rw [Nat.succ_mul] at hup
        exact (load64_of_agrees_outside_offset a2
          (fun q hq => List.mem_singleton.1 hq ▸ nop) _ (by omega)).trans ((iz h r hr).2 t hlo)
      · rw [hz.1, show t % 21 = t - 21 * b by omega, show t / 21 = b by omega]
  · rw [zf, g2 8#4 (by decide), ig _ (by decide), h8]
    simp only [Option.some.injEq, decide_eq_decide]
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- A call leaves the first blocks of SHAKE128 of the inputs of four rows. -/
theorem FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CORRECT :
    shake_rows_correct frodo_shake_rows4_avx2_mc 4 1696 (fun _ => True) := by
  intro out seed rc first blocks stride D pc sp ra hb hs
  refine prog_correct frodo_shake_rows4_avx2_mc_bridge frodo_shake_rows4_avx2_ok rfl _ _ hs.1
    (rows4a_run hb hs) ?_
  rintro m z m' ⟨rfl, hc⟩ h
  refine ⟨trivial, fun r hr => ?_⟩
  have hup : (r + 1) * stride ≤ 4 * stride := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hup
  rw [subrange_load_list out m' (by omega),
    shake128_row_input (length_load_list _ _ _) (by omega),
    le64_at_load_list seed m (by decide), le64_at_load_list seed m (by decide),
    BitVec.add_zero]
  refine squeezed_of_memory (rw := 21) fun k l hk hl => ?_
  rw [Arm.add_ofNat_add_ofNat]
  refine (h hc r (21 * k + l) hr (by omega)).trans ?_
  rw [show (21 * k + l) % 21 = l by omega, show (21 * k + l) / 21 = k by omega]

theorem FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_SAFE :
    shake_rows_safe frodo_shake_rows4_avx2_mc 4 1696 :=
  ⟨fun args pc sp ra => laid_events frodo_shake_rows4_avx2_prog 3576 0 args pc sp sp ra,
    fun e _ _ _ _ _ _ _ _ _ _ hb hs ha => ha ▸ prog_safe frodo_shake_rows4_avx2_mc_bridge
      frodo_shake_rows4_avx2_ok rfl e hs.1 (rows4a_run hb hs)⟩

end FrodoAsm.X86
