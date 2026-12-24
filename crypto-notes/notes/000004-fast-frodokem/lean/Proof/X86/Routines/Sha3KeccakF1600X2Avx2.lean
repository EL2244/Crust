import Proof.X86.Routines.Sha3KeccakF1600X2Avx2Laid
import Proof.X86.Routines.FrodoShakeRows4Avx2

/-!
# `sha3_keccak_f1600_x2_avx2`: `_CORRECT` and `_SAFE`

The two states are in the frame, from the address `p` in `r10`: field `s` of 64 bits of the 16 bytes
at an offset is a lane of state `s`. A round goes from one copy of the states to the other. Before
it and after it, the two halves of vector register `c`, for `c` below 5, add up to the parity of
column `c`.
-/

namespace FrodoAsm.X86

open Frodo Keccak Wide trace_event

/-! ## The two halves of a register -/

/-- The halves of the values of instructions of 256 bits. -/
theorem x2_wide (x : BitVec 512) :
    (∀ f, zlane (wmap1 V256 f x) 0 = f (zlane x 0) ∧
      zlane (wmap1 V256 f x) 1 = f (zlane x 1) ∧
      zlane (wdup V256 f x) 0 = f (zlane x 0)) ∧
    (∀ g y, zlane (wmap2 V256 g x y) 0 = g (zlane x 0) (zlane y 0) ∧
      zlane (wmap2 V256 g x y) 1 = g (zlane x 1) (zlane y 1)) ∧
    zlane (wlow V256 x) 0 = zlane x 0 ∧ zlane (wlow V256 x) 1 = zlane x 1 :=
  ⟨fun _ => ⟨zlane_wmap1 (by decide) .., zlane_wmap1 (by decide) .., zlane_wdup (by decide) ..⟩,
    fun _ _ => ⟨zlane_wmap2 (by decide) .., zlane_wmap2 (by decide) ..⟩,
    zlane_wlow (by decide) _, zlane_wlow (by decide) _⟩

/-- The halves of the values of instructions of 128 bits. -/
theorem x2_narrow (x : BitVec 512) :
    (∀ g y, zlane (wmap2 V128 g x y) 0 = g (zlane x 0) (zlane y 0) ∧
      zlane (wmap2 V128 g x y) 1 = 0#128) ∧
    zlane (wlow V128 x) 0 = zlane x 0 ∧ zlane (wlow V128 x) 1 = 0#128 :=
  ⟨fun _ _ => ⟨zlane_wmap2 (by decide) .., zlane_wjoin_above (by decide) _⟩,
    zlane_wlow (by decide) _, zlane_wjoin_above (by decide) _⟩

/-- The halves of the values of the instructions that move halves. -/
theorem x2_moved (x y : BitVec 512) :
    zlane (winsert 1 x y) 0 = zlane x 0 ∧ zlane (winsert 1 x y) 1 = zlane y 0 ∧
    zlane (wperm2 33#8 x y) 0 = zlane x 1 ∧ zlane (wperm2 33#8 x y) 1 = zlane y 0 ∧
    zlane (wblendd 240#8 x y) 0 = zlane x 0 ∧ zlane (wblendd 240#8 x y) 1 = zlane y 1 :=
  ⟨zlane_wjoin (sz := V256) (by decide) _, zlane_wjoin (sz := V256) (by decide) _,
    zlane_wperm2 (by decide) .., zlane_wperm2 (by decide) ..,
    zlane_wblendd_f0 (by decide) .., zlane_wblendd_f0 (by decide) ..⟩

/-- The halves of what a store of 256 bits writes. -/
theorem x2_stored (x : BitVec 512) :
    BitVec.extractLsb' 0 128 (zero_ext x : BitVec 256) = zlane x 0 ∧
    BitVec.extractLsb' 128 128 (zero_ext x : BitVec 256) = zlane x 1 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [getLsbD_zlane, zero_ext, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
      show i < 256 by omega, show 128 + i < 256 by omega, decide_true, Bool.true_and, Nat.mul_zero,
      Nat.mul_one, Nat.zero_add]

/-- A field of zeros. -/
theorem x2_zero (s : Nat) : field 64 0#128 s = 0#64 := by simp [field, bits_at]

/-! ## The rounds -/

/-- The offsets of the lanes before an even round. -/
def x2_home : List (BitVec 64) :=
  [640#64, 656#64, 672#64, 688#64, 704#64, 0#64, 32#64, 64#64, 96#64, 128#64, 16#64,
    48#64, 80#64, 112#64, 144#64, 160#64, 192#64, 224#64, 256#64, 288#64, 176#64, 208#64,
    240#64, 272#64, 304#64]

/-- The offsets of the lanes before an odd round. -/
def x2_away : List (BitVec 64) :=
  [720#64, 736#64, 752#64, 768#64, 784#64, 320#64, 352#64, 384#64, 416#64, 448#64, 336#64,
    368#64, 400#64, 432#64, 464#64, 480#64, 512#64, 544#64, 576#64, 608#64, 496#64, 528#64,
    560#64, 592#64, 624#64]

/-- State `s`, whose lanes are at the offsets `q` from `p`. -/
def x2_state (q : List (BitVec 64)) (p : BitVec 64) (m : Memory) (s : Nat) : List (BitVec 64) :=
  q.map fun d => field 64 (load128 (p + d) m) s

/-- The sum of field `s` of the two halves of a register. -/
def x2_sum (x : BitVec 512) (s : Nat) : BitVec 64 :=
  field 64 (zlane x 0) s ^^^ field 64 (zlane x 1) s

/-- State `s` is `S`, and the registers 0 to 4 have its parities. -/
def x2_holds (q : List (BitVec 64)) (p : BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory)
    (s : Nat) (S : List (BitVec 64)) : Prop :=
  x2_state q p m s = S ∧ [x2_sum (z 0#5) s, x2_sum (z 1#5) s, x2_sum (z 2#5) s, x2_sum (z 3#5) s,
    x2_sum (z 4#5) s] = rows4a_parities (x2_state q p m s)

/-- The count in field `s` of half `l` of the 32 bytes at `a`. -/
def x2_count (a : BitVec 64) (m : Memory) (l s : Nat) : Nat :=
  (field 64 (zlane (zero_ext (load256 a m)) l) s).toNat

/-- The table at `t` has the counts of the shifts. -/
def x2_counts (t : BitVec 64) (m : Memory) (s : Nat) : Prop :=
  ([0#64, 32#64, 64#64, 96#64, 128#64, 160#64, 192#64, 224#64, 256#64, 288#64, 320#64,
    352#64, 384#64, 416#64, 448#64, 480#64, 512#64, 544#64, 576#64, 608#64].map fun d =>
      (x2_count (t + d) m 0 s, x2_count (t + d) m 1 s)) =
    [(28, 1), (36, 63), (20, 6), (44, 58), (3, 25), (61, 39), (45, 8), (19, 56), (61, 18),
      (3, 46), (27, 62), (37, 2), (36, 55), (28, 9), (10, 39), (54, 25), (15, 41),
      (49, 23), (56, 2), (8, 62)]

/-- The list `is` loads the constant at offset `d`, and is a round of each state from the offsets
`q` to the offsets `q'`. -/
def x2_round (is : List instruction) (d : BitVec 64) (q q' : List (BitVec 64)) : Prop :=
  ∀ (v : wide_state) (rr ws : List (BitVec 64 × Nat)), (v.regs 10#4, 800) ∈ rr →
    (v.regs 10#4, 800) ∈ ws → (v.regs 2#4, 640) ∈ rr →
    inside (v.regs 6#4 + (v.regs 0#4 + d)) 8 rr →
    no_overlap (v.regs 2#4, 640) (v.regs 10#4, 800) →
    no_overlap (v.regs 6#4 + (v.regs 0#4 + d), 8) (v.regs 10#4, 800) →
    (wide_run is v).regs = v.regs ∧ frodo_added rr ws v.ev (wide_run is v).ev ∧
    ∀ ir s S, s < 2 → x2_counts (v.regs 2#4) v.mem s → x2_holds q (v.regs 10#4) v.zmm v.mem s S →
      load64 (v.regs 6#4 + (v.regs 0#4 + d)) v.mem = round_constant ir →
      x2_holds q' (v.regs 10#4) (wide_run is v).zmm (wide_run is v).mem s (keccak_round S ir)

/-- The words of a round as the lists compute them, in the shape of `keccak_round_lanes`. -/
theorem x2_shapes :
    (∀ (x : BitVec 64) (j k : Nat), k + j = 64 → k < 64 → x >>> j ||| x <<< k = BitVec.rotateLeft x k) ∧
    (∀ (x : BitVec 64) (j k : Nat), k + j = 64 → k < 64 → x <<< k ||| x >>> j = BitVec.rotateLeft x k) ∧
    (∀ c e : BitVec 64, c >>> 63 ^^^ e ^^^ c <<< 1 = e ^^^ BitVec.rotateLeft c 1 ∧
      e ^^^ c >>> 63 ^^^ c <<< 1 = e ^^^ BitVec.rotateLeft c 1 ∧
      c <<< 1 ^^^ (c >>> 63 ^^^ e) = e ^^^ BitVec.rotateLeft c 1 ∧
      c <<< 1 ^^^ (e ^^^ c >>> 63) = e ^^^ BitVec.rotateLeft c 1) ∧
    (∀ (c e : BitVec 64) (u : BitVec 128) (s : Nat),
      e ^^^ BitVec.rotateLeft c 1 ^^^ field 64 u s = field 64 u s ^^^ (e ^^^ BitVec.rotateLeft c 1)) ∧
    (∀ a b c : BitVec 64, (~~~a &&& b) ^^^ c = c ^^^ (~~~a &&& b)) ∧
    (∀ x : BitVec 64, BitVec.rotateLeft x 0 = x) ∧
    (∀ (ir : Nat) (x : BitVec 64), round_constant ir ^^^ x = x ^^^ round_constant ir) ∧
    ∀ (x : BitVec 512) (s : Nat), field 64 (zlane x 1) s ^^^ field 64 (zlane x 0) s =
      field 64 (zlane x 0) s ^^^ field 64 (zlane x 1) s := by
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
  exact ⟨hk, fun x j k h hlt => (BitVec.or_comm _ _).trans (hk x j k h hlt),
    fun c e => ⟨hd c e, by rw [← hd]; ac_rfl, by rw [← hd]; ac_rfl, by rw [← hd]; ac_rfl⟩,
    fun _ _ _ _ => BitVec.xor_comm _ _, fun _ _ _ => BitVec.xor_comm _ _,
    fun x => by rw [op_rol_eq x (by decide), ite_eq_left rfl], fun _ _ => BitVec.xor_comm _ _,
    fun _ _ => BitVec.xor_comm _ _⟩

/-- A field of each function of lanes that a round has. -/
theorem x2_fields {s : Nat} (hs : s < 2) :
    (∀ x y, field 64 (pandn x y) s = ~~~field 64 x s &&& field 64 y s ∧
      field 64 (psllvq x y) s = field 64 x s <<< (field 64 y s).toNat ∧
      field 64 (psrlvq x y) s = field 64 x s >>> (field 64 y s).toNat) ∧
    (∀ x k, field 64 (psllq k x) s = field 64 x s <<< k ∧
      field 64 (psrlq k x) s = field 64 x s >>> k) ∧
    ∀ w : BitVec 64, field 64 (pdup 64 (zlane (replicate_to w) 0)) s = w :=
  ⟨fun _ _ => ⟨field_pandn (by omega) .., field_psllvq hs .., field_psrlvq hs ..⟩,
    fun _ _ => ⟨field_psllq hs .., field_psrlq hs ..⟩, fun _ => by
      rw [field_pdup (by omega), field_zlane (k := 2) rfl _ _ (by decide), rows8_low_dup]⟩

/-- Bytes at the start or at an offset of a region, for the simplifier. -/
theorem x2_inside {rs : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : (b, n) ∈ rs) :
    (∀ k, k ≤ n → inside b k rs) ∧
      ∀ off k, off + k ≤ n → inside (b + BitVec.ofNat 64 off) k rs :=
  ⟨fun _ => inside_start h, fun _ _ => inside_offset h⟩

set_option maxRecDepth 8000 in
/-- The even list of the loop is a round. -/
theorem x2_even : x2_round frodo_x2_even 0#64 x2_home x2_away := by
  rintro ⟨g, z, zf, m, ev⟩ rr ws hr hw ht hc nt nc
  dsimp only at hr hw ht hc nt nc
  rw [file16_eta g, file32_eta z]
  rw [BitVec.add_zero] at hc nc
  wide_eval frodo_x2_even [load_store, true_and]
  refine ⟨?_, fun ir s S hs hT ⟨hS, hP⟩ hrc => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (by simp (disch := decide) only [x2_inside hw]) ?_
      | refine frodo_added_load
          (by simp (disch := decide) only [x2_inside hr, x2_inside ht, hc]) ?_
  subst hS
  simp only [x2_holds, x2_state, x2_sum, x2_counts, x2_count, rows4a_parities, x2_home, x2_away,
    List.map_cons, List.map_nil, file32_read, BitVec.add_zero, load_store, List.cons.injEq,
    Prod.mk.injEq, and_true, x2_stored] at hP hT ⊢
  constructor
  · simp only [keccak_round_lanes, x2_wide, x2_narrow, x2_moved, zlane_zx128, field_pxor, field_por,
      x2_fields hs, x2_shapes, hP, hT, hrc, Nat.reduceAdd, Nat.reduceLT]
  · simp only [x2_wide, x2_narrow, field_pxor, x2_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

set_option maxRecDepth 8000 in
/-- The odd list of the loop is a round. -/
theorem x2_odd : x2_round frodo_x2_odd 8#64 x2_away x2_home := by
  rintro ⟨g, z, zf, m, ev⟩ rr ws hr hw ht hc nt nc
  dsimp only at hr hw ht hc nt nc
  rw [file16_eta g, file32_eta z]
  wide_eval frodo_x2_odd [load_store, true_and]
  refine ⟨?_, fun ir s S hs hT ⟨hS, hP⟩ hrc => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (by simp (disch := decide) only [x2_inside hw]) ?_
      | refine frodo_added_load
          (by simp (disch := decide) only [x2_inside hr, x2_inside ht, hc]) ?_
  subst hS
  simp only [x2_holds, x2_state, x2_sum, x2_counts, x2_count, rows4a_parities, x2_home, x2_away,
    List.map_cons, List.map_nil, file32_read, BitVec.add_zero, load_store, List.cons.injEq,
    Prod.mk.injEq, and_true, x2_stored] at hP hT ⊢
  constructor
  · simp only [keccak_round_lanes, x2_wide, x2_narrow, x2_moved, zlane_zx128, field_pxor, field_por,
      x2_fields hs, x2_shapes, hP, hT, hrc, Nat.reduceAdd, Nat.reduceLT]
  · simp only [x2_wide, x2_narrow, field_pxor, x2_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

/-- The counts, from the words of the table. -/
theorem x2_counts_of {t : BitVec 64} {m : Memory} {s : Nat} (hs : s < 2)
    (h : memory_words t 80 m = keccak_pair_counts) : x2_counts t m s := by
  have one : ∀ k l, k < 20 → l < 2 → x2_count (t + BitVec.ofNat 64 (32 * k)) m l s =
      (nth (4 * k + 2 * l + s) keccak_pair_counts).toNat := fun k l hk hl => by
    rw [x2_count, zlane_read256 hl, field64_read128 hs, Arm.add_ofNat_add_ofNat,
      Arm.add_ofNat_add_ofNat, ← h, nth_memory_words _ _ (by omega)]
    congr 5
    omega
  refine (show _ = (List.range 20).map fun k => (x2_count (t + BitVec.ofNat 64 (32 * k)) m 0 s,
    x2_count (t + BitVec.ofNat 64 (32 * k)) m 1 s) from rfl).trans ?_
  rw [List.map_congr_left fun k hk => congr (congrArg Prod.mk
    (one k 0 (List.mem_range.1 hk) (by decide))) (one k 1 (List.mem_range.1 hk) (by decide))]
  clear one
  revert s
  decide +kernel

/-- The loop permutes each state. -/
theorem x2_permute {c : Nat} {sp rc t p : BitVec 64} {rr : List (BitVec 64 × Nat)} {o1 o2 : Nat}
    (hr : (rc, 192) ∈ rr) (ht : (t, 640) ∈ rr) (hp : (p, 800) ∈ rr)
    (nc : no_overlap (rc, 192) (p, 800)) (nt : no_overlap (t, 640) (p, 800))
    (v : wide_state) (h0 : v.regs 0#4 = 0#64) (h6 : v.regs 6#4 = rc) (h2 : v.regs 2#4 = t)
    (h10 : v.regs 10#4 = p) :
    reaches ⟨c, sp, 0⟩ rr [(p, 800)] (.loop o1 o2 <| .seq (.run frodo_x2_even) <|
        .seq (.run frodo_x2_odd) (.run frodo_rows8_count)) v fun w =>
      memory_words rc 24 v.mem = round_constants → memory_words t 80 v.mem = keccak_pair_counts →
        ∀ s S, s < 2 → x2_holds x2_home p v.zmm v.mem s S →
          x2_holds x2_home p w.zmm w.mem s (keccak_f S) := by
  simp only [keccak_f_eq]
  refine reaches_imp (reaches_loop (n := 12) (fun u g z m => g 0#4 = BitVec.ofNat 64 (16 * u) ∧
    g 6#4 = rc ∧ g 2#4 = t ∧ g 10#4 = p ∧ agrees_outside [(p, 800)] v.mem m ∧
    (memory_words rc 24 v.mem = round_constants → memory_words t 80 v.mem = keccak_pair_counts →
      ∀ s S, s < 2 → x2_holds x2_home p v.zmm v.mem s S →
        x2_holds x2_home p z m s (keccak (2 * u) S))) (by decide)
    ?_ ⟨h0, h6, h2, h10, agrees_outside_refl _ _, fun _ _ _ _ _ h => h⟩) fun _ _ h => h.2.2.2.2.2
  rintro u x hu ⟨i0, i6, i2, i10, im, iz⟩
  have hfr : ∀ r ∈ [(p, 800)], no_overlap (sp, 8 * 0) r := fun _ _ => no_overlap_empty _ _
  have hc : ∀ i d m, i < 24 → d = 8 * i → agrees_outside [(p, 800)] v.mem m →
      memory_words rc 24 v.mem = round_constants →
      load64 (rc + BitVec.ofNat 64 d) m = round_constant i := fun i d m hi hd ha h => by
    rw [round_constant_eq i hi, ← h, ← memory_words_of_agrees_outside ha rc 24 fun q hq =>
      List.mem_singleton.1 hq ▸ nc, nth_memory_words _ _ hi, hd]
  have hk : ∀ m s, s < 2 → agrees_outside [(p, 800)] v.mem m →
      memory_words t 80 v.mem = keccak_pair_counts → x2_counts t m s := fun m s hs ha h =>
    x2_counts_of hs ((memory_words_of_agrees_outside ha t 80 fun q hq =>
      List.mem_singleton.1 hq ▸ nt).trans h)
  have h1 := x2_even x rr [(p, 800)]
  rw [i0, i6, i2, i10, ← BitVec.ofNat_add] at h1
  obtain ⟨g1, e1, z1⟩ := h1 hp List.mem_cons_self ht (inside_offset hr (by omega)) nt
    (no_overlap_offset nc _ 8 (by omega))
  refine reaches_seq (M := (· = wide_run frodo_x2_even x)) (frodo_reaches hfr ⟨e1, rfl⟩)
    fun y ry hy => ?_
  rw [← hy] at g1 z1
  have h2 := x2_odd y rr [(p, 800)]
  rw [g1, i0, i6, i2, i10, ← BitVec.ofNat_add] at h2
  obtain ⟨g2, e2, z2⟩ := h2 hp List.mem_cons_self ht (inside_offset hr (by omega)) nt
    (no_overlap_offset nc _ 8 (by omega))
  refine reaches_seq (M := (· = wide_run frodo_x2_odd y)) (frodo_reaches hfr ⟨e2, rfl⟩)
    fun w rw' hw => ?_
  rw [← hw] at g2 z2
  have ay := agrees_outside_trans im (runs_agrees ry)
  have aw := agrees_outside_trans ay (runs_agrees rw')
  refine reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
    ⟨⟨?_, (congrFun g2 6#4).trans i6, (congrFun g2 2#4).trans i2, (congrFun g2 10#4).trans i10, aw,
      fun h h' s S hs hS => ?_⟩, ?_⟩
  · show w.regs 0#4 + 16#64 = _
    rw [g2, i0, ← BitVec.ofNat_add, Nat.mul_succ]
  · exact z2 (2 * u + 1) s _ hs (hk _ s hs ay h') (z1 (2 * u) s _ hs (hk _ s hs im h')
      (iz h h' s S hs hS) (hc _ _ _ (by omega) (by omega) im h))
      (hc _ _ _ (by omega) (by omega) ay h)
  · show some (decide (w.regs 0#4 + 16#64 = 192#64)) = _
    rw [g2, i0]
    exact (by decide : ∀ u, u < 12 → some (decide (BitVec.ofNat 64 (16 * u) + 16#64 = 192#64)) =
      some (decide (u + 1 = 12))) u hu

/-! ## The frame, and the way in and out -/

/-- State `s` of the array, by its words. -/
theorem x2_group (a : BitVec 64) (m : Memory) {s : Nat} (hs : s < 2) :
    group (memory_words a 50 m) s =
      (List.range 25).map fun l => load64 (a + BitVec.ofNat 64 (8 * (25 * s + l))) m := by
  rw [memory_words_def]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals rfl

/-- The words of what a store of 128 bits writes. -/
theorem x2_words (x : BitVec 128) :
    BitVec.extractLsb' 0 64 x = field 64 x 0 ∧ BitVec.extractLsb' 64 64 x = field 64 x 1 :=
  ⟨rfl, rfl⟩

/-- A field of an interleaving. -/
theorem x2_unpack (x y : BitVec 128) :
    field 64 (punpckqdq 0 x y) 0 = field 64 x 0 ∧ field 64 (punpckqdq 0 x y) 1 = field 64 y 0 ∧
    field 64 (punpckqdq 64 x y) 0 = field 64 x 1 ∧ field 64 (punpckqdq 64 x y) 1 = field 64 y 1 :=
  ⟨field_punpcklqdq (by decide) .., field_punpcklqdq (by decide) ..,
    field_punpckhqdq (by decide) .., field_punpckhqdq (by decide) ..⟩

set_option maxRecDepth 8000 in
/-- The states go to the frame. -/
theorem x2_load {rr ws : List (BitVec 64 × Nat)} {a p : BitVec 64} (hw : (p, 800) ∈ ws)
    (hr : (a, 400) ∈ rr) (hno : no_overlap (a, 400) (p, 800)) (v : wide_state)
    (h7 : v.regs 7#4 = a) (h10 : v.regs 10#4 = p) :
    frodo_added rr ws v.ev (wide_run frodo_x2_load v).ev ∧
      (wide_run frodo_x2_load v).regs 0#4 = 0#64 ∧
      ∀ s, s < 2 → x2_holds x2_home p (wide_run frodo_x2_load v).zmm
        (wide_run frodo_x2_load v).mem s (group (memory_words a 50 v.mem) s) := by
  have order : ∀ a b c d e : BitVec 64,
      a ^^^ b ^^^ d ^^^ (0#64 ^^^ c ^^^ e) = a ^^^ b ^^^ c ^^^ d ^^^ e := fun _ _ _ _ _ => by
    ac_rfl
  rw [frodo_state_eta v, h7, h10]
  wide_eval frodo_x2_load [load_store, true_and]
  refine ⟨?_, fun s hs => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (by simp (disch := decide) only [x2_inside hw]) ?_
      | refine frodo_added_load (by simp (disch := decide) only [x2_inside hr]) ?_
  rw [x2_group a _ hs]
  simp only [x2_holds, x2_state, x2_sum, rows4a_parities, x2_home, List.map_cons, List.map_nil,
    file32_read, BitVec.add_zero, load_store, x2_stored, x2_wide, x2_narrow, x2_moved, field_pxor,
    zlane_zx128]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals
    simp only [x2_unpack, x2_zero, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := decide) only [field64_read128, Arm.add_ofNat_add_ofNat, BitVec.add_zero,
        List.range, List.range.loop, List.map_cons, List.map_nil, Nat.reduceMul, Nat.reduceAdd]
    all_goals exact order ..

set_option maxRecDepth 8000 in
/-- The states go back to the array. -/
theorem x2_store {rr ws : List (BitVec 64 × Nat)} {a p : BitVec 64} (hw : (a, 400) ∈ ws)
    (hr : (p, 800) ∈ rr) (hno : no_overlap (a, 400) (p, 800)) (v : wide_state)
    (h7 : v.regs 7#4 = a) (h10 : v.regs 10#4 = p) :
    frodo_added rr ws v.ev (wide_run frodo_x2_store v).ev ∧ ∀ s, s < 2 →
      group (memory_words a 50 (wide_run frodo_x2_store v).mem) s = x2_state x2_home p v.mem s := by
  rw [frodo_state_eta v, h7, h10]
  wide_eval frodo_x2_store [load_store, true_and]
  refine ⟨?_, fun s hs => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (by simp (disch := decide) only [x2_inside hw]) ?_
      | refine frodo_added_load (by simp (disch := decide) only [x2_inside hr]) ?_
  rw [x2_group a _ hs]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals
    simp only [x2_state, x2_home, List.range, List.range.loop, List.map_cons, List.map_nil,
      Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, load_store, x2_words, zlane_wextract, x2_wide,
      x2_narrow, x2_unpack, zlane_zx128]
    simp (disch := decide) only [zlane_read256, Arm.add_ofNat_add_ofNat, BitVec.add_zero,
      Nat.reduceMul, Nat.reduceAdd]

/-! ## The call -/

/-- What a call leaves. -/
def x2_post (a rc t : BitVec 64) (m : Memory) (_ : BitVec 5 → BitVec 512) (m' : Memory) : Prop :=
  memory_words rc 24 m = round_constants → memory_words t 80 m = keccak_pair_counts →
    ∀ s, s < 2 → group (memory_words a 50 m') s = keccak_f (group (memory_words a 50 m) s)

/-- The run of a call. -/
theorem x2_run {a rc t sp : BitVec 64} {pc len : Nat}
    (hs : separate pc len sp [(rc, 192), (t, 640)] [(a, 400), (sp - 832#64, 832)])
    (v : wide_state) (hc : called [a, rc, t] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩ [(rc, 192), (t, 640), (a, 400), (sp - 832#64, 832)]
      [(a, 400), (sp - 832#64, 832)] sha3_keccak_f1600_x2_avx2_prog v fun w =>
        abi_kept v w ∧ x2_post a rc t v.mem w.zmm w.mem := by
  obtain ⟨h7, h6, h2⟩ : v.regs 7#4 = a ∧ v.regs 6#4 = rc ∧ v.regs 2#4 = t := by
    simpa [arg_regs] using hc.2
  obtain ⟨d, hd, hp⟩ := rows4a_align (sp - 832#64)
  have hin := FrodoAsm.inside_offset (sp - 832#64) d 800 832 (by omega)
  have part : ∀ q, no_overlap q (sp - 832#64, 832) →
      no_overlap q (sp - 832#64 + BitVec.ofNat 64 d, 800) := fun q h =>
    no_overlap_part_right h d 800 (by omega)
  have ncp := part (rc, 192) (hs.2.2 _ (by simp) _ (by simp))
  have ntp := part (t, 640) (hs.2.2 _ (by simp) _ (by simp))
  have nap := part (a, 400) (by simpa using hs.2.1)
  clear part
  generalize sp - 832#64 + BitVec.ofNat 64 d = p at hp hin ncp ntp nap
  -- The run is inside the array, the tables and the 800 bytes from `p`.
  refine reaches_imp (reaches_within (rr' := [(rc, 192), (t, 640), (a, 400), (p, 800)])
    (ws' := [(a, 400), (p, 800)])
    (M := fun w => w.regs 4#4 = v.regs 4#4 ∧ x2_post a rc t v.mem w.zmm w.mem)
    (fun _ h => Arm.trace_within_within h ?_ ?_) ?_) fun w hw h => ⟨fun i hi => ?_, h.1.2⟩
  · simp [Arm.regions_within, inside_refl, hin, -BitVec.toNat_sub]
  · simp [Arm.regions_within, inside_refl, hin, -BitVec.toNat_sub]
  rotate_left
  · rcases hi with rfl | hi
    · exact h.1.1
    · exact runs_keeps_gpr hw (by revert i; decide +kernel)
  have hfr : ∀ ws : List (BitVec 64 × Nat), ∀ r ∈ ws, no_overlap (sp, 8 * 0) r := fun _ _ _ =>
    no_overlap_empty _ _
  have lift : ∀ evs, trace_within evs [(rc, 192), (t, 640), (a, 400), (p, 800)] [(p, 800)] →
      trace_within evs [(rc, 192), (t, 640), (a, 400), (p, 800)] [(a, 400), (p, 800)] :=
    fun _ h => Arm.trace_within_within h (fun r h => ⟨r, h, inside_refl _ _⟩)
      fun r h => ⟨r, .tail _ h, inside_refl _ _⟩
  refine reaches_seq (M := fun x => x.regs 4#4 = v.regs 4#4 - 832#64 ∧ x.regs 10#4 = p ∧
    x.mem = v.mem) (frodo_reaches (hfr _) ⟨frodo_added_nil, rfl, (hc.1 ▸ hp :), rfl⟩)
    fun x0 r0 ⟨g4, g10, m0⟩ => ?_
  obtain ⟨e1, g0, z1⟩ := x2_load (rr := [(rc, 192), (t, 640), (a, 400), (p, 800)])
    (ws := [(p, 800)]) List.mem_cons_self (by simp) nap x0
    ((runs_keeps_gpr r0 (by decide)).trans h7) g10
  refine reaches_seq (reaches_within (M := (· = wide_run frodo_x2_load x0)) lift
    (frodo_reaches (hfr _) ⟨e1, rfl⟩)) fun x1 r1 ⟨e, a1⟩ => ?_
  rw [← e, m0] at z1
  rw [← e] at g0
  rw [m0] at a1
  refine reaches_seq (reaches_within lift (x2_permute (by simp) (by simp) (by simp) ncp ntp x1 g0
    ((runs_keeps_gpr (.seq r0 r1) (by decide +kernel)).trans h6)
    ((runs_keeps_gpr (.seq r0 r1) (by decide +kernel)).trans h2)
    ((runs_keeps_gpr r1 (by decide +kernel)).trans g10))) fun x2 r2 ⟨z2, _⟩ => ?_
  obtain ⟨e3, m3⟩ := x2_store (rr := [(rc, 192), (t, 640), (a, 400), (p, 800)])
    (ws := [(a, 400), (p, 800)]) List.mem_cons_self (by simp) nap x2
    ((runs_keeps_gpr (.seq r0 (.seq r1 r2)) (by decide +kernel)).trans h7)
    ((runs_keeps_gpr (.seq r1 r2) (by decide +kernel)).trans g10)
  refine reaches_seq (M := (· = wide_run frodo_x2_store x2)) (frodo_reaches (hfr _) ⟨e3, rfl⟩)
    fun x3 r3 e => reaches_seq (M := (· = wide_run frodo_x2_leave x3))
      (frodo_reaches (hfr _) ⟨frodo_added_nil, rfl⟩) fun _ _ e' =>
        reaches_imp (leave_vex_run _ _ _ _) fun _ _ h => ⟨?_, fun hc ht s hs => ?_⟩
  · rw [h.1, e']
    show x3.regs 4#4 + 832#64 = _
    rw [runs_keeps_gpr (.seq r1 (.seq r2 r3)) (by decide +kernel), g4, BitVec.sub_add_cancel]
  · rw [h.2, e']
    show group (memory_words a 50 x3.mem) s = _
    rw [e, m3 s hs]
    exact (z2 ((memory_words_of_agrees_outside a1 rc 24 (by simpa using ncp)).trans hc)
      ((memory_words_of_agrees_outside a1 t 80 (by simpa using ntp)).trans ht) s _ hs (z1 s hs)).1

/-- A call permutes the two states. -/
theorem SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CORRECT :
    keccak_pair_correct sha3_keccak_f1600_x2_avx2_mc := by
  intro a rc t A pc sp ra hs
  refine prog_correct sha3_keccak_f1600_x2_avx2_mc_bridge sha3_keccak_f1600_x2_avx2_ok rfl _ _ hs.1
    (x2_run hs) ?_
  rintro m z m' ⟨rfl, hc, ht⟩ h
  refine ⟨(memory_words_length ..).trans (memory_words_length ..).symm, fun s hs => h hc ht s ?_⟩
  rwa [memory_words_length] at hs

/-- The arguments decide the events of a call, which are inside the regions. -/
theorem SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_SAFE :
    keccak_pair_safe sha3_keccak_f1600_x2_avx2_mc :=
  ⟨fun args pc sp ra => laid_events sha3_keccak_f1600_x2_avx2_prog _ 0 args pc sp sp ra,
    fun e _ _ _ _ _ _ _ hs ha => ha ▸ prog_safe sha3_keccak_f1600_x2_avx2_mc_bridge
      sha3_keccak_f1600_x2_avx2_ok rfl e hs.1 (x2_run hs)⟩

end FrodoAsm.X86
