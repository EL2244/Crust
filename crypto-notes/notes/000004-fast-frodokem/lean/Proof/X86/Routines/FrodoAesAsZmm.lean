import Proof.Frodo.Sums
import Proof.X86.WideEval
import Proof.X86.WideLanes
import Proof.X86.Routines.FrodoAes
import Proof.X86.Routines.FrodoAesAsVnniLaid
import Proof.X86.Routines.FrodoAesShape

/-!
# `frodo_aes_as_vnni`, and lemmas that other variants of `aes_as` use

A pass makes eight rows of the product, row `i` and row `i + 4` in one lane of the registers. A
step takes eight columns: the blocks of the step are in the registers 16 and 17, those of the next
step after some rounds in 18 and 19, and the sums in 0 to 15. `asz_form` is the `aes_form` from
what its three lists do.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-! ## Lanes -/

/-- The sum of the low halves of the four 32-bit fields. -/
def asz_sum (x : BitVec 128) : BitVec 16 :=
  field 16 x 6 + field 16 x 2 + (field 16 x 4 + field 16 x 0)

/-- The low half of a 32-bit field of a sum of products. -/
theorem asz_even {q : Nat} (h : q < 4) (d x y : BitVec 128) :
    field 16 (paddd d (pmaddwd x y)) (2 * q) = field 16 d (2 * q) +
      (field 16 x (2 * q) * field 16 y (2 * q) +
        field 16 x (2 * q + 1) * field 16 y (2 * q + 1)) := by
  have e := fun (z : BitVec 128) (j : Nat) (hj : j < 2) =>
    field_field (v := 16) (w := 32) rfl z q hj
  rw [← Nat.add_zero (2 * q), ← e _ 0 (by decide), field_paddd h, field_add32, field_pmaddwd h,
    field_madd32]
  simp only [e _ 0 (by decide), e _ 1 (by decide), Nat.add_zero]

/-- The sum after a step. -/
theorem asz_sum_step (d x y : BitVec 128) :
    asz_sum (paddd d (pmaddwd x y)) = asz_sum d + bsum 8 fun e => field 16 x e * field 16 y e := by
  have h := fun q h => asz_even (q := q) h d x y
  rw [asz_sum, asz_sum, bsum_eight, h 3 (by decide), h 1 (by decide), h 2 (by decide),
    h 0 (by decide)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  ac_rfl

/-- A 16-bit field of an interleaving of 32-bit fields. -/
theorem asz_field_dq {j : Nat} (h : j < 8) (x y : BitVec 128) :
    (field 16 (punpckdq 0 x y) j =
      field 16 (if j / 2 % 2 = 0 then x else y) (2 * (j / 4) + j % 2)) ∧
    field 16 (punpckdq 64 x y) j =
      field 16 (if j / 2 % 2 = 0 then x else y) (2 * (2 + j / 4) + j % 2) := by
  have e := fun (z : BitVec 128) (i : Nat) =>
    field_field (v := 16) (w := 32) rfl z i (Nat.mod_lt j (by decide : 0 < 2))
  have h4 : j / 2 / 2 = j / 4 := by omega
  conv => enter [1, 1]; rw [← Nat.div_add_mod j 2, ← e, field_punpckldq (by omega), h4]
  conv => enter [2, 1]; rw [← Nat.div_add_mod j 2, ← e, field_punpckhdq (by omega), h4]
  split <;> exact ⟨e _ _, e _ _⟩

/-- A 16-bit field of an interleaving of 64-bit fields. -/
theorem asz_field_qdq {j : Nat} (h : j < 8) (x y : BitVec 128) :
    field 16 (punpckqdq 0 x y) j = field 16 (if j / 4 = 0 then x else y) (j % 4) := by
  have e := fun (z : BitVec 128) (i : Nat) =>
    field_field (v := 16) (w := 64) rfl z i (Nat.mod_lt j (by decide : 0 < 4))
  conv => lhs; rw [← Nat.div_add_mod j 4, ← e, field_punpcklqdq (by omega)]
  split <;> rw [e, Nat.mul_zero, Nat.zero_add]

/-- The first stage of the sums at the end of a pass. -/
def asz_fold2 (a b : BitVec 128) : BitVec 128 := paddw (punpckwd 64 a b) (punpckwd 0 a b)

/-- The second stage. -/
def asz_fold4 (a b : BitVec 128) : BitVec 128 := paddw (punpckdq 64 a b) (punpckdq 0 a b)

/-- The eight sums in one lane. -/
theorem asz_fold (a : Nat → BitVec 128) (k : Nat) (hk : k < 8) :
    field 16 (punpckqdq 0 (asz_fold4 (asz_fold2 (a 0) (a 1)) (asz_fold2 (a 2) (a 3)))
      (asz_fold4 (asz_fold2 (a 4) (a 5)) (asz_fold2 (a 6) (a 7)))) k = asz_sum (a k) := by
  revert k
  simp (disch := decide) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
    implies_true, asz_field_qdq, asz_fold4, asz_fold2, field_paddw, asz_field_dq, field_punpcklwd,
    field_punpckhwd, asz_sum, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte, and_self]

/-- The state after the rounds 3 to `n + 2`. -/
def asz_rounds (k : Nat → BitVec 128) (s : BitVec 128) : Nat → BitVec 128
  | 0 => s
  | n + 1 => aesenc (asz_rounds k s n) (k (n + 3))

/-! ## Memory -/

/-- Bytes inside a region that stores are outside. -/
theorem asz_kept {rs : List (BitVec 64 × Nat)} {m m' : Memory} (h : agrees_outside rs m m')
    {a : BitVec 64} {base len : Nat}
    (hno : ∀ q ∈ rs, no_overlap (a + BitVec.ofNat 64 base, len) q) {off k n : Nat}
    (h1 : base ≤ off) (h2 : off + k ≤ base + len) :
    load n k (a + BitVec.ofNat 64 off) m' = load n k (a + BitVec.ofNat 64 off) m := by
  have := load_nat_of_agrees_outside_offset h hno (off - base) k (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1] at this
  exact congrArg (BitVec.ofNat n) this

variable {c : aes_call} {m0 : Memory}

/-- The first `j` terms of entry `k` of row `i` of the product. -/
def asz_dot (c : aes_call) (m0 : Memory) (i k j : Nat) : BitVec 16 :=
  bsum j fun j => aes_entry16 (load_list c.rk 176 m0) i j *
    w16 (load_list c.s (16 * c.n) m0) (k * c.n + j)

/-- Block `t` of row `i`. -/
def asz_block (c : aes_call) (m0 : Memory) (i t : Nat) : BitVec 128 :=
  Frodo.aes_block (load_list c.rk 176 m0) i (8 * t)

/-- That block after round 2. -/
def asz_start (c : aes_call) (m0 : Memory) (i t : Nat) : BitVec 128 :=
  pxor (aes_G (c.key m0) (8 * t)) (aes_F (c.key m0) i)

theorem asz_last (hc : c.ok) {i t : Nat} (hi : i < c.n) (ht : t < c.n / 8) :
    aesenclast (asz_rounds (c.key m0) (asz_start c m0 i t) 7) (c.key m0 10) =
      asz_block c m0 i t := by
  have := hc.size
  rw [asz_block, ← aes_tail_F_G _ (k := c.key m0) (fun _ _ => rfl) (by omega) (by omega),
    aes_tail_aesenc, BitVec.xor_comm]
  rfl

/-- A step adds eight terms. -/
theorem asz_step {m : Memory} (hm : c.copied m0 m) {d x : BitVec 128} {i k t off : Nat}
    (hd : asz_sum d = asz_dot c m0 i k (8 * t)) (hx : x = asz_block c m0 i t) (hk : k < 8)
    (ht : t < c.n / 8) (ho : off = 6400 + 2688 * k + 16 * t) :
    asz_sum (paddd d (pmaddwd x (load128 (c.scratch + BitVec.ofNat 64 off) m))) =
      asz_dot c m0 i k (8 * (t + 1)) := by
  rw [asz_sum_step, hd, asz_dot, asz_dot, bsum_block_succ']
  refine congrArg _ (bsum_congr fun e he => ?_)
  rw [aes_entry16_block _ _ _ he, ← hm k _ hk (by omega), field16_read128 he, BitVec.add_assoc,
    ← BitVec.ofNat_add, hx, show off + 2 * e = 6400 + 2688 * k + 2 * (8 * t + e) by omega]
  simp only [field, bits_at, BitVec.setWidth_eq, asz_block]

theorem asz_zero (l : Nat) : asz_sum (zlane 0#512 l) = 0#16 := by
  simp only [asz_sum, zlane, field, bits_at, BitVec.extractLsb'_zero, BitVec.setWidth_eq]
  rfl

/-- A lane of a load from the table `F`. -/
theorem asz_F {m : Memory} (h : c.tables m0 m) {i l off : Nat} (hi : i < c.n) (hl : l < 4)
    (ho : off + 16 * l = 30720 + 16 * i) :
    zlane (load512 (c.scratch + BitVec.ofNat 64 off) m) l = aes_F (c.key m0) i := by
  rw [zlane_read512 hl, BitVec.add_assoc, ← BitVec.ofNat_add, ho, h.F i hi]

theorem asz_key (hc : c.ok) {m : Memory} (h : agrees_outside c.ws m0 m) (r : Nat) (hr : r ≤ 10) :
    load128 (c.rk + BitVec.ofNat 64 (16 * r)) m = c.key m0 r := by
  rw [aes_call.key, rkey_read _ _ hr]
  exact load128_of_agrees_outside_offset h (fun q hq => (hc.kept q hq).2) _ (by omega)

/-- The copy of `s`, and the last `n` round keys in each lane. -/
def asz_scratch (c : aes_call) (m0 : Memory) (n : Nat) (m : Memory) : Prop :=
  c.copied m0 m ∧ ∀ l, l < 4 → ∀ r, r < n →
    zlane (load512 (c.scratch + BitVec.ofNat 64 (5696 - 64 * r)) m) l = c.key m0 (10 - r)

/-- The rows below `i` are written. -/
def asz_rows (c : aes_call) (m0 : Memory) (i : Nat) (m : Memory) : Prop :=
  ∀ r k, r < i → r < c.n → k < 8 →
    load16 (c.out + BitVec.ofNat 64 (2 * (8 * r + k))) m = asz_dot c m0 r k c.n

/-- Stores outside the copy keep it. -/
theorem asz_copied_kept (hc : c.ok) {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') {base len : Nat}
    (hno : ∀ q ∈ rs, no_overlap (c.scratch + BitVec.ofNat 64 base, len) q)
    (hb : base ≤ 6400 ∧ 27904 ≤ base + len) (hm : c.copied m0 m) : c.copied m0 m' :=
  fun k j hk hj => by
    have := hc.size
    exact (asz_kept h hno (by omega) (by omega)).trans (hm k j hk hj)

/-- Stores outside the scratch of the variant keep what it holds. -/
theorem asz_scratch_kept (hc : c.ok) {rs : List (BitVec 64 × Nat)} {m m' : Memory} {n : Nat}
    (hn : n ≤ 3) (h : agrees_outside rs m m')
    (hno : ∀ q ∈ rs, no_overlap (c.scratch + 5248#64, 22656) q)
    (hm : asz_scratch c m0 n m) : asz_scratch c m0 n m' :=
  ⟨asz_copied_kept hc h hno (by decide) hm.1, fun l hl r hr =>
    (congrArg (zlane · l) (asz_kept h hno (by omega) (by omega))).trans (hm.2 l hl r hr)⟩

/-! ## The conditions -/

/-- The round keys from 3 are in a lane `x` of the last `n` registers. -/
def asz_keys (c : aes_call) (m0 : Memory) (n : Nat) (x : BitVec 5 → BitVec 128) : Prop :=
  ∀ r, r < n → x (BitVec.ofNat 5 (31 - r)) = c.key m0 (r + 3)

/-- The lane `x` of the rows `i` and `i + 4` before step `t`. -/
def asz_lane (c : aes_call) (m0 : Memory) (held i t : Nat) (x : BitVec 5 → BitVec 128) : Prop :=
  x 22#5 = aes_F (c.key m0) i ∧ x 23#5 = aes_F (c.key m0) (i + 4) ∧
  (t < c.n / 8 → x 16#5 = asz_block c m0 i t ∧ x 17#5 = asz_block c m0 (i + 4) t) ∧
  (t + 1 < c.n / 8 → x 18#5 = asz_rounds (c.key m0) (asz_start c m0 i (t + 1)) held ∧
    x 19#5 = asz_rounds (c.key m0) (asz_start c m0 (i + 4) (t + 1)) held) ∧
  ∀ k, k < 8 → asz_sum (x (BitVec.ofNat 5 k)) = asz_dot c m0 i k (8 * t) ∧
    asz_sum (x (BitVec.ofNat 5 (8 + k))) = asz_dot c m0 (i + 4) k (8 * t)

/-- Before pass `u`, with `n` round keys in registers. -/
def asz_outer (c : aes_call) (m0 : Memory) (n u : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  asz_rows c m0 (8 * u) m ∧ asz_scratch c m0 (8 - n) m ∧
    ∀ l, l < 4 → asz_keys c m0 n fun r => zlane (z r) l

/-- Before step `t` of pass `u`. -/
def asz_inner (c : aes_call) (m0 : Memory) (n held u t : Nat) (z : BitVec 5 → BitVec 512)
    (m : Memory) : Prop :=
  asz_outer c m0 n u z m ∧ ∀ l, l < 4 → asz_lane c m0 held (8 * u + l) t fun r => zlane (z r) l

/-! ## Events -/

/-- Events inside the regions of the variant. -/
abbrev asz_events (c : aes_call) : List trace_event → List trace_event → Prop :=
  frodo_added c.rr c.own

section
variable {base es : List trace_event} {off k : Nat}

/-- A load from the scratch. -/
theorem asz_load_scratch (h : off + k ≤ 30976 + 16 * c.n) (hs : asz_events c base es) :
    asz_events c base (Loads (c.scratch + BitVec.ofNat 64 off) k :: es) :=
  frodo_added_load (inside_offset (by simp [aes_call.rr]) h) hs

/-- A load of a round key. -/
theorem asz_load_key (h : off + k ≤ 176) (hs : asz_events c base es) :
    asz_events c base (Loads (c.rk + BitVec.ofNat 64 off) k :: es) :=
  frodo_added_load (inside_offset (by simp [aes_call.rr]) h) hs

/-- A store to the product. -/
theorem asz_store_out (h : off + k ≤ 16 * c.n) (hs : asz_events c base es) :
    asz_events c base (Stores (c.out + BitVec.ofNat 64 off) k :: es) :=
  frodo_added_store (inside_offset (.head _) h) hs

/-- A store to the scratch. -/
theorem asz_store_scratch (h : 5248 ≤ off ∧ off + k ≤ 27904) (hs : asz_events c base es) :
    asz_events c base (Stores (c.scratch + BitVec.ofNat 64 off) k :: es) :=
  frodo_added_store (frodo_inside_part (.tail _ (.head _)) h.1 h.2) hs

end

/-! ## The end of a pass -/

/-- The eight sums of the registers from `b`, in each lane. -/
def asz_folded (z : BitVec 5 → BitVec 512) (b : Nat) : BitVec 512 :=
  let two := fun j => wmap2 V512 asz_fold2 (z (BitVec.ofNat 5 (b + j)))
    (z (BitVec.ofNat 5 (b + j + 1)))
  wmap2 V512 (punpckqdq 0) (wmap2 V512 asz_fold4 (two 0) (two 2))
    (wmap2 V512 asz_fold4 (two 4) (two 6))

/-- A word of them. -/
theorem asz_folded_field (z : BitVec 5 → BitVec 512) (b : Nat) {l k : Nat} (hl : l < 4)
    (hk : k < 8) :
    field 16 (asz_folded z b) (8 * l + k) = asz_sum (zlane (z (BitVec.ofNat 5 (b + k))) l) := by
  rw [← field_zlane (v := 16) rfl _ _ hk,
    ← asz_fold (fun k => zlane (z (BitVec.ofNat 5 (b + k))) l) k hk]
  simp only [asz_folded, zlane_wmap2 (sz := V512) hl, Nat.add_assoc]

/-- A sum of two interleavings of the same registers is one function of lanes. -/
theorem asz_wmap2_paddw (f g : BitVec 128 → BitVec 128 → BitVec 128) (x y : BitVec 512) :
    wmap2 V512 paddw (wmap2 V512 f x y) (wmap2 V512 g x y) =
      wmap2 V512 (fun a b => paddw (f a b) (g a b)) x y :=
  eq_of_zlane fun l hl => by simp only [zlane_wmap2 (sz := V512) hl]

/-- What the end of a pass stores. -/
theorem asz_end_run (v : wide_state) :
    (wide_run frodo_as_zmm_end v).mem = store512 (v.regs 7#4 + v.regs 8#4 + 64#64)
      (asz_folded v.zmm 8) (store512 (v.regs 7#4 + v.regs 8#4) (asz_folded v.zmm 0) v.mem) ∧
    (wide_run frodo_as_zmm_end v).ev = Stores (v.regs 7#4 + v.regs 8#4 + 64#64) 64 ::
      Stores (v.regs 7#4 + v.regs 8#4) 64 :: v.ev := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  wide_eval frodo_as_zmm_end [asz_folded, asz_wmap2_paddw, Nat.reduceAdd, and_true]
  rfl

/-- The eight rows of a pass. -/
theorem asz_rows_next (hc : c.ok) {u : Nat} (hu : u < c.n / 8) {m : Memory}
    (hm : asz_rows c m0 (8 * u) m) {x y : BitVec 512}
    (h : ∀ l k, l < 4 → k < 8 → field 16 x (8 * l + k) = asz_dot c m0 (8 * u + l) k c.n ∧
      field 16 y (8 * l + k) = asz_dot c m0 (8 * u + l + 4) k c.n) :
    asz_rows c m0 (8 * (u + 1)) (store512 (c.out + BitVec.ofNat 64 (128 * u + 64)) y
      (store512 (c.out + BitVec.ofNat 64 (128 * u)) x m)) := by
  intro r k hr hn hk
  have := hc.size
  by_cases h4 : 8 * u + 4 ≤ r
  · have e := read16_write512 (j := 8 * (r - 8 * u - 4) + k) (by omega)
      (c.out + BitVec.ofNat 64 (128 * u + 64)) y
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (h _ k (by omega) hk).2,
      show 128 * u + 64 + 2 * (8 * (r - 8 * u - 4) + k) = 2 * (8 * r + k) by omega,
      show 8 * u + (r - 8 * u - 4) + 4 = r by omega] at e
    exact e _
  refine (load_write_outside _ _ (by omega) (by omega) (by omega)).trans ?_
  by_cases h0 : 8 * u ≤ r
  · have e := read16_write512 (j := 8 * (r - 8 * u) + k) (by omega)
      (c.out + BitVec.ofNat 64 (128 * u)) x
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (h _ k (by omega) hk).1,
      show 128 * u + 2 * (8 * (r - 8 * u) + k) = 2 * (8 * r + k) by omega,
      show 8 * u + (r - 8 * u) = r by omega] at e
    exact e _
  exact (load_write_outside _ _ (by omega) (by omega) (by omega)).trans (hm r k (by omega) hn hk)

theorem asz_fin (hc : c.ok) {n held u : Nat} (hn : 5 ≤ n ∧ n ≤ 8) (v : wide_state)
    (hu : u < c.n / 8) (h : asz_inner c m0 n held u (c.n / 8) v.zmm v.mem)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (128 * u)) (h7 : v.regs 7#4 = c.out)
    (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_as_zmm_end) v fun w =>
      asz_outer c m0 n (u + 1) w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch := by
  have hs := hc.size
  obtain ⟨⟨hrows, hscr, hkeys⟩, hl⟩ := h
  have hz : ∀ r, r < 8 → (frodo_as_zmm_end.all fun i =>
      (wide_op i).keeps_vec (BitVec.ofNat 5 (31 - r))) = true := by decide +kernel
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [asz_outer, (asz_end_run v).1, (asz_end_run v).2, wide_run_keeps_gpr (by decide +kernel),
    wide_run_keeps_gpr (by decide +kernel), h7, h8, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨asz_store_out (by omega) (asz_store_out (by omega) frodo_added_nil),
    ⟨asz_rows_next hc hu hrows fun l k h4 hk => ?_, ?_, fun l h4 r hr => ?_⟩, rfl, h14⟩
  · have := (hl l h4).2.2.2.2 k hk
    rw [show 8 * (c.n / 8) = c.n by omega] at this
    rwa [asz_folded_field _ _ h4 hk, asz_folded_field _ _ h4 hk, Nat.zero_add]
  · refine asz_scratch_kept hc (rs := [(c.out, 16 * c.n)]) (by omega)
      (agrees_outside_store512 (agrees_outside_store512 (agrees_outside_refl _ _) _ _
        (.head _) rfl (by omega)) _ _ (.head _) rfl (by omega)) ?_ hscr
    exact List.forall_mem_singleton.2 (no_overlap_offset (no_overlap_symm
      (List.rel_of_pairwise_cons hc.written (.tail _ (.head _)))) 5248 _ (by omega))
  · exact (congrArg (zlane · l) (wide_run_keeps_vec (hz r (by omega)) v)).trans (hkeys l h4 r hr)

/-! ## The variant -/

abbrev asz_parts (keys head step : List instruction) (o1 o2 : Nat) : aes_parts :=
  ⟨4, 128, aes_shape_as, head, step, frodo_leave_evex,
    .seq (.seq (.run frodo_zmm_copy_start) (.loop o1 o2 (.run frodo_zmm_copy))) (.run keys),
    .run frodo_as_zmm_end, 24⟩

/-- With `n` round keys in registers and `held` rounds made a step ahead. -/
def asz_form (hc : c.ok) {n held o1 o2 : Nat} (hn : 5 ≤ n ∧ n ≤ 7)
    {keys head step : List instruction}
    (hkeys : ∀ v : wide_state, agrees_outside c.ws m0 v.mem → c.copied m0 v.mem →
      v.regs 2#4 = c.rk → v.regs 14#4 = c.scratch →
      asz_events c v.ev (wide_run keys v).ev ∧
        asz_outer c m0 n 0 (wide_run keys v).zmm (wide_run keys v).mem ∧
        (wide_run keys v).regs = v.regs)
    (hhead : ∀ (u : Nat) (v : wide_state), u < c.n / 8 → c.tables m0 v.mem →
      asz_outer c m0 n u v.zmm v.mem → v.regs 8#4 = BitVec.ofNat 64 (128 * u) →
      v.regs 14#4 = c.scratch → asz_events c v.ev (wide_run head v).ev ∧
        asz_inner c m0 n held u 0 (wide_run head v).zmm (wide_run head v).mem ∧
        (wide_run head v).regs = v.regs)
    (hstep : ∀ (u t : Nat) (v : wide_state), u < c.n / 8 → t < c.n / 8 → c.tables m0 v.mem →
      asz_inner c m0 n held u t v.zmm v.mem → v.regs 7#4 = BitVec.ofNat 64 (t * 16) →
      v.regs 14#4 = c.scratch → asz_events c v.ev (wide_run step v).ev ∧
        asz_inner c m0 n held u (t + 1) (wide_run step v).zmm (wide_run step v).mem ∧
        (wide_run step v).regs = v.regs) :
    aes_form (asz_parts keys head step o1 o2) c m0
      (fun m => aes_as_product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
        (load_list c.out (16 * c.n) m)) high_zero where
  passes := c.n / 8
  steps := c.n / 8
  pos u := 128 * u
  Outer := asz_outer c m0 n
  Inner := asz_inner c m0 n held
  numbers := by
    dsimp only
    rcases hc.size with ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩ <;> rw [h] <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by omega,
        rfl, by decide, by decide, fun _ => rfl⟩
  stable rs m m' h hno := by
    have ho : ∀ u z, asz_outer c m0 n u z m → asz_outer c m0 n u z m' := fun u z ⟨h1, h2, h3⟩ =>
      ⟨fun r k hr hi hk => (congrArg (BitVec.ofNat 16) (load_nat_of_agrees_outside_offset h
          (hno _ (.head _)) _ 2 (by omega))).trans (h1 r k hr hi hk),
        asz_scratch_kept hc (by omega) h (hno _ (.tail _ (.head _))) h2, h3⟩
    refine ⟨ho, fun u t z hi => ⟨ho u z hi.1, hi.2⟩, fun hd => ?_⟩
    rwa [load_list_of_agrees_outside h _ _ (hno _ (.head _))]
  spare z m a := by
    have ne : ∀ k, k < 8 → BitVec.ofNat 5 k ≠ 24 ∧ BitVec.ofNat 5 (8 + k) ≠ 24 := by decide
    have nk : ∀ r, r < 7 → BitVec.ofNat 5 (31 - r) ≠ 24 := by decide
    have ho : ∀ u, asz_outer c m0 n u z m → asz_outer c m0 n u (upd z 24 a) m := fun u h =>
      ⟨h.1, h.2.1, fun l hl r hr => by
        dsimp only
        rw [upd_ne _ _ _ _ (nk r (by omega))]
        exact h.2.2 l hl r hr⟩
    refine ⟨ho, fun u t h => ⟨ho u h.1, fun l hl => ?_⟩⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.2 l hl
    refine ⟨a1, a2, a3, a4, fun k hk => ?_⟩
    dsimp only
    rw [upd_ne _ _ _ _ (ne k hk).1, upd_ne _ _ _ _ (ne k hk).2]
    exact a5 k hk
  shape := by
    have := hc.size
    rw [show 128 * (c.n / 8) = 16 * c.n by omega]
    exact as_shaped hc (by omega)
  init v ht _ h6 h2 h9 h14 :=
    reaches_seq (aes_copy_run hc v ht.outside h6 h9 h14) fun x hx hcopy => by
      have e14 := (runs_keeps_gpr hx (r := 14#4) rfl).trans h14
      obtain ⟨he, ho, hr⟩ := hkeys x (agrees_outside_trans ht.outside
        (runs_agrees (runs_mono (aes_own_within hc) hx))) hcopy
        ((runs_keeps_gpr hx rfl).trans h2) e14
      exact frodo_reaches (aes_own_apart hc) ⟨he, ho, hr ▸ runs_keeps_gpr hx rfl, hr ▸ e14⟩
  head u v hu ht ho h8 _ h14 := frodo_reaches (aes_own_apart hc) (hhead u v hu ht ho h8 h14)
  step u t v hu ht hm hi h7 h14 := frodo_reaches (aes_own_apart hc) (hstep u t v hu ht hm hi h7 h14)
  fin u v hu _ hi h8 h7 _ _ h14 := asz_fin hc ⟨hn.1, by omega⟩ v hu hi h8 h7 h14
  done z m h := is_as_of (ofInt_aes_entry _) fun r k hr hk => by
    have := hc.size
    rw [w16_load_list _ _ (by omega), h.1 r k (by omega) hr hk, Nat.zero_add, asz_dot]
  leave v := reaches_imp (leave_evex_run _ _ _ v) fun _ _ h => ⟨h.1, h.2.1⟩

end FrodoAsm.X86
