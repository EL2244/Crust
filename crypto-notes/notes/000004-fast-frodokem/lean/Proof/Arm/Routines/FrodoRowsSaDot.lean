import Proof.Arm.Regions
import Proof.Arm.FrodoDot
import Proof.Arm.FrodoLabels

/-!
# `frodo_rows_sa_dot`: `_CORRECT` and `_SAFE`

The routine adds to each tile of eight columns the product of some columns of the matrix of the
table with as many stored rows. For each tile one loop adds the products with the high bytes of the
entries, four rows in a pass, and a second loop those with the low bytes.
-/

namespace FrodoAsm.Arm

open trace_event

namespace RowsSaDot

open Term FrodoAsm.Frodo FrodoAsm.Arm.Frodo

/-! ## The terms of the blocks -/

/-- General registers that a block keeps. -/
private def keepx (l : List Nat) : List (Nat × T) := l.map fun i => (i, .x i)

/-- The vector registers 7 to 15, which each block after the first keeps. -/
private def keepq : List (Nat × T) := (List.range' 7 9).map fun i => (i, .q i)

/-- The arguments, and the registers that a callee keeps. -/
private def fixed : List Nat := List.range 6 ++ List.range' 18 14

/-- Eight entries of row `r` of a pass, with 128 added in the loop over the high bytes. -/
private def rowT (hi : Bool) (r : Nat) : T :=
  if hi then .opq .add16 0 (.ld true (1 + r) 0) (.q 7) (.c 0) else .ld true (1 + r) 0

/-- The address of row `r` of a pass. -/
private def ptrT : Nat → T
  | 0 => .x 6
  | r + 1 => .opx .add 0 (ptrT r) (.x 2)

private def headW : Want where
  xs := keepx fixed
  qs := (7, .opq .dupxh 0 (.c 128) (.c 0) (.c 0)) :: (List.range' 8 8).map fun i => (i, .q i)

/-- A block that starts a loop over the rows, and leaves `f i` in vector `i` of the sums. -/
private def startW (f : Nat → T) : Want where
  xs := [(6, .x 1), (10, .x 3), (11, .x 5)] ++ keepx fixed
  qs := keepq ++ (List.range 16).map fun i => (16 + i, f i)

private def passL : List Region :=
  [⟨.x 10, 64, 32, false⟩, ⟨ptrT 0, 0, 16, false⟩, ⟨ptrT 1, 0, 16, false⟩, ⟨ptrT 2, 0, 16, false⟩,
    ⟨ptrT 3, 0, 16, false⟩]

private def passW (hi : Bool) : Want where
  xs := [(6, ptrT 4), (10, .addc (.x 10) 128), (11, .addc (.x 11) (W - 4))] ++ keepx fixed
  qs := keepq ++ (List.range 16).map fun i => (16 + i, .opq .sdot (i / 2 % 4) (.q (16 + i))
    (column4 hi (i % 2) (rowT hi)) (.ld true 0 (16 * (i / 8))))
  zf := [(.x 11, .c 4)]

private def tileL : List Region := [⟨.x 0, 0, 128, true⟩]

private def tileW : Want where
  xs := [(0, .addc (.x 0) 128), (1, .addc (.x 1) 16), (2, .x 2), (3, .x 3),
    (4, .addc (.x 4) (W - 8)), (5, .x 5)] ++ keepx (List.range' 18 14)
  qs := keepq
  cq := (List.range 8).map fun k => (0, 16 * k, .opq .add16 0 (.ld true 0 (16 * k))
    (.opq .trn1h 0 (.q (16 + (2 * k + 0))) (.q (16 + (2 * k + 1))) (.c 0)) (.c 0))
  zf := [(.x 4, .c 8)]

private def zeroT (_ : Nat) : T := .opq .movi 0 (.c 0) (.c 0) (.c 0)

private def shiftT (i : Nat) : T := .opq .shl32 8 (.q (16 + i)) (.c 0) (.c 0)

private theorem head_ok :
    passes (block dec [] frodo_rows_sa_dot_words 0 rows_sa_dot.at_column) (headW.ok []) = true := by
  decide +kernel

private theorem zero_ok :
    passes (block dec [] frodo_rows_sa_dot_words rows_sa_dot.at_column rows_sa_dot.at_high)
      ((startW zeroT).ok []) = true := by decide +kernel

private theorem high_ok :
    passes (block dec passL frodo_rows_sa_dot_words rows_sa_dot.at_high rows_sa_dot.at_to_high)
      ((passW true).ok passL) = true := by decide +kernel

private theorem shift_ok :
    passes (block dec [] frodo_rows_sa_dot_words (rows_sa_dot.at_to_high + 1) rows_sa_dot.at_low)
      ((startW shiftT).ok []) = true := by decide +kernel

private theorem low_ok :
    passes (block dec passL frodo_rows_sa_dot_words rows_sa_dot.at_low rows_sa_dot.at_to_low)
      ((passW false).ok passL) = true := by decide +kernel

private theorem tile_ok :
    passes (block dec tileL frodo_rows_sa_dot_words (rows_sa_dot.at_to_low + 1)
      rows_sa_dot.at_to_column) (tileW.ok tileL) = true := by decide +kernel

private theorem rowT_eval (e : Env) (hi : Bool) (r t : Nat) (ht : t < 8) {a : BitVec 16}
    (h7 : lane8 (e.simd 7#5) t = 128#16) (h : lane8 ((T.ld true (1 + r) 0).eval e).q t = a) :
    sx ((if hi then hi8 else lo8) (lane8 ((rowT hi r).eval e).q t)) = piece hi a := by
  cases hi
  · exact congrArg (fun x => sx (lo8 x)) h
  · refine congrArg (fun x => sx (hi8 x)) ((FQ.lane8_add16 0 _ _ ((T.c 0).eval e) t ht).trans ?_)
    rw [h]
    exact congrArg _ h7

/-! ## The segments -/

variable {out rows table ra : BitVec 64} {stride first n count pc : Nat}

private def tops (out rows table : BitVec 64) (stride n count : Nat) : List Top :=
  [⟨out, 16 * n, true⟩, ⟨rows, count * stride, false⟩, ⟨table, 32 * n + 256, false⟩]

private theorem apart (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc) :
    Apart (tops out rows table stride n count) (BitVec.ofNat 64 pc)
      (4 * frodo_rows_sa_dot_words.length) := by
  have h1 := hr.stride_low
  have h2 := hr.stride_high
  have h3 := Nat.mul_le_mul hr.count_high hr.stride_high
  refine ⟨?_, ?_, ?_⟩
  · simp only [tops, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    omega
  · simp only [tops, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨fun _ => hr.out_rows, fun _ => hr.out_table⟩, nofun⟩
  · rw [← length_bytes_of_words]
    exact List.forall_mem_cons.2 ⟨hr.code_out, nofun⟩

/-- The registers at the entry. -/
private structure Entry (out rows table ra : BitVec 64) (stride first n count : Nat) (s : St) :
    Prop where
  x0 : s.regs 0#5 = out
  x1 : s.regs 1#5 = rows
  x2 : s.regs 2#5 = BitVec.ofNat 64 stride
  x3 : s.regs 3#5 = table + BitVec.ofNat 64 (32 * first)
  x4 : s.regs 4#5 = BitVec.ofNat 64 n
  x5 : s.regs 5#5 = BitVec.ofNat 64 count
  x30 : s.regs 30#5 = ra
  x31 : aligned 16 (s.regs 31#5)

/-- The state after `c` tiles. -/
private structure Base (out rows table ra : BitVec 64) (stride first n count c : Nat)
    (g : List (BitVec 8)) (s0 s : St) : Prop where
  entry : Entry out rows table ra stride first n count s0
  x0 : s.regs 0#5 = out + BitVec.ofNat 64 (128 * c)
  x1 : s.regs 1#5 = rows + BitVec.ofNat 64 (16 * c)
  x2 : s.regs 2#5 = BitVec.ofNat 64 stride
  x3 : s.regs 3#5 = table + BitVec.ofNat 64 (32 * first)
  x4 : s.regs 4#5 = BitVec.ofNat 64 (n - 8 * c)
  x5 : s.regs 5#5 = BitVec.ofNat 64 count
  keptx : ∀ i, i ∈ List.range' 18 14 → s.regs (BitVec.ofNat 5 i) = s0.regs (BitVec.ofNat 5 i)
  keptq : ∀ i, i ∈ List.range' 8 8 → s.simd (BitVec.ofNat 5 i) = s0.simd (BitVec.ofNat 5 i)
  q7 : ∀ t, t < 8 → lane8 (s.simd 7#5) t = 128#16
  tiles : Operand table s0.mem g n → ∀ b k t, b < n / 8 → k < 8 → t < 8 →
    lane8 (load128 (out + BitVec.ofNat 64 (128 * b + 16 * k)) s.mem) t =
      lane8 (load128 (out + BitVec.ofNat 64 (128 * b + 16 * k)) s0.mem) t +
        if b < c then bsum count fun r => w16 g (k * n + first + r) *
          stored16 (load_list rows (count * stride) s0.mem) stride r (8 * b + t) else 0#16

private theorem Base.sp {c : Nat} {g : List (BitVec 8)} {s0 s : St}
    (h : Base out rows table ra stride first n count c g s0 s) : aligned 16 (s.regs 31#5) := by
  rw [h.keptx 31 (by decide)]
  exact h.entry.x31

private theorem Base.same {c : Nat} {g : List (BitVec 8)} {s0 s s' : St}
    (h : Base out rows table ra stride first n count c g s0 s)
    (hx : ∀ i, i ∈ fixed → s'.regs (BitVec.ofNat 5 i) = s.regs (BitVec.ofNat 5 i))
    (hq : ∀ i, i ∈ List.range' 7 9 → s'.simd (BitVec.ofNat 5 i) = s.simd (BitVec.ofNat 5 i))
    (hm : s'.mem = s.mem) : Base out rows table ra stride first n count c g s0 s' :=
  ⟨h.entry, (hx 0 (by decide)).trans h.x0, (hx 1 (by decide)).trans h.x1,
    (hx 2 (by decide)).trans h.x2, (hx 3 (by decide)).trans h.x3, (hx 4 (by decide)).trans h.x4,
    (hx 5 (by decide)).trans h.x5,
    fun i hi => (hx i (List.mem_append_right _ hi)).trans (h.keptx i hi),
    fun i hi => (hq i (List.mem_cons_of_mem _ hi)).trans (h.keptq i hi),
    by rw [hq 7 (by decide)]; exact h.q7, by rw [hm]; exact h.tiles⟩

/-- The sum over one of the bytes of the first `m` rows, for lane `l` of vector `i` in tile `c`. -/
private def part (a g : List (BitVec 8)) (stride first n c : Nat) (hi : Bool) (m i l : Nat) :
    BitVec 16 :=
  bsum m fun r => piece hi (stored16 a stride r (8 * c + (2 * l + i % 2))) *
    w16 g (i / 2 * n + first + r)

/-- The state after `v` passes of a loop over the rows in tile `c`. -/
private structure Inner (out rows table ra : BitVec 64) (stride first n count c : Nat) (hi : Bool)
    (v : Nat) (g : List (BitVec 8)) (s0 s : St) : Prop where
  base : Base out rows table ra stride first n count c g s0 s
  x6 : s.regs 6#5 = rows + BitVec.ofNat 64 (4 * v * stride + 16 * c)
  x10 : s.regs 10#5 = table + BitVec.ofNat 64 (32 * first + 128 * v)
  x11 : s.regs 11#5 = BitVec.ofNat 64 (count - 4 * v)
  sums : Operand table s0.mem g n → ∀ i l, i < 16 → l < 4 →
    low (s.simd (BitVec.ofNat 5 (16 + i))) l =
      (if hi then 0#16 else 256#16 *
        part (load_list rows (count * stride) s0.mem) g stride first n c true count i l) +
      part (load_list rows (count * stride) s0.mem) g stride first n c hi (4 * v) i l

private theorem no_parts (ts : List Top) : Parts ts [] [] := ⟨rfl, nofun, .nil⟩

private theorem head (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_dot_words
      (ins (BitVec.ofNat 64 pc) 0)
      (fun _ s0 s => s = s0 ∧ Entry out rows table ra stride first n count s0)
      (ins (BitVec.ofNat 64 pc) rows_sa_dot.at_column)
      (Base out rows table ra stride first n count 0) := by
  refine Seg.block (apart hr) head_ok [] (no_parts _) ?_ ?_
  · rintro g s0 s - ⟨rfl, h⟩
    exact ⟨h.x31, nofun⟩
  · rintro g s0 s σ s' - ⟨rfl, h⟩ hc ha
    obtain ⟨hx, hq, -, -, -⟩ := ha.got hc
    have hmem : s'.mem = s.mem := eq_of_agrees_outside_nil ha.outside
    simp only [headW, keepx, List.forall_mem_cons, List.forall_mem_map, T.eval, St.env] at hx hq
    refine ⟨h, ?_, ?_, (hx 2 (by decide)).trans h.x2, (hx 3 (by decide)).trans h.x3,
      (hx 4 (by decide)).trans h.x4, (hx 5 (by decide)).trans h.x5,
      fun i hi => hx i (List.mem_append_right _ hi), hq.2, fun t ht => ?_, fun _ b k t _ _ _ => ?_⟩
    · rw [hx 0 (by decide), h.x0, BitVec.add_zero]
    · rw [hx 1 (by decide), h.x1, BitVec.add_zero]
    · rw [hq.1, FQ.lane8_dupxh _ _ _ _ t ht]
      rfl
    · rw [hmem, ite_eq_right (Nat.not_lt_zero b), BitVec.add_zero]

/-- A block that starts a loop over the rows. -/
private theorem start (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc)
    {lo hi c : Nat} {f : Nat → T} {b : Bool} {P : List (BitVec 8) → St → St → Prop}
    (hok : passes (block dec [] frodo_rows_sa_dot_words lo hi) ((startW f).ok []) = true)
    (hP : ∀ g s0 s, P g s0 s → Base out rows table ra stride first n count c g s0 s)
    (hf : ∀ g s0 s, P g s0 s → Operand table s0.mem g n → ∀ i l, i < 16 → l < 4 →
      low ((f i).eval (s.env (tops out rows table stride n count) [])).q l = if b then 0#16 else
        256#16 * part (load_list rows (count * stride) s0.mem) g stride first n c true
          count i l) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_dot_words
      (ins (BitVec.ofNat 64 pc) lo) P (ins (BitVec.ofNat 64 pc) hi)
      (Inner out rows table ra stride first n count c b 0) := by
  refine Seg.block (apart hr) hok [] (no_parts _) (fun g s0 s _ h => ⟨(hP g s0 s h).sp, nofun⟩) ?_
  intro g s0 s σ s' _ h hc ha
  have hB := hP g s0 s h
  obtain ⟨hx, hq, -, -, -⟩ := ha.got hc
  simp only [startW, keepx, keepq, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, List.mem_range] at hx hq
  obtain ⟨⟨x6, x10, x11, -⟩, hk⟩ := hx
  refine ⟨hB.same hk hq.1 (eq_of_agrees_outside_nil ha.outside), x6.trans ?_, x10.trans hB.x3,
    x11.trans hB.x5, fun hD i l hi hl => ?_⟩
  · rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    exact hB.x1
  · rw [hq.2 i hi, hf g s0 s h hD i l hi hl]
    exact (BitVec.add_zero _).symm

/-- A pass of a loop over the rows. -/
private theorem pass (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc)
    {lo hi c : Nat} {b : Bool} (hc : c < n / 8)
    (hok : passes (block dec passL frodo_rows_sa_dot_words lo hi) ((passW b).ok passL) = true)
    (hb : branch_at frodo_rows_sa_dot_words hi 0x54000001#32 lo = true) (v : Nat)
    (hv : v < count / 4) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_dot_words
      (ins (BitVec.ofNat 64 pc) lo) (Inner out rows table ra stride first n count c b v)
      (if v + 1 < count / 4 then ins (BitVec.ofNat 64 pc) lo else ins (BitVec.ofNat 64 pc) (hi + 1))
      (Inner out rows table ra stride first n count c b (v + 1)) := by
  have h1 := hr.stride_low
  have h2 := hr.count_high
  have h3 := hr.count_mod
  have h4 := hr.first_mod
  have h5 := hr.inside
  have hle : (4 * v + 4) * stride ≤ count * stride := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at hle
  refine (Seg.block (apart hr) hok [(2, 32 * first + 128 * v + 64),
    (1, (4 * v + 0) * stride + 16 * c), (1, (4 * v + 1) * stride + 16 * c),
    (1, (4 * v + 2) * stride + 16 * c), (1, (4 * v + 3) * stride + 16 * c)]
    ⟨rfl, ?_, by simp [passL]⟩ ?_ ?_).trans (Seg.bne (apart hr) hb _)
  · simp [passL, top, tops, Nat.add_mul]
    omega
  · intro g s0 s _ h
    refine ⟨h.base.sp, ?_⟩
    simp only [passL, ptrT, List.zip_cons_cons, List.forall_mem_cons, T.eval, FX.eval, St.env, h.x6,
      h.x10, h.base.x2, BitVec.add_zero, BitVec.shiftLeft_zero, add_ofNat_add_ofNat, Nat.add_mul]
    refine ⟨rfl, ?_, ?_, ?_, ?_, nofun⟩ <;>
      exact congrArg (fun x => rows + BitVec.ofNat 64 x) (by omega)
  · intro g s0 s σ s' hm h hchk ha
    obtain ⟨hx, hq, -, -, hz⟩ := ha.got hchk
    simp only [passW, keepx, keepq, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map, List.mem_range] at hx hq hz
    obtain ⟨hx, hk⟩ := hx
    simp only [ptrT, T.eval, FX.eval, St.env, h.x6, h.x10, h.x11, h.base.x2, BitVec.shiftLeft_zero,
      add_ofNat_add_ofNat] at hx hz
    obtain ⟨x6, x10, x11, -⟩ := hx
    refine ⟨?_, h.base.same hk hq.1 (eq_of_agrees_outside_nil ha.outside), x6.trans ?_, x10, ?_,
      fun hD i l hi hl => ?_⟩
    · rw [hz.1, count_ne (by omega) (by decide)]
      omega
    · rw [Nat.mul_succ 4, Nat.add_mul]
      exact congrArg (fun x => rows + BitVec.ofNat 64 x) (by omega)
    · rw [x11, count_down (by omega) (by decide), Nat.sub_sub, Nat.mul_succ]
    · have ht : load_list table (32 * n + 256) s.mem =
          load_list table (32 * n + 256) s0.mem :=
        (apart hr).unwritten_list hm (i := 2) (by simp [tops]) rfl
      have hrows : load_list rows (count * stride) s.mem =
          load_list rows (count * stride) s0.mem :=
        (apart hr).unwritten_list hm (i := 1) (by simp [tops]) rfl
      have hD' : Operand table s.mem g n := ⟨hD.len, hD.small, by rw [ht]; exact hD.holds⟩
      rw [hq.2 i hi]
      refine (low_sdot _ _ _ _ l hl).trans ?_
      have hsum := h.sums hD i l hi hl
      unfold part at hsum ⊢
      rw [bsum_block_succ', ← BitVec.add_assoc, ← hsum]
      refine congrArg _ (bsum_congr fun r hr4 => ?_)
      have ht8 : 2 * l + i % 2 < 8 := by omega
      have hle' : r * stride ≤ 3 * stride := Nat.mul_le_mul_right _ (by omega)
      rw [laneB_column4 _ b _ _ l r (by omega) hl hr4, rowT_eval _ b r _ ht8 (h.base.q7 _ ht8) rfl,
        ← hrows, ← lane8_load_stored rows s.mem (off := (4 * v + r) * stride + 16 * c) ht8
          (by omega) (by rw [Nat.add_mul]; omega),
        show i / 2 * n + first + (4 * v + r) =
          (4 * (i / 8) + i / 2 % 4) * n + (4 * (first / 4 + v) + r) by
            rw [show 4 * (i / 8) + i / 2 % 4 = i / 2 by omega]; omega,
        ← hD'.byte (off := 32 * first + 128 * v + 64 + 16 * (i / 8)) (by omega) (by omega)
          (by omega) (by omega) hr4, ← add_ofNat_add_ofNat table _ (16 * (i / 8)),
        ← BitVec.add_zero (rows + _)]
      obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      all_goals rfl

/-- The sums are added to tile `c`. -/
private theorem tile (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc)
    {c : Nat} (hc : c < n / 8) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_dot_words
      (ins (BitVec.ofNat 64 pc) (rows_sa_dot.at_to_low + 1))
      (Inner out rows table ra stride first n count c false (count / 4))
      (if c + 1 < n / 8 then ins (BitVec.ofNat 64 pc) rows_sa_dot.at_column
        else ins (BitVec.ofNat 64 pc) (rows_sa_dot.at_to_column + 1))
      (Base out rows table ra stride first n count (c + 1)) := by
  have hn : n % 8 = 0 ∧ n ≤ 1344 := by rcases hr.dim with h | h | h <;> omega
  have h3 := hr.count_mod
  have hps : Parts (tops out rows table stride n count) [(0, 128 * c)] tileL :=
    ⟨rfl, by simp [tileL, top, tops]; omega, by simp [tileL]⟩
  refine (Seg.block (apart hr) tile_ok _ hps ?_ ?_).trans (Seg.bne (apart hr) (by decide +kernel) _)
  · intro g s0 s _ h
    refine ⟨h.base.sp, List.forall_mem_cons.2 ⟨?_, nofun⟩⟩
    exact (h.base.x0.symm.trans (BitVec.add_zero _).symm :)
  · intro g s0 s σ s' hm ⟨h, _, _, _, hs⟩ hchk ha
    obtain ⟨hx, hq, -, hcq, hz⟩ := ha.got hchk
    simp only [tileW, keepx, keepq, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map, List.mem_range, T.eval, St.env, h.x0, h.x1, h.x2, h.x3, h.x4, h.x5,
      add_ofNat_add_ofNat] at hx hq hz hcq
    obtain ⟨⟨x0, x1, x2, x3, x4, x5, -⟩, hk⟩ := hx
    refine ⟨?_, h.entry, x0, x1, x2, x3, ?_, x5, fun i hi => (hk i hi).trans (h.keptx i hi),
      fun i hi => (hq i (List.mem_cons_of_mem _ hi)).trans (h.keptq i hi),
      by rw [hq 7 (by decide)]; exact h.q7, fun hD b k t hb hk8 ht => ?_⟩
    · rw [hz.1, count_ne (by omega) (by decide)]
      omega
    · rw [x4, count_down (by omega) (by decide), Nat.sub_sub, Nat.mul_succ]
    · have hold := h.tiles hD b k t hb hk8 ht
      by_cases hbc : b = c
      · subst hbc
        have hp : Term.place (addrs_of (tops out rows table stride n count) [(0, 128 * b)]) 0
            (16 * k) = out + BitVec.ofNat 64 (128 * b + 16 * k) := add_ofNat_add_ofNat _ _ _
        have hnew := hcq k hk8
        have hsum := hs hD (2 * k + t % 2) (t / 2) (by omega) (by omega)
        rw [ite_eq_right (Nat.lt_irrefl b), BitVec.add_zero] at hold
        rw [ite_eq_right Bool.false_ne_true, show 4 * (count / 4) = count by omega, part, part,
          BitVec.add_comm, ← bsum_pieces, bsum_mul_comm, show (2 * k + t % 2) / 2 = k by omega,
          show 2 * (t / 2) + (2 * k + t % 2) % 2 = t by omega] at hsum
        rw [hp] at hnew
        rw [hnew, ite_eq_left (Nat.lt_succ_self b), FQ.lane8_add16 _ _ _ _ t ht,
          lane8_trn1h_low _ _ _ _ t ht, ← hold, ← hsum]
        obtain h2 | h2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
        all_goals
          rw [h2]
          rfl
      · have hkept : load_nat (out + BitVec.ofNat 64 (128 * b + 16 * k)) 16 s'.mem =
            load_nat (out + BitVec.ofNat 64 (128 * b + 16 * k)) 16 s.mem :=
          ha.kept (apart hr) hps (i := 0) (by simp [tops]) (by simp [top, tops]; omega)
            (by simp [tileL]; omega)
        rw [load128_def _ s'.mem, hkept, ← load128_def, hold]
        simp only [show b < c + 1 ↔ b < c by omega]

private theorem column (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc)
    (c : Nat) (hc : c < n / 8) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_dot_words
      (ins (BitVec.ofNat 64 pc) rows_sa_dot.at_column)
      (Base out rows table ra stride first n count c)
      (if c + 1 < n / 8 then ins (BitVec.ofNat 64 pc) rows_sa_dot.at_column
        else ins (BitVec.ofNat 64 pc) (rows_sa_dot.at_to_column + 1))
      (Base out rows table ra stride first n count (c + 1)) := by
  have h3 := hr.count_mod
  have hk : 0 < count / 4 := by have := hr.count_low; omega
  refine (start hr (b := true) zero_ok (fun _ _ _ h => h) fun _ _ _ _ _ _ _ _ _ => ?_).trans
    ((Seg.loop hk (pass hr hc high_ok (by decide +kernel))).trans
      ((start hr shift_ok (fun _ _ _ h => h.base) fun g s0 s h hD i l hi hl => ?_).trans
        ((Seg.loop hk (pass hr hc low_ok (by decide +kernel))).trans (tile hr hc))))
  · simp only [zeroT, T.eval, movi_zero, low_zero, ↓reduceIte]
  · have hsum := h.sums hD i l hi hl
    rw [ite_eq_left rfl, BitVec.zero_add, show 4 * (count / 4) = count by omega] at hsum
    rw [ite_eq_right Bool.false_ne_true, ← hsum]
    simp only [shiftT, T.eval, St.env, low_shl32 _ _ _ l hl]

private theorem tail (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc) :
    Seg (fin := true) (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_dot_words
      (ins (BitVec.ofNat 64 pc) (rows_sa_dot.at_to_column + 1))
      (Base out rows table ra stride first n count (n / 8)) ra fun g s0 s => Kept s0 s ∧
        (Operand table s0.mem g n → adds_rows true n
          (FrodoAsm.Frodo.stored (load_list rows (count * stride) s0.mem) stride) first count
          g (load_list out (16 * n) s0.mem) (load_list out (16 * n) s.mem)) := by
  have hn : n % 8 = 0 := by rcases hr.dim with h | h | h <;> omega
  refine (Seg.imp fun g s0 s _ h => ?_).trans
    (Seg.ret (i := rows_sa_dot.at_to_column + 1) (apart hr) (by decide +kernel) ra)
  refine ⟨(h.keptx 30 (by decide)).trans h.entry.x30, ⟨fun i hi => ?_, fun i h8 h15 => ?_⟩,
    fun hD => adds_rows_of (ofInt_stored _ _) fun k j hk hj => ?_⟩
  · have := h.keptx i.toNat (List.mem_range'_1.2 (by bv_omega))
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := h.keptq i.toNat (List.mem_range'_1.2 (by omega))
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [this]
  · have ht : j % 8 < 8 := by omega
    have := h.tiles hD (j / 8) k (j % 8) (by omega) hk ht
    rwa [ite_eq_left (by omega), Nat.div_add_mod,
      lane8_load_w16 (len := 16 * n) (i := 64 * (j / 8) + 8 * k) out s.mem ht (by omega)
        (by omega),
      lane8_load_w16 (len := 16 * n) (i := 64 * (j / 8) + 8 * k) out s0.mem ht (by omega)
        (by omega)]
      at this

private theorem call
    (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc) (ra : BitVec 64) :
    ∃ E : List trace_event, ∀ (g : List (BitVec 8)) (s : ArmState),
      aligned_holds_code s (BitVec.ofNat 64 pc) frodo_rows_sa_dot_mc →
      s.PC = BitVec.ofNat 64 pc → aligned 16 ((s.registers 31#5)) → (s.registers 30#5) = ra →
      passes_args [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first),
        BitVec.ofNat 64 n, BitVec.ofNat 64 count] s →
      returns_with arm Model.Arm.at_ret (fun s' => s'.PC = ra ∧ s'.events = E ++ s.events ∧
        trace_within E [(out, 16 * n), (rows, count * stride), (table, 32 * n + 256)]
          [(out, 16 * n)] ∧
        (frame [(out, 16 * n)])
          s s' ∧
        (Operand table s.memory g n → adds_rows true n
          (FrodoAsm.Frodo.stored (load_list rows (count * stride) s.memory) stride) first
          count g (load_list out (16 * n) s.memory)
          (load_list out (16 * n) s'.memory))) s := by
  have hk : 0 < n / 8 := by rcases hr.dim with h | h | h <;> omega
  have h := ((head (ra := ra) hr).trans (Seg.loop hk (column hr))).trans (tail hr)
  obtain ⟨E, hE⟩ := Seg.call (apart hr) h
  refine ⟨E, fun g s hc hp hsp h30 hargs => ?_⟩
  simp only [arm_sim, passes_args] at hargs
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hargs
  exact returns_with_mono (fun s' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    (hE g _ hc hp ⟨h0, h1, h2, h3, h4, h5, h30, hsp⟩)

end RowsSaDot

open FrodoAsm.Frodo

theorem FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT (out rows table : BitVec 64)
    (stride first n count : Nat) (out_in rows_in table_in s : List (BitVec 8)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_rows_sa_dot_regions out rows table stride first n count pc)
    (hlen : s.length = 16 * n) (hsmall : all_small s) (htable : holds_operand .Dot table_in s n) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_sa_dot_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first),
          BitVec.ofNat 64 n, BitVec.ofNat 64 count] st ∧
        load_list out (16 * n) (st.memory) = out_in ∧
        load_list rows (count * stride) (st.memory) = rows_in ∧
        load_list table (32 * n + 256) (st.memory) = table_in)
      (fun st => st.PC = returnaddress ∧
        adds_rows true n (stored rows_in stride) first count s out_in
          (load_list out (16 * n) (st.memory)))
      (frame [(out, 16 * n)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, rfl, rfl⟩
  obtain ⟨E, hE⟩ := RowsSaDot.call hr returnaddress
  exact returns_with_mono (fun _ h => ⟨⟨h.1, h.2.2.2.2 ⟨hlen, hsmall, htable⟩⟩, h.2.2.2.1⟩)
    (hE s st hcode hpc hal h30 hargs)

theorem FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat → Nat → Nat → BitVec 64 →
        List trace_event,
      ∀ (e : List trace_event) (out rows table : BitVec 64) (stride first n count pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_rows_sa_dot_regions out rows table stride first n count pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_sa_dot_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first),
              BitVec.ofNat 64 n, BitVec.ofNat 64 count] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of out rows table stride first n count pc returnaddress ∧
              trace_within e2 [(out, 16 * n), (rows, count * stride), (table, 32 * n + 256)]
                [(out, 16 * n)])
          (frame [(out, 16 * n)]) := by
  classical
  refine ⟨fun out rows table stride first n count pc ra =>
    if h : frodo_rows_sa_dot_regions out rows table stride first n count pc then
      Classical.choose (RowsSaDot.call h ra) else [], ?_⟩
  rintro e out rows table stride first n count pc _ ra hal hr st
    ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  exact returns_with_mono
    (fun _ h => ⟨⟨h.1, _, h.2.1, by simp only [dite_eq_left hr], h.2.2.1⟩, h.2.2.2.1⟩)
    (Classical.choose_spec (RowsSaDot.call hr ra) [] st hcode hpc hal h30 hargs)

end FrodoAsm.Arm
