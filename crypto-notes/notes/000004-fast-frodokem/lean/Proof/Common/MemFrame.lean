import Proof.Model.Memory

/-!
# Memory that changes inside given regions

A routine that stores to more than one region, or stores inside a loop, leaves a memory that is
a chain of stores. A proof needs that this memory is the first one outside the regions written:
a read of a region that overlaps none of them is a read of the first memory.
`agrees_outside rs m m'` says so, and each store inside a region of `rs` keeps it.
The lemmas here are of a memory alone, so the proofs of both models use them.
-/

namespace FrodoAsm

/-- `in_region b (a,k)`: the address `b` is one of the `k` from `a`. -/
def in_region (b : BitVec 64) (r : BitVec 64 × Nat) : Prop :=
  ∃ i, i < r.2 ∧ b = r.1 + BitVec.ofNat 64 i

/-- `agrees_outside rs m m'`: the memory `m'` is `m` at every address outside the regions
`rs`. -/
def agrees_outside (rs : List (BitVec 64 × Nat)) (m m' : Memory) : Prop :=
  ∀ b, (∀ r, r ∈ rs → ¬ in_region b r) → m' b = m b

theorem agrees_outside_refl (rs : List (BitVec 64 × Nat)) (m : Memory) :
    agrees_outside rs m m := fun _ _ => rfl

/-- Two memories that agree outside no region are one memory. -/
theorem eq_of_agrees_outside_nil {m m' : Memory} (h : agrees_outside [] m m') : m' = m :=
  funext fun b => h b fun _ hr => nomatch hr

/-- A write inside one of the regions keeps the agreement outside them. -/
theorem agrees_outside_write {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (a : BitVec 64) (k n : Nat) {r : BitVec 64 × Nat}
    (hr : r ∈ rs) (hin : ∀ i, i < k → in_region (a + BitVec.ofNat 64 i) r) :
    agrees_outside rs m (store_nat a k n m') := by
  intro b hb
  rw [store_nat_apply_of_not_mem a k n m' b, h b hb]
  intro i hi heq
  exact hb r hr (heq ▸ hin i hi)

/-- Agreement outside some regions is agreement outside more. -/
theorem agrees_outside_mono {rs rs' : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (hsub : ∀ r, r ∈ rs → r ∈ rs') : agrees_outside rs' m m' :=
  fun b hb => h b fun r hr => hb r (hsub r hr)

/-- Agreement outside some regions is agreement outside regions that hold each address of
them. -/
theorem agrees_outside_within {rs rs' : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m')
    (hsub : ∀ r, r ∈ rs → ∀ b, in_region b r → ∃ r', r' ∈ rs' ∧ in_region b r') :
    agrees_outside rs' m m' :=
  fun b hb => h b fun r hr hin =>
    let ⟨r', hr', hin'⟩ := hsub r hr b hin
    hb r' hr' hin'

/-- Two memories that agree outside the regions of a list agree outside those regions with one
of them longer: the first `n` bytes at an address, at any place of the list, become the first `m`,
for `n` at most `m`. -/
theorem agrees_outside_append_prefix_le {pre post : List (BitVec 64 × Nat)} {a : BitVec 64}
    {n m : Nat} {mem mem' : Memory} (h : agrees_outside (pre ++ (a, n) :: post) mem mem')
    (hnm : n ≤ m) : agrees_outside (pre ++ (a, m) :: post) mem mem' :=
  agrees_outside_within h fun r hr b hb => by
    rcases List.mem_append.1 hr with hpre | hrest
    · -- A region before the one that grows is a region of both lists.
      exact ⟨r, List.mem_append_left _ hpre, hb⟩
    · rcases List.mem_cons.1 hrest with rfl | hpost
      · -- Byte `i` of `(a, n)` is byte `i` of `(a, m)`.
        obtain ⟨i, hi, rfl⟩ : ∃ i, i < n ∧ b = a + BitVec.ofNat 64 i := hb
        have hi' : i < m := by omega
        exact ⟨(a, m), List.mem_append_right _ List.mem_cons_self, i, hi', rfl⟩
      · -- A region after it is a region of both lists.
        exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hpost), hb⟩

/-- The `k` bytes at offset `off` of a region are in the region. -/
theorem in_region_offset (a : BitVec 64) (n off k : Nat) (h : off + k ≤ n) (i : Nat)
    (hi : i < k) : in_region (a + BitVec.ofNat 64 off + BitVec.ofNat 64 i) (a, n) :=
  ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

/-- An address in the `k` bytes at offset `off` of a region is in the region. -/
theorem in_region_of_part {a b : BitVec 64} {n off k : Nat} (h : off + k ≤ n)
    (hb : in_region b (a + BitVec.ofNat 64 off, k)) : in_region b (a, n) := by
  obtain ⟨i, hi, rfl⟩ := hb
  exact in_region_offset a n off k h i hi

/-- The first `k` bytes of a region are in the region. -/
theorem in_region_prefix (a : BitVec 64) (n k : Nat) (h : k ≤ n) (i : Nat) (hi : i < k) :
    in_region (a + BitVec.ofNat 64 i) (a, n) := ⟨i, by omega, rfl⟩

/-- An address of the `k` bytes at `a` is in a region that those bytes are inside. -/
theorem in_region_of_inside {a : BitVec 64} {k : Nat} {range : BitVec 64 × Nat}
    (h : inside (a, k) (range.1, range.2)) (i : Nat)
    (hi : i < k) : in_region (a + BitVec.ofNat 64 i) range :=
  h i hi

/-- Two memories that agree outside the regions of a list agree outside those regions with one
of them a region that it is a part of: the `k` bytes at offset `off` of an address, at any place of
the list, become the first `n` bytes at the address, for `off + k` at most `n`.
`agrees_outside_append_prefix_le` is this at the offset zero. -/
theorem agrees_outside_append_part_le {pre post : List (BitVec 64 × Nat)} {a : BitVec 64}
    {off k n : Nat} {mem mem' : Memory}
    (h : agrees_outside (pre ++ (a + BitVec.ofNat 64 off, k) :: post) mem mem')
    (hle : off + k ≤ n) : agrees_outside (pre ++ (a, n) :: post) mem mem' :=
  agrees_outside_within h fun r hr b hb => by
    rcases List.mem_append.1 hr with hpre | hrest
    · -- A region before the one that grows is a region of both lists.
      exact ⟨r, List.mem_append_left _ hpre, hb⟩
    · rcases List.mem_cons.1 hrest with rfl | hpost
      · -- A byte of the part is a byte of the region, by `in_region_of_part`.
        exact ⟨(a, n), List.mem_append_right _ List.mem_cons_self, in_region_of_part hle hb⟩
      · -- A region after it is a region of both lists.
        exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hpost), hb⟩

/-- A read of a region that overlaps none of the regions written is a read of the first
memory. -/
theorem load_nat_of_agrees_outside {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (a : BitVec 64) (k : Nat)
    (hno : ∀ r, r ∈ rs → no_overlap (a, k) r) :
    load_nat a k m' = load_nat a k m := by
  refine load_nat_congr a k m' m fun i hi => h _ fun r hr hin => ?_
  obtain ⟨j, hj, heq⟩ := hin
  exact ne_of_no_overlap (hno r hr) hi hj heq

/-- A load of sixteen bytes that are outside the regions is the same in two memories that
agree outside them: `load_nat_of_agrees_outside` at sixteen bytes. -/
theorem load128_of_agrees_outside {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (a : BitVec 64)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ rs → no_overlap (a, 16) r) :
    load128 a m' = load128 a m := by
  -- Each load is the word of the number of its sixteen bytes, by `load128_def`.
  show BitVec.ofNat 128 (load_nat a 16 m') = BitVec.ofNat 128 (load_nat a 16 m)
  rw [load_nat_of_agrees_outside h a 16 hno]

/-- A load of eight bytes that are outside the regions is the same in two memories that agree
outside them: `load_nat_of_agrees_outside` at eight bytes. -/
theorem load64_of_agrees_outside {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (a : BitVec 64)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ rs → no_overlap (a, 8) r) :
    load64 a m' = load64 a m := by
  -- Each load is the word of the number of its eight bytes, by the definition of `load64`.
  show BitVec.ofNat 64 (load_nat a 8 m') = BitVec.ofNat 64 (load_nat a 8 m)
  rw [load_nat_of_agrees_outside h a 8 hno]

/-- `l` bytes at offset `j` of a buffer are outside `k` bytes at offset `off` of it, where
they end at or before `off` or start at or after `off + k`, and both are inside the address
space. -/
theorem io_part_outside (io : BitVec 64) {j l off k : Nat}
    (h : j + l ≤ off ∨ off + k ≤ j) (hj : j + l ≤ 2 ^ 64) (hk : off + k ≤ 2 ^ 64) :
    ∀ x : BitVec 64 × Nat, x ∈ [(io + BitVec.ofNat 64 off, k)] →
      no_overlap (io + BitVec.ofNat 64 j, l) x := by
  intro (x : BitVec 64 × Nat) (hx : x ∈ [(io + BitVec.ofNat 64 off, k)])
  rw [List.mem_singleton.mp hx]
  rcases h with (hbefore : j + l ≤ off) | (hafter : off + k ≤ j)
  · -- The `l` bytes end at or before the `k` bytes.
    exact no_overlap_of_offsets_le hbefore hk
  · -- The `l` bytes start at or after the end of the `k` bytes.
    exact no_overlap_symm (no_overlap_of_offsets_le hafter hj)

/-- A block of a buffer at offset `j` is as it was in a memory that agrees with the first
outside `k` bytes at offset `off` of the buffer, where the block ends at or before `off` or
starts at or after `off + k`, and both are inside the address space. -/
theorem io_block_of_slot {io : BitVec 64} {mem mem' : Memory} {off k : Nat}
    (hag : agrees_outside [(io + BitVec.ofNat 64 off, k)] mem mem') (j : Nat)
    (h : j + 16 ≤ off ∨ off + k ≤ j) (hj : j + 16 ≤ 2 ^ 64) (hk : off + k ≤ 2 ^ 64) :
    load128 (io + BitVec.ofNat 64 j) mem' =
      load128 (io + BitVec.ofNat 64 j) mem :=
  load128_of_agrees_outside hag _ (io_part_outside io h hj hk)

/-- `l` bytes of a buffer at offset `j` are as they were in a memory that agrees with the
first outside `k` bytes at offset `off` of the buffer, where the `l` bytes end at or before
`off` or start at or after `off + k`, and both are inside the address space. -/
theorem io_bytes_of_slot {io : BitVec 64} {mem mem' : Memory} {off k : Nat}
    (hag : agrees_outside [(io + BitVec.ofNat 64 off, k)] mem mem') (j l : Nat)
    (h : j + l ≤ off ∨ off + k ≤ j) (hj : j + l ≤ 2 ^ 64) (hk : off + k ≤ 2 ^ 64) :
    load_nat (io + BitVec.ofNat 64 j) l mem' =
      load_nat (io + BitVec.ofNat 64 j) l mem :=
  load_nat_of_agrees_outside hag _ l (io_part_outside io h hj hk)

/-- A word of a buffer at offset `j` is as it was in a memory that agrees with the first
outside `k` bytes at offset `off` of the buffer, where the word ends at or before `off` or
starts at or after `off + k`, and both are inside the address space: `io_block_of_slot` at
eight bytes. So a word of a frame that a block stores outside is kept. -/
theorem load64_of_agrees_outside_part {io : BitVec 64} {mem mem' : Memory} {off k : Nat}
    (hag : agrees_outside [(io + BitVec.ofNat 64 off, k)] mem mem') (j : Nat)
    (h : j + 8 ≤ off ∨ off + k ≤ j) (hj : j + 8 ≤ 2 ^ 64) (hk : off + k ≤ 2 ^ 64) :
    load64 (io + BitVec.ofNat 64 j) mem' =
      load64 (io + BitVec.ofNat 64 j) mem :=
  load64_of_agrees_outside hag _ (io_part_outside io h hj hk)

/-- A part of a region overlaps nothing that the region does not. -/
theorem no_overlap_offset {a : BitVec 64} {n : Nat} {r : BitVec 64 × Nat}
    (h : no_overlap (a, n) r) (off k : Nat) (hk : off + k ≤ n) :
    no_overlap (a + BitVec.ofNat 64 off, k) r :=
  fun i (hi : i < k) j hj heq => h (off + i) (show off + i < n by omega) j hj
    ((Arm.add_ofNat_add_ofNat a off i).symm.trans heq)

/-- `k` bytes at `off` bytes from `a`, inside the `n` bytes there, are the same number in two
memories that agree outside regions `rs`, each of which the `n` bytes at `a` are outside:
`load_nat_of_agrees_outside` at a part of the `n` bytes, which is outside each region by
`no_overlap_offset`. -/
theorem load_nat_of_agrees_outside_offset {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    {a : BitVec 64} {n : Nat} (hag : agrees_outside rs m m')
    (hno : ∀ q : BitVec 64 × Nat, q ∈ rs → no_overlap (a, n) q) (off k : Nat)
    (hoff : off + k ≤ n) :
    load_nat (a + BitVec.ofNat 64 off) k m' = load_nat (a + BitVec.ofNat 64 off) k m :=
  load_nat_of_agrees_outside hag _ k
    fun (q : BitVec 64 × Nat) (hq : q ∈ rs) => no_overlap_offset (hno q hq) off k hoff

/-- Sixteen bytes at `off` bytes from `a`, inside the `n` bytes there, are the same in two
memories that agree outside regions `rs`, each of which the `n` bytes at `a` are outside:
`load_nat_of_agrees_outside_offset` at sixteen bytes. -/
theorem load128_of_agrees_outside_offset {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    {a : BitVec 64} {n : Nat} (hag : agrees_outside rs m m')
    (hno : ∀ q : BitVec 64 × Nat, q ∈ rs → no_overlap (a, n) q) (off : Nat)
    (hoff : off + 16 ≤ n) :
    load128 (a + BitVec.ofNat 64 off) m' =
      load128 (a + BitVec.ofNat 64 off) m := by
  -- Each load is the word of the number of its sixteen bytes, by `load128_def`.
  rw [load128_def, load128_def,
    load_nat_of_agrees_outside_offset hag hno off 16 hoff]

/-- Eight bytes at `off` bytes from `a`, inside the `n` bytes there, are the same in two
memories that agree outside regions `rs`, each of which the `n` bytes at `a` are outside:
`load_nat_of_agrees_outside_offset` at eight bytes. -/
theorem load64_of_agrees_outside_offset {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    {a : BitVec 64} {n : Nat} (hag : agrees_outside rs m m')
    (hno : ∀ q : BitVec 64 × Nat, q ∈ rs → no_overlap (a, n) q) (off : Nat)
    (hoff : off + 8 ≤ n) :
    load64 (a + BitVec.ofNat 64 off) m' = load64 (a + BitVec.ofNat 64 off) m := by
  -- Each load is the word of the number of its eight bytes, by the definition of `load64`.
  show BitVec.ofNat 64 (load_nat (a + BitVec.ofNat 64 off) 8 m') =
    BitVec.ofNat 64 (load_nat (a + BitVec.ofNat 64 off) 8 m)
  rw [load_nat_of_agrees_outside_offset hag hno off 8 hoff]

/-- The first `k` bytes of a region overlap nothing that the region does not. -/
theorem no_overlap_prefix {a : BitVec 64} {n : Nat} {r : BitVec 64 × Nat}
    (h : no_overlap (a, n) r) (k : Nat) (hk : k ≤ n) : no_overlap (a, k) r :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hk)

/-- The first `k` bytes of a region overlap nothing that does not overlap the region:
`no_overlap_prefix` with the region second in the hypothesis and in the conclusion, as the
hypothesis of a segment has the code and a region. -/
theorem no_overlap_prefix_right {a : BitVec 64} {n : Nat} {r : BitVec 64 × Nat}
    (h : no_overlap r (a, n)) (k : Nat) (hk : k ≤ n) : no_overlap r (a, k) :=
  no_overlap_symm (no_overlap_prefix (no_overlap_symm h) k hk)

/-- A part of a region overlaps nothing that does not overlap the region: `no_overlap_offset`
with the region second in the hypothesis and in the conclusion, as the hypothesis of a segment
has the code and a region. The part is the `k` bytes at offset `off` of the `n` bytes at `a`,
and `hk` is that it ends inside them. -/
theorem no_overlap_part_right {a : BitVec 64} {n : Nat} {r : BitVec 64 × Nat}
    (h : no_overlap r (a, n)) (off k : Nat) (hk : off + k ≤ n) :
    no_overlap r (a + BitVec.ofNat 64 off, k) :=
  no_overlap_symm (no_overlap_offset (no_overlap_symm h) off k hk)

/-- A read of a list of bytes that overlaps none of the regions written is a read of the first
memory. -/
theorem load_list_of_agrees_outside {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (a : BitVec 64) (k : Nat)
    (hno : ∀ r, r ∈ rs → no_overlap (a, k) r) :
    load_list a k m' = load_list a k m := by
  rw [load_list_def, load_list_def, load_nat_of_agrees_outside h a k hno]

/-- The first `k` bytes at an address do not overlap a region that starts `k` bytes or more
after the address and ends within `2 ^ 64` bytes of it. -/
theorem no_overlap_prefix_of_le {a : BitVec 64} {j k l : Nat} (h : k ≤ j)
    (hl : j + l ≤ 2 ^ 64) : no_overlap (a, k) (a + BitVec.ofNat 64 j, l) := by
  have h0 : 0 + k ≤ j := by omega
  have hparts : no_overlap (a + BitVec.ofNat 64 0, k) (a + BitVec.ofNat 64 j, l) :=
    no_overlap_of_offsets_le h0 hl
  rw [BitVec.add_zero] at hparts
  exact hparts

/-- A region and the one that starts where it ends do not overlap. -/
theorem no_overlap_adjacent (a : BitVec 64) (k l : Nat) (h : k + l ≤ 2 ^ 64) :
    no_overlap (a, k) (a + BitVec.ofNat 64 k, l) :=
  no_overlap_prefix_of_le (Nat.le_refl k) h

/-- Writing what a memory holds in a region over another memory gives the first memory in the
region and the second outside it. -/
theorem store_load_nat_apply (a : BitVec 64) (k : Nat) (hk : k ≤ 2 ^ 64) (m m' : Memory)
    (b : BitVec 64) :
    (in_region b (a, k) → store_nat a k (load_nat a k m') m b = m' b) ∧
      (¬ in_region b (a, k) → store_nat a k (load_nat a k m') m b = m b) := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [store_nat_apply_of_lt a k _ m i hi hk, byte_digit_load_nat a k m' i hi]
  · intro hb
    exact store_nat_apply_of_not_mem a k _ m b fun i hi heq => hb ⟨i, hi, heq⟩

/-! ## A store inside a region -/

/-- A store of a word at an offset of one of the regions, inside it, keeps the agreement
outside them. -/
theorem agrees_outside_store {rs : List (BitVec 64 × Nat)} {m m' : Memory} {p : Nat}
    (h : agrees_outside rs m m') {a b : BitVec 64} {n : Nat} (off k : Nat) (v : BitVec p)
    (hr : (b, n) ∈ rs) (ha : a = b + BitVec.ofNat 64 off) (hle : off + k ≤ n) :
    agrees_outside rs m
      (store_nat a k v.toNat m') := by
  subst ha
  exact agrees_outside_write h _ k _ hr (in_region_offset b n off k hle)

/-- `agrees_outside_store` at eight bytes. -/
theorem agrees_outside_store64 {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') {a b : BitVec 64} {n : Nat} (off : Nat) (v : BitVec 64)
    (hr : (b, n) ∈ rs) (ha : a = b + BitVec.ofNat 64 off) (hle : off + 8 ≤ n) :
    agrees_outside rs m (store64 a v m') :=
  agrees_outside_store h off 8 v hr ha hle

/-- `agrees_outside_store` at sixteen bytes. -/
theorem agrees_outside_store128 {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') {a b : BitVec 64} {n : Nat} (off : Nat) (v : BitVec 128)
    (hr : (b, n) ∈ rs) (ha : a = b + BitVec.ofNat 64 off) (hle : off + 16 ≤ n) :
    agrees_outside rs m (store128 a v m') :=
  agrees_outside_store h off 16 v hr ha hle

/-- `agrees_outside_store` at 32 bytes. -/
theorem agrees_outside_store256 {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') {a b : BitVec 64} {n : Nat} (off : Nat) (v : BitVec 256)
    (hr : (b, n) ∈ rs) (ha : a = b + BitVec.ofNat 64 off) (hle : off + 32 ≤ n) :
    agrees_outside rs m (store256 a v m') :=
  agrees_outside_store h off 32 v hr ha hle

/-- `agrees_outside_store` at 64 bytes. -/
theorem agrees_outside_store512 {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') {a b : BitVec 64} {n : Nat} (off : Nat) (v : BitVec 512)
    (hr : (b, n) ∈ rs) (ha : a = b + BitVec.ofNat 64 off) (hle : off + 64 ≤ n) :
    agrees_outside rs m (store512 a v m') :=
  agrees_outside_store h off 64 v hr ha hle

/-- Two agreements outside the same regions chain: where `m1` is `m` outside the regions `rs`
and `m2` is `m1` outside them, `m2` is `m` outside them. -/
theorem agrees_outside_trans {rs : List (BitVec 64 × Nat)} {m m1 m2 : Memory}
    (h1 : agrees_outside rs m m1) (h2 : agrees_outside rs m1 m2) : agrees_outside rs m m2 :=
  fun (b : BitVec 64) (hb : ∀ r : BitVec 64 × Nat, r ∈ rs → ¬ in_region b r) =>
    (h2 b hb).trans (h1 b hb)

end FrodoAsm

namespace FrodoAsm.Arm

/-! ## A store at the start of the one region of a frame

The lemmas of this namespace are of a memory alone, as those above are, so a proof of an
x86-64 routine can use them too. -/

/-- A store of `w` bytes at the start of a region keeps the agreement outside it. -/
theorem agrees_outside_frame_write_zero {w : Nat} {a : BitVec 64} {n : Nat} {m m' : Memory}
    (h : agrees_outside [(a, n)] m m') (v : BitVec (8 * w)) (hw : w ≤ n) :
    agrees_outside [(a, n)] m (store_nat a w v.toNat m') :=
  agrees_outside_write h _ w _ (List.mem_singleton.mpr rfl) (in_region_prefix a n w hw)

/-! A store of eight bytes, in the words a state is written in, so that a tactic finds the lemma
without unfolding a definition. -/

theorem agrees_outside_frame_write64_zero {a : BitVec 64} {n : Nat} {m m' : Memory}
    (h : agrees_outside [(a, n)] m m') (v : BitVec 64) (hw : 8 ≤ n) :
    agrees_outside [(a, n)] m (store64 a v m') :=
  agrees_outside_frame_write_zero (w := 8) h v hw

end FrodoAsm.Arm
