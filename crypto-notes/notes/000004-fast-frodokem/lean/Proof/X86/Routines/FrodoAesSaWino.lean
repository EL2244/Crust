import Proof.X86.Routines.FrodoAesAsZmm
import Proof.X86.Routines.FrodoAesSaWinoLaid
import Proof.X86.Routines.FrodoWino

/-!
# The routine `frodo_aes_sa_wino`

A pass makes sixteen columns of the product, each in the low half of a 32-bit field of the
registers 0 to 7, and a step takes four rows of the matrix. The registers 9 and 10 hold the entries
of the step, two rows each, 15 and 16 the blocks of the next step after six more rounds, 13 and 14
those of the second after four, and 11 and 12 those of the third after two. The sums are of
Winograd's products: register 8 collects the products of entries of the matrix, and
the scratch holds those of entries of `s`, negated.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-! ## Words of a register -/

/-- A word of a function of lanes. -/
theorem swn_word {j : Nat} (h : j < 32) (x y : BitVec 512) :
    field 16 (wmap2 V512 paddw x y) j = field 16 x j + field 16 y j ∧
      field 16 (wmap2 V512 psubw x y) j = field 16 x j - field 16 y j := by
  have hl : j / 8 < wlanes V512 := show j / 8 < 4 by omega
  have h8 : j % 8 < 8 := by omega
  simp only [field_eq_zlane (v := 16) (k := 8) rfl _ j, zlane_wmap2 hl, field_paddw h8,
    field_psubw h8, and_self]

/-- The low half of a 32-bit field of a sum of products. -/
theorem swn_mac {e : Nat} (h : e < 16) (d x y : BitVec 512) :
    field 16 (wmap3 V512 pdpwssd d x y) (2 * e) = field 16 d (2 * e) +
      (field 16 x (2 * e) * field 16 y (2 * e) +
        field 16 x (2 * e + 1) * field 16 y (2 * e + 1)) := by
  have hl : e / 4 < wlanes V512 := show e / 4 < 4 by omega
  have e0 : 2 * e = 8 * (e / 4) + 2 * (e % 4) := by omega
  have e1 : 2 * e + 1 = 8 * (e / 4) + (2 * (e % 4) + 1) := by omega
  rw [e1, e0]
  simp (disch := omega) only [← field_zlane (v := 16) (k := 8) rfl, zlane_wmap3 hl, pdpwssd,
    asz_even]

/-- A word of a repetition of 32 bits. -/
theorem swn_dup {j : Nat} (h : j < 32) (x : BitVec 32) :
    field 16 (wdup V512 (pdup 32) (replicate_to x)) j = field 16 x (j % 2) := by
  have hl : j / 8 < wlanes V512 := show j / 8 < 4 by omega
  rw [field_eq_zlane (k := 8) rfl, zlane_wdup hl, zlane_duplicate x rfl (by decide), pdup,
    ← field_zero, field_duplicate_self x (by decide),
    field_duplicate (w := 16) (k := 2) rfl x (by omega), show j % 8 % 2 = j % 2 by omega]

/-- A word of what the end of a pass stores. -/
theorem swn_out {e : Nat} (h : e < 16) (x y : BitVec 512) :
    field 16 (zero_ext (wmovdw (wmap2 V512 psubw x y)) : BitVec 256) e =
      field 16 x (2 * e) - field 16 y (2 * e) := by
  rw [field_zx _ (by omega), field_wmovdw h, field_field (k := 2) rfl _ _ (by decide)]
  exact (swn_word (j := 2 * e) (by omega) x y).2

theorem swn_zero (j : Nat) : field 16 0#512 j = 0#16 := by
  simp only [field, bits_at, BitVec.extractLsb'_zero, BitVec.setWidth_eq]

/-- Winograd's identity, for four products. -/
theorem swn_ring {d b x p q s0 s1 s2 s3 a0 a1 a2 a3 : BitVec 16} (h : d - b = x + p - q) :
    d + ((s0 + a2) * (s2 + a0) + (s1 + a3) * (s3 + a1)) - (b + (a2 * a0 + a3 * a1)) =
      x + (s0 * a0 + s1 * a1 + s2 * a2 + s3 * a3) + (p + (s2 * s0 + s3 * s1)) - q := by
  grind

/-- Word `i` of 64 bits of the two vectors of indices. -/
def swn_index (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (0x9000100080000 + 0x1000100010001 * (i % 4 * 2 + i % 8 / 4 * 32 + i / 8 * 16))

/-- The index of entry `j / 2` of row `2 * q + j % 2`. -/
theorem swn_index_field : ∀ q, q < 2 → ∀ j, j < 32 →
    (field 16 (swn_index (8 * q + j / 4)) (j % 4)).toNat / 32 % 2 = j / 2 / 8 ∧
      (field 16 (swn_index (8 * q + j / 4)) (j % 4)).toNat % 32 =
        8 * (2 * q + j % 2) + j / 2 % 8 := by
  decide +kernel

/-- A statement of the numbers below eight. -/
theorem swn_eight {p : Nat → Prop} :
    (∀ k, k < 8 → p k) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 := by
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
    and_assoc]

variable {c : aes_call} {m0 : Memory}

/-! ## The values -/

/-- Entry `i` of row `k` of `s`. -/
abbrev swn_s (c : aes_call) (m0 : Memory) (k i : Nat) : BitVec 16 :=
  w16 (load_list c.s (16 * c.n) m0) (k * c.n + i)

/-- An entry of the matrix. -/
abbrev swn_a (c : aes_call) (m0 : Memory) (i j : Nat) : BitVec 16 :=
  aes_entry16 (load_list c.rk 176 m0) i j

/-- The first `i` terms of entry `j` of row `k` of the product. -/
def swn_dot (c : aes_call) (m0 : Memory) (k j i : Nat) : BitVec 16 :=
  bsum i fun i => swn_s c m0 k i * swn_a c m0 i j

/-- The products of entries of row `k` of `s` of the first `t` steps. -/
def swn_ss (c : aes_call) (m0 : Memory) (k t : Nat) : BitVec 16 :=
  bsum t fun i => swn_s c m0 k (4 * i + 2) * swn_s c m0 k (4 * i) +
    swn_s c m0 k (4 * i + 3) * swn_s c m0 k (4 * i + 1)

/-- The difference of a sum and register 8 before step `t`. -/
def swn_acc (c : aes_call) (m0 : Memory) (k j t : Nat) : BitVec 16 :=
  swn_dot c m0 k j (4 * t) + swn_ss c m0 k t - swn_ss c m0 k (c.n / 4)

/-- The entries of step `t` of pass `u`. -/
def swn_now (c : aes_call) (m0 : Memory) (u t : Nat) (x y : BitVec 512) : Prop :=
  ∀ e, e < 16 → field 16 x (2 * e) = swn_a c m0 (4 * t) (16 * u + e) ∧
    field 16 x (2 * e + 1) = swn_a c m0 (4 * t + 1) (16 * u + e) ∧
    field 16 y (2 * e) = swn_a c m0 (4 * t + 2) (16 * u + e) ∧
    field 16 y (2 * e + 1) = swn_a c m0 (4 * t + 3) (16 * u + e)

/-- Two entries of the copy of `s` in each 32-bit field. -/
abbrev swn_pair (c : aes_call) (m : Memory) (off : Nat) : BitVec 512 :=
  wdup V512 (pdup 32) (replicate_to (load32 (c.scratch + BitVec.ofNat 64 off) m))

/-- The words of that register. -/
theorem swn_secret {m : Memory} (hm : c.copied m0 m) {k i e off : Nat} (hk : k < 8)
    (hi : i + 1 < c.n) (he : e < 16) (ho : off = 6400 + 2688 * k + 2 * i) :
    field 16 (swn_pair c m off) (2 * e) = swn_s c m0 k i ∧
      field 16 (swn_pair c m off) (2 * e + 1) = swn_s c m0 k (i + 1) := by
  have h : ∀ r, r < 2 → field 16 (load32 (c.scratch + BitVec.ofNat 64 off) m) r =
      swn_s c m0 k (i + r) := fun r hr => by
    refine (field_load_nat_for (k := 2) (n := 32) _ m (by omega)).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ho, Nat.add_assoc, ← Nat.mul_add]
    exact hm k _ hk (by omega)
  rw [swn_dup (by omega), swn_dup (by omega), show 2 * e % 2 = 0 by omega,
    show (2 * e + 1) % 2 = 1 by omega]
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

/-- A step of the sums of products of entries of `s`. -/
theorem swn_sums_step {m : Memory} (hm : c.copied m0 m) {k t e o1 o2 : Nat} (hk : k < 8)
    (ht : t < c.n / 4) (he : e < 16) {d : BitVec 512} (hd : field 16 d (2 * e) = swn_ss c m0 k t)
    (h1 : o1 = 6400 + 2688 * k + 8 * t) (h2 : o2 = o1 + 4) :
    field 16 (wmap3 V512 pdpwssd d (swn_pair c m o2) (swn_pair c m o1)) (2 * e) =
      swn_ss c m0 k (t + 1) := by
  have s1 := swn_secret hm hk (i := 4 * t) (off := o1) (by omega) he (by omega)
  have s2 := swn_secret hm hk (i := 4 * t + 2) (off := o2) (by omega) he (by omega)
  rw [swn_mac he, hd, s1.1, s1.2, s2.1, s2.2]
  rfl

/-- A step of the sums. -/
theorem swn_step {m : Memory} (hm : c.copied m0 m) {u k t e o1 o2 : Nat} (hk : k < 8)
    (ht : t < c.n / 4) (he : e < 16) {d b x y : BitVec 512} (hn : swn_now c m0 u t x y)
    (hd : field 16 d (2 * e) - field 16 b (2 * e) = swn_acc c m0 k (16 * u + e) t)
    (h1 : o1 = 6400 + 2688 * k + 8 * t) (h2 : o2 = o1 + 4) :
    field 16 (wmap3 V512 pdpwssd d (wmap2 V512 paddw (swn_pair c m o1) y)
        (wmap2 V512 paddw (swn_pair c m o2) x)) (2 * e) -
      field 16 (wmap3 V512 pdpwssd b y x) (2 * e) = swn_acc c m0 k (16 * u + e) (t + 1) := by
  have s1 := swn_secret hm hk (i := 4 * t) (off := o1) (by omega) he (by omega)
  have s2 := swn_secret hm hk (i := 4 * t + 2) (off := o2) (by omega) he (by omega)
  have w0 := fun x y => (swn_word (j := 2 * e) (by omega) x y).1
  have w1 := fun x y => (swn_word (j := 2 * e + 1) (by omega) x y).1
  obtain ⟨a0, a1, a2, a3⟩ := hn e he
  rw [swn_mac he, swn_mac he, w0, w0, w1, w1, s1.1, s1.2, s2.1, s2.2, a0, a1, a2, a3, swn_acc,
    swn_dot, bsum_block_succ', bsum_four]
  exact swn_ring hd

/-! ## The conditions -/

/-- The scratch holds the indices. -/
def swn_indices (c : aes_call) (m : Memory) : Prop :=
  ∀ i, i < 16 → load64 (c.scratch + BitVec.ofNat 64 (6272 + 8 * i)) m = swn_index i

/-- The blocks of four rows at sixteen columns, paired. -/
theorem swn_paired {m : Memory} (hm : swn_indices c m) {u t : Nat} {x y : BitVec 512}
    (h : ∀ l, l < 4 → zlane x l = asz_block c m0 (4 * t + l) (2 * u) ∧
      zlane y l = asz_block c m0 (4 * t + l) (2 * u + 1)) :
    swn_now c m0 u t (permi2w (load512 (c.scratch + 6272#64) m) x y)
      (permi2w (load512 (c.scratch + 6336#64) m) x y) := by
  have key : ∀ q, q < 2 → ∀ j, j < 32 → field 16
      (permi2w (load512 (c.scratch + BitVec.ofNat 64 (6272 + 64 * q)) m) x y) j =
      swn_a c m0 (4 * t + (2 * q + j % 2)) (16 * u + j / 2) := fun q hq j hj => by
    have hi : field 16 (load512 (c.scratch + BitVec.ofNat 64 (6272 + 64 * q)) m) j =
        field 16 (swn_index (8 * q + j / 4)) (j % 4) := by
      rw [← hm _ (by omega), show 6272 + 8 * (8 * q + j / 4) = 6272 + 64 * q + 8 * (j / 4) by omega,
        BitVec.ofNat_add (6272 + 64 * q), ← BitVec.add_assoc, ← field64_read512 (by omega),
        field_field (k := 4) rfl _ _ (by omega), Nat.div_add_mod]
    have h8 : j / 2 % 8 < 8 := by omega
    have hl := h (2 * q + j % 2) (by omega)
    rw [field_permi2w hj, hi, (swn_index_field q hq j hj).1, (swn_index_field q hq j hj).2,
      ← field_zlane rfl _ _ h8]
    split
    · rw [hl.2, show 16 * u + j / 2 = 8 * (2 * u + 1) + j / 2 % 8 by omega, swn_a,
        aes_entry16_block _ _ _ h8]
      exact BitVec.setWidth_eq _
    · rw [hl.1, show 16 * u + j / 2 = 8 * (2 * u) + j / 2 % 8 by omega, swn_a,
        aes_entry16_block _ _ _ h8]
      exact BitVec.setWidth_eq _
  intro e he
  have k0 := fun q hq => key q hq (2 * e) (by omega)
  have k1 := fun q hq => key q hq (2 * e + 1) (by omega)
  rw [show 2 * e % 2 = 0 by omega, show 2 * e / 2 = e by omega] at k0
  rw [show (2 * e + 1) % 2 = 1 by omega, show (2 * e + 1) / 2 = e by omega] at k1
  exact ⟨k0 0 (by decide), k1 0 (by decide), k0 1 (by decide), k1 1 (by decide)⟩

/-- The copy of `s`, the indices, and the negated sums. -/
def swn_scratch (c : aes_call) (m0 m : Memory) : Prop :=
  c.copied m0 m ∧ swn_indices c m ∧ ∀ k, k < 8 → ∀ e, e < 16 →
    field 16 (load512 (c.scratch + BitVec.ofNat 64 (5760 + 64 * k)) m) (2 * e) =
      -swn_ss c m0 k (c.n / 4)

/-- Stores outside the indices keep them. -/
theorem swn_indices_kept {rs : List (BitVec 64 × Nat)} {m m' : Memory} (h : agrees_outside rs m m')
    {base len : Nat} (hno : ∀ q ∈ rs, no_overlap (c.scratch + BitVec.ofNat 64 base, len) q)
    (hb : base ≤ 6272 ∧ 6400 ≤ base + len) (hm : swn_indices c m) : swn_indices c m' :=
  fun i hi => (asz_kept h hno (by omega) (by omega)).trans (hm i hi)

/-- Stores outside the scratch of the variant keep what it holds. -/
theorem swn_scratch_kept (hc : c.ok) {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (hno : ∀ q ∈ rs, no_overlap (c.scratch + 5248#64, 22656) q)
    (hm : swn_scratch c m0 m) : swn_scratch c m0 m' :=
  ⟨asz_copied_kept hc h hno (by decide) hm.1, swn_indices_kept h hno (by decide) hm.2.1,
    fun k hk e he => (congrArg (field 16 · (2 * e))
      (asz_kept (n := 512) h hno (by omega) (by omega))).trans (hm.2.2 k hk e he)⟩

/-- The columns of the passes below `u` are written. -/
def swn_columns (c : aes_call) (m0 : Memory) (u : Nat) (m : Memory) : Prop :=
  ∀ p, p < u → p < c.n / 16 → ∀ k, k < 8 → ∀ e, e < 16 →
    field 16 (load256 (c.out + BitVec.ofNat 64 (32 * p + k * (2 * c.n))) m) e =
      swn_dot c m0 k (16 * p + e) c.n

/-- Before pass `u`. -/
def swn_outer (c : aes_call) (m0 : Memory) (u : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  swn_columns c m0 u m ∧ swn_scratch c m0 m ∧ ∀ l, l < 4 → asz_keys c m0 8 fun r => zlane (z r) l

/-- The two blocks of lane `l` of step `t` of pass `u`, after `n` more rounds. -/
def swn_held (c : aes_call) (m0 : Memory) (u l t n : Nat) (x y : BitVec 128) : Prop :=
  t < c.n / 4 → x = asz_rounds (c.key m0) (asz_start c m0 (4 * t + l) (2 * u)) n ∧
    y = asz_rounds (c.key m0) (asz_start c m0 (4 * t + l) (2 * u + 1)) n

/-- Lane `l` before step `t` of pass `u`. -/
def swn_lane (c : aes_call) (m0 : Memory) (u l t : Nat) (x : BitVec 5 → BitVec 128) : Prop :=
  x 19#5 = aes_G (c.key m0) (8 * (2 * u)) ∧ x 20#5 = aes_G (c.key m0) (8 * (2 * u + 1)) ∧
    swn_held c m0 u l (t + 1) 6 (x 15#5) (x 16#5) ∧ swn_held c m0 u l (t + 2) 4 (x 13#5) (x 14#5) ∧
    swn_held c m0 u l (t + 3) 2 (x 11#5) (x 12#5)

/-- Before step `t` of pass `u`. -/
def swn_inner (c : aes_call) (m0 : Memory) (u t : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  swn_outer c m0 u z m ∧ (∀ l, l < 4 → swn_lane c m0 u l t fun r => zlane (z r) l) ∧
    (t < c.n / 4 → swn_now c m0 u t (z 9#5) (z 10#5)) ∧ ∀ e, e < 16 → ∀ k, k < 8 →
      field 16 (z (BitVec.ofNat 5 k)) (2 * e) - field 16 (z 8#5) (2 * e) =
        swn_acc c m0 k (16 * u + e) t

/-! ## The lists -/

theorem swn_head (hc : c.ok) (u : Nat) (v : wide_state) (hu : u < c.n / 16)
    (ht : c.tables m0 v.mem) (ho : swn_outer c m0 u v.zmm v.mem)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (32 * u)) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_sa_wino_head v).ev ∧
      swn_inner c m0 u 0 (wide_run frodo_sa_wino_head v).zmm
        (wide_run frodo_sa_wino_head v).mem ∧ (wide_run frodo_sa_wino_head v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  have hs : 640 ≤ c.n ∧ c.n ≤ 1344 := by have := hc.size; omega
  rw [file16_eta r, file32_eta z]
  dsimp only at h8 h14 ht ho
  have g0 : load128 (c.scratch + BitVec.ofNat 64 (32 * u + 27904)) m = _ :=
    (show 27904 + 16 * (2 * u) = 32 * u + 27904 by omega) ▸ ht.G (2 * u) (by omega)
  have g1 : load128 (c.scratch + BitVec.ofNat 64 (32 * u + 27920)) m = _ :=
    (show 27904 + 16 * (2 * u + 1) = 32 * u + 27920 by omega) ▸ ht.G (2 * u + 1) (by omega)
  wide_eval frodo_sa_wino_head [h8, h14, ← BitVec.ofNat_add, and_true, g0, g1]
  have hk := fun l hl => ho.2.2 l hl
  have hF := fun i l (hi : i < 4) (hl : l < 4) =>
    asz_F ht (i := 4 * i + l) (off := 30720 + 64 * i) (by omega) hl (by omega)
  simp only [asz_keys, Nat.reduceSub, Nat.reduceAdd, swn_eight] at hk
  refine ⟨?_, ⟨ho.1, ho.2.1, ?_⟩, fun l hl => ?_, fun _ => ?_, fun e he => ?_⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simpa only [asz_keys, Nat.reduceSub, Nat.reduceAdd, swn_eight, file32_read] using hk
  · simp only [swn_lane, swn_held, file32_read, zlane_wmap2 (sz := V512) hl,
      zlane_wdup (sz := V512) hl, zlane_zx128, id, hk l hl, hF 1 l (by decide) hl,
      hF 2 l (by decide) hl, hF 3 l (by decide) hl, asz_rounds, asz_start, Nat.reduceAdd,
      and_self, implies_true]
  · simp only [file32_read]
    refine swn_paired ho.2.1.2.1 fun l hl => ?_
    simp only [zlane_wmap2 (sz := V512) hl, zlane_wdup (sz := V512) hl, zlane_zx128, id,
      hk l hl, hF 0 l (by decide) hl]
    exact ⟨asz_last hc (by omega) (by omega), asz_last hc (by omega) (by omega)⟩
  · have h := fun k hk => ho.2.1.2.2 k hk e he
    simp only [swn_eight, Nat.reduceMul, Nat.reduceAdd] at h
    simp only [swn_eight, file32_read, h, swn_zero, swn_acc, swn_dot, swn_ss, Nat.mul_zero,
      bsum_zero, BitVec.sub_zero, BitVec.add_zero, BitVec.zero_sub, and_self]

theorem swn_step_run (hc : c.ok) (u t : Nat) (v : wide_state) (hu : u < c.n / 16)
    (hlt : t < c.n / 4) (ht : c.tables m0 v.mem) (hi : swn_inner c m0 u t v.zmm v.mem)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 8)) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_sa_wino_step v).ev ∧
      swn_inner c m0 u (t + 1) (wide_run frodo_sa_wino_step v).zmm
        (wide_run frodo_sa_wino_step v).mem ∧ (wide_run frodo_sa_wino_step v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨ho, hz, hnow, hacc⟩ := hi
  have hs : 640 ≤ c.n ∧ c.n ≤ 1344 := by have := hc.size; omega
  rw [file16_eta r, file32_eta z]
  dsimp only at h7 h14 ht ho hz hnow hacc
  wide_eval frodo_sa_wino_step [h7, h14, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, and_true]
  have hk := fun l hl => ho.2.2 l hl
  simp only [asz_keys, Nat.reduceSub, Nat.reduceAdd, swn_eight] at hk
  refine ⟨?_, ⟨ho.1, ho.2.1, ?_⟩, fun l hl => ?_, fun h => ?_, fun e he => ?_⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simpa only [asz_keys, Nat.reduceSub, Nat.reduceAdd, swn_eight, file32_read] using hk
  · obtain ⟨g0, g1, -, h2, h3⟩ := hz l hl
    dsimp only at g0 g1 h2 h3
    simp only [swn_lane, swn_held, file32_read, zlane_wmap2 (sz := V512) hl, hk l hl, g0, g1,
      true_and]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [(h2 h).1, (h2 h).2]
      exact ⟨rfl, rfl⟩
    · rw [(h3 h).1, (h3 h).2]
      exact ⟨rfl, rfl⟩
    · rw [asz_F ht (i := 4 * (t + 1 + 3) + l) (by omega) hl (by omega)]
      exact ⟨rfl, rfl⟩
  · simp only [file32_read]
    refine swn_paired ho.2.1.2.1 fun l hl => ?_
    have h1 := (hz l hl).2.2.1 h
    dsimp only at h1
    simp only [zlane_wmap2 (sz := V512) hl, hk l hl, h1]
    exact ⟨asz_last hc (by omega) (by omega), asz_last hc (by omega) (by omega)⟩
  · simp only [swn_eight, file32_read]
    repeat' apply And.intro
    all_goals
      exact swn_step ho.2.1.1 (by decide) hlt he (hnow hlt) (hacc e he _ (by decide)) (by omega)
        (by omega)

theorem swn_fin (hc : c.ok) (u : Nat) (v : wide_state) (hu : u < c.n / 16)
    (hi : swn_inner c m0 u (c.n / 4) v.zmm v.mem) (h8 : v.regs 8#4 = BitVec.ofNat 64 (32 * u))
    (h7 : v.regs 7#4 = c.out) (h1 : v.regs 1#4 = BitVec.ofNat 64 (2 * c.n))
    (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_sa_wino_end) v fun w =>
      swn_outer c m0 (u + 1) w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch := by
  have hs : c.n ≤ 1344 ∧ c.n % 16 = 0 := by have := hc.size; omega
  obtain ⟨⟨hcol, hscr, hkeys⟩, -, -, hacc⟩ := hi
  have hz : ∀ r, r < 8 → (prog.run frodo_sa_wino_end).keeps_vec (BitVec.ofNat 5 (31 - r)) = true :=
    by decide +kernel
  refine reaches_imp (reaches_within (ws' := [(c.out, 16 * c.n)])
    (M := fun w => swn_columns c m0 (u + 1) w.mem) (fun evs h => Arm.trace_within_within h
      (Arm.regions_within_of_mem fun _ h => h)
      (Arm.regions_within_of_mem fun _ h => List.mem_singleton.1 h ▸ .head _))
    (frodo_reaches (List.forall_mem_singleton.2 (aes_own_apart hc _ (.head _))) ?_))
    fun w hw h => ⟨⟨h.1, swn_scratch_kept hc h.2 ?_ hscr, fun l hl r hr =>
      (congrArg (zlane · l) (runs_keeps_vec hw (hz r hr))).trans (hkeys l hl r hr)⟩,
      runs_keeps_gpr hw (by decide), (runs_keeps_gpr hw (by decide)).trans h14⟩
  · rw [frodo_state_eta v]
    wide_eval frodo_sa_wino_end [h7, h8, h1, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, fun p hp hn k hk e he => ?_⟩
    · repeat first
        | exact frodo_added_nil | refine frodo_added_store (inside_offset (.head _) (by omega)) ?_
    have h := hacc e he k hk
    rw [swn_acc, BitVec.add_sub_cancel, show 4 * (c.n / 4) = c.n by omega] at h
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
    · rw [← hcol p hp hn k hk e he]
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [frodo_read256_other]
    · rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [frodo_read256_other, frodo_read256_same, swn_out he, h]
  · exact List.forall_mem_singleton.2 (no_overlap_offset (no_overlap_symm
      (List.rel_of_pairwise_cons hc.written (.tail _ (.head _)))) 5248 _ (by omega))

/-- The round keys go to eight registers, and the indices to the scratch. -/
theorem swn_keys (hc : c.ok) (v : wide_state) (hm : agrees_outside c.ws m0 v.mem)
    (hcopy : c.copied m0 v.mem) (h2 : v.regs 2#4 = c.rk) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_sa_wino_keys) v fun w =>
      c.copied m0 w.mem ∧ swn_indices c w.mem ∧
        ∀ l, l < 4 → asz_keys c m0 8 fun r => zlane (w.zmm r) l := by
  have hk := asz_key hc hm
  refine reaches_imp (reaches_within (ws' := [(c.scratch + 6272#64, 128)])
    (M := fun w => swn_indices c w.mem ∧ ∀ l, l < 4 → asz_keys c m0 8 fun r => zlane (w.zmm r) l)
    (fun evs h => Arm.trace_within_within h (Arm.regions_within_of_mem fun _ h => h)
      (Arm.regions_within_cons 1024 (.tail _ (.head _)) (by rw [BitVec.add_assoc]; rfl)
        (by decide) (Arm.regions_within_nil _)))
    (frodo_reaches (List.forall_mem_singleton.2 (aes_part_apart hc (by omega))) ?_))
    fun w _ h => ⟨asz_copied_kept hc h.2
      (io_part_outside _ (j := 6400) (l := 21504) (by omega) (by omega) (by omega)) (by omega)
      hcopy, h.1⟩
  rw [frodo_state_eta v]
  wide_eval frodo_sa_wino_keys [h2, h14]
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (frodo_inside_part (.head _) (by decide) (by decide)) ?_
      | refine frodo_added_load (inside_offset (.tail _ (.head _)) (by decide)) ?_
  · simp only [swn_indices, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      true_and, Nat.reduceMul, Nat.reduceAdd, load_store]
    decide +kernel
  · simp (disch := decide) only [asz_keys, swn_eight, Nat.reduceSub, and_self, Nat.reduceMul,
      Nat.reduceAdd, file32_read, zlane_wdup (sz := V512) hl, zlane_zx128, id, ← hk]

/-- The sums of products of entries of `s`. -/
theorem swn_sums (hc : c.ok) {o1 o2 : Nat} (v : wide_state) (hcopy : c.copied m0 v.mem)
    (hz : ∀ k, k < 8 → v.zmm (BitVec.ofNat 5 k) = 0#512) (h7 : v.regs 7#4 = 0#64)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.loop o1 o2 (.run frodo_sa_wino_sums)) v fun w =>
      w.mem = v.mem ∧ ∀ e, e < 16 → ∀ k, k < 8 →
        field 16 (w.zmm (BitVec.ofNat 5 k)) (2 * e) = swn_ss c m0 k (c.n / 4) := by
  have hs : 640 ≤ c.n ∧ c.n ≤ 1344 ∧ c.n % 16 = 0 := by have := hc.size; omega
  refine reaches_imp (reaches_loop (n := c.n / 4) (fun t r z m =>
    r 7#4 = BitVec.ofNat 64 (8 * t) ∧ r 9#4 = BitVec.ofNat 64 (2 * c.n) ∧ r 14#4 = c.scratch ∧
    m = v.mem ∧ ∀ e, e < 16 → ∀ k, k < 8 →
      field 16 (z (BitVec.ofNat 5 k)) (2 * e) = swn_ss c m0 k t) (by omega) ?_
    ⟨h7, h9, h14, rfl, fun e _ k hk => by rw [hz k hk, swn_zero]; rfl⟩) fun w _ hw => hw.2.2.2
  intro t y ht ⟨r7, r9, r14, hm, hacc⟩
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [frodo_state_eta y]
  wide_eval frodo_sa_wino_sums [r7, r9, r14, hm, ← BitVec.ofNat_add, true_and]
  refine ⟨?_, ⟨rfl, fun e he => ?_⟩, congrArg some (decide_eq_decide.2 ?_)⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simp only [swn_eight, file32_read]
    repeat' apply And.intro
    all_goals
      exact swn_sums_step hcopy (by decide) ht he (hacc e he _ (by decide)) (by omega) (by omega)
  · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-! ## The variant -/

abbrev swn_parts (o1 o2 o3 o4 : Nat) : aes_parts :=
  ⟨3, 32, aes_shape_sa_wino, frodo_sa_wino_head, frodo_sa_wino_step, frodo_leave_evex,
    .seq (.seq (.run frodo_zmm_copy_start) (.loop o1 o2 (.run frodo_zmm_copy))) <|
      .seq (.run frodo_sa_wino_keys) <| .seq (.run frodo_wino_start) <|
      .seq (.loop o3 o4 (.run frodo_sa_wino_sums)) <| .run frodo_wino_negated,
    .run frodo_sa_wino_end, 21⟩

/-- What goes before the passes. -/
theorem swn_init (hc : c.ok) {o1 o2 o3 o4 : Nat} (v : wide_state) (ht : c.tables m0 v.mem)
    (h6 : v.regs 6#4 = c.s) (h2 : v.regs 2#4 = c.rk)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (swn_parts o1 o2 o3 o4).init v fun w =>
      swn_outer c m0 0 w.zmm w.mem := by
  have hz : ∀ r, r < 8 → ∀ is ∈ [frodo_wino_start, frodo_sa_wino_sums, frodo_wino_negated],
      (prog.run is).keeps_vec (BitVec.ofNat 5 (31 - r)) = true := by decide +kernel
  refine reaches_seq (aes_copy_run hc v ht.outside h6 h9 h14) fun x hx hcopy => ?_
  have x14 := (runs_keeps_gpr hx (r := 14#4) rfl).trans h14
  refine reaches_seq (swn_keys hc x (agrees_outside_trans ht.outside
    (runs_agrees (runs_mono (aes_own_within hc) hx))) hcopy ((runs_keeps_gpr hx rfl).trans h2) x14)
    fun y hy ⟨ycopy, yi, yk⟩ => ?_
  have y14 := (runs_keeps_gpr hy (r := 14#4) (by decide)).trans x14
  have y9 := (runs_keeps_gpr hy (r := 9#4) (by decide)).trans ((runs_keeps_gpr hx rfl).trans h9)
  refine reaches_seq (wino_start_run _ _ _ y) fun a ha ⟨a0, ar, am⟩ => ?_
  rw [← am] at ycopy yi
  have a14 : a.regs 14#4 = c.scratch := ar ▸ y14
  refine reaches_seq (swn_sums hc a ycopy (fun k hk => a0 k (by omega)) (ar ▸ rfl) (ar ▸ y9) a14)
    fun b hb ⟨bm, bs⟩ => ?_
  rw [← bm] at ycopy yi
  refine reaches_imp (wino_negated_run hc b ((runs_keeps_gpr hb rfl).trans a14)
    ((runs_keeps_vec hb rfl).trans (a0 8 (by decide)))) fun w hw ⟨hn, hag⟩ => ?_
  have hno := io_part_outside c.scratch (j := 6272) (l := 21632) (off := 5760) (k := 512)
    (by omega) (by omega) (by omega)
  refine ⟨nofun, ⟨asz_copied_kept hc hag hno (by omega) ycopy,
    swn_indices_kept hag hno (by omega) yi, fun k hk e he => ?_⟩, fun l hl r hr => ?_⟩
  · rw [field_eq_zlane (k := 8) rfl, hn k hk _ (by omega) _ (by omega),
      ← field_eq_zlane (k := 8) rfl, bs e he k hk]
  · rw [← yk l hl r hr]
    exact congrArg (zlane · l) ((runs_keeps_vec hw (hz r hr _ (by simp))).trans
      ((runs_keeps_vec hb (hz r hr frodo_sa_wino_sums (by simp))).trans
        (runs_keeps_vec ha (hz r hr _ (by simp)))))

def swn_form (hc : c.ok) {o1 o2 o3 o4 : Nat} :
    aes_form (swn_parts o1 o2 o3 o4) c m0
      (fun m => aes_sa_product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
        (load_list c.out (16 * c.n) m)) high_zero where
  passes := c.n / 16
  steps := c.n / 4
  pos u := 32 * u
  Outer := swn_outer c m0
  Inner := swn_inner c m0
  numbers := by
    dsimp only
    rcases hc.size with ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩ <;> rw [h] <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by omega,
        rfl, by decide, by decide, fun _ => rfl⟩
  stable rs m m' h hno := by
    have hs : c.n % 16 = 0 := by have := hc.size; omega
    have ho : ∀ u z, swn_outer c m0 u z m → swn_outer c m0 u z m' := fun u z ⟨h1, h2, h3⟩ =>
      ⟨fun p hp hn k hk e he => by
        have := Nat.mul_le_mul_right (2 * c.n) (show k ≤ 7 by omega)
        exact (congrArg (fun x => field 16 (BitVec.ofNat 256 x) e)
          (load_nat_of_agrees_outside_offset h (hno _ (.head _)) _ 32 (by omega))).trans
          (h1 p hp hn k hk e he),
        swn_scratch_kept hc h (hno _ (.tail _ (.head _))) h2, h3⟩
    refine ⟨ho, fun u t z hi => ⟨ho u z hi.1, hi.2⟩, fun hd => ?_⟩
    rwa [load_list_of_agrees_outside h _ _ (hno _ (.head _))]
  spare z m a := by
    have ne : ∀ k, k < 8 → BitVec.ofNat 5 k ≠ 21 := by decide
    have nk : ∀ r, r < 8 → BitVec.ofNat 5 (31 - r) ≠ 21 := by decide
    have ho : ∀ u, swn_outer c m0 u z m → swn_outer c m0 u (upd z 21 a) m := fun u h =>
      ⟨h.1, h.2.1, fun l hl r hr => by
        dsimp only
        rw [upd_ne _ _ _ _ (nk r hr)]
        exact h.2.2 l hl r hr⟩
    refine ⟨ho, fun u t ⟨h, a1, a2, a3⟩ => ⟨ho u h, a1, a2, fun e he k hk => ?_⟩⟩
    dsimp only
    rw [upd_ne _ _ _ _ (ne k hk)]
    exact a3 e he k hk
  shape := by
    have := hc.size
    rw [show 32 * (c.n / 16) = 2 * c.n by omega]
    exact sa_wino_shaped hc (by omega)
  init v ht _ h6 h2 h9 h14 := reaches_imp (swn_init hc v ht h6 h2 h9 h14) fun _ hw h =>
    ⟨h, runs_keeps_gpr hw rfl, (runs_keeps_gpr hw rfl).trans h14⟩
  head u v hu ht ho h8 _ h14 := frodo_reaches (aes_own_apart hc) (swn_head hc u v hu ht ho h8 h14)
  step u t v hu ht hm hi h7 h14 :=
    frodo_reaches (aes_own_apart hc) (swn_step_run hc u t v hu ht hm hi h7 h14)
  fin u v hu _ hi h8 h7 _ h1 h14 := swn_fin hc u v hu hi h8 h7 h1 h14
  done z m h := is_sa_of (ofInt_aes_entry _) fun k j hk hj => by
    have hs : c.n % 16 = 0 := by have := hc.size; omega
    have hkn := Nat.mul_le_mul_right c.n (show k ≤ 7 by omega)
    have e := h.1 (j / 16) (by omega) (by omega) k hk (j % 16) (by omega)
    rw [field16_read256 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod,
      Nat.mul_left_comm k] at e
    rw [show place false c.n k j = k * c.n + j from rfl, w16_load_list _ _ (by omega),
      show 2 * (k * c.n + j) = 32 * (j / 16) + 2 * (k * c.n) + 2 * (j % 16) by omega, e, swn_dot]
  leave v := reaches_imp (leave_evex_run _ _ _ v) fun _ _ h => ⟨h.1, h.2.1⟩

theorem swn_statements :
    aes_correct frodo_aes_sa_wino_mc aes_sa_product high_zero ∧ aes_safe frodo_aes_sa_wino_mc :=
  aes_statements (f := swn_parts _ _ _ _) frodo_aes_sa_wino_mc_bridge frodo_aes_sa_wino_ok
    fun _ _ hc => ⟨swn_form hc⟩

theorem FRODO_AES_SA_WINO_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_sa_wino_mc aes_sa_product high_zero := swn_statements.1

theorem FRODO_AES_SA_WINO_SUBROUTINE_SAFE : aes_safe frodo_aes_sa_wino_mc := swn_statements.2

end FrodoAsm.X86
