import Proof.Frodo.Sums
import Proof.X86.Routines.FrodoAes
import Proof.X86.Routines.FrodoAesAsWinoLaid
import Proof.X86.Routines.FrodoAesShape
import Proof.X86.Routines.FrodoWino

/-!
# `frodo_aes_as_wino`

A pass computes eight rows of `A S`. A step takes eight columns: the words `a` and `a'` of `A` four
columns apart and the words `s` and `s'` of `S` there give `(s + a') (s' + a)`, which is
`a s + a' s'` with `a' a` and `s' s` added. The sums start from the negated sum of the `s' s`, and
register 8 has the sum of the `a' a`. The blocks of the next three steps are in three stages of two
rounds each.
-/

namespace FrodoAsm.X86

open Frodo

/-! ## Words of lanes -/

/-- A word as a half of a field of 32 bits. -/
theorem asw_half (x : BitVec 128) (e : Nat) :
    field 16 x e = field 16 (field 32 x (e / 2)) (e % 2) := by
  rw [field_field (k := 2) rfl x _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

/-- A word as a quarter of a field of 64 bits. -/
theorem asw_quarter (x : BitVec 128) (g : Nat) {c : Nat} (hc : c < 4) :
    field 16 x (4 * g + c) = field 16 (field 64 x g) c := (field_field (k := 4) rfl x g hc).symm

/-- The low half of a sum of products. -/
theorem asw_dpw {g p : Nat} (hg : g < 2) (hp : p < 2) (x y z : BitVec 128) :
    field 16 (pdpwssd x y z) (4 * g + 2 * p) = field 16 x (4 * g + 2 * p) +
      (field 16 y (4 * g + 2 * p) * field 16 z (4 * g + 2 * p) +
        field 16 y (4 * g + (2 * p + 1)) * field 16 z (4 * g + (2 * p + 1))) := by
  have a : (4 * g + 2 * p) / 2 = 2 * g + p ∧ (4 * g + 2 * p) % 2 = 0 ∧
    (4 * g + (2 * p + 1)) / 2 = 2 * g + p ∧ (4 * g + (2 * p + 1)) % 2 = 1 := by omega
  simp only [asw_half _ (4 * g + _), a, field_pdpwssd (show 2 * g + p < 4 by omega), field_add32,
    field_madd32]

/-- The transposition at the end of a pass: word `k` is the sum of two words of `y k`. -/
theorem asw_fold (y : Nat → BitVec 128) {g k : Nat} (hg : g < 2) (hk : k < 8) :
    field 16 (punpckqdq 0
      (paddw (punpckdq 64 (punpckwd (64 * g) (y 0) (y 1)) (punpckwd (64 * g) (y 2) (y 3)))
        (punpckdq 0 (punpckwd (64 * g) (y 0) (y 1)) (punpckwd (64 * g) (y 2) (y 3))))
      (paddw (punpckdq 64 (punpckwd (64 * g) (y 4) (y 5)) (punpckwd (64 * g) (y 6) (y 7)))
        (punpckdq 0 (punpckwd (64 * g) (y 4) (y 5)) (punpckwd (64 * g) (y 6) (y 7))))) k =
      field 16 (y k) (4 * g + 2 * 1) + field 16 (y k) (4 * g + 2 * 0) := by
  have q : ∀ a b, ∀ e, e < 8 →
      field 16 (punpckqdq 0 a b) e = field 16 (if e / 4 = 0 then a else b) (e % 4) := by
    intro a b e he
    have hc := Nat.mod_lt e (show 0 < 4 by decide)
    rw [← Nat.div_add_mod e 4, asw_quarter _ _ hc, field_punpcklqdq (by omega), Nat.div_add_mod]
    split <;> exact (asw_quarter _ 0 hc).symm.trans (congrArg _ (Nat.zero_add _))
  have d : ∀ a b, ∀ e, e < 4 →
      field 16 (punpckdq 0 a b) e = field 16 (if e / 2 = 0 then a else b) (e % 2) ∧
      field 16 (punpckdq 64 a b) e = field 16 (if e / 2 = 0 then a else b) (4 + e % 2) := by
    intro a b
    simp (disch := decide) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
      implies_true, asw_half, field_punpckldq, field_punpckhdq, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceEqDiff, ite_true, ite_false, and_self]
  revert k
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals simp (disch := decide) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
    implies_true, q, field_paddw, fun a b e h => (d a b e h).1, fun a b e h => (d a b e h).2,
    field_punpcklwd, field_punpckhwd, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceMod, Nat.reduceEqDiff, ite_true, ite_false, and_self]

/-- Lane `l` of the register is `f l`. -/
def asw_lanes (x : BitVec 512) (f : Nat → BitVec 128) : Prop := ∀ l, l < 4 → zlane x l = f l

/-- A function of the lanes of two registers. -/
theorem asw_lanes.map {x y : BitVec 512} {f g : Nat → BitVec 128} (hx : asw_lanes x f)
    (hy : asw_lanes y g) (op : BitVec 128 → BitVec 128 → BitVec 128) :
    asw_lanes (wmap2 V512 op x y) fun l => op (f l) (g l) := fun l hl => by
  rw [zlane_wmap2 (sz := V512) hl, hx l hl, hy l hl]

/-- A block in each lane. -/
theorem asw_lanes_dup {x y : BitVec 128} (h : x = y) :
    asw_lanes (wdup V512 id (zero_ext x)) fun _ => y := fun l hl => by
  rw [zlane_wdup (sz := V512) hl, zlane_zx128, id, h]

/-! ## The values -/

section
variable (c : aes_call) (m0 : Memory)

/-- An entry of `A`. -/
def asw_A (r j : Nat) : BitVec 16 := aes_entry16 (load_list c.rk 176 m0) r j

/-- An entry of `S`. -/
def asw_S (k j : Nat) : BitVec 16 := w16 (load_list c.s (16 * c.n) m0) (k * c.n + j)

/-- The products of words of `S` that step `t` adds to a field. -/
def asw_ss (k p t : Nat) : BitVec 16 :=
  asw_S c m0 k (8 * t + 4 + 2 * p) * asw_S c m0 k (8 * t + 2 * p) +
    asw_S c m0 k (8 * t + 4 + (2 * p + 1)) * asw_S c m0 k (8 * t + (2 * p + 1))

/-- The four terms of an entry of `A S` that step `t` adds to a field. -/
def asw_as (r k p t : Nat) : BitVec 16 :=
  asw_A c m0 r (8 * t + 2 * p) * asw_S c m0 k (8 * t + 2 * p) +
    asw_A c m0 r (8 * t + (2 * p + 1)) * asw_S c m0 k (8 * t + (2 * p + 1)) +
    asw_A c m0 r (8 * t + 4 + 2 * p) * asw_S c m0 k (8 * t + 4 + 2 * p) +
    asw_A c m0 r (8 * t + 4 + (2 * p + 1)) * asw_S c m0 k (8 * t + 4 + (2 * p + 1))

/-- The low halves of the fields of `x` are `f` of the parity of the field. -/
def asw_sum (x : BitVec 512) (f : Nat → BitVec 16) : Prop :=
  ∀ l, l < 4 → ∀ g, g < 2 → ∀ p, p < 2 → field 16 (zlane x l) (4 * g + 2 * p) = f p

/-- The sum `x` of column `k` and the sum `y` of register 8 before step `t` of pass `u`. -/
def asw_acc (u t k : Nat) (x y : BitVec 512) : Prop :=
  ∀ l, l < 4 → ∀ g, g < 2 → ∀ p, p < 2 →
    field 16 (zlane x l) (4 * g + 2 * p) - field 16 (zlane y l) (4 * g + 2 * p) =
      bsum t (asw_as c m0 (8 * u + 4 * g + l) k p) + bsum t (asw_ss c m0 k p) -
        bsum (c.n / 8) (asw_ss c m0 k p)

/-- The block of row `i` and step `t` after `s` stages. -/
def asw_stage (i t : Nat) : Nat → BitVec 128
  | 0 => pxor (aes_G (c.key m0) (8 * t)) (aes_F (c.key m0) i)
  | s + 1 => aesenc (aesenc (asw_stage i t s) (c.key m0 (2 * s + 3))) (c.key m0 (2 * s + 4))

/-- The two registers of a stage. -/
def asw_held (u t s : Nat) (x y : BitVec 512) : Prop :=
  8 * t < c.n → (asw_lanes x fun l => asw_stage c m0 (8 * u + l) t s) ∧
    asw_lanes y fun l => asw_stage c m0 (8 * u + 4 + l) t s

/-- The entries of step `t`. -/
def asw_words (u t : Nat) (x y : BitVec 512) : Prop :=
  8 * t < c.n → ∀ l, l < 4 → ∀ g, g < 2 → ∀ e, e < 4 →
    field 16 (zlane x l) (4 * g + e) = asw_A c m0 (8 * u + 4 * g + l) (8 * t + e) ∧
    field 16 (zlane y l) (4 * g + e) = asw_A c m0 (8 * u + 4 * g + l) (8 * t + 4 + e)

/-- Round key `r` in each lane. -/
abbrev asw_key (x : BitVec 512) (r : Nat) : Prop := asw_lanes x fun _ => c.key m0 r

def asw_keys (z : BitVec 5 → BitVec 512) : Prop :=
  asw_key c m0 (z 31#5) 3 ∧ asw_key c m0 (z 30#5) 4 ∧ asw_key c m0 (z 29#5) 5 ∧
    asw_key c m0 (z 28#5) 6 ∧ asw_key c m0 (z 27#5) 7 ∧ asw_key c m0 (z 26#5) 8 ∧
    asw_key c m0 (z 25#5) 9 ∧ asw_key c m0 (z 24#5) 10

/-- The copy of `S` and the negated sums. -/
def asw_scratch (m : Memory) : Prop :=
  c.copied m0 m ∧ ∀ k, k < 8 →
    asw_sum (load512 (c.scratch + BitVec.ofNat 64 (5760 + 64 * k)) m) fun p =>
      -bsum (c.n / 8) (asw_ss c m0 k p)

/-- The first `i` rows of the product. -/
def asw_rows (i : Nat) (m : Memory) : Prop :=
  ∀ r k, r < i → k < 8 → load16 (c.out + BitVec.ofNat 64 (2 * (8 * r + k))) m =
    bsum c.n fun j => asw_A c m0 r j * asw_S c m0 k j

/-- What holds before pass `u`. -/
def asw_outer (u : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
  (8 * u ≤ c.n ∧ asw_scratch c m0 m ∧ asw_rows c m0 (8 * u) m) ∧ asw_keys c m0 z

/-- What holds of the registers before step `t` of pass `u`. -/
def asw_inner (u t : Nat) (z : BitVec 5 → BitVec 512) : Prop :=
  (asw_lanes (z 19#5) fun l => aes_F (c.key m0) (8 * u + l)) ∧
    (asw_lanes (z 20#5) fun l => aes_F (c.key m0) (8 * u + 4 + l)) ∧
    asw_held c m0 u (t + 3) 1 (z 11#5) (z 12#5) ∧ asw_held c m0 u (t + 2) 2 (z 13#5) (z 14#5) ∧
    asw_held c m0 u (t + 1) 3 (z 15#5) (z 16#5) ∧ asw_words c m0 u t (z 9#5) (z 10#5) ∧
    ∀ k, k < 8 → asw_acc c m0 u t k (z (BitVec.ofNat 5 k)) (z 8#5)

end

/-! ## The registers -/

section
variable {c : aes_call} {m0 m : Memory} {u t : Nat} {x y a b : BitVec 512}

/-- The blocks of a step enter the first stage. -/
theorem asw_held_zero (hT : c.tables m0 m)
    (hx : asw_lanes x fun l => aes_F (c.key m0) (8 * u + l))
    (hy : asw_lanes y fun l => aes_F (c.key m0) (8 * u + 4 + l)) {i : Nat}
    (hi : i = 27904 + 16 * t) :
    asw_held c m0 u t 0
      (wmap2 V512 pxor (wdup V512 id
        (zero_ext (load128 (c.scratch + BitVec.ofNat 64 i) m))) x)
      (wmap2 V512 pxor (wdup V512 id
        (zero_ext (load128 (c.scratch + BitVec.ofNat 64 i) m))) y) := fun ht =>
  have h := asw_lanes_dup (hi ▸ hT.G t ht)
  ⟨h.map hx _, h.map hy _⟩

theorem asw_held.next {s : Nat} (h : asw_held c m0 u t s x y) (ha : asw_key c m0 a (2 * s + 3))
    (hb : asw_key c m0 b (2 * s + 4)) :
    asw_held c m0 u t (s + 1) (wmap2 V512 aesenc (wmap2 V512 aesenc x a) b)
      (wmap2 V512 aesenc (wmap2 V512 aesenc y a) b) := fun ht =>
  ⟨((h ht).1.map ha _).map hb _, ((h ht).2.map ha _).map hb _⟩

/-- The last two rounds, and the halves of the blocks. -/
theorem asw_held.last (hc : c.ok) (hu : 8 * u ≤ c.n) (h : asw_held c m0 u t 3 x y)
    (ha : asw_key c m0 a 9) (hb : asw_key c m0 b 10) :
    asw_words c m0 u t
      (wmap2 V512 (punpckqdq 0) (wmap2 V512 aesenclast (wmap2 V512 aesenc x a) b)
        (wmap2 V512 aesenclast (wmap2 V512 aesenc y a) b))
      (wmap2 V512 (punpckqdq 64) (wmap2 V512 aesenclast (wmap2 V512 aesenc x a) b)
        (wmap2 V512 aesenclast (wmap2 V512 aesenc y a) b)) := by
  intro ht l hl g hg e he
  have hn := hc.size
  have blk : ∀ i, i < 65536 → ∀ j, j < 8 → field 16 (aesenclast
      (aesenc (asw_stage c m0 i t 3) (c.key m0 9)) (c.key m0 10)) j = asw_A c m0 i (8 * t + j) := by
    intro i hi j hj
    rw [asw_A, aes_entry16_block _ _ _ hj, ← aes_tail_F_G _ (fun _ _ => rfl) hi (by omega),
      aes_tail_aesenc, BitVec.xor_comm]
    rfl
  have hx := ((h ht).1.map ha aesenc).map hb aesenclast
  have hy := ((h ht).2.map ha aesenc).map hb aesenclast
  rw [hx.map hy _ l hl, hx.map hy _ l hl, asw_quarter _ _ he, asw_quarter _ _ he,
    field_punpcklqdq hg, field_punpckhqdq hg]
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals
    simp only [Nat.reduceEqDiff, ite_true, ite_false, ← asw_quarter _ _ he]
    rw [blk _ (by omega) _ (by omega), blk _ (by omega) _ (by omega)]
    exact ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩

/-- Four words of the copy in each half of each lane. -/
theorem asw_dup (h : c.copied m0 m) {k j i l g e : Nat} (hk : k < 8) (hj : j + 4 ≤ c.n)
    (hi : i = 6400 + 2688 * k + 2 * j) (hl : l < 4) (hg : g < 2) (he : e < 4) :
    field 16 (zlane (wdup V512 (pdup 64)
      (replicate_to (load64 (c.scratch + BitVec.ofNat 64 i) m))) l) (4 * g + e) =
      asw_S c m0 k (j + e) := by
  rw [zlane_wdup (sz := V512) hl, asw_quarter _ _ he, field_pdup (by omega),
    zlane_duplicate _ rfl (by decide), field_duplicate_self _ (by decide), asw_S,
    ← h k (j + e) hk (by omega)]
  refine (field_load_nat_for (k := 2) (n := 64) _ m (by omega)).trans ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hi, Nat.add_assoc, ← Nat.mul_add]
  rfl

/-- A step of the sum of products of words of `S`. -/
theorem asw_sum.step {k i j : Nat} (hx : asw_sum x fun p => bsum t (asw_ss c m0 k p))
    (h : c.copied m0 m) (ht : 8 * t + 8 ≤ c.n)
    (hi : k < 8 ∧ i = 6400 + 2688 * k + 2 * (8 * t + 4) ∧ j = 6400 + 2688 * k + 2 * (8 * t)) :
    asw_sum (wmap3 V512 pdpwssd x
      (wdup V512 (pdup 64)
        (replicate_to (load64 (c.scratch + BitVec.ofNat 64 i) m)))
      (wdup V512 (pdup 64)
        (replicate_to (load64 (c.scratch + BitVec.ofNat 64 j) m))))
      fun p => bsum (t + 1) (asw_ss c m0 k p) := by
  intro l hl g hg p hp
  have e1 := fun e => asw_dup (e := e) h hi.1 (by omega) hi.2.1 hl hg
  have e2 := fun e => asw_dup (e := e) h hi.1 (by omega) hi.2.2 hl hg
  rw [zlane_wmap3 (sz := V512) hl, asw_dpw hg hp, hx l hl g hg p hp, e1 _ (by omega),
    e1 _ (by omega), e2 _ (by omega), e2 _ (by omega)]
  rfl

/-- The sums at the start of a pass. -/
theorem asw_acc_zero {k : Nat} (hx : asw_sum x fun p => -bsum (c.n / 8) (asw_ss c m0 k p)) :
    asw_acc c m0 u 0 k x 0#512 := by
  intro l hl g hg p hp
  rw [hx l hl g hg p hp]
  simp [zlane, field, bits_at, bsum]

/-- A step of the sums. -/
theorem asw_acc.step {k i j : Nat} (hx : asw_acc c m0 u t k x y) (hw : asw_words c m0 u t a b)
    (h : c.copied m0 m) (ht : 8 * t + 8 ≤ c.n)
    (hi : k < 8 ∧ i = 6400 + 2688 * k + 2 * (8 * t + 4) ∧ j = 6400 + 2688 * k + 2 * (8 * t)) :
    asw_acc c m0 u (t + 1) k (wmap3 V512 pdpwssd x
      (wmap2 V512 paddw (wdup V512 (pdup 64)
        (replicate_to (load64 (c.scratch + BitVec.ofNat 64 j) m))) b)
      (wmap2 V512 paddw (wdup V512 (pdup 64)
        (replicate_to (load64 (c.scratch + BitVec.ofNat 64 i) m))) a))
      (wmap3 V512 pdpwssd y b a) := by
  intro l hl g hg p hp
  have e1 := fun e => asw_dup (e := e) h hi.1 (by omega) hi.2.1 hl hg
  have e2 := fun e => asw_dup (e := e) h hi.1 (by omega) hi.2.2 hl hg
  have e3 := hw (by omega) l hl g hg
  have e4 := hx l hl g hg p hp
  simp (disch := omega) only [zlane_wmap3 (sz := V512) hl, zlane_wmap2 (sz := V512) hl,
    asw_dpw hg hp, field_paddw, e1, e2, fun e he => (e3 e he).1, fun e he => (e3 e he).2, bsum,
    asw_as, asw_ss]
  grind

/-- A store of four rows. -/
theorem asw_rows.store {r i : Nat} (h : asw_rows c m0 r m) (hi : i = 16 * r ∧ r ≤ 1344)
    (hx : ∀ l, l < 4 → ∀ k, k < 8 →
      field 16 (zlane x l) k = bsum c.n fun j => asw_A c m0 (r + l) j * asw_S c m0 k j) :
    asw_rows c m0 (r + 4) (store512 (c.out + BitVec.ofNat 64 i) x m) := by
  intro q k hq hk
  by_cases hr : q < r
  · exact (load_write_outside (n := 16) c.out m (by omega) (by omega) (by omega)).trans
      (h q k hr hk)
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hr)
    rw [← hx l (by omega) k hk, field_zlane (k := 8) rfl _ _ hk,
      ← read16_write512 (by omega) (c.out + BitVec.ofNat 64 i) x m, BitVec.add_assoc,
      ← BitVec.ofNat_add, show i + 2 * (8 * l + k) = 2 * (8 * (r + l) + k) by omega]

/-- After the last step, two fields of a sum less those of register 8 add to an entry. -/
theorem asw_acc.entry {k l g : Nat} (hc : c.ok) (h : asw_acc c m0 u (c.n / 8) k x y) (hl : l < 4)
    (hg : g < 2) :
    field 16 (psubw (zlane x l) (zlane y l)) (4 * g + 2 * 1) +
        field 16 (psubw (zlane x l) (zlane y l)) (4 * g + 2 * 0) =
      bsum c.n fun j => asw_A c m0 (8 * u + 4 * g + l) j * asw_S c m0 k j := by
  have hn : c.n = 8 * (c.n / 8) := by have := hc.size; omega
  rw [field_psubw (by omega), field_psubw (by omega), h l hl g hg 1 (by decide),
    h l hl g hg 0 (by decide), BitVec.add_sub_cancel, BitVec.add_sub_cancel, ← bsum_add_distrib,
    congrArg (bsum · _) hn, bsum_blocks']
  refine bsum_congr fun t _ => ?_
  simp only [bsum_eight, asw_as, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero]
  ac_rfl

end

/-! ## The parts -/

/-- A statement of the numbers below 8. -/
theorem asw_all8 {P : Nat → Prop} :
    (∀ k, k < 8 → P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
    and_assoc]

def asw_parts : aes_parts where
  log := 4
  advance := 128
  shape := frodo_as_wino_shape
  head := frodo_as_wino_head
  step := frodo_as_wino_step
  leave := frodo_leave_evex
  init := .seq (.seq (.run frodo_zmm_copy_start) <| .loop 715 868 <| .run frodo_zmm_copy) <|
    .seq (.run frodo_as_wino_keys) <| .seq (.run frodo_wino_start) <|
    .seq (.loop 963 1200 <| .run frodo_as_wino_sums) <| .run frodo_wino_negated
  fin := .run frodo_as_wino_end
  via := 21

section
variable {c : aes_call} {m0 : Memory} (hc : c.ok)
include hc

/-- Stores outside the scratch of the variant keep what it holds. -/
theorem asw_scratch.kept {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : asw_scratch c m0 m) (hm : agrees_outside rs m m')
    (hno : ∀ q ∈ rs, no_overlap (c.scratch + 5248#64, 22656) q) : asw_scratch c m0 m' := by
  refine ⟨wino_copied_kept hc hm hno (by decide) h.1, fun k hk => ?_⟩
  have e : load 512 64 _ m' = load 512 64 _ m := congrArg (BitVec.ofNat 512)
    (wino_read_kept (i := 5760 + 64 * k) hm hno (by omega) (by omega))
  exact (congrArg (asw_sum · _) e).mpr (h.2 k hk)

/-- The loop of the sums of products of words of `S`. -/
theorem asw_sums_run {o1 o2 : Nat} (v : wide_state) (h : c.copied m0 v.mem)
    (hz : ∀ k, k < 9 → v.zmm (BitVec.ofNat 5 k) = 0#512) (h7 : v.regs 7#4 = 0#64)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.loop o1 o2 (.run frodo_as_wino_sums)) v fun w =>
      w.mem = v.mem ∧ ∀ k, k < 8 →
        asw_sum (w.zmm (BitVec.ofNat 5 k)) fun p => bsum (c.n / 8) (asw_ss c m0 k p) := by
  have hn := hc.size
  have hs : (c.scratch, 30976 + 16 * c.n) ∈ c.rr := by simp [aes_call.rr]
  refine reaches_imp (reaches_loop (n := c.n / 8) (fun t r z m =>
    (r 7#4 = BitVec.ofNat 64 (16 * t) ∧ r 9#4 = BitVec.ofNat 64 (2 * c.n) ∧ r 14#4 = c.scratch) ∧
      m = v.mem ∧ ∀ k, k < 8 →
        asw_sum (z (BitVec.ofNat 5 k)) fun p => bsum t (asw_ss c m0 k p)) (by omega) ?_
    ⟨⟨h7, h9, h14⟩, rfl, fun k hk l _ g _ p _ => ?_⟩) fun _ _ hw => hw.2
  · intro t x ht ⟨⟨r7, r9, r14⟩, hm, ha⟩
    refine frodo_reaches (aes_own_apart hc) ?_
    rw [frodo_state_eta x]
    simp only [asw_all8]
    wide_eval frodo_as_wino_sums [r7, r9, r14, hm, ← BitVec.ofNat_add, true_and, and_true]
    refine ⟨?_, ⟨congrArg _ (by omega), ?_⟩, ?_⟩
    · repeat refine frodo_added_load (inside_offset hs (by omega)) ?_
      exact frodo_added_nil
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact (ha _ (by decide)).step h (by omega) (by omega)
    · rw [aes_word_eq (by omega) (by omega)]
      exact congrArg some (decide_eq_decide.2 (by omega))
  · rw [hz k (by omega)]
    simp [zlane, field, bits_at, bsum]

/-- The round keys are loaded. -/
theorem asw_keys_run (v : wide_state) (hm : agrees_outside c.ws m0 v.mem)
    (h2 : v.regs 2#4 = c.rk) :
    reaches c.site c.rr c.own (.run frodo_as_wino_keys) v fun w =>
      asw_keys c m0 w.zmm ∧ w.regs = v.regs ∧ w.mem = v.mem := by
  have key : ∀ r i, r ≤ 10 ∧ i = 16 * r → asw_key c m0 (wdup V512 id
      (zero_ext (load128 (c.rk + BitVec.ofNat 64 i) v.mem))) r := by
    rintro r _ ⟨hr, rfl⟩
    exact asw_lanes_dup ((load128_of_agrees_outside_offset hm (fun q hq => (hc.kept q hq).2)
      _ (by omega)).trans (rkey_read _ _ hr).symm)
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [frodo_state_eta v]
  unfold asw_keys
  wide_eval frodo_as_wino_keys [h2, and_true]
  refine ⟨?_, ?_⟩
  · repeat refine frodo_added_load (inside_offset (.tail _ (.head _)) (by decide)) ?_
    exact frodo_added_nil
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact key _ _ (by decide)

/-- The part before the passes. -/
theorem asw_init_run (v : wide_state) (hT : c.tables m0 v.mem) (h6 : v.regs 6#4 = c.s)
    (h2 : v.regs 2#4 = c.rk) (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n))
    (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own asw_parts.init v fun w => asw_outer c m0 0 w.zmm w.mem := by
  refine reaches_seq (aes_copy_run hc v hT.outside h6 h9 h14) fun x1 r1 c1 => ?_
  refine reaches_seq (asw_keys_run hc x1 (wino_tables_kept hc hT (runs_agrees r1)).outside
    ((runs_keeps_gpr r1 (by decide +kernel)).trans h2)) fun x2 _ ⟨k2, g2, m2⟩ => ?_
  have a9 := (congrFun g2 _).trans ((runs_keeps_gpr r1 (by decide +kernel)).trans h9)
  have a14 := (congrFun g2 _).trans ((runs_keeps_gpr r1 (by decide +kernel)).trans h14)
  refine reaches_imp (M := fun w => asw_scratch c m0 w.mem) ?_ fun w r hw =>
    ⟨⟨Nat.zero_le _, hw, nofun⟩, ?_⟩
  · refine reaches_seq (wino_start_run _ _ _ x2) fun x3 _ ⟨z3, g3, m3⟩ => ?_
    have c3 : c.copied m0 x3.mem := by rwa [m3, m2]
    refine reaches_seq (asw_sums_run hc x3 c3 z3 (by rw [g3]; rfl) (by rw [g3]; exact a9)
      (by rw [g3]; exact a14)) fun x4 r4 ⟨m4, s4⟩ => ?_
    refine reaches_imp (wino_negated_run hc x4 ((runs_keeps_gpr r4 (by decide +kernel)).trans
      (by rw [g3]; exact a14)) ((runs_keeps_vec r4 (by decide +kernel)).trans (z3 8 (by decide))))
      fun w _ ⟨hw, ha⟩ => ⟨wino_copied_kept hc ha (off := 6400) (len := 21504)
        (List.forall_mem_singleton.2 (no_overlap_symm
          (no_overlap_of_offsets_le (by decide) (by decide)))) (by decide) (m4 ▸ c3),
        fun k hk l hl g hg p hp => ?_⟩
    rw [hw k hk l hl _ (by omega), s4 k hk l hl g hg p hp]
  · have e : ∀ i : BitVec 5, 24 ≤ i.toNat → w.zmm i = x2.zmm i := fun i hi =>
      runs_keeps_vec r (by revert i; decide +kernel)
    unfold asw_keys
    simp (disch := decide) only [e]
    exact k2

set_option maxRecDepth 8000 in
theorem asw_head_run {u : Nat} (v : wide_state) (hu : u < c.n / 8) (hT : c.tables m0 v.mem)
    (h : asw_outer c m0 u v.zmm v.mem) (h8 : v.regs 8#4 = BitVec.ofNat 64 (128 * u))
    (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_as_wino_head) v fun w =>
      (asw_outer c m0 u w.zmm w.mem ∧ asw_inner c m0 u 0 w.zmm) ∧ w.regs = v.regs := by
  have hs : (c.scratch, 30976 + 16 * c.n) ∈ c.rr := by simp [aes_call.rr]
  have hF : ∀ i j, i = 30720 + 16 * j ∧ j + 4 ≤ c.n →
      asw_lanes (load512 (c.scratch + BitVec.ofNat 64 i) v.mem) fun l =>
        aes_F (c.key m0) (j + l) := by
    rintro _ j ⟨rfl, hj⟩ l hl
    rw [zlane_read512 hl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_add,
      hT.F _ (by omega)]
  have f0 := hF (128 * u + 30720) (8 * u) (by omega)
  have f1 := hF (128 * u + 30784) (8 * u + 4) (by omega)
  have g := fun t i => (asw_held_zero (t := t) (i := i) hT f0 f1 · |>.next h.2.1 h.2.2.1)
  obtain ⟨hm, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [frodo_state_eta v]
  simp only [asw_outer, asw_keys, asw_inner, asw_all8]
  wide_eval frodo_as_wino_head [h8, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨hm, k3, k4, k5, k6, k7, k8, k9, k10⟩, f0, f1, g _ _ rfl, (g _ _ rfl).next k5 k6,
    ((g _ _ rfl).next k5 k6).next k7 k8,
    (((g _ _ rfl).next k5 k6).next k7 k8).last hc hm.1 k9 k10, ?_⟩
  · repeat refine frodo_added_load (inside_offset hs (by omega)) ?_
    exact frodo_added_nil
  · have hz := fun k hk => asw_acc_zero (u := u) (hm.2.1.2 k hk)
    simpa only [asw_all8, Nat.reduceMul, Nat.reduceAdd] using hz

set_option maxRecDepth 8000 in
theorem asw_step_run {u t : Nat} (v : wide_state) (ht : t < c.n / 8) (hT : c.tables m0 v.mem)
    (h : asw_outer c m0 u v.zmm v.mem ∧ asw_inner c m0 u t v.zmm)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 16)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_as_wino_step) v fun w =>
      (asw_outer c m0 u w.zmm w.mem ∧ asw_inner c m0 u (t + 1) w.zmm) ∧ w.regs = v.regs := by
  have hs : (c.scratch, 30976 + 16 * c.n) ∈ c.rr := by simp [aes_call.rr]
  have hn := hc.size
  obtain ⟨⟨hm, k3, k4, k5, k6, k7, k8, k9, k10⟩, f0, f1, s1, s2, s3, hw, ha⟩ := h
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [frodo_state_eta v]
  simp only [asw_outer, asw_keys, asw_inner, asw_all8]
  wide_eval frodo_as_wino_step [h7, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨hm, k3, k4, k5, k6, k7, k8, k9, k10⟩, f0, f1,
    (asw_held_zero hT f0 f1 (by omega)).next k3 k4, s1.next k5 k6, s2.next k7 k8,
    s3.last hc hm.1 k9 k10, ?_⟩
  · repeat refine frodo_added_load (inside_offset hs (by omega)) ?_
    exact frodo_added_nil
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (ha _ (by decide)).step hw hm.2.1.1 (by omega) (by omega)

set_option maxRecDepth 8000 in
theorem asw_end_run {u : Nat} (v : wide_state) (hu : u < c.n / 8)
    (h : asw_outer c m0 u v.zmm v.mem ∧ asw_inner c m0 u (c.n / 8) v.zmm)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (128 * u)) (h7 : v.regs 7#4 = c.out) :
    reaches c.site c.rr c.own (.run frodo_as_wino_end) v fun w =>
      asw_outer c m0 (u + 1) w.zmm w.mem := by
  have hn := hc.size
  obtain ⟨⟨hm, hk⟩, -, -, -, -, -, -, ha⟩ := h
  refine reaches_imp (reaches_within (ws' := [(c.out, 16 * c.n)])
    (M := fun w => asw_rows c m0 (8 * u + 4 + 4) w.mem ∧ asw_keys c m0 w.zmm)
    (fun evs h => Arm.trace_within_within h (Arm.regions_within_of_mem fun _ h => h)
      (Arm.regions_within_of_mem (List.forall_mem_singleton.2 (.head _))))
    (frodo_reaches (List.forall_mem_singleton.2 (aes_own_apart hc _ (.head _))) ?_))
    fun w _ ⟨hw, hag⟩ => ⟨⟨by omega, hm.2.1.kept hc hag (List.forall_mem_singleton.2
      (no_overlap_offset (aes_scratch_apart hc _ (by simp)) 5248 _ (by omega))), hw.1⟩, hw.2⟩
  have y := fun g hg l hl k hk => (asw_fold (g := g) (k := k)
    (fun k => psubw (zlane (v.zmm (BitVec.ofNat 5 k)) l) (zlane (v.zmm 8#5) l)) hg hk).trans
      ((ha k hk).entry hc hl hg)
  rw [frodo_state_eta v]
  unfold asw_keys
  wide_eval frodo_as_wino_end [h7, h8, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, (hm.2.2.store (by omega) fun l hl k hk => ?_).store (by omega) fun l hl k hk => ?_,
    hk⟩
  · repeat refine frodo_added_store (inside_offset (.head _) (by omega)) ?_
    exact frodo_added_nil
  · simp only [zlane_wmap2 (sz := V512) hl]
    exact y 0 (by decide) l hl k hk
  · simp only [zlane_wmap2 (sz := V512) hl]
    exact y 1 (by decide) l hl k hk

def asw_form : aes_form asw_parts c m0 (fun m => aes_as_product c.n (load_list c.rk 176 m0)
    (load_list c.s (16 * c.n) m0) (load_list c.out (16 * c.n) m)) high_zero where
  passes := c.n / 8
  steps := c.n / 8
  pos u := 128 * u
  Outer := asw_outer c m0
  Inner u t z m := asw_outer c m0 u z m ∧ asw_inner c m0 u t z
  numbers := by
    have hn := hc.size
    refine ⟨by decide, by decide, show _ * 16 = _ by omega, by omega, by omega, by decide,
      by decide, ?_, rfl, by decide, by decide, fun u => Nat.mul_succ 128 (u + 1)⟩
    rcases hn with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  stable rs m m' hm hno := by
    have ho := hno _ (.head _)
    have outer : ∀ u z, asw_outer c m0 u z m → asw_outer c m0 u z m' := fun u z h =>
      ⟨⟨h.1.1, h.1.2.1.kept hc hm (hno _ (.tail _ (.head _))), fun r k hr hk =>
        (congrArg (BitVec.ofNat 16) (load_nat_of_agrees_outside_offset hm ho _ 2
          (by have := h.1.1; omega))).trans (h.1.2.2 r k hr hk)⟩, h.2⟩
    exact ⟨outer, fun u _ z h => ⟨outer u z h.1, h.2⟩,
      fun h => (load_list_of_agrees_outside hm _ _ ho).symm ▸ h⟩
  spare z m a := by
    have ne : ∀ k, k < 8 → BitVec.ofNat 5 k ≠ 21 := by decide
    refine ⟨fun _ => id, fun u t ⟨h, a1, a2, a3, a4, a5, a6, a7⟩ =>
      ⟨h, a1, a2, a3, a4, a5, a6, fun k hk => ?_⟩⟩
    dsimp only [asw_parts]
    rw [upd_ne _ _ _ _ (ne k hk)]
    exact a7 k hk
  shape := by
    have hn := hc.size
    rw [show 128 * (c.n / 8) = 16 * c.n by omega]
    exact as_shaped hc (by omega)
  init v hT _ h6 h2 h9 h14 := reaches_imp (asw_init_run hc v hT h6 h2 h9 h14) fun _ r h =>
    ⟨h, runs_keeps_gpr r (by decide +kernel), (runs_keeps_gpr r (by decide +kernel)).trans h14⟩
  head _ v hu hT h h8 _ h14 := asw_head_run hc v hu hT h h8 h14
  step _ _ v _ ht hT h h7 h14 := asw_step_run hc v ht hT h h7 h14
  fin _ v hu _ h h8 h7 _ _ h14 := reaches_imp (asw_end_run hc v hu h h8 h7) fun _ r h =>
    ⟨h, runs_keeps_gpr r (by decide +kernel), (runs_keeps_gpr r (by decide +kernel)).trans h14⟩
  done z m h := is_as_of (ofInt_aes_entry _) fun r k hr hk => by
    have hn := hc.size
    rw [w16_load_list _ _ (by omega), h.1.2.2 r k (by omega) hk, Nat.zero_add]
    rfl
  leave v := reaches_imp (leave_evex_run _ _ _ v) fun _ _ h => ⟨h.1, h.2.1⟩

end

theorem asw_statements : aes_correct frodo_aes_as_wino_mc aes_as_product high_zero ∧
    aes_safe frodo_aes_as_wino_mc :=
  aes_statements frodo_aes_as_wino_mc_bridge (f := asw_parts) (t1 := 613) (t2 := 654) (t3 := 670)
    (t4 := 713) (o0 := 1304) (o1 := 1843) (o2 := 5554) (o3 := 5069) (o4 := 5545) (o5 := 5478)
    (o6 := 5534) (o7 := 5576) (o8 := 6046) (o9 := 6368) frodo_aes_as_wino_ok
    fun _ _ hc => ⟨asw_form hc⟩

theorem FRODO_AES_AS_WINO_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_as_wino_mc aes_as_product high_zero := asw_statements.1

theorem FRODO_AES_AS_WINO_SUBROUTINE_SAFE : aes_safe frodo_aes_as_wino_mc := asw_statements.2

end FrodoAsm.X86
