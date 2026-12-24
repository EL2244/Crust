import Aggregate.Built.Proof.Fips
import Aggregate.Circuit.Proof.Slot.Final
import Aggregate.Inner.Proof.Relation.Split
import Aggregate.Inner.Proof.Unpack.Unpack
import Digest.Proof.Decode
import Digest.Proof.Round
open Aggregate.Circuit.Ring Aggregate.Circuit.Rounds Digest

/-! # A good table of an inner proof opens the digest with valid signatures -/

namespace Aggregate.Built.Table
open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop Aggregate.Iop.Mod
open Aggregate.Iop.Decode hiding Shard Derived Digits Ok InRanges Shows vals phase
open Digest (RP RZ KeyMatrix Row entry Used ofWords roundUp uncode Ω)

/-- The digits of a slot, as a matrix. -/
def digits (d : ℕ → ℕ → ℤ) : Digest.Digits := .of fun c g => .of fun u => d (g + 6 * c) u

theorem digit_digits (d : ℕ → ℕ → ℤ) {i : ℕ} (hi : i < 12) (u : Fin 256) : Digest.digit (digits d) i u = d i u := by
  simp only [Digest.digit, digits, Matrix.of_apply, Digest.Poly.of_apply, Fin.val_ofNat]
  congr 1; omega

theorem inRange {d : ℕ → ℕ → ℤ} (h : Mod.Digits d) : Digest.InRange (digits d) := by
  intro c g u
  have := h (g + 6 * c) u u.2
  have e : Decode.bound (g + 6 * c) = Digest.bound c g := by fin_cases c <;> fin_cases g <;> rfl
  rw [e] at this
  exact this

/-- The product of the ring, by integer coefficients. -/
theorem mul_eq (f g : RP) (a b : ℕ → ℤ) (ha : ∀ u : Fin 256, f u = a u) (hb : ∀ u : Fin 256, g u = b u) (u : Fin 256) :
    (f * g) u = (mulX 256 a b u : ℤ) := by
  rw [mul_comm, Digest.Poly.mul_apply, mulX, ← Fin.sum_univ_eq_sum_range (fun x => a x * if x ≤ u.val then b (u - x)
    else -b (u + 256 - x)), Int.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  have := Digest.Poly.sub_val u v
  rw [ha, hb, Digest.Poly.sign]
  by_cases c : v ≤ u
  · rw [if_pos c] at this ⊢
    rw [if_pos (Fin.le_def.1 c), this]; push_cast; ring
  · rw [if_neg c] at this ⊢
    rw [if_neg (fun h => c (Fin.le_def.2 h)), this, show 256 + u.val - v.val = u.val + 256 - v.val by omega]
    push_cast; ring

/-- A nibble by its bits. -/
theorem nibble (x k : ℕ) : ((x / 16 ^ k % 16 : ℕ) : ℤ) = bit (x.testBit (4 * k)) + 2 * bit (x.testBit (4 * k + 1)) +
    4 * bit (x.testBit (4 * k + 2)) + 8 * bit (x.testBit (4 * k + 3)) := by
  have e (j : ℕ) : bit (x.testBit (4 * k + j)) = ((x / 16 ^ k / 2 ^ j % 2 : ℕ) : ℤ) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, show 16 ^ k * 2 ^ j = 2 ^ (4 * k + j) by
      rw [pow_add, pow_mul]; norm_num]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (4 * k + j)) with h | h <;> simp [h, bit]
  have := e 0
  rw [Nat.add_zero] at this
  rw [this, e 1, e 2, e 3]
  generalize x / 16 ^ k = y
  omega

/-- The value of an entry from its 96 words is the same in both definitions. -/
theorem elem_value (w : ℕ → W) (ρ u : ℕ) (hu : u < 256) :
    elem w ρ u = (roundUp (∑ b ∈ range 6, (w (96 * ρ + 16 * b + u / 16)).toNat / 16 ^ (u % 16) % 16 * 16 ^ b) : ℕ) := by
  have pl (b p : ℕ) (hb : b < 6) (hp : p < 4) : plane (Split.shown w ρ) (36 + 40 * (ρ % 2) + (4 * b + p)) u =
      bit ((w (96 * ρ + 16 * b + u / 16)).toNat.testBit (4 * (u % 16) + p)) := by
    have hs : start ρ = 144 + 160 * (ρ % 2) := by unfold start; omega
    unfold plane Split.shown
    rw [if_pos (by omega), BitVec.getLsbD]
    congr 4 <;> omega
  have out (π : ℕ) (h : π < 36 + 40 * (ρ % 2)) : plane (Split.shown w ρ) π u = 0 := Split.plane_out hu (.inl h)
  have key : elem w ρ u = 64 * (2 ^ 16 * bits (Split.shown w ρ) (36 + 40 * (ρ % 2)) 3 u +
      523895 * plane (Split.shown w ρ) (36 + 40 * (ρ % 2) + 3) u) + RX * (bits (Split.shown w ρ) (36 + 40 * (ρ % 2) + 4) 19 u +
      523895 * plane (Split.shown w ρ) (36 + 40 * (ρ % 2) + 23) u) := by
    rw [Split.elem_eq, held]
    rcases Nat.mod_two_eq_zero_or_one ρ with h | h
    · have a := bits_add (Split.shown w ρ) 20 16 3 u
      simp only [h, if_true, c1, loD, Z, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd,
        Nat.add_zero] at a ⊢
      rw [a, Split.bits_out (π := 0) hu (by omega), out 19 (by omega), Split.bits_out (π := 20) hu (by omega)]
      ring
    · have a := bits_add (Split.shown w ρ) 60 16 3 u
      simp only [h, one_ne_zero, if_false, c2, hiD, Z, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMul,
        Nat.reduceAdd] at a ⊢
      rw [a, Split.bits_out (π := 10) hu (by omega), out 19 (by omega), Split.bits_out (π := 60) hu (by omega)]
      ring
  have range01 (x : Bool) : 0 ≤ bit x ∧ bit x ≤ 1 := by cases x <;> simp [bit]
  have n0 := nibble (w (96 * ρ + 16 * 0 + u / 16)).toNat (u % 16)
  have n1 := nibble (w (96 * ρ + 16 * 1 + u / 16)).toNat (u % 16)
  have n2 := nibble (w (96 * ρ + 16 * 2 + u / 16)).toNat (u % 16)
  have n3 := nibble (w (96 * ρ + 16 * 3 + u / 16)).toNat (u % 16)
  have n4 := nibble (w (96 * ρ + 16 * 4 + u / 16)).toNat (u % 16)
  have n5 := nibble (w (96 * ρ + 16 * 5 + u / 16)).toNat (u % 16)
  have all : ∀ e < 24, plane (Split.shown w ρ) (36 + 40 * (ρ % 2) + e) u =
      bit ((w (96 * ρ + 16 * (e / 4) + u / 16)).toNat.testBit (4 * (u % 16) + e % 4)) := fun e he => by
    rw [← pl (e / 4) (e % 4) (by omega) (by omega), Nat.div_add_mod]
  rw [key]
  simp only [bits, sum_range_succ, range_zero, sum_empty, Nat.add_assoc (36 + 40 * (ρ % 2)), Nat.reduceAdd]
  simp only [all, Nat.reduceLT, Nat.reduceDiv, Nat.reduceMod]
  simp only [Nat.add_zero, roundUp, uncode, Ω, RX]
  generalize (w (96 * ρ + 16 * 0 + u / 16)).toNat = x0 at *
  generalize (w (96 * ρ + 16 * 1 + u / 16)).toNat = x1 at *
  generalize (w (96 * ρ + 16 * 2 + u / 16)).toNat = x2 at *
  generalize (w (96 * ρ + 16 * 3 + u / 16)).toNat = x3 at *
  generalize (w (96 * ρ + 16 * 4 + u / 16)).toNat = x4 at *
  generalize (w (96 * ρ + 16 * 5 + u / 16)).toNat = x5 at *
  have a3 := range01 (x0.testBit (4 * (u % 16) + 3))
  have f3 := range01 (x5.testBit (4 * (u % 16) + 3))
  have a0 := range01 (x0.testBit (4 * (u % 16)))
  have a1 := range01 (x0.testBit (4 * (u % 16) + 1))
  have a2 := range01 (x0.testBit (4 * (u % 16) + 2))
  have f0 := range01 (x5.testBit (4 * (u % 16)))
  have f1 := range01 (x5.testBit (4 * (u % 16) + 1))
  have f2 := range01 (x5.testBit (4 * (u % 16) + 2))
  have l0 : x0 / 16 ^ (u % 16) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have l1 : x1 / 16 ^ (u % 16) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have l2 : x2 / 16 ^ (u % 16) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have l3 : x3 / 16 ^ (u % 16) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have l4 : x4 / 16 ^ (u % 16) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have l5 : x5 / 16 ^ (u % 16) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  generalize x0 / 16 ^ (u % 16) % 16 = y0 at *
  generalize x1 / 16 ^ (u % 16) % 16 = y1 at *
  generalize x2 / 16 ^ (u % 16) % 16 = y2 at *
  generalize x3 / 16 ^ (u % 16) % 16 = y3 at *
  generalize x4 / 16 ^ (u % 16) % 16 = y4 at *
  generalize x5 / 16 ^ (u % 16) % 16 = y5 at *
  omega

/-- The rows of a witness are an opening of the digest. -/
theorem opens {eA S l d τ} (h : Witness pinned eA S l d τ) (M : ℕ → KeyMatrix)
    (hM : ∀ j ∈ l.bm, ∀ (t : Row) (c : Fin 2) (u : Fin 256), M j t c u = S.M j t.number c u) :
    Digest.Opens M l.bm (ofWords fun i => l.words i) fun j => digits (d j) := by
  refine ⟨fun j hj => inRange (h.digits j hj), .of fun t g => .of fun u => τ (Digest.entry t g) u, fun t g hu => ?_⟩
  have he : Digest.entry t g < 107 := (Digest.entry_spec t g hu).1
  have hg : pinned.group (Digest.entry t g) = g ∧ pinned.row (Digest.entry t g) = t.number := by
    revert t g; decide
  refine ⟨fun u => h.rests _ he u u.2, Digest.Poly.ext fun u => ?_⟩
  have row := (ZMod.intCast_eq_intCast_iff _ _ Digest.P).2 (h.rows _ he u u.2)
  rw [hg.1, hg.2, elem_value _ _ _ u.2] at row
  have left : ofWords (fun i => l.words i) t g u = ((roundUp (∑ b ∈ range 6,
      (l.words (96 * Digest.entry t g + 16 * b + u / 16)).toNat / 16 ^ (u.val % 16) % 16 * 16 ^ b) : ℕ) : ZMod Digest.P) := by
    obtain ⟨u, hu'⟩ := u
    simp only [ofWords, Matrix.of_apply, Digest.Poly.of_apply, if_pos hu, Fin.val_ofNat]
    congr 2
    refine sum_congr rfl fun b hb => ?_
    rw [Nat.mod_eq_of_lt (a := 96 * Digest.entry t g + 16 * b + u / 16) (by have := mem_range.1 hb; omega)]
  rw [Digest.Poly.add_apply, left, Matrix.sum_apply, Digest.Poly.sum_apply]
  push_cast at row
  refine Eq.trans ?_ (row.trans (sum_congr rfl fun j hj => ?_))
  · simp [Digest.red]
  · rw [Matrix.mul_apply, Digest.Poly.sum_apply, Shape.dot, show pinned.w = 2 from rfl, show pinned.g = 6 from rfl,
      ← Fin.sum_univ_eq_sum_range (fun c => mulX 256 (S.M j t.number c) (d j (g + 6 * c)) u), Int.cast_sum]
    exact sum_congr rfl fun c _ => (mul_eq _ _ _ _ (hM j hj t c) (fun v => by simp [Digest.red, digits]) u).symm

/-- The slot of a set offset in a good table unpacks to a signature that the standard's verifier accepts. -/
theorem valid {eA S l T} (hD : Derived pinned eA S l) (hG : Mod.Good pinned l T) {j : ℕ} (hj : j ∈ l.bm) {b : Fips204.Bound}
    {A : Vector (Vector Fips204.Rq 5) 6} (hA : Fips204.expandA Fips204.ml65 Fips204.real b (Fips204.pkDecode Fips204.ml65 (S.pk j)).1 = some A)
    (he : eA (pkDecode (S.pk j)).1 = fun k m i => A[k][m][i]) :
    ∃ b', Fips204.verifyInternal Fips204.ml65 Fips204.real b' (S.pk j) (l.msg j) (Digest.unpack Fips204.real b (S.pk j)
      (l.msg j) (digits (Decode.digit (blk (T (l.slot pinned j)))))) = some true := by
  have hchk := hG.circuit j hj
  have hr := hG.ring j hj
  generalize T (l.slot pinned j) = z at *
  have hm := slot_sound _ (hD.sizes.2 j hj) z hchk
  obtain ⟨hk, htr⟩ := tr_eq (S := ⟨S.nKeys, S.pk, S.absent, 0, 0⟩) (j := j) (z := z) fun u hu => by
    rw [← (hD.keys j hj 0 u hu).2.2]; exact hr.2 u hu
  have hag := agrees (A := eA (pkDecode (S.pk j)).1) (t1 := (pkDecode (S.pk j)).2)
    (fun k u hu => by have := hD.keys j hj k u hu; rw [if_pos hk] at this; exact ⟨this.1, this.2.1⟩) hr
  have hct := hm.ct _ hag
  obtain ⟨c, hsib, -, hmask⟩ := hm.sib
  have hc' : (fun n : Fin 256 => bit (posBit z n) - bit (negBit z n)) = c := by
    funext n
    have := sibFips_ternary Shake.shake256 (ctB z) n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [(hmask n).1, (hmask n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  have ten (u : Fin 256) : Digest.digit (digits (Decode.digit (blk z))) 10 u = hc (blk z) u := digit_digits _ (by omega) u
  refine Std.accepts hA (hD.sizes.1 j hk) _ (fun m n => Z (blk z) m n - 524091) (hB z) c (ctB z) (capOf (l.msg j))
    (fun m u => ?_) (fun k u => by rw [ten, (hc_bits z u).1]) (fun u => ?_) (fun m u => ?_) hm.hint hsib ?_
  · have := m.2
    rw [digit_digits _ (by omega), digit_digits _ (by omega), ← lo_add_hi]
    unfold Decode.digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · have h := hc_range (blk z) u
    rw [ten, ← hc']
    dsimp only
    rw [← (hc_bits z u).2.1, ← (hc_bits z u).2.2, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    generalize hc (blk z) u = y at *
    unfold bit
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · have := Z_range (blk z) m u
    rw [abs_le]; constructor <;> omega
  · rw [← he, ← hc', show Shake.shake256 (bytesToBits (S.pk j)) 64 = trB z from htr.symm, ← hm.mu]
    exact hct

end Aggregate.Built.Table
