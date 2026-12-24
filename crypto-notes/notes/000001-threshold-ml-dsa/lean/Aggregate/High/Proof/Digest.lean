import Aggregate.High.Statement.Systems
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.RingForm.Proof.Digest
import Aggregate.Statement.QuantumKeys
import Quantum.Extract.Proof.CellsBase
open Aggregate.Circuit.Compact Aggregate.Circuit.Ring Aggregate.Circuit.Rounds

/-! # The form near category 3: what a good table of the inner proof gives -/

namespace Aggregate.High
open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop Aggregate.Iop.Decode Aggregate.Built
open Aggregate.Built.Table (digits digit_digits)

section Rests
variable {L B : ℕ → W} {u : ℕ}
theorem plane_same {a b π : ℕ} (h : ∀ x, 16 * a ≤ x → x < 16 * b → B x = L x) (hu : u < 256) (h1 : 4 * a ≤ π)
    (h2 : π < 4 * b) : plane B π u = plane L π u := by
  unfold plane
  rw [h _ (by omega) (by omega)]
theorem bits_same {a b π n : ℕ} (h : ∀ x, 16 * a ≤ x → x < 16 * b → B x = L x) (hu : u < 256) (h1 : 4 * a ≤ π)
    (h2 : π + n ≤ 4 * b) : bits B π n u = bits L π n u :=
  sum_congr rfl fun e he => by rw [plane_same h hu (by omega) (by have := mem_range.1 he; omega)]
theorem plane_zero (π u : ℕ) : plane 0 π u = 0 := by simp [plane, Compact.bit]
theorem bits_zero (π n u : ℕ) : bits 0 π n u = 0 := by simp [bits, plane_zero]

/-- The upper part loses the low digit and 16 bits. -/
theorem rest_upper (h0 : ∀ x, 16 * 0 ≤ x → x < 16 * 9 → B x = (0 : ℕ → W) x)
    (h1 : ∀ x, 16 * 9 ≤ x → x < 16 * 15 → B x = L x) (hu : u < 256) :
    ∃ τ : ℕ, τ ≤ 4195894 ∧ c1 B u + τ = c1 L u := by
  have a := loD_range L 0 u
  have b := bits_range L 20 16 u
  refine ⟨(loD L 0 u + 64 * bits L 20 16 u).toNat, by omega, ?_⟩
  have e1 := bits_add L 20 16 3 u
  have e2 := bits_add B 20 16 3 u
  rw [Int.toNat_of_nonneg (by omega)]
  simp only [c1, Z, Nat.reduceMul, Nat.reduceAdd] at e1 e2 ⊢
  rw [e1, e2, show loD B 0 u = 0 by
      rw [loD, bits_same h0 hu (by omega) (by omega), plane_same h0 hu (by omega) (by omega), bits_zero, plane_zero]; rfl,
    bits_same (π := 20) h0 hu (by omega) (by omega), bits_zero, bits_same (π := 36) h1 hu (by omega) (by omega),
    plane_same (π := 39) h1 hu (by omega) (by omega), bits_same (π := 40) h1 hu (by omega) (by omega),
    plane_same (π := 59) h1 hu (by omega) (by omega)]
  ring
/-- The lower part loses the high digit, one value and 8 bits. -/
theorem rest_lower (h0 : ∀ x, 16 * 0 ≤ x → x < 16 * 9 → B x = (0 : ℕ → W) x)
    (h1 : ∀ x, 16 * 15 ≤ x → x < 16 * 22 → B x = (0 : ℕ → W) x)
    (h2 : ∀ x, 16 * 22 ≤ x → x < 16 * 25 → B x = L x) (hu : u < 256) :
    ∃ τ : ℕ, τ ≤ 17173431230 ∧ c2 B u + τ = c2 L u := by
  have a := hiD_range L 0 u
  have b := bits_range L 80 8 u
  have c := Z_range L 3 u
  refine ⟨(hiD L 0 u + 64 * Z L 3 u + RX * bits L 80 8 u).toNat, by unfold RX; omega, ?_⟩
  have e1 := bits_add L 80 8 11 u
  have e2 := bits_add B 80 8 11 u
  have z3 : Z B 3 u = 0 := by
    rw [Z, bits_same h1 hu (by omega) (by omega), plane_same h1 hu (by omega) (by omega), bits_zero, plane_zero]; rfl
  rw [Int.toNat_of_nonneg (by unfold RX; omega), c2, c2, z3]
  generalize Z L 3 u = y
  simp only [Z, Nat.reduceMul, Nat.reduceAdd] at e1 e2 ⊢
  rw [e1, e2, show hiD B 0 u = 0 by
      rw [hiD, bits_same h0 hu (by omega) (by omega), plane_same h0 hu (by omega) (by omega), bits_zero, plane_zero]; rfl,
    bits_same (π := 80) h1 hu (by omega) (by omega), bits_zero, bits_same (π := 88) h2 hu (by omega) (by omega),
    plane_same (π := 99) h2 hu (by omega) (by omega)]
  ring
end Rests

open Digest.Family in
/-- The rows of the digest in both halves open the shown part, read from blocks `B` that hold the shown words alone. -/
theorem opens {ι : Type} (s : Finset ι) (M : ι → KeyMatrix (ring 1024)) (L : ι → ℕ → W) (S B : ℕ → ℕ → W)
    (R : ℕ → ι → ℕ → ℕ → ℤ)
    (hR : ∀ π < 2, ∀ j ∈ s, ∀ k < 16, ∀ u < 256, R π j (37 + k) u = part (Ring.upper (M j)) k u % qHalf π ∧
      R π j (53 + k) u = part (Ring.lower (M j)) k u % qHalf π)
    (h : ∀ π < 2, ∀ u < 256,
      (∀ k < 16, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 37 k i) (digit (L j) i) u ≡ c1 (S k) u [ZMOD qHalf π]) ∧
      ∀ k < 11, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 53 k i) (digit (L j) i) u ≡ c2 (S k) u [ZMOD qHalf π])
    (hB : ∀ k < 16, ∀ x, B k x = if (144 ≤ x ∧ x < 240) ∨ (352 ≤ x ∧ x < 400 ∧ k < 11) then S k x else 0) :
    Opens (shown 1024) M s (valueOf B) fun j => Ring.digits (limit := 1024) (L j) := by
  refine ⟨fun j _ => Ring.inRange (limit := 1024) _, fun t g v b hb => ?_⟩
  obtain rfl : g = 0 := Subsingleton.elim _ _
  obtain ⟨h1, h2⟩ := Ring.sums s M L S R hR h v
  have hv : v.val < 4096 := v.2
  have hk := hB (v % 16) (by omega)
  have zero (a b : ℕ) (h : b ≤ 9 ∨ 15 ≤ a ∧ b ≤ 22) : ∀ x, 16 * a ≤ x → x < 16 * b → B (v % 16) x = (0 : ℕ → W) x :=
    fun x _ _ => (hk x).trans (if_neg (by omega))
  rcases t with t | t <;> obtain rfl : t = 0 := Subsingleton.elim _ _
  · obtain rfl : 4195894 = b := Option.some.inj hb
    obtain ⟨τ, t1, t2⟩ := rest_upper (L := S (v % 16)) (u := v / 16) (zero 0 9 (by omega))
      (fun x _ _ => (hk x).trans (if_pos (by omega))) (by omega)
    refine ⟨τ, t1, Eq.trans ?_ h1.symm⟩
    rw [← t2]
    simp [valueOf]
  · simp only [allowance, Option.mem_def] at hb
    split_ifs at hb with c1 c2 c3 c4 <;> try omega
    all_goals
      obtain rfl : 17173431230 = b := Option.some.inj hb
      obtain ⟨τ, t1, t2⟩ := rest_lower (L := S (v % 16)) (u := v / 16) (zero 0 9 (by omega)) (zero 15 22 (by omega))
        (fun x _ _ => (hk x).trans (if_pos (by omega))) (by omega)
      refine ⟨τ, t1, Eq.trans ?_ (h2 (by omega)).symm⟩
      rw [← t2]
      simp [valueOf]

/-- The slot of a signer in a good table unpacks to a signature that the standard's verifier accepts. -/
theorem valid {eA S l T} (hD : Derived eA S l) (hG : InnerStmt.Good l T) {j : ℕ} (hj : j ∈ l.bm) {b : Fips204.Bound}
    {A : Vector (Vector Fips204.Rq 5) 6}
    (hA : Fips204.expandA Fips204.ml65 Fips204.real b (Fips204.pkDecode Fips204.ml65 (S.pk j)).1 = some A)
    (he : eA (pkDecode (S.pk j)).1 = fun k m i => A[k][m][i]) :
    ∃ b', Fips204.verifyInternal Fips204.ml65 Fips204.real b' (S.pk j) (l.M j) (Digest.unpack Fips204.real b (S.pk j)
      (l.M j) (digits (digit (blk (T (l.slot j)))))) = some true := by
  have hchk := hG.1.1 j hj
  have hr := hG.1.2 j hj
  generalize T (l.slot j) = z at *
  have hm := slot_sound _ (hD.sizes.2 j hj) z hchk
  obtain ⟨hk, htr⟩ := tr_eq (S := S) (j := j) (z := z) fun u hu => by
    rw [← (hD.keys j hj 0 u hu).2.2]; exact hr.2 u hu
  have hag := agrees (A := eA (pkDecode (S.pk j)).1) (t1 := (pkDecode (S.pk j)).2)
    (fun k u hu => by have := hD.keys j hj k u hu; rw [if_pos hk] at this; exact ⟨this.1, this.2.1⟩) hr
  have hct := hm.ct _ hag
  obtain ⟨c, hsib, -, hmask⟩ := hm.sib
  have hc' : (fun n : Fin 256 => Compact.bit (posBit z n) - Compact.bit (negBit z n)) = c := by
    funext n
    have := sibFips_ternary Shake.shake256 (ctB z) n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [(hmask n).1, (hmask n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  have ten (u : Fin 256) : Digest.digit (digits (digit (blk z))) 10 u = hc (blk z) u := digit_digits _ (by omega) u
  refine Std.accepts hA (hD.sizes.1 j hk) _ (fun m n => Z (blk z) m n - 524091) (hB z) c (ctB z) (capOf (l.M j))
    (fun m u => ?_) (fun k u => by rw [ten, (hc_bits z u).1]) (fun u => ?_) (fun m u => ?_) hm.hint hsib ?_
  · have := m.2
    rw [digit_digits _ (by omega), digit_digits _ (by omega), ← lo_add_hi]
    unfold digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · have h := hc_range (blk z) u
    rw [ten, ← hc']
    dsimp only
    rw [← (hc_bits z u).2.1, ← (hc_bits z u).2.2, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    generalize hc (blk z) u = y at *
    unfold Compact.bit
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · have := Z_range (blk z) m u
    rw [abs_le]; constructor <;> omega
  · rw [← he, ← hc', show Shake.shake256 (bytesToBits (S.pk j)) 64 = trB z from htr.symm, ← hm.mu]
    exact hct

end Aggregate.High
