import Aggregate.Flat.Proof.Digest.RingDigest
import Aggregate.Flat.Statement.DigestMeaning

/-! # The digits of a slot, and the relation of the digest scheme -/

noncomputable section
namespace Aggregate.Flat.DigestRing
open Classical Finset Aggregate.Circuit Aggregate.Iop Digest.Family
open Aggregate.Circuit.Compact (W)

theorem plane_bit (L : ℕ → W) (π u : ℕ) : Decode.plane L π u = 0 ∨ Decode.plane L π u = 1 := by
  unfold Decode.plane Compact.bit
  split_ifs <;> simp
theorem seven (b : ℕ → ℤ) (hb : ∀ e, b e = 0 ∨ b e = 1) :
    (0 ≤ ∑ e ∈ range 7, 2 ^ e * b e ∧ ∑ e ∈ range 7, 2 ^ e * b e ≤ 127) ∧
      ∀ k < 7, (∑ e ∈ range 7, 2 ^ e * b e) / 2 ^ k % 2 = b k := by
  have all : ∀ c : Fin 7 → Bool, let s : ℤ := ∑ e : Fin 7, 2 ^ e.val * (c e).toNat
      (0 ≤ s ∧ s ≤ 127) ∧ ∀ k : Fin 7, s / 2 ^ k.val % 2 = (c k).toNat := by decide +kernel
  have e (k : ℕ) : ((decide (b k = 1)).toNat : ℤ) = b k := by rcases hb k with h | h <;> simp [h]
  have := all fun k => decide (b k = 1)
  simp only [e] at this
  rw [sum_range]
  exact ⟨this.1, fun k hk => this.2 ⟨k, hk⟩⟩
theorem digit7_eq (L : ℕ → W) (v : ℕ) : digit7 L v = ∑ e ∈ range 7, 2 ^ e *
    if 7 * (v % 16) + e < 108 then Decode.plane L (planeAt (7 * (v % 16) + e)) (v / 16) else 0 :=
  sum_congr rfl fun e _ => by split_ifs <;> simp
theorem digit7_bits (L : ℕ → W) (v : ℕ) : (0 ≤ digit7 L v ∧ digit7 L v ≤ 127) ∧ ∀ k < 7, 7 * (v % 16) + k < 108 →
    digit7 L v / 2 ^ k % 2 = Decode.plane L (planeAt (7 * (v % 16) + k)) (v / 16) := by
  have := seven (fun e => if 7 * (v % 16) + e < 108 then Decode.plane L (planeAt (7 * (v % 16) + e)) (v / 16) else 0)
    fun e => by split_ifs; exacts [plane_bit _ _ _, .inl rfl]
  rw [← digit7_eq] at this
  exact ⟨this.1, fun k hk h => (this.2 k hk).trans (if_pos h)⟩
theorem bitOf_digits (L : ℕ → W) {t u : ℕ} (ht : t < 108) (hu : u < 256) :
    bitOf (digitsOf L) t u = Decode.plane L (planeAt t) u := by
  have e : (16 * u + t / 7) % 4096 = 16 * u + t / 7 := Nat.mod_eq_of_lt (by omega)
  have := (digit7_bits L (16 * u + t / 7)).2 (t % 7) (Nat.mod_lt _ (by norm_num)) (by omega)
  rw [show (16 * u + t / 7) % 16 = t / 7 by omega, show (16 * u + t / 7) / 16 = u by omega, Nat.div_add_mod] at this
  show digit7 L ((16 * u + t / 7) % 4096) / _ % 2 = _
  rwa [e]

theorem regroup_digits (L : ℕ → W) : regroup (digitsOf L) = .of fun c g => .of fun u => Decode.digit L (g + 6 * c) u := by
  funext c g u
  have low {t : ℕ} (ht : t < 100) : bitOf (digitsOf L) t u = Decode.plane L t u := by
    rw [bitOf_digits L (by omega) u.2, planeAt, if_pos ht]
  show (if g.val + 6 * c.val < 5 then _ else _) = Decode.digit L (g.val + 6 * c.val) u
  generalize g.val + 6 * c.val = i
  unfold Decode.digit
  split_ifs with h1 h2 h3
  · rw [low (by omega), sum_congr rfl fun e he => by rw [low (by have := mem_range.1 he; omega)]]; rfl
  · rw [low (by omega), sum_congr rfl fun e he => by rw [low (by have := mem_range.1 he; omega)]]; rfl
  · rw [sum_congr rfl fun e he => by rw [bitOf_digits L (by have := mem_range.1 he; omega) u.2]]
    simp [sum_range_succ, planeAt, Decode.hc]
  · rfl

theorem err_range (S : Digested) (z : ℕ → ℕ → W) (h : Fin 2) (v : ℕ) :
    0 ≤ err S z h v ∧ err S z h v ≤ (![524383, 8589934687] h : ℕ) := by
  have most : ∀ h : Fin 2, ∀ r < 16, ∑ f ∈ range 128, (if (dropped f).1 = h ∧ f % 16 = r then (dropped f).2 * 127 else 0) =
      ![524383, 8589934687] h := by decide +kernel
  rw [← most h (v % 16) (Nat.mod_lt _ (by norm_num)), Nat.cast_sum]
  refine ⟨sum_nonneg fun f _ => ?_, sum_le_sum fun f _ => ?_⟩
  · split_ifs
    exacts [mul_nonneg (Int.natCast_nonneg _) (digit7_bits _ _).1.1, le_rfl]
  · split_ifs with a b b
    · exact_mod_cast mul_le_mul_of_nonneg_left (digit7_bits _ _).1.2 (Int.natCast_nonneg (dropped f).2)
    · exact (b a.2).elim
    · exact Int.natCast_nonneg _
    · exact le_rfl

theorem digestMeaning : DigestMeaning := by
  refine ⟨regroup_digits, fun S z M D hM hD ho => ⟨fun j _ c g u => (digit7_bits _ _).1, fun t g u b hb => ?_⟩⟩
  obtain ⟨h, rfl, rfl⟩ : ∃ h : Fin 2, t = Flat.half h ∧ b = ![524383, 8589934687] h := by
    rcases t with t | t <;> obtain rfl := Subsingleton.elim t 0
    · exact ⟨0, rfl, (Option.some.inj hb).symm⟩
    · exact ⟨1, rfl, (Option.some.inj hb).symm⟩
  obtain rfl := Subsingleton.elim g 0
  obtain ⟨e0, e1⟩ := err_range S z h u
  refine ⟨(err S z h u).toNat, Int.toNat_le.2 e1, ?_⟩
  have := ho h u u.2
  rw [hD] at this
  rw [← Int.cast_natCast, Int.toNat_of_nonneg e0, Matrix.sum_apply, Digest.Poly.sum_apply]
  refine this.trans (sum_congr rfl fun j hj => ?_)
  rw [Matrix.mul_apply, Fin.sum_univ_one, mul_comm, Digest.Poly.mul_apply, sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [hM h j (mem_range.1 hj), Digest.Poly.sign]
  show _ = _ * (((digit7 (Decode.blk (z j)) (u - t : Fin 4096).val : ℤ) : ZMod p) * _)
  rw [Digest.Poly.sub_val]
  by_cases c : t ≤ u
  · rw [if_pos c, if_pos c, if_pos (show t.val ≤ u.val from c), one_mul, mul_comm]
  · rw [if_neg c, if_neg c, if_neg (show ¬ t.val ≤ u.val from c), add_comm 4096]
    push_cast
    ring

end Aggregate.Flat.DigestRing
