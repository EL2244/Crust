import Refine.Glaze.Proof.Pins.Series
import Refine.Glaze.Statement.Parts.Pins
/-! # The radius stays in its shell -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Nm
namespace Pn
/-- The argument of the series of the logarithm at the chance p with k leading zero bits. -/
def mantissa (k p : ℕ) : ℤ := (p * 2 ^ k / 2 ^ 78 : ℕ) - 3 * 2 ^ 112
/-- On chances from a to b with k leading zero bits, the series of the table lies from lo to hi. -/
def Seg (rows : Std.Array (Std.Array I128 32#usize) 7#usize) (k a b : ℕ) (lo hi : ℤ) : Prop :=
  let x := Normal.chebyshev (ints tables.LOG2.val) (mantissa k a)
  let y := Normal.chebyshev (ints tables.LOG2.val) (mantissa k b)
  let i := Nat.log 2 k
  let t₁ := 2 * (k * 2 ^ 112 + (min x y - 2 ^ 50)) / 2 ^ i - 3 * 2 ^ 112
  let t₂ := 2 * (k * 2 ^ 112 + (max x y + 2 ^ 50)) / 2 ^ i - 3 * 2 ^ 112
  let c := ints (rows.val[i]!).val
  (-(2 ^ 112 + 2 ^ 60) ≤ t₁ ∧ t₂ ≤ 2 ^ 112 + 2 ^ 60) ∧
    lo ≤ min (Normal.chebyshev c t₁) (Normal.chebyshev c t₂) - 2 ^ 50 ∧ max (Normal.chebyshev c t₁) (Normal.chebyshev c t₂) + 2 ^ 50 ≤ hi
instance (rows k a b lo hi) : Decidable (Seg rows k a b lo hi) := by unfold Seg; infer_instance

theorem Seg.invert {rows k a b lo hi} (h : Seg rows k a b lo hi) (hs : ∀ i < 7, Steady (ints (rows.val[i]!).val) (2 ^ 112 + 2 ^ 60))
    {p : ℕ} (hk : k < 128) (h0 : 2 ^ 191 ≤ a * 2 ^ k) (h1 : a ≤ p) (h2 : p ≤ b) (h3 : b * 2 ^ k < 2 ^ 192) :
    lo ≤ Normal.invert rows p ∧ Normal.invert rows p ≤ hi := by
  have m1 : a * 2 ^ k ≤ p * 2 ^ k := Nat.mul_le_mul_right _ h1
  have m2 : p * 2 ^ k ≤ b * 2 ^ k := Nat.mul_le_mul_right _ h2
  have lg := log_of (h0.trans m1) (m2.trans_lt h3)
  have e : 191 - Nat.log 2 p = k := by omega
  have l := log2_steady.between (a := mantissa k a) (t := mantissa k p) (b := mantissa k b)
    (by unfold mantissa; omega) (by unfold mantissa; omega) (by unfold mantissa; omega) (by unfold mantissa; omega)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := h
  have v := (hs _ (piece k hk).1).between r1
    (t := 2 * (k * 2 ^ 112 + Normal.chebyshev (ints tables.LOG2.val) (mantissa k p)) / 2 ^ Nat.log 2 k - 3 * 2 ^ 112)
    (sub_le_sub_right (Int.ediv_le_ediv (by positivity) (by omega)) _)
    (sub_le_sub_right (Int.ediv_le_ediv (by positivity) (by omega)) _) r2
  unfold Normal.invert Normal.locate
  simp only [e]
  exact ⟨r3.trans v.1, v.2.trans r4⟩

/-- The least and the largest lesser tail of shell s. -/
def least (s : ℕ) : ℕ := if s < 16 then Normal.level s else 2 ^ 192 - Normal.level (s + 1)
def most (s : ℕ) : ℕ := if s < 16 then Normal.level (s + 1) else 2 ^ 192 - Normal.level s
theorem tail_in (s u : ℕ) (hs : s < 63) (hu : u < 2 ^ 128) : least s ≤ tail s u ∧ tail s u ≤ most s := by
  have m : Normal.level s ≤ Normal.level (s + 1) ∧ Normal.level (s + 1) ≤ 2 ^ 192 := by
    revert s; decide +kernel
  unfold tail least most
  generalize Normal.level s = a at *
  generalize Normal.level (s + 1) = b at *
  have : (u * (b - a) + (2 ^ 128 - 1)) / 2 ^ 128 ≤ b - a := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity)]
    have : u * (b - a) ≤ 2 ^ 128 * (b - a) := Nat.mul_le_mul_right _ hu.le
    omega
  generalize (u * (b - a) + (2 ^ 128 - 1)) / 2 ^ 128 = z at *
  dsimp only
  split <;> omega

def Inside (s : ℕ) : Prop := ∀ k < 78,
  max (least s) (2 ^ (191 - k)) ≤ min (most s) (2 ^ (192 - k) - 1) →
    Seg (if s < 16 then tables.RADIUS_LOW else tables.RADIUS_HIGH) k (max (least s) (2 ^ (191 - k))) (min (most s) (2 ^ (192 - k) - 1))
      (((nats tables.LOW.val)[s]! : ℕ) * 2 ^ 102 - 2 ^ 100) (((nats tables.HIGH.val)[s]! : ℕ) * 2 ^ 102 + 2 ^ 100)
instance (s) : Decidable (Inside s) := by unfold Inside; infer_instance
theorem inside : ∀ s < 63, Inside s ∧ 2 ^ 114 ≤ least s := by
  unfold Inside Seg tables.RADIUS_LOW tables.RADIUS_HIGH tables.LOG2 tables.LOW tables.HIGH; decide +kernel
theorem ends : ∀ s < 63,
    let at' (u : ℕ) := roundedUp (Normal.invert (if s < 16 then tables.RADIUS_LOW else tables.RADIUS_HIGH) (tail s u)) 48
    (((nats tables.LOW.val)[s]! : ℕ) : ℤ) = at' 0 / 2 ^ 54 ∧ (((nats tables.HIGH.val)[s]! : ℕ) : ℤ) = at' (2 ^ 128 - 1) / 2 ^ 54 + 1 := by
  unfold Normal.invert Normal.locate tables.RADIUS_LOW tables.RADIUS_HIGH tables.LOG2 tables.LOW tables.HIGH; decide +kernel
end Pn
open Pn in
theorem shelled : Shelled := by
  intro s hs f i
  have hu := wide_lt f i 0
  obtain ⟨p1, p2, -⟩ := tail_eq s _ hs hu
  obtain ⟨t1, t2⟩ := tail_in s _ hs hu
  obtain ⟨k1, k2, k3, -⟩ := lead p1 p2
  obtain ⟨ins, low⟩ := inside s hs
  have en := ends s hs
  dsimp only at en k1 k2 k3 ⊢
  rw [radius_tail]
  refine ⟨?_, ?_, fun e => by rw [e]; exact en.1, fun e => by rw [e]; exact en.2⟩
  all_goals
    generalize tail s (Normal.wide (read f i 16)) = p at *
    generalize 191 - Nat.log 2 p = k at *
    have hk : k < 78 := by
      by_contra c
      have : 2 ^ 114 * 2 ^ 78 ≤ p * 2 ^ k := Nat.mul_le_mul (low.trans t1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have e1 : 2 ^ (191 - k) * 2 ^ k = 2 ^ 191 := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (192 - k) * 2 ^ k = 2 ^ 192 := by rw [← pow_add]; congr 1; omega
    have a1 : 2 ^ (191 - k) ≤ p := Nat.le_of_mul_le_mul_right (e1 ▸ k2) (by positivity)
    have a2 : p < 2 ^ (192 - k) := Nat.lt_of_mul_lt_mul_right (e2 ▸ k3)
    have b1 : max (least s) (2 ^ (191 - k)) ≤ p := max_le t1 a1
    have b2 : p ≤ min (most s) (2 ^ (192 - k) - 1) := le_min t2 (by omega)
    have v := (ins k hk (b1.trans b2)).invert (by split; exacts [low_steady, high_steady]) (by omega)
      (e1 ▸ Nat.mul_le_mul_right _ (le_max_right _ _)) b1 b2
      (e2 ▸ Nat.mul_lt_mul_of_pos_right ((min_le_right _ _).trans_lt (by omega)) (by positivity))
    unfold roundedUp
    generalize Normal.invert _ p = V at *
    omega

end Refine.Glaze
