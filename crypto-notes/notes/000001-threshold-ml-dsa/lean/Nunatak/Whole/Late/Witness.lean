import Nunatak.Whole.Late.Main
import Nunatak.Whole.Bound.Witness.Late
/-! # The count of instances, the sizes of the header, and the terms of a forger that wins

The game is that of `Whole.Bound`, whose witnesses show that it can be won and lost and that the premises can be met. Here the
forger of `Bound.Witness.winnable` shows that a pair can meet, and `Witness.Keeps` follows its win down to the stock forger. No control
shows that the third clause of `Met` is needed. -/
noncomputable section
namespace Nunatak.Whole.Late.Witness
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairs)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

/-- **The instances number at most `n₁`**, all `n₁` count if all pairs do, and a pair that is fixed ahead has at most one. -/
theorem instances (J : Set ℕ) (n₁ k : ℕ) : (firsts J n₁).card ≤ n₁ ∧ firsts Set.univ n₁ = range n₁ ∧ (firsts {k} n₁).card ≤ 1 := by
  have mem (J : Set ℕ) (k : ℕ) : k ∈ Bound.pairs J n₁ ↔ k < n₁ ^ 2 ∧ k ∈ J := by simp only [Bound.pairs, mem_filter, mem_range]
  have sub (J : Set ℕ) : firsts J n₁ ⊆ range n₁ := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    have l := Nat.max_sq_add_min_le_pair k.unpair.1 k.unpair.2
    rw [Nat.pair_unpair] at l
    have := ((mem J k).1 hk).1
    exact mem_range.2 ((le_max_left _ k.unpair.2).trans_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)))
  refine ⟨(card_le_card (sub J)).trans_eq (card_range _), (sub _).antisymm fun j hj => mem_image.2 ⟨Nat.pair j 0, (mem _ _).2
    ⟨(Nat.pair_lt_max_add_one_sq j 0).trans_le (Nat.pow_le_pow_left ?_ 2), trivial⟩, by simp⟩,
    card_image_le.trans (card_le_one.2 fun a ha b hb => ((mem _ _).1 ha).2.trans ((mem _ _).1 hb).2.symm)⟩
  have := mem_range.1 hj
  omega
/-- **The count is not symmetric.** A target that is fixed at party `c + 1` has one instance, with any partner, and a target that is fixed at
party `c + 2` has all `n₁`. -/
theorem fixed {a n : ℕ} (ha : a < n) : firsts {k | k.unpair.1 = a} n = {a} ∧ firsts {k | k.unpair.2 = a} n = range n := by
  have lt {a b : ℕ} (ha : a < n) (hb : b < n) : Nat.pair a b < n ^ 2 :=
    (Nat.pair_lt_max_add_one_sq a b).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have mem (J : Set ℕ) (k : ℕ) : k ∈ pairs J n ↔ k < n ^ 2 ∧ k ∈ J := by simp only [pairs, mem_filter, mem_range]
  refine ⟨?_, subset_antisymm ?_ fun j hj => mem_image.2 ⟨Nat.pair j a, (mem _ _).2 ⟨lt (mem_range.1 hj) ha, by simp⟩, by simp⟩⟩
  · ext j; simp only [firsts, mem_image, mem, Set.mem_setOf_eq, mem_singleton]
    exact ⟨fun ⟨k, hk, e⟩ => e ▸ hk.2, fun e => ⟨Nat.pair a a, ⟨lt ha ha, by simp⟩, by simp [e]⟩⟩
  · rw [← (instances Set.univ n 0).2.1]
    exact image_subset_image fun k hk => (mem _ _).2 ⟨((mem _ _).1 hk).1, trivial⟩
/-- **The prices of the header**, with an advantage linear in the work, `2^128` calls and `2^64` signing requests. With the factor `2^35` the
stock forger's terms sum to 1 at `2^18` runs (181 bits) and at `2^13` runs (176 bits). At 181 bits the terms of MLWE pass `2^12` for one
instance. With no factor and MLWE at 257 bits, both kinds sum to less than `2^-32` at `2^20` runs. At work `2^157`, the 31 PRF terms of `2^40`
pairs lie between `2^-55` and `2^-54`, and one term a pair at 252 bits gives `2^-55`. The PRF terms pass `n₁ 2^-66` at `n₁ = 2^29`, and 1 at `2^48`. -/
theorem sizes : (2 : ℝ) ^ 18 * (2 ^ 128 * 2 ^ 35 / 2 ^ 181) = 1 ∧ (2 : ℝ) ^ 13 * (2 ^ 128 * 2 ^ 35 / 2 ^ 176) = 1 ∧
    (2 : ℝ) ^ 12 ≤ 3 * 2 ^ 64 * (2 ^ 128 / 2 ^ 181) ∧
    (2 : ℝ) ^ 20 * (2 ^ 128 / 2 ^ 181) + 2 ^ 20 * (3 * 2 ^ 64) * (2 ^ 128 / 2 ^ 257) < 1 / 2 ^ 32 ∧
    ((1 : ℝ) / 2 ^ 55 ≤ 2 ^ 40 * (31 * 2 ^ 157 / 2 ^ 256) ∧ (2 : ℝ) ^ 40 * (31 * 2 ^ 157 / 2 ^ 256) ≤ 1 / 2 ^ 54) ∧
    (2 : ℝ) ^ 40 * (2 ^ 157 / 2 ^ 252) = 1 / 2 ^ 55 ∧ (2 : ℝ) ^ 29 / 2 ^ 66 ≤ (2 ^ 29) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256) ∧
    (1 : ℝ) ≤ (2 ^ 48) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256) := by norm_num
/-- **The engine's terms over the instances** are at least `2^-46` at `2^20` runs, `2^59` joins, adoptions and dealer's answers and `2^128` calls of
the digest or the MAC. -/
theorem slips (F : Field₂) (b : Budget) (m r : ℕ) (h₁ : b.requests = 2 ^ 59) (h₂ : b.keys = 2 ^ 128) :
    1 / 2 ^ 46 ≤ ∑ _j ∈ firsts Set.univ (2 ^ 20), engineLoss F b m r := by
  have h := (Whole.Bound.Witness.slips F b m r h₁ h₂).1
  rw [show Whole.Bound.pairs Set.univ (2 ^ 20) = Finset.range ((2 ^ 20) ^ 2) by simp [Whole.Bound.pairs], Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h
  rw [(instances Set.univ (2 ^ 20) 0).2.1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at h ⊢
  linarith

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (H : Bytes → Out) (C : Wire.Code F M L)
/-- **A pair can meet**: the one term of `Reduces` keeps the win of the forger that follows key generation, on a pair from one run or two. -/
theorem one_term_large [EarlyRule] (strong : Bool) (a : Party) (ρ : Roles) : ∃ out, 1 - 3 * κ.fails - 1 / 2 ^ 252 ≤
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0}
      (onPair c D nm Mac prf expandA Keygen.Bind.byOracle (Bound.Witness.across c a)
        (Bound.Witness.follower (κ := κ) c D nm Mac prf expandA H a ρ out)) := by
  obtain ⟨out, h⟩ := Bound.Witness.win_single c e e' Fw D nm Mac prf expandA (Keygen.Bind.byOracle (κ := κ)) H C strong (.inl rfl) a ρ
  refine ⟨out, ?_⟩
  obtain ⟨s, g, -⟩ := Bound.Witness.met c D nm Mac prf expandA H (κ := κ) (F := F) (M := M) a ρ out 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have r := Late.reduces' H expandA G κ F M e e' L L' C D nm Mac Fw prf c Keygen.Bind.byOracle strong _ {Bound.Witness.across c a} 2 2 s
  have b := Bound.rare' H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong _ 20 2160 g
  rw [Bound.Witness.pairs_one ((by decide : ∀ c a : Party, Bound.Witness.across c a < 2 ^ 2) c a), Finset.sum_singleton] at r
  have x : (((2160 : ℕ) : ℝ) + 301 * (20 : ℕ)) ^ 2 / 2 ^ 512 + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 ≤ 1 / 2 ^ 252 := by norm_num
  linarith
end Nunatak.Whole.Late.Witness
