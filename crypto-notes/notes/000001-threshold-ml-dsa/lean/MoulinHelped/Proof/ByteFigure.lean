import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Model.ReductionConcrete
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Model.Bytes.MixedQueries
import MoulinMajority.Model.Reduction
import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Proof.Packed.Base
open Common Moulin.Proof.Box MoulinMajority MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped _root_.Real
open Common (Gains Sends)
open Moulin.Proof.Box (Ora X)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type}

theorem near_final {c x kems X E Z B₁ B₂ x₀ : ℝ} (h : Near c (x + kems) X E) (c0 : 0 ≤ c) (hX : X ≤ x₀)
    (hE : x + E ≤ B₁ + B₂) (hk : kems ≤ Z) : c ≤ (x₀ + √(Z + B₁ + B₂)) ^ 2 := by
  unfold Near at h
  have s : √(x + kems + E) ≤ √(Z + B₁ + B₂) := Real.sqrt_le_sqrt (by linarith)
  have : √c ≤ x₀ + √(Z + B₁ + B₂) := by linarith
  calc c = √c ^ 2 := (Real.sq_sqrt c0).symm
    _ ≤ (x₀ + √(Z + B₁ + B₂)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2

theorem staged_fresh (v : Gains) (n0 n1 K : ℕ) :
    ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1).freshE 1 K = v.freshE 2 (K + n1 + n0) ∧
    ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1).freshX 1 K = v.freshX 2 (K + n1 + n0) := by
  constructor <;> funext m μ <;> simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero]

theorem staged_collide (v : Gains) (n0 x : ℕ) (μ : ℝ) :
    (((v.under (2 * ·) n0).under id 0).under (max · 1) 0).collide 1 x μ = v.collide 2 (x + n0) μ := by
  simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero]

theorem core_mixed (C : Caps) (q d h n0 n1 K : ℕ) (D : Reduction.Inner) :
    coreBound C Chain.law21 (((((Mix.mixed q d h).under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D =
      coreBound C Chain.law21 (Gains.quantum (2 * q) d (2 * h)) (K + n1 + n0) D := by
  have e1 : (Mix.mixed q d h).freshE 2 (K + n1 + n0) = (Gains.quantum (2 * q) d (2 * h)).freshE 1 (K + n1 + n0) := by
    funext m μ; simp only [Mix.mixed, Gains.quantum]; push_cast; ring_nf
  have e2 : (Mix.mixed q d h).freshX 2 (K + n1 + n0) = (Gains.quantum (2 * q) d (2 * h)).freshX 1 (K + n1 + n0) := by
    funext m μ; simp only [Mix.mixed, Gains.quantum]; push_cast; ring_nf
  unfold coreBound
  rw [(staged_fresh _ n0 n1 K).1, (staged_fresh _ n0 n1 K).2, e1, e2]

theorem core_counted (C : Caps) (q n0 n1 K : ℕ) (D : Reduction.Inner) :
    coreBound C Chain.law21 (((((Gains.counted q).under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D ≤
      coreBound C Chain.law21 (Gains.quantum (2 * q) 0 0) (K + n1 + n0) D := by
  have e : (Gains.counted q).freshE 2 (K + n1 + n0) = (Gains.quantum (2 * q) 0 0).freshE 1 (K + n1 + n0) := by
    funext m μ; simp only [Gains.counted, Gains.quantum]; push_cast; ring_nf
  have x0 : (Gains.counted q).freshX 2 (K + n1 + n0) C.opens Chain.eCell = 0 := rfl
  have x1 : 0 ≤ (Gains.quantum (2 * q) 0 0).freshX 1 (K + n1 + n0) C.opens Chain.eCell := Real.sqrt_nonneg _
  unfold coreBound
  rw [(staged_fresh _ n0 n1 K).1, (staged_fresh _ n0 n1 K).2, e, x0]
  have := Chain.dithered_nonneg
  dsimp only
  gcongr
  exact Real.rpow_nonneg (by unfold Chain.law21; positivity) _

theorem pair_small {X : ℝ} (x0 : 0 ≤ X) (hx : X ≤ 2 ^ 182) : X * (X - 1) / 2 * (1 / 2 ^ 512) ≤ 1 / 2 ^ 140 := by
  have : X * (X - 1) ≤ (2 ^ 182) ^ 2 := by nlinarith
  calc X * (X - 1) / 2 * (1 / 2 ^ 512) ≤ (2 ^ 182) ^ 2 / 2 * (1 / 2 ^ 512) := by gcongr
    _ ≤ 1 / 2 ^ 140 := by norm_num

theorem chance_nonneg (Γ : Game (Party G → Bytes) (ByteMove.Reply (G := G)) α) (A : ByteAdversary G α) : 0 ≤ Γ.chance A :=
  ENNReal.toReal_nonneg

end MoulinHelped.Byte
