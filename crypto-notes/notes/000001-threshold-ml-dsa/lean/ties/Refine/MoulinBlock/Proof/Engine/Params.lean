import Refine.MoulinBlock.Proof.Engine.Base
import Refine.MoulinUnaided.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Engine.Bridge
/-! # src/engine/params.rs and src/engine/recent.rs, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (ChainIs top IntervalIs weight_facts weights_spec chain_plain chain_times times_spec eq_ok
  counts claim_modulus_spec product_bits_spec RecentIs recent_new position_spec)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.params
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
theorem chains : NOISE ⦃ c => ChainIs c 16 9062201101803 ⦄ ∧
    engine.long.params.PRODUCT_MASK ⦃ c => ChainIs c 45 10561089071334944582554298238593092402 ⦄ ∧
    engine.long.params.OPENING_TAIL ⦃ c => ChainIs c 51 1642492255488433999629502841505270534891003 ⦄ ∧
    KEY ⦃ c => ChainIs c 13 28143753123 ⦄ ∧ KEY_MASK ⦃ c => ChainIs c 15 881438214802 ⦄ ∧ MASK ⦃ c => ChainIs c 3 0 ⦄ ∧
    engine.long.params.PROJECTION_MASKS ⦃ a =>
      ChainIs a.val[0] 22 187917426909946968 ∧ ChainIs a.val[1] 5 5778 ∧ ChainIs a.val[2] 6 0 ⦄ := by
  obtain ⟨a, -, -, b, c, d, -⟩ := MoulinUnaided.Engine.chains
  refine ⟨a, ?_, ?_, b, c, d, ?_⟩
  · unfold engine.long.params.PRODUCT_MASK; exact chain_times _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · unfold engine.long.params.OPENING_TAIL; exact chain_times _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · unfold engine.long.params.PROJECTION_MASKS
    exact spec_bind (from_i64_spec _) fun _ a => spec_bind (chain_times _ _ (by decide) (by decide +kernel) (by decide)) fun _ b =>
      spec_bind (chain_plain _ (by decide)) fun _ c => (spec_ok _).2 ⟨⟨rfl, a, by decide, by decide, by decide +kernel⟩, b, c⟩
theorem tops : top 16 9062201101803 + 2 ^ 49 < 2 ^ 52 ∧ top 45 10561089071334944582554298238593092402 < 2 ^ 132 ∧
    top 51 1642492255488433999629502841505270534891003 < 2 ^ 149 ∧ top 13 28143753123 < 2 ^ 43 ∧
    top 15 881438214802 < 2 ^ 48 ∧ top 3 0 = 7440 ∧ top 22 187917426909946968 < 2 ^ 67 ∧ top 5 5778 < 2 ^ 21 ∧
    top 6 0 < 2 ^ 22 ∧ top 13 0 < 2 ^ 41 := by decide +kernel
/-- A small number times a power of two. -/
theorem scaled (k : U32) (x : U64) (h : k.val < 160 ∧ x.val < 2 ^ 13) :
    (do let p ← ring.int192.I192.pow2 k; ring.int192.I192.mul_u64 p x) ⦃ r => big r = x.val * 2 ^ k.val ⦄ := times_spec x k h
theorem intervals : engine.long.params.OPENING_INTERVAL ⦃ v => IntervalIs v (9 * 2 ^ 152) (9 * 2 ^ 136) ⦄ ∧
    KEY_INTERVAL ⦃ v => IntervalIs v (3 * 2 ^ 47) (17 * 2 ^ 15) ⦄ := by
  refine ⟨?_, MoulinUnaided.Engine.intervals.2⟩
  unfold engine.long.params.OPENING_INTERVAL
  rw [← LawfulMonad.bind_assoc]
  refine spec_bind (scaled _ _ (by decide)) fun _ a => ?_
  rw [← LawfulMonad.bind_assoc]
  exact spec_bind (scaled _ _ (by decide)) fun _ b => (spec_ok _).2 ⟨a, b⟩
theorem bounds : UPSILON ⦃ x => big x = Γ ⦄ ∧ THETA ⦃ x => big x = Θ ⦄ ∧ KEY_STEP_BOUND ⦃ x => big x = 27 * 2 ^ 38 ⦄ ∧
    RESPONSE_BOUND ⦃ x => big x = 4600 ⦄ ∧ KEY_RESPONSE_BOUND ⦃ x => big x = 27 * 2 ^ 45 ⦄ ∧
    OPENING_BOUND ⦃ x => big x = 19 * 2 ^ 151 ⦄ ∧ engine.long.params.SQUARES_BOUNDS ⦃ a =>
      ∀ i : Fin 3, big a.val[i.val]! = ![projCap true, 5 * 2 ^ 39, 3 * 2 ^ 42] i ⦄ := by
  obtain ⟨a, b, c, d, e, f, -⟩ := MoulinUnaided.Engine.bounds
  refine ⟨a, b, c, d, e, f, ?_⟩
  unfold engine.long.params.SQUARES_BOUNDS
  refine spec_bind (pow2_spec _ (by decide)) fun _ a => ?_
  rw [← LawfulMonad.bind_assoc]
  refine spec_bind (scaled _ _ (by decide)) fun _ b => ?_
  rw [← LawfulMonad.bind_assoc]
  refine spec_bind (scaled _ _ (by decide)) fun _ c => (spec_ok _).2 fun i => ?_
  fin_cases i
  exacts [a, b, c]
end Refine.MoulinBlock.Engine
