import Graupel.Moves.Quantum.Witness.FrontLog
import Graupel.Moves.Quantum.Witness.FrontSize
/-! # With calls in superposition: the limit of the raider with no move -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source}

theorem no_slots (σ back) (B : QuantumAdversary F S) : advSlots σ 0 back F S B = 0 :=
  sum_eq_zero fun e _ => absurd e.2.2 (by simp)
theorem unasked {c d P msg} (x i) : Law.Calls (isAsked F i) (raider F S c d [] P msg x) 0 :=
  Paths.around_paid (o := isAsked F i) (k := 0) le_rfl le_rfl (fun y => Paths.Walk.wary (y := y) (P := fun _ => True)
    (Paths.ending_paid (y := y) (r := 0) (P := P) (msg := msg) (z := fun _ => none) (f := fun z => ∑ i ∈ P, lagrange P i • (z (0, i)).elim 0 (shareOf ·.1))
      (a := 0) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl)) x
set_option exponentiation.threshold 300 in
attribute [local irreducible] Steady.limit raider probing Adaptive.After.Dealt.table Adaptive.After.Ideal.table Capped in
theorem small_of (probes : Probes) : Small := by
  have one {S D table E L kem} {F : Prims E L (Kem.CT kem)} {σ c d} {P : Finset Party} {msg j rel} (r : Reads F (probing F j (raider F S c d [] P msg)) D table) :
      let B := probing F j (raider F S c d [] P msg)
      Capped F B 1 1 4 (2 + #P) 0 0 ∧ (∀ ε δ γ q l h M u, limit F D table σ B rel ε δ γ q l h M 0 u = Sizes.size L 0 u ε δ γ q l h M) ∧
      (L.last ≤ 2 ^ 22 → ∀ δ γ, limit F D table σ B rel (2 ^ (-130.91 : ℝ)) δ γ 1 1 4 (2 + #P) 0 0 ≤ 2 ^ (-130.8 : ℝ)) := by
    obtain ⟨-, -, -, hash, caps, -⟩ := probes E L kem F S j (raider F S c d [] P msg)
    rw [Paths.no_collision] at hash
    have few := (card_le_univ P).trans_eq (Fintype.card_fin _)
    refine ⟨caps _ _ _ _ (Paths.counted E L kem F S c d ∅ 0 P msg).1 (.inr (.inr unasked)), fun ε δ γ q l h M u => ?_, fun line δ γ =>
      limit_le' r line le_rfl le_rfl le_rfl (by omega) (by simp) (by omega) (by simp [slots]) (by simp) (by simp [slots])
        (hash.trans_le (by positivity)) fun b => (no_slots ..).trans_le (by positivity)⟩
    rw [r, hash]
    simp only [Sizes.size, beside, under, finds, Sizes.found, no_slots, zero_add, sum_const, card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ => one ((mute.1 ..).2 ..).2, fun _ _ _ _ _ _ _ _ _ _ _ => one ((mute.2 ..).2 ..).2⟩
theorem twice_le (r : L.Place) : ∑ c, Moves.Control.twice r c ≤ 512 := by
  refine (sum_le_sum (g := fun c => (if c = 0 then 256 else 0) + if c = r then 256 else 0) fun c _ => ?_).trans (by simp [sum_add_distrib])
  unfold Moves.Control.twice; split_ifs <;> simp_all
set_option exponentiation.threshold 300 in
attribute [local irreducible] Steady.limit raider in
/-- The figure after one move, for a form B of the raider whose terms on IND-CCA are small. -/
theorem calm_le {D table σ c P₀ r msg rel q l u δ γ} {d : Change} {P : Finset Party} {B : QuantumAdversary F S} (reads : Reads F B D table)
    (same : advCollision F B.shadow = advCollision F (raider F S c d (calm P₀ r) P msg)) (hash : F.hash = kinds) (none' : d.handle = none)
    (later : 0 < r) (line : L.last ≤ 2 ^ 22) (hq : q ≤ 1) (hl : l ≤ 1) (hu : u ≤ 512) (δ₀ : δ ≤ 2 ^ (-174.8 : ℝ)) (γ₀ : γ ≤ 1 / 2 ^ 256)
    (adv : ∀ back, advSlots σ (Moves.Control.twice r) back F S B ≤ 1 / 2 ^ 200) :
    limit F D table σ B rel (2 ^ (-130.91 : ℝ)) δ γ q l 4 (1794 + #P) (Moves.Control.twice r) u ≤ 2 ^ (-130.8 : ℝ) :=
  have few := (card_le_univ P).trans_eq (Fintype.card_fin _)
  limit_le reads line hq hl le_rfl (by omega) (twice_le r) hu δ₀ γ₀
    (same.trans_le ((Paths.apart _ _ _ _ _ _ _ _ _ _ _ hash none' later).trans (by norm_num))) adv
end Graupel.Reshare.Moves.Steady.Control
