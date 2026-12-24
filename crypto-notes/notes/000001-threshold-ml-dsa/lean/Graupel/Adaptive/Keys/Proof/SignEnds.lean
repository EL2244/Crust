import Graupel.Adaptive.Keys.Proof.SignEndsCore
import Graupel.Adaptive.Keys.Proof.SignPlan
import Graupel.Adaptive.Whole.Proof.SignChain
import Graupel.Proof.IdealKeygen.LowEnding
import Graupel.Proof.Tamper.Release.Core
import Graupel.Proof.Tamper.Release.Ending
open Common.Hop
/-! # After influenced keys: the static games end in key-only forgery -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Real Common Graupel.Falls Graupel.Proof
open Common (Game Gains)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eSmooth)
open Graupel.Tamper (any ora)

/-- A change that draws from a point is a change that draws nothing. -/
theorem chance_sure {I Q α D β : Type} {R : Q → Type} (Γ : Game I R α) (o no) (μ : D → Γ.σ → PMF β) (a : D → Γ.σ → β)
    (e : ∀ d s, μ d s = .pure (a d s)) (f : β → Γ.σ → Γ.σ) (A) :
    Game.chance (Tamper.late Γ o no false fun d s => (fun b => (true, f b s)) <$> sample (μ d s)) A =
      Game.chance (Tamper.late Γ o no false fun d s => pure (true, f (a d s) s)) A := by
  obtain rfl : μ = fun d s => .pure (a d s) := funext₂ e
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Alike.fixed_eq ?_ _)
  refine ((Alike.bind_right _ fun y => (Alike.serve_host _ (fun x s => ?_) _).bind_left _).serve_left ..).fmap _
  rcases x with x | d
  · exact .refl _
  · obtain ⟨_ | b, s⟩ := s
    exacts [Alike.sure (a d s) fun b => .ret ((), some true, f b s), .refl _]
set_option exponentiation.threshold 6000 in
/-- The terms of the last hops lie in the term for the rejection test, at the opening and at a release. -/
theorem folded {a b c p y : ℝ} {n : ℕ} (top : n ≤ 2 ^ 256) (y0 : 0 ≤ y) (c0 : 0 ≤ c) (h13 : a ≤ phi ^ caps.tries * b + eSmooth)
    (h14 : b ≤ proved.CG * c ^ (1 - 1 / 450 : ℝ) + proved.est) (h15 : c ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * p) :
    let v := Gains.counted n; let loop := max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
    (p ≤ y + loop → a ≤ rejection (1 * y)) ∧
    (p ≤ LastMessage.unseen * (√(y + v.freshE 1 (Sign.own caps) caps.tries eCell) + v.freshX 1 (Sign.own caps) caps.tries eCell) ^ 2 +
      (loop + 1 / 2 ^ 198) → a ≤ rejection (2 ^ (1.21 : ℝ) * y)) := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n1 : (n : ℝ) ≤ 2 ^ 256 := by exact_mod_cast top
  have small : eSmooth ≤ 1 / 2 ^ 150 := by unfold eSmooth; norm_num
  have loop : max 0 ((Gains.counted n).search 1 (Sign.own caps) (1 / 2 ^ 512)) ≤ 1 / 2 ^ 250 := by
    refine max_le (by positivity) ?_
    simp only [Gains.counted, Sign.own, caps]
    push_cast; linarith
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rw [one_mul]
    exact (Signer.three h13 h14 h15 c0 l).trans ((add_le_add_right small _).trans (Graupel.rejection_le y0 (le_max_left ..) loop))
  · have e0 : 0 ≤ (Gains.counted n).freshE 1 (Sign.own caps) caps.tries eCell :=
      (Signer.counted_positive n _ _ _ _ (by unfold eCell; positivity)).2.1
    have u := Signer.three h13 h14 h15 c0 (l.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold y0 e0) _) (add_assoc ..)))
    refine u.trans ((add_le_add_right small _).trans (LastMessage.rejection_le
      (mul_nonneg (rpow_nonneg zero_le_two _) y0) (by have := le_max_left (0 : ℝ); positivity) ?_))
    refine le_trans (add_le_add ?_ (add_le_add loop le_rfl)) (show 1 / 2 ^ 250 + (1 / 2 ^ 250 + 1 / 2 ^ 198) ≤ (1 / 2 ^ 197 : ℝ) by norm_num)
    simp only [Gains.counted, Sign.own, caps, eCell]
    push_cast; linarith
theorem ends_dealt : Ends dealt := fun rel X n b few top => by
  have v : (Gains.counted n).Bounds ora X := (Pass.meets _ _ _ _ _).1 X n b
  cases rel
  · refine (chance_sure (Two.Sign.tried caps engine .hidden) _ _ (fun d s => dealt.move d s.1) (fun (d : Near) s => d.move s.1)
      (fun _ _ => PMF.pure_map ..) (fun k s => (k, s.2)) X).trans_le ?_
    exact (folded top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (Tamper.hop13 X) (Tamper.hop14 X) (Tamper.hop15 X)).1
      (Tamper.ending X _ v few)
  · refine (chance_sure (Release.tried caps engine .hidden) _ _ (fun d s => dealt.move d s.1.1) (fun (d : Near) s => d.move s.1.1)
      (fun _ _ => PMF.pure_map ..) (fun k s => ((k, s.1.2), s.2)) X).trans_le ?_
    exact (folded top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (Tamper.Release.hop13 X) (Tamper.Release.hop14 X)
      (Tamper.Release.hop15 X)).2 (Tamper.Release.ending X _ (Signer.counted_positive n) v few)
theorem drawn_move : drawn.move = IdealKeygen.Drift.move := funext₂ fun _ _ => PMF.map_comp ..
theorem ends_drawn : Ends drawn := fun rel X n b few top => by
  have v : (Gains.counted n).Bounds ora X := (Pass.meets _ _ _ _ _).1 X n b
  cases rel
  · have e : (hidden false drawn).chance X = Game.chance (Opened.tried .hidden) X := by
      rw [hidden, if_neg nofun, drawn_move]
      exact IdealKeygen.chance_map (Two.Sign.tried caps engine .hidden) _ _ (fun (d : IdealKeygen.Drift) s => IdealKeygen.cutGamma s.1.s d.1)
        (fun d s γ => d.set γ s.1) (fun k s => (k, s.2)) X
    exact e.trans_le ((folded top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (Opened.hop13 X) (Opened.hop14 X) (Opened.hop15 X)).1
      (Opened.ending _ X _ v few))
  · have e : hidden true drawn = IdealKeygen.tried .hidden := by rw [hidden, if_pos rfl, drawn_move]; rfl
    rw [e]
    exact (folded top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (IdealKeygen.hop13 X) (IdealKeygen.hop14 X)
      (IdealKeygen.hop15 X)).2 (IdealKeygen.ending X _ (Signer.counted_positive n) v few)
end Graupel.Adaptive.After
