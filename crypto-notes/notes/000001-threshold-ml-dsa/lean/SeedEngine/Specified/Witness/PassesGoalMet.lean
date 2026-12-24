import SeedEngine.Specified.Witness.Size
import SeedEngine.Specified.Witness.PassesGoalOracle
import SeedEngine.Specified.Witness.PassesGoalFresh
import SeedEngine.Specified.Witness.PassesGoalControl
import SeedEngine.Specified.Witness.PassesGoalSide
import SeedEngine.Specified.Proof.JoinPrice
/-! # Numbers for the ideal world of the whole engine, wherever the premises at the sizes of the specification hold

No term of a solver is left open. The keyed functions, the hashes of the set-up, the KEM and the cipher are any. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common
open SeedEngine.Setting (Counts)
open Setup.Setting (Serves Hedging freshOpens freshSimulator)
open Streaming Dealing
open scoped ENNReal

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) (X : E.Profile)
  (M : E.Program → E.Matching) (I : Intake E) (p : E.Plan) (wrap : E.H → ℕ → E.Msg → E.Str) (τ : P.Terms) (run : P.H → P.Id)
  (s : Specified.Sizes) (N : Counts) (n m k : ℕ)

/-- What the honest run of a plan does in the ideal world of `Whole` and `WholeOracle`, for the one hidden seed of `C⁺`. -/
structure InGoal : Prop where
  /-- From a dealer it passes but for `2⁻¹¹⁹`, with corrupt targets that run honest code. -/
  dealt : ∀ F D z, 1 - 1 / 2 ^ 119 ≤ goal T X I F Post.opens (dealtSimulator D) {E.plus} M (Done p <$> dealtRun T X F p wrap D τ run z)
  /-- It is an environment of `WholeOracle` with at most `2⁵²` calls of the function, and it passes in the mean. -/
  oracle : ∀ (D : Dealing P) z, ∃ A : Caller S P D.Post Post.Ans Prop, (∀ F, A.at F = Done p <$> dealtRun T X F p wrap D τ run z) ∧
    (∀ F, Counted (A.at F) N n m) ∧ A.Calls Sum.isRight (2 ^ 52) ∧ A.Calls (fun | .inl (.inl (.inl c)) => c.deals | _ => false) 1 ∧
    A.Calls (fun | .inl (.inl (.inl c)) => c.hashes | _ => false) 0 ∧
    1 - 1 / 2 ^ 119 ≤ overF S P fun F => goal T X I F Post.opens (dealtSimulator D) {E.plus} M (A.at F)
  /-- From a KEM it passes but for `2⁻¹¹⁹`, among honest holders. -/
  fresh : E.corrupt = ∅ → ∀ F W (D : Hedging W) c₀ z,
    1 - 1 / 2 ^ 119 ≤ goal T X I F (freshOpens D) (freshSimulator D) {E.plus} M (Done p <$> freshRun T X p wrap D τ run c₀ z)
  /-- Control: with no deal it passes with a chance of at most `2⁻¹¹⁹`. -/
  idle : ∀ F D z, goal T X I F Post.opens (dealtSimulator D) {E.plus} M
    (Done p <$> jointRun X p wrap (pure none) (shownAnswers T F D) (fun j => run (T.same j)) z) ≤ 1 / 2 ^ 119
  /-- For the event that the run from a dealer fails, the counts hold and the whole right side of `Whole` is at most `2⁻¹¹⁸` and twice the price of counter mode. -/
  side : ∀ (L : Form S P) (D : Dealing P) z, Fintype.card D.Fresh = 2 ^ 512 →
    let A := (¬ Done p ·) <$> dealtRun T X L.fn p wrap D τ run z
    Counted A N n m ∧ A.Calls (Top.mark Act.brings) k ∧
    goal T X I L.fn Post.opens (dealtSimulator D) {E.plus} M A + dealtTerms D (above T X I L.fn A) 1 + dealtCost D 1 0 + price Y X s N n m +
      |L.terms T X I Post.opens (dealtSimulator D) {E.plus} A k| + L.squares {E.plus} k ≤ 1 / 2 ^ 118 + 2 * L.squares {E.plus} k

variable {T X M I p wrap τ run s N n m k}

set_option exponentiation.threshold 600 in
/-- This holds for each plan of honest code at such sizes. -/
theorem Met.inGoal (met : Met S P X M s N n m) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) (fit : T.fits τ)
    (inj : Set.InjOn run (P.holders τ)) (small : p.calls * (p.prog.nodeChance + .ofReal s.η) ≤ .ofReal (1 / 2 ^ 128)) {j} (hj : p.Honest j)
    (names : Fintype.card P.Dg = 2 ^ 512) (few : (p.prog.last + 2) * labels E 0 ≤ 2 ^ 52)
    (counted : ∀ {B β : Type} {RB : B → Type} (pre : Prog B RB β) known run z (f : Outcome E → Prop),
      let A : Joint S P B RB Prop := f <$> jointRun X p wrap pre known run z
      Counted A N n m ∧ A.Calls (Top.mark Act.brings) k) : InGoal T X M I p wrap τ run s N n m k := by
  have pr := met.price Proof.priceAtSize
  have inj' : Set.InjOn run ↑(P.holders τ \ P.corrupt) := inj.mono (coe_subset.2 sdiff_subset)
  have pos : (0 : ℝ) ≤ 1 / 2 ^ 128 := by positivity
  have num : (1 : ℝ) / 2 ^ 128 + (1 / 2 ^ 120 + 1 / 2 ^ 128) ≤ 1 / 2 ^ 119 := by norm_num
  refine ⟨fun F D z => ?_, fun D z => ?_, fun hon F W D c₀ z => ?_, fun F D z => ?_, fun L D z fresh => ⟨(counted ..).1, (counted ..).2, ?_⟩⟩
  · have := (dealt_goal T F D met.premises met.within fits no hw fit inj' z pos small).2 N n m (counted ..).1
    linarith
  · obtain ⟨A, e, a, b, c, d⟩ := dealt_oracle T D met.premises met.within fits no hw fit inj' z pos small
    have hN (F) : Counted (A.at F) N n m := e F ▸ (counted ..).1
    have := d N n m hN
    exact ⟨A, e, hN, a.mono few, b.of_le (by rintro (((_ | _) | _) | _) h <;> exact h), c.of_le (by rintro (((_ | _) | _) | _) h <;> exact h),
      by linarith⟩
  · have := (fresh_goal T F D c₀ hon met.setup met.premises fits no hw fit inj z pos small).2 N n m (counted ..).1
    linarith
  · have := goal_le (I := I) T F Post.opens (dealtSimulator D) met.premises met.within
      (met.premises.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1.shape hj none
      (counted (pure none) (shownAnswers T F D) (fun j => run (T.same j)) z (Done p)).1
    linarith
  · refine (dealt_side met.premises met.within fits no hw pos small D fit inj' z L (counted ..).1 (counted ..).2).trans ?_
    have : dealtCost D 1 0 ≤ 1 / 2 ^ 128 := by rw [dealtCost, fresh, names]; norm_num
    have : 5 * ((1 : ℝ) / 2 ^ 128) + 2 * (1 / 2 ^ 120 + 1 / 2 ^ 128) ≤ 1 / 2 ^ 118 := by norm_num
    linarith

end SeedEngine.Specified.Witness.Size
