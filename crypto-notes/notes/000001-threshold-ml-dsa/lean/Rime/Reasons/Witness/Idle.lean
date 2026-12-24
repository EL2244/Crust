import Rime.Reasons.Statement
import Rime.Witness.Idle
/-! # Rime with reasons: the right side of the bound with numbers can be small

This is the witness of Rime/Witness/Idle.lean for the bound with numbers of Rime/Reasons/Statement.lean. The adversary
makes no call and no move, so it reads no reason, each advantage is 0 for any primitives, and the multiples of ε remain.
The witness shows nothing on an adversary that plays, and nothing at the four Gaussian rows with T = N. -/
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Common
open Model (setting signer counting)

/-- At each row with stock pieces or with T < N, and for each corrupt set of fewer than T parties, a world with toy
primitives meets the premises, the caps and δ = 0 at g runs of one party and r runs in all. Some adversary makes no call
and no move. For this adversary, at Q_h = 2^128 and Q_m = 2^93, for each d and both wins, the right side with the sum
over the honest parties is at most 2^-a, and the right side for the fixed party is at most 2^-b. The minimum in End
hides one of its two branches, so the last clause reads both: for the fixed party, the three advantages in End are 0 in
each run. -/
def IdleAt (g r a b : ℕ) : Prop := ∀ ρ ∈ allowed, ρ.dist = .uniform ∨ ρ.t < ρ.n →
  ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (U : _) (i : _) (w : _) (k : Model.Counts), (W.C = C ∧ W.h = h) ∧
    (W.qG = g ∧ k.qG = g ∧ W.qRun = r ∧ k.qRun = r) ∧ Premises (W := W) U i w k ∧ Capped W ∧ GivesUp W 0 ∧
    ∃ A : Adversary w, (∀ q, Calls A q ∧ Moves A q) ∧
      (∀ d weak, let ε := unit ρ (2 ^ 128) (2 ^ 93)
        ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U i (innerAt h A) ε
          (identityTerms (W := counting W h) 0 d (innerAt h A) ε (2 ^ 93)) ≤ 1 / 2 ^ a ∧
        partyTerms weak U i (direct A) ε (identityTerms 0 d (direct A) ε (2 ^ 93)) ≤ 1 / 2 ^ b) ∧
      ∀ m, stmsisAdv (selfTargetSolver 480 U i m (direct A)) = 0 ∧ nmaAdv (keyOnlyForger 480 U i m (direct A)) = 0 ∧
        stockMlweAdv (keyOnlyForger 480 U i m (direct A)) = 0

/-- The right sides at one counted run and five runs in all, and at 2^24 runs on both counts. -/
def IdleBound : Prop := IdleAt 1 5 116 118 ∧ IdleAt (2 ^ 24) (2 ^ 24) 74 77

open Rime.Witness.Idle in
theorem idleAt {g r a b : ℕ} (base : Rime.Witness.IdleAt g r a b) (x : ℝ)
    (hx : 85 + (r : ℝ) / 2 ^ 15 + 2 * 5 * (1 + r / 2 ^ 22) + g * (1001 / 1000 * r + 11) ≤ x)
    (ha : 5 * (x * (70001 / 10000 / 2 ^ 128)) ≤ 1 / 2 ^ a) (hb : x * (70001 / 10000 / 2 ^ 128) ≤ 1 / 2 ^ b) : IdleAt g r a b := by
  intro ρ hρ pass C h few hh
  obtain ⟨W, U, i, w, k, e, ⟨rfl, kg, rfl, kr⟩, p, cap, up, A, -⟩ := base ρ hρ pass C h few hh
  obtain ⟨-, tn, n5⟩ := sizes ρ hρ
  obtain ⟨f⟩ : Nonempty (Model.Output ρ W) := by
    generalize A (fun _ => none) = q
    induction q with
    | ret a => exact ⟨a⟩
    | draw u k ih => exact ih u.support_nonempty.some
    | ask y k ih =>
      rcases y with (y | y) | y
      · exact ih (0 : Wide.Stream)
      · exact ih (0 : B _)
      · cases y <;> first | exact ih () | exact ih none | exact ih false
  have q : Quiet (fun _ => pure f : Rime.Adversary w) := ⟨fun _ => trivial⟩
  have same : direct (w := w) (fun _ => pure f) = Rime.direct (w := w) fun _ => pure f := rfl
  have q' : Quiet (direct (w := w) fun _ => pure f) := by rw [same]; exact direct_quiet q
  obtain ⟨e0, e1⟩ := unit_le (tn.trans n5)
  have n : (ρ.n : ℝ) ≤ 5 := by exact_mod_cast n5
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have one : (85 + (W.qRun : ℝ) / 2 ^ 15 + 2 * ρ.n * (1 + W.qRun / 2 ^ 22) + W.qG * (1001 / 1000 * W.qRun + 11)) *
      unit ρ (2 ^ 128) (2 ^ 93) ≤ x * (70001 / 10000 / 2 ^ 128) := mul_le_mul (le_trans (by gcongr) hx) e1 e0 x0
  refine ⟨W, U, i, w, k, e, ⟨rfl, kg, rfl, kr⟩, p, cap, up, fun _ => pure f, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩,
    fun d weak => ⟨?_, ((party_eq U i q' pass weak d _ e0).trans_le one).trans hb⟩, fun m => end_zero (B := direct (w := w) fun _ => pure f) U i q' m⟩
  refine (sum_le_card_nsmul _ _ _ fun h' _ => (party_eq (W := counting W h') U i (inner_quiet q h') pass weak d _ e0).trans_le
    one).trans (le_trans ?_ ha)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (card_le_univ _).trans ((Fintype.card_fin _).trans_le n5)
theorem idleBound : IdleBound :=
  ⟨idleAt Rime.Witness.idleBound.1 112 (by norm_num) (by norm_num) (by norm_num),
    idleAt Rime.Witness.idleBound.2 (10011 / 10000 * 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)⟩
end Rime.Reasons.Witness
