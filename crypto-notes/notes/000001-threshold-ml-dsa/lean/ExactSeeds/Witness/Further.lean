import ExactSeeds.Proof.FurtherSizes
import ExactSeeds.Proof.FurtherWritten
import ExactSeeds.Statement.Carried
import ExactSeeds.Witness.Wide
import ExactSeeds.Witness.Game
/-! # Witnesses for the sizes, the premise on the matrix and the step to the standard -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Common.Regularity Online Further Proof
open scoped BigOperators

/-- Witness: for each `f ≤ 12` some matrix meets the premise on the matrix. -/
theorem regular_exists {f : ℕ} (hf : f ≤ 12) : ∃ A, Further.Regular ((f + 1) * 1023) A := by
  by_contra h
  have := usual f hf
  rw [expect_congr rfl fun A _ => if_neg fun c => h ⟨A, c⟩, expect_const univ_nonempty] at this
  exact absurd this (by norm_num)

/-- Control: the zero matrix does not meet the premise, and there the middle term of the ordinary game is 1 from one attempt on,
so the bound on forgery says nothing. -/
theorem zero_not_regular (S : Setting) {N : ℕ} (hN : 1 ≤ N) :
    ¬ Further.Regular S.B 0 ∧ min 1 ((N : ℝ) * S.term 0) = 1 := by
  have w := wide_zero S.B
  have f0 := Terms.fine_nonneg 0
  have k0 := Terms.kept_nonneg 0
  have c0 := Terms.carried_nonneg S 0
  have small : (1 : ℝ) / 2 ^ 80 ≤ 1 / 2 := by norm_num
  have t : 1 ≤ S.term 0 := by unfold Setting.term; linarith
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨fun h => by rw [Further.Regular] at h; linarith, min_eq_left (by nlinarith)⟩

/-- If a pass signs with a chance `p` from `1/5.14` to 0.1954, then `8/(1 - (1 - p)^8)` lies between 9.7 and 9.73. This is the mean
count of attempts for a signature, if eight independent attempts are spent at once. -/
theorem eight_count {p : ℝ} (h0 : 1 / 5.14 ≤ p) (h1 : p ≤ 0.1954) :
    9.7 ≤ 8 / (1 - (1 - p) ^ 8) ∧ 8 / (1 - (1 - p) ^ 8) ≤ 9.73 := by
  have a : (0.8046 : ℝ) ^ 8 ≤ (1 - p) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
  have b : (1 - p) ^ 8 ≤ (1 - 1 / 5.14 : ℝ) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
  have a' : (0.1754 : ℝ) ≤ 0.8046 ^ 8 := by norm_num
  have b' : (1 - 1 / 5.14 : ℝ) ^ 8 ≤ 0.1772 := by norm_num
  rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

/-- Control: from `9.7 · 2^64` attempts on the factor is above 1.1, so the figure 1.07 does not serve for eight attempts at once. -/
theorem eight_above (f N : ℕ) (carry : Bool) (hN : 9.7 * 2 ^ 64 ≤ (N : ℝ)) : 1.1 < (⟨design, f, carry⟩ : Setting).theta ^ N := by
  obtain ⟨lo, hi⟩ := delta_between
  have d0 := designDelta.1
  have d1 : design.delta ≤ 1 / 2 := hi.trans (by norm_num)
  have t : 1 + 5 / 4 * design.delta ≤ (⟨design, f, carry⟩ : Setting).theta := by
    show _ ≤ (1 + design.delta / 4) / (1 - design.delta)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have b := one_add_mul_le_pow (a := 5 / 4 * design.delta) (by linarith) N
  have e : 9.7 * 2 ^ 64 * (5 / 4 * (0.5653 / 2 ^ 70)) ≤ (N : ℝ) * (5 / 4 * design.delta) :=
    mul_le_mul hN (by linarith) (by positivity) (Nat.cast_nonneg _)
  have g : (0.1 : ℝ) < 9.7 * 2 ^ 64 * (5 / 4 * (0.5653 / 2 ^ 70)) := by norm_num
  linarith [pow_le_pow_left₀ (by linarith) t N]

theorem no_left {α : Type} {R : Empty ⊕ Bytes → Type} (p : Prog (Empty ⊕ Bytes) R α) : p.Calls Sum.isLeft 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih =>
    rcases x with x | x
    · exact x.elim
    · exact ⟨le_rfl, ih⟩
/-- A limit: under fixed functions, where the security claims are stated, the count of hash calls holds with 0. -/
theorem hashes_void (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (L : ℕ) (B : Forger (.plain H e)) (pk) :
    (toStock (.plain H e) S L B pk).Calls Sum.isLeft 0 := no_left _

section Written
open Fips204 Fips204.Derived
/-- With no room for ExpandS, no forger has a chance against the standard. -/
theorem written_zero (X : Xof) {b : Bound} (hk : b.bounded = 0) (strong : Bool) (F : Fixed.Forger) :
    Fixed.chance X b strong false F = 0 := by
  have none (xi : Bytes) : keyGenInternal ml65 X b xi = Option.none := by
    have s (r : Bytes) : expandS ml65 X b r = Option.none := by
      have : ∀ x, rejBoundedPoly ml65 X b x = Option.none := fun x => by simp [rejBoundedPoly, first256, Xof.h, hk]
      simp [expandS, every, this]
      exact fun _ => ⟨0, by decide⟩
    simp only [keyGenInternal, s]
    cases expandA ml65 X b _ <;> rfl
  have : Fixed.chance X b strong false F = Env.closed.Pr (sample (unif (Fin 32 → Fin 256)) >>= fun xi =>
      Fixed.realAt X b strong false F ((keyGenInternal ml65 X b (List.ofFn xi)).getD ([], []))) := by cases strong <;> rfl
  rw [this, Fixed.pr_val, Fixed.val_sample]
  simp only [none, Option.getD_none, Fixed.realAt_empty, PMF.bind_const]
  simp [PMF.pure_apply]
/-- Control: for all fixed functions and a bound with no room for ExpandS, which meets the premises at 814 passes, the standard has
no forger while a forger with no attempt wins the online game surely. So the chance of a forgery
against the standard does not bound the game alone. -/
theorem written_split (X : Xof) (f : ℕ) (carry strong : Bool) : ∃ b : Bound, b.tries = 813 + 1 ∧ b.ball ≤ 256 ∧
    design.delta < 1 ∧ (∀ F, Fixed.chance X b strong false F = 0) ∧ ∃ B : Forger (Fixed.plain X b), Starts _ B 0 ∧
      (Fixed.plain X b).Pr (game _ ⟨design, f, carry⟩ strong B) = 1 :=
  ⟨⟨221, 0, 298, 814⟩, rfl, by decide, designDelta.2.trans_lt (by norm_num), written_zero X rfl strong,
    solver _ _, solver_starts _ _ 0, solver_wins _ _ _ strong⟩
end Written
end ExactSeeds.Witness
