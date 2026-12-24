import Flurry.Proof.BudgetBound
/-! # The budget machine: runs that its rules allow, and a control for each rule

Two of three, with the budget 1, the peak load `2^32` and party 0 corrupt. Requests are numbers, each on all three parties,
so that `h = 2`, a reserve is `u = 2^30`, and each honest maker starts with two reserves. -/
namespace Flurry.Budget
open Finset Function
variable {n : ℕ} {I V : Type} (B : Board n I) (keeps : Rule → Bool)

/-- Each move of the list passes its tests, in order from `s`. -/
def Plays : State n I V → List (Move n I V) → Prop
  | _, [] => True
  | s, m :: ms => Ok B keeps s m ∧ Plays (next B keeps s m) ms
def small (D : Finset (Fin 3)) : Board 3 ℕ := ⟨2, 1, 2 ^ 32, {0}, D, fun _ => univ⟩
abbrev Run := List (Move 3 ℕ ℕ)
def u : ℕ := 2 ^ 30
def birth : Run := [.open 1 1, .open 2 2, .check 1, .check 2]
def sign (p q ct : ℕ) : Run := [.reveal p ct, .reveal q ct]
/-- Party `i` enters at the number `p` on `nu`, its process `q` gives `γ`, and `p` takes it. -/
def hand (q p : ℕ) (i : Fin 3) (nu γ : ℕ) : Run := [.enter p i nu, .give q i nu γ, .take p {i} fun _ => γ]
/-- Request 3 has the load 0, and every other request the peak. -/
def load (ct : ℕ) : ℕ := if ct = 3 then 0 else 2 ^ 32

/-! ## Witnesses -/
/-- After a crash of party 1, its new process takes a gift of party 2 beside one of the corrupt party, and both sign. -/
def crash : Run := birth ++ [.drop 1, .enter 3 1 7, .give 2 1 7 u, .take 3 {0, 2} fun _ => u] ++ sign 3 2 0
/-- After a planned restart of party 1 two requests complete, whose loads use the whole budget. -/
def planned : Run := birth ++ hand 1 3 1 7 (2 * u) ++ [.drop 1] ++ sign 3 2 0 ++ sign 3 2 1
/-- A request of load 0 is paid back, so two more complete. -/
def repaid : Run := birth ++ sign 1 2 3 ++ [.answer 1 3 0, .answer 2 3 0] ++ sign 1 2 0 ++ sign 1 2 1
def Completes (keeps : Rule → Bool) (D : Finset (Fin 3)) (r : Run) (F : Finset ℕ) : Prop :=
  let s := r.foldl (next (small D) keeps) .start
  Plays (small D) keeps .start r ∧ s.Loads (small D) load ∧ ∀ ct ∈ F, s.Done (small D) {0} ct
/-- The runs pass, and the bound is met with equality. -/
def Lives : Prop := Completes all univ crash {0} ∧ Completes all univ planned {0, 1} ∧ Completes all univ repaid {0, 1, 3} ∧
  weights (small univ) load {0, 1, 3} = 2 ^ 32 * (small univ).B

/-! ## Controls -/
/-- The makers in the control of a rule. -/
def makers : Rule → Finset (Fin 3) | .inside => {1, 2} | _ => univ
def play : Rule → Run
  | .single => birth ++ sign 1 2 0 ++ sign 1 2 1 ++ [.open 3 1, .open 4 2, .check 3, .check 4] ++ sign 3 4 2
  | .agreed => [.open 1 1, .check 1]
  | .signer => [.open 1 1]
  | .inside | .afford | .square => birth ++ sign 1 2 0 ++ sign 1 2 1 ++ sign 1 2 2
  | .settle => birth ++ sign 1 2 3 ++ [.answer 1 3 0, .answer 1 3 0, .answer 2 3 0, .answer 2 3 0] ++
      sign 1 2 0 ++ sign 1 2 1 ++ sign 1 2 2
  | .fresh => birth ++ hand 1 3 1 7 (2 * u) ++ hand 2 4 2 8 (2 * u) ++ sign 3 4 0 ++ sign 3 4 1 ++
      [.enter 5 1 7, .take 5 {1} fun _ => 2 * u, .enter 6 2 8, .take 6 {2} fun _ => 2 * u] ++ sign 5 6 2
  | .empty => birth ++ sign 1 2 0 ++ sign 1 2 1 ++ [.enter 3 1 7, .enter 4 2 8] ++ sign 3 4 2
  | .giver => .open 1 1 :: hand 1 3 1 7 u
  | .within => birth ++ sign 1 2 0 ++ sign 1 2 1 ++ hand 1 3 1 7 u ++ hand 2 4 2 8 u ++ sign 3 4 2
  | .pays => birth ++ hand 1 3 1 7 u ++ hand 2 4 2 8 u ++ sign 1 2 0 ++ sign 1 2 1 ++ sign 3 4 2
  | .tagged => birth ++ sign 1 2 0 ++ sign 1 2 1 ++
      [.enter 3 1 7, .take 3 {1} fun _ => u, .enter 4 2 8, .take 4 {2} fun _ => u] ++ sign 3 4 2
  | .once => birth ++ hand 1 3 1 7 (2 * u) ++ hand 2 4 2 8 (2 * u) ++
      [.take 3 {1} fun _ => 2 * u, .take 4 {2} fun _ => 2 * u] ++ sign 3 4 0 ++ sign 3 4 1 ++ sign 3 4 2
  | .largest => birth ++ sign 1 2 0 ++ sign 1 2 1 ++
      [.enter 3 1 7, .take 3 {0} fun _ => u, .enter 4 2 8, .take 4 {0} fun _ => u] ++ sign 3 4 2
/-- The run of `r` passes each test. It ends with three requests at the peak complete, or with a Reveal allowed before party 2
has opened. -/
def Breaks (r : Rule) (keeps : Rule → Bool) : Prop :=
  Completes keeps (makers r) (play r) {0, 1, 2} ∨ Plays (small (makers r)) keeps .start (play r) ∧
    let s := (play r).foldl (next (small (makers r)) keeps) .start
    (∃ p ≤ 3, Ok (small (makers r)) keeps s (.reveal p 0)) ∧ ¬ s.Whole (small (makers r))
/-- With the rule `r` off its run breaks a claim. With all rules on it does not. -/
def Controls : Prop := ∀ r : Rule, Breaks r (· != r) ∧ ¬ Breaks r all ∧ ¬ (Bounded (· != r) ∧ Whole (· != r))

/-! ## Proofs -/
instance (D) (s : State 3 ℕ ℕ) : Decidable (s.Whole (small D)) := by unfold State.Whole; infer_instance
instance (D) (s : State 3 ℕ ℕ) (ct) : Decidable (s.Done (small D) {0} ct) := by unfold State.Done; infer_instance
instance (D) (s : State 3 ℕ ℕ) (m) : Decidable (Ok (small D) keeps s m) := by cases m <;> unfold Ok <;> infer_instance
instance plays (D) : ∀ (s : State 3 ℕ ℕ) (r : Run), Decidable (Plays (small D) keeps s r)
  | _, [] => isTrue trivial
  | _, _ :: ms => @instDecidableAnd _ _ _ (plays D _ ms)
theorem load_le (D) (ct) : load ct ≤ (small D).E := by unfold load small; split_ifs <;> simp
instance (D) (s : State 3 ℕ ℕ) : Decidable (s.Loads (small D) load) :=
  decidable_of_iff _ (and_iff_right (load_le D)).symm
instance (D r F) : Decidable (Completes keeps D r F) := by unfold Completes; infer_instance
instance (r) : Decidable (Breaks r keeps) := by unfold Breaks; infer_instance
theorem Plays.reach {B : Board n I} {keeps} {r} {s : State n I V} (p : Plays B keeps s r) (h : Reach B keeps s) :
    Reach B keeps (r.foldl (next B keeps) s) := by
  induction r generalizing s with
  | nil => exact h
  | cons m ms ih => exact ih p.2 (h.step m p.1)
theorem lives : Lives := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp [weights, small, load]; norm_num
theorem broken {r keeps} (h : Breaks r keeps) : ¬ (Bounded keeps ∧ Whole keeps) := by
  rintro ⟨b, w⟩
  rcases h with ⟨p, l, d⟩ | ⟨p, ⟨q, -, ok⟩, n⟩
  · have := b _ _ _ (small (makers r)) {0} subset_rfl (by simp [small]) (by simp [small]) _ (p.reach .start) load l _ d
    simp [weights, small, load] at this; norm_num at this
  · exact n (w _ _ _ (small (makers r)) (by simp [small]) (by simp [small]) _ (p.reach .start) q 0 ok)
theorem controls : Controls := fun r =>
  have h : Breaks r (· != r) := by cases r <;> decide +kernel
  ⟨h, fun b => broken b holds, broken h⟩
end Flurry.Budget
