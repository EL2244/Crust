import Graupel.Outside.Statement.Phases
/-! # Tests on phases: a form in the class, figures and controls

The form has the sizes of s1: 1,280 secrets, each among the nine integers from -4 to 4. It is a toy and no scheme. A
ciphertext is a linear form in the secrets, and its phase is the form's value. -/
noncomputable section
namespace Graupel.Outside.Phases
open Classical Finset Common
open scoped ENNReal

/-- A ciphertext (v, b) has the phase ⟨v, x⟩ + b. -/
abbrev Lin := (Fin 1280 → ℤ) × ℤ
abbrev Secrets := Fin 1280 → Fin 9
/-- The public data of a run are its true ciphertext, and R = 3. -/
abbrev formWith (shift : ℤ → Fin 1280 → Fin 9 → Lin) : Form 1280 9 where
  Public := Lin
  Ct := Lin
  Phase := ℤ
  candidate _ a := a.val - 4
  distinct _ _ _ e := Fin.ext (by simpa using e)
  truth u := u
  draw _ := pure 3
  shift _ := shift
/-- d_{j,a} has R at place j and -a R at the last place. -/
def honestShift (R : ℤ) (j : Fin 1280) (a : Fin 9) : Lin := (Pi.single j R, -(a.val - 4) * R)
def phaseOf (x : Secrets) : Lin →+ ℤ :=
  .mk' (fun c => ∑ j, c.1 j * ((x j).val - 4) + c.2) fun c c' => by simp [add_mul, sum_add_distrib]; ring
variable {shift : ℤ → Fin 1280 → Fin 9 → Lin} (ν : PMF Lin) (x : Secrets)
/-- Each run draws its true ciphertext u from ν. verdict c u is the distribution of the event when c is handed out. -/
abbrev signers (verdict : Lin → Lin → PMF Bool) : Signers (formWith shift) where
  World := Lin
  secret := x
  phase := phaseOf x
  start _ := ν.map fun u => (u, u)
  finish c u := (verdict c u).map (·, u)
/-- A test on phases: the event has the distribution near if the phase lies within 1 of the true one, and far if not. -/
abbrev onPhases (near far : PMF Bool) : Signers (formWith shift) :=
  signers ν x fun c u => if |phaseOf x c - phaseOf x u| ≤ 1 then near else far
/-- A test on bytes: the event happens on the true ciphertext alone. -/
abbrev onBytes : Signers (formWith shift) := signers ν x fun c u => pure (decide (c = u))

/-- The three conditions can be met, at β = 1, for all secrets and all chances p and ε: by coins of these chances. So they
are met at p = 1 or 1/2 with ε = 2 ^ (-199). -/
def Met : Prop := (∀ ν x near far, let S := onPhases (shift := honestShift) ν x near far
    S.Linear 1 ∧ S.Forgiving 1 (near true).toReal ∧ S.Sensitive 1 (far true).toReal) ∧
  ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ coin : PMF Bool, (coin true).toReal = p
/-- The bound on runs is reached. At p = 1 and ε = 0 the first attack finds all secrets for sure, in exactly the sum of their
places plus 1,280 runs, which is 11,520 if each secret is the last candidate. -/
def Reached : Prop := ∀ ν x K w, let S (x : Secrets) := onPhases (shift := honestShift) ν x (pure true) (pure false)
  (S x).outcome (cycling (K + 1)) w = pure (fun j => some (x j), ∑ j, ((x j).val + 1)) ∧
  runs ((S fun _ => 8).outcome (cycling (K + 1)) w) = 11520
/-- The figures at these sizes, for each form in the class with ε = 2 ^ (-199). At p = 1 the first attack takes 11,520 runs
or fewer in the mean and one cycle is enough. At p = 1/2 it takes 23,040 or fewer. For uniform secrets the means are
6,400 and 17,920. At p = 1/2 the second attack with r = 800 misses with chance 2 ^ (-128) or less. -/
def Figures : Prop :=
  (∀ (Φ : Form 1280 9) (S : Signers Φ) (β : ℝ) (w : S.World), S.Linear β → S.Sensitive β (1 / 2 ^ 199) →
    (S.Forgiving β 1 → ∀ K, let l := S.outcome (cycling (K + 1)) w
      runs l ≤ 11520 ∧ chance l (fun y => ∃ j, y j ≠ some (S.secret j)) ≤ 1 / 2 ^ 185) ∧
    (S.Forgiving β (1 / 2) → (∀ K, runs (S.outcome (cycling K) w) ≤ 23040) ∧
      chance (S.outcome (cycling 111) w) (fun y => ∃ j, y j ≠ some (S.secret j)) ≤ 1 / 2 ^ 100 ∧
      chance (S.outcome (voting 800 (800 * (1 / 2 + 1 / 2 ^ 199) / 2)) w) (fun y => ∃ j, y j ≠ some (S.secret j)) ≤ 1 / 2 ^ 128)) ∧
  ∀ (Φ : Form 1280 9) (S : Secrets → Signers Φ) (β : ℝ) (K : ℕ) (w : ∀ x, (S x).World),
    let mean := mean (unif _) fun x => runs ((S x).outcome (cycling K) (w x))
    ((∀ x, (S x).secret = x ∧ (S x).Linear β ∧ (S x).Forgiving β 1) → mean ≤ 6400) ∧
    ((∀ x, (S x).secret = x ∧ (S x).Linear β ∧ (S x).Forgiving β (1 / 2)) → mean ≤ 17920)
/-- Control for (S). If the event always happens, (L) and (F) hold at p = 1, and the first attack names a wrong candidate
for sure unless each secret is the first candidate. -/
def WithoutS : Prop := ∀ ν x K w, x ≠ 0 → let S := onPhases (shift := honestShift) ν x (pure true) (pure true)
  S.Linear 1 ∧ S.Forgiving 1 1 ∧ chance (S.outcome (cycling (K + 1)) w) (fun y => ∃ j a, y j = some a ∧ a ≠ x j) = 1
/-- Control for (L). If each d_{j,a} is 0, (F) and (S) hold at p = 1 and ε = 0, and the first attack errs in the same way. -/
def WithoutL : Prop := ∀ ν x K w, x ≠ 0 → let S := onPhases (shift := fun _ _ _ => 0) ν x (pure true) (pure false)
  S.Forgiving 1 1 ∧ S.Sensitive 1 0 ∧ chance (S.outcome (cycling (K + 1)) w) (fun y => ∃ j a, y j = some a ∧ a ≠ x j) = 1
/-- Control for (F). Under a test on bytes (L) and (S) hold at ε = 0, and (F) fails for each p > 0. A run does not depend
on the secrets, whatever the evaluator hands out, and each attack names uniform secrets with chance 9 ^ (-1280). -/
def WithoutF : Prop := ∀ ν w, let S (x : Secrets) := onBytes (shift := honestShift) ν x
  (∀ x, (S x).Linear 1 ∧ (S x).Sensitive 1 0 ∧ ∀ p > 0, ¬ (S x).Forgiving 1 p) ∧
  (∀ x x' hand w', (S x).run hand w' = (S x').run hand w') ∧
  ∀ X : Attack 1280 9 Secrets, mean (unif _) (fun x => chance ((S x).outcome X w) (· = x)) = (9 ^ 1280)⁻¹
end Graupel.Outside.Phases
