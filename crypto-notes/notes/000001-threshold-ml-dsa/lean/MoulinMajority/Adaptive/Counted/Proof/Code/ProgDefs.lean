-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgDefs`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Rep
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {S α : Type}

def reach (R : ℕ → ℕ → Fp × S) : ℕ → ℕ → Program S α → Program S α
  | n + 1, t, .step c k => reach R n (t + 1) (k ((List.range c.length).map (R t)))
  | _, _, p => p
@[simp] theorem reach_zero (R : ℕ → ℕ → Fp × S) (t) (p : Program S α) : reach R 0 t p = p := by cases p <;> rfl
@[simp] theorem reach_done (R : ℕ → ℕ → Fp × S) (n t) (b : α) : reach R n t (.done b) = .done b := by cases n <;> rfl
@[simp] theorem reach_fail (R : ℕ → ℕ → Fp × S) (n t) : reach R n t (.fail : Program S α) = .fail := by cases n <;> rfl
theorem reach_succ (R : ℕ → ℕ → Fp × S) : ∀ (n t) (p : Program S α), reach R (n + 1) t p = reach R 1 (t + n) (reach R n t p)
  | 0, _, p => by simp
  | n + 1, t, .step c k => by
    rw [reach, reach_succ R n, reach, show t + 1 + n = t + (n + 1) by omega]
  | _ + 1, _, .done _ => by simp
  | _ + 1, _, .fail => by simp
theorem reach_congr {R R' : ℕ → ℕ → Fp × S} : ∀ (n t) (p : Program S α), (∀ i, t ≤ i → i < t + n → R i = R' i) →
    reach R n t p = reach R' n t p
  | 0, _, _, _ => by simp
  | n + 1, t, .step c k, h => by
    rw [reach, reach, h t le_rfl (by omega)]; exact reach_congr n _ _ fun i a b => h i (by omega) (by omega)
  | _ + 1, _, .done _, _ => by simp
  | _ + 1, _, .fail, _ => by simp

def Claim.parts (c : Relation S) : List (S × S) × S × Option Bool := (c.pairs, c.v, c.mask)
def claim : _root_.Cost.Rep (Relation Fp) := fun c => _root_.Cost.both (many (_root_.Cost.both fp fp) 127) (_root_.Cost.both fp (maybe (sized 2))) (Claim.parts c)
def ahead (r : _root_.Cost.Rep α) : _root_.Cost.Rep (Program Fp α) := fun p w => match p with
  | .done b => w.fst = num 0 ∧ r b w.snd | .fail => w.fst = num 1 | .step c _ => w.fst = num 2 ∧ many claim (2 ^ 19) c w.snd
abbrev replies : _root_.Cost.Rep (ℕ → ℕ → Fp × Fp) := table (table (_root_.Cost.both fp fp))
def outs : _root_.Cost.Rep (Outputs Fp) := fun o w => table (maybe vecP) o.revealed w.fst ∧ table (table fp) o.shared w.snd ∧
  (∀ x k, 2 ^ 13 ≤ k → o.shared x k = 0) ∧ (∀ i, ∀ y ∈ o.revealed i, ∀ k, 2816 ≤ k → y k = 0) ∧
  ∀ i, 32 ≤ i → o.revealed i = none ∧ o.shared (.nonce i) = 0 ∧ o.shared (.cross i) = 0 ∧ o.shared (.noise i) = 0

end MoulinMajority.Adaptive.Code
