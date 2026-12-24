import OracleKit.Games
import OracleKit.Round
/-! Cells of different widths. A run whose oracle returns only π x (H x) is a run against H. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Z M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [AddCommGroup Y] [AddCommGroup Z]

/-- The memory of the simulation holds the memory and the response registers of the run. -/
abbrev Wide (M Z : Type) (n : ℕ) := M × (Fin n → Z)
instance [Inhabited M] : Inhabited (Wide M Z n) := ⟨(default, 0)⟩
/-- The registers of the run inside those of the simulation. -/
def down (w : St Y (Wide M Z n) n T) : St Z M n T := (w.1, w.2.1)

/-- The step that gives u the amplitude of σ u. -/
def Op.perm (σ : Equiv.Perm (M × (Fin n → Y))) : Op X Y M C n T :=
  .act (fun _ => .of fun u' u => if σ u' = u then 1 else 0) fun _ => by
    ext u v
    rw [mul_apply, ← σ.symm.sum_comp, one_apply]
    by_cases k : u = v <;> simp [k, eq_comm (a := v)]
/-- A matrix on each factor. -/
def both {A B : Type} (V : Matrix A A ℂ) (U : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ := fun u' u => V u'.1 u.1 * U u'.2 u.2
theorem both_iso {A B : Type} [Fintype A] [Fintype B] {_ : DecidableEq A} {_ : DecidableEq B} {_ : DecidableEq (A × B)} {V : Matrix A A ℂ}
    {U : Matrix B B ℂ} (a : Vᴴ * V = 1) (b : Uᴴ * U = 1) : (both V U)ᴴ * both V U = 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have e : ((both V U)ᴴ * both V U) (x, y) (x', y') = (Vᴴ * V) x x' * (Uᴴ * U) y y' := by
    simp only [mul_apply, conjTranspose_apply, both, Fintype.sum_prod_type, sum_mul_sum, star_mul']
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e, a, b]
  by_cases k : x = x' <;> by_cases k' : y = y' <;> simp [one_apply, k, k']

variable (π : X → Y →+ Z)
/-- The oracle that returns π x (H x). -/
def narrow (H : X → Y) (x : X) : Z := π x (H x)
/-- The same step on the registers of the simulation. -/
@[reducible] def Op.wide : Op X Z M C n T → Op X Y (Wide M Z n) C n T
  | act V h => act (fun c => both (V c) 1) fun c => both_iso (h c) (by rw [conjTranspose_one, Matrix.one_mul])
  | round inp => round fun m => inp m.1
  | @read _ _ _ _ _ _ _ _ E _ f => read E fun w => f (down w)
  | @coin _ _ _ _ _ _ _ _ E _ μ Z b b0 le => coin E μ Z b b0 le
  | close Z => close Z
  | release Z => release Z
  | call a => call a
  | note l => note l
/-- The entry that the run sees: the answer to a call is cut. -/
def Op.back : (o : Op X Z M C n T) → (o.wide (Y := Y)).Out → o.Out
  | call a, y => π a y
  | act .., e | round _, e | @read _ _ _ _ _ _ _ _ _ _ _, e | @coin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, e
  | close _, e | release _, e | note _, e => e
/-- The inputs of a step. -/
def Op.inputs : Op X Z M C n T → M → Fin n → Option X | round inp => inp | _ => fun _ _ => none
/-- Add the cut of each register of the simulation to the run's own. -/
def shift (inp : M → Fin n → Option X) : Equiv.Perm (Wide M Z n × (Fin n → Y)) where
  toFun u := ((u.1.1, fun j => u.1.2 j + (inp u.1.1 j).elim 0 (π · (u.2 j))), u.2)
  invFun u := ((u.1.1, fun j => u.1.2 j - (inp u.1.1 j).elim 0 (π · (u.2 j))), u.2)
  left_inv u := by simp
  right_inv u := by simp
def Prog.body : Prog X Z M C n T → Prog X Y (Wide M Z n) C n T
  | stop => stop
  | step o k => .perm (shift π o.inputs) ⨾ step o.wide fun e => .perm (shift π o.inputs).symm ⨾ body (k (o.back π e))
/-- Put the response registers in uniform superposition. Around each step, subtract their cut from the run's registers
and add it again. -/
def Prog.widen (P : Prog X Z M C n T) : Prog X Y (Wide M Z n) C n T :=
  .act (fun _ => both 1 four) (fun _ => both_iso (by rw [conjTranspose_one, Matrix.one_mul]) four_iso) ⨾ P.body π

/-- Keep the first w bits. -/
def firstBits (N w : ℕ) : (Fin N → ZMod 2) →+ (Fin N → ZMod 2) :=
  AddMonoidHom.mk' (fun y i => if (i : ℕ) < w then y i else 0) fun y y' => funext fun i => by
    simp only [Pi.add_apply]; split_ifs <;> simp

end OracleKit
