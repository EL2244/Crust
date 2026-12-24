import NistP.Models.Link.Rule
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import NistP.Spec.Curve
/-! # The meaning of statements on a curve of prime order -/
namespace NistP.Link
open NistP.Sched

variable (C : Curve)

abbrev Pred := List Bool → C.Point → List C.F → Prop

/-- Statements about `n` elements. -/
def Curry (F : Type) : Nat → Type
  | 0 => Prop
  | n + 1 => F → Curry F n

def uncurry {F : Type} : (n : Nat) → Curry F n → List F → Prop
  | 0, p, [] => p
  | n + 1, p, x :: l => uncurry n (p x) l
  | _, _, _ => False

/-- A numbered statement; `fin` says that it holds of finite points only. -/
structure Entry where
  id : Nat
  pred : Pred C
  fin : Bool := false
  hfin : fin = true → ∀ b Q a, pred b Q a → Q ≠ 0 := by intro h; cases h

variable {C}

variable (C)

def E.eq : Entry C := { id := 0, pred := fun _ _ a => uncurry 2 (fun u w => u = w) a }
def E.nz : Entry C := { id := 1, pred := fun _ _ a => uncurry 1 (fun u => u ≠ 0) a }
def E.pnz : Entry C := { id := 2, pred := fun _ Q a => uncurry 0 (Q ≠ 0) a }

variable {C}

def find : List (Entry C) → Nat → Entry C
  | [], r => { id := r, pred := fun _ _ _ => False }
  | e :: l, r => bif Nat.beq e.id r then e else find l r

/-- The statements of a list, after the three reserved ones. -/
def interp (ext : List (Entry C)) : Interp C.Point C.F :=
  fun r => (find (E.eq C :: E.nz C :: E.pnz C :: ext) r).pred

/-- `I` gives the number of `e` the meaning of `e`. -/
def Has (I : Interp C.Point C.F) (e : Entry C) : Prop := I e.id = e.pred

theorem Has.elim {I : Interp C.Point C.F} {e : Entry C} (h : Has I e) {b Q Q' l l'} (p : I e.id b Q l)
    (hQ : Q = Q') (hl : l = l') : e.pred b Q' l' := by subst hQ hl; rw [← h]; exact p

theorem Has.intro {I : Interp C.Point C.F} {e : Entry C} (h : Has I e) {b Q Q' l l'} (hQ : Q = Q')
    (hl : l = l') (p : e.pred b Q' l') : I e.id b Q l := by subst hQ hl; rw [h]; exact p

theorem cons_of_len {α : Type} {l : List α} {n : Nat} (h : l.length = n + 1) :
    ∃ x t, l = x :: t ∧ t.length = n := by
  cases l with
  | nil => cases h
  | cons x t => exact ⟨x, t, rfl, Nat.succ.inj h⟩

theorem cc {α : Type} {a b : α} {l r : List α} (h : a = b) (h' : l = r) : a :: l = b :: r := by rw [h, h']

theorem ne_of_lin {A : Type} [AddCommGroup A] {L P Q : A} (h : L ≠ 0) (e : L = P - Q) : P ≠ Q :=
  fun h' => h (by rw [e, h', sub_self])

variable (C)

theorem natCast_ne {k : Nat} (h0 : 0 < k) (hk : k ≤ 2 ^ 64) : (k : C.F) ≠ 0 := fun h => by
  have h1 := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h2 : 2 ^ 64 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by omega) (by have := C.bits_large; omega)
  have := C.p_lower
  omega

theorem two_ne : (2 : C.F) ≠ 0 := by exact_mod_cast natCast_ne C (k := 2) (by omega) (by norm_num)

theorem three_ne : (3 : C.F) ≠ 0 := by exact_mod_cast natCast_ne C (k := 3) (by omega) (by norm_num)

theorem Spec.Sound.mono {A F : Type} [AddCommGroup A] [CommRing F] {I : Interp A F} {x : Nat} {sp : Spec}
    {R S : List F → List F → Prop} (h : sp.Sound I x R) (i : ∀ a b, S a b → R a b) : sp.Sound I x S :=
  fun a g b P y h1 h2 h3 h4 h5 h6 => h a g b P y h1 h2 h3 h4 h5 (i a b h6)

end NistP.Link
