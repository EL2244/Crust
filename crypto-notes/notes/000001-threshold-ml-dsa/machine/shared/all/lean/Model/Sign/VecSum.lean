import Model.Sign.Fp
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

section
variable {R : Type _} [CommRing R]

theorem iv_true {p : Prop} [Decidable p] (h : p) : (iv p : R) = 1 := if_pos h
theorem iv_false {p : Prop} [Decidable p] (h : ¬ p) : (iv p : R) = 0 := if_neg h

def sumVec {R : Type _} [Add R] [OfNat R 0] (N : Nat) : Nat → (List Nat → R) → R
  | 0, F => F []
  | n + 1, F => sumTo N (fun x => sumVec N n (fun l => F (x :: l)))

theorem sumVec_zero (N : Nat) (F : List Nat → R) : sumVec N 0 F = F [] := rfl
theorem sumVec_succ (N n : Nat) (F : List Nat → R) :
    sumVec N (n + 1) F = sumTo N (fun x => sumVec N n (fun l => F (x :: l))) := rfl

theorem sumVec_congr {N n : Nat} {F G : List Nat → R}
    (h : ∀ l, l.length = n → (∀ x ∈ l, x < N) → F l = G l) : sumVec N n F = sumVec N n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    rw [sumVec_succ, sumVec_succ]
    refine sumTo_congr (fun x hx => ih (fun l hl hb => h _ (by simp [hl]) ?_))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hb y hy

theorem sumVec_mul_left (N n : Nat) (c : R) (F : List Nat → R) :
    sumVec N n (fun l => c * F l) = c * sumVec N n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [sumVec_succ, sumVec_succ, ← sumTo_mul_left]
    exact sumTo_congr (fun x _ => ih _)

theorem sumVec_add (N n : Nat) (F G : List Nat → R) :
    sumVec N n (fun l => F l + G l) = sumVec N n F + sumVec N n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    rw [sumVec_succ, sumVec_succ, sumVec_succ, ← sumTo_add]
    exact sumTo_congr (fun x _ => ih _ _)

attribute [local instance] Semiring.natCast Ring.intCast in
theorem sumVec_const (N n : Nat) (c : R) : sumVec N n (fun _ => c) = (N : R) ^ n * c := by
  induction n with
  | zero => rw [sumVec_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [sumVec_succ]
    simp only [ih]
    rw [sumTo_const, Semiring.pow_succ]; grind

end

section
variable {R : Type _} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
  [OrderedRing R]

theorem sumVec_le {N n : Nat} {F G : List Nat → R}
    (h : ∀ l, l.length = n → (∀ x ∈ l, x < N) → F l ≤ G l) : sumVec N n F ≤ sumVec N n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    rw [sumVec_succ, sumVec_succ]
    refine sumTo_le (fun x hx => ih (fun l hl hb => h _ (by simp [hl]) ?_))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hb y hy

theorem sumVec_nonneg {N n : Nat} {F : List Nat → R} (h : ∀ l, 0 ≤ F l) : 0 ≤ sumVec N n F := by
  induction n generalizing F with
  | zero => exact h []
  | succ n ih => rw [sumVec_succ]; exact sumTo_nonneg (fun x _ => ih (fun l => h _))

end

def expPow {α R : Type _} (E : (α → R) → R) : Nat → (List α → R) → R
  | 0, F => F []
  | n + 1, F => E (fun x => expPow E n (fun l => F (x :: l)))

theorem expPow_congr {α R : Type _} (E : (α → R) → R) {n : Nat} {F G : List α → R}
    (h : ∀ l, l.length = n → F l = G l) : expPow E n F = expPow E n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    show E _ = E _
    congr 1; funext x
    exact ih (fun l hl => h _ (by simp [hl]))

structure LinExp {α R : Type _} [CommRing R] (E : (α → R) → R) : Prop where
  add : ∀ F G, E (fun x => F x + G x) = E F + E G
  smul : ∀ c F, E (fun x => c * F x) = c * E F

theorem LinExp.pow {α R : Type _} [CommRing R] {E : (α → R) → R} (h : LinExp E) (n : Nat) :
    LinExp (expPow E n) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    constructor
    · intro F G
      show E _ = E _ + E _
      rw [← h.add]; congr 1; funext x; exact ih.add _ _
    · intro c F
      show E _ = c * E _
      rw [← h.smul]; congr 1; funext x; exact ih.smul _ _

def ipL (a : Nat → Int) : List Int → Int
  | [] => 0
  | x :: l => a 0 * x + ipL (fun i => a (i + 1)) l

theorem ipL_eq (a : Nat → Int) (l : List Int) :
    ipL a l = sumTo l.length (fun i => a i * l.getD i 0) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, sumTo_succ', ipL, ih]; rfl

theorem expPow_congr_supp {α R : Type _} {E : (α → R) → R} (ok : α → Prop)
    (hE : ∀ F G, (∀ x, ok x → F x = G x) → E F = E G) {n : Nat} {F G : List α → R}
    (h : ∀ l, l.length = n → (∀ x ∈ l, ok x) → F l = G l) : expPow E n F = expPow E n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    exact hE _ _ (fun x hx => ih (fun l hl hs => h _ (by simp [hl]) (List.forall_mem_cons.2 ⟨hx, hs⟩)))

end Sig
