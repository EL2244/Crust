import Lang.PrintC
import Lang.Types
/-! The C printer writes public expressions plainly. What it takes for public is public for the type check. -/
namespace MlDsa.Lang

variable {h : Head} {l pub b : Bool} {e : Expr}

theorem level_eq (l : Bool) : ∀ (ls : List Lab) (i : Nat), level l ls i = (ls[i]?.map (·.at l)).getD false
  | [], i => by
    show Nat.beq ((0 >>> i) &&& 1) 1 = false
    rw [Nat.zero_shiftRight]; rfl
  | x :: ls, 0 => by
    show Nat.beq ((2 * mask l ls + cond (x.at l) 1 0) &&& 1) 1 = x.at l
    rw [Nat.and_one_is_mod]
    cases x.at l
    · rw [show (2 * mask l ls + cond false 1 0) % 2 = 0 by simp]; rfl
    · rw [show (2 * mask l ls + cond true 1 0) % 2 = 1 by simp]; rfl
  | x :: ls, i + 1 => by
    have : (2 * mask l ls + cond (x.at l) 1 0) / 2 = mask l ls := by cases x.at l <;> simp <;> omega
    show Nat.beq (((2 * mask l ls + cond (x.at l) 1 0) >>> (i + 1)) &&& 1) 1 = _
    rw [Nat.shiftRight_succ_inside, this]
    exact level_eq l ls i
theorem level_pub {α : Type} {xs : List α} {f : α → Lab} {i : Nat} {d : α} (hp : (f (xs.getD i d) == .pub) = true) :
    level l (xs.map f) i = false := by
  rw [level_eq, List.getElem?_map]
  cases e : xs[i]? with
  | none => rfl
  | some x => rw [List.getD_eq_getElem?_getD, e, beq_iff_eq] at hp; exact congrArg (Lab.at l) hp
/-- What the C printer takes for public is public at every level. -/
theorem isPub_low : ∀ {e : Expr}, C.Expr.isPub h e = true → e.hi (h.env l) = false := by
  intro e
  induction e with
  | var x => exact fun he => level_pub he
  | get a i ih =>
    intro he; simp only [C.Expr.isPub, Bool.and_eq_true] at he
    exact Bool.or_eq_false_iff.2 ⟨level_pub he.1, ih he.2⟩
  | _ => simp_all [C.Expr.isPub, Expr.hi]

end MlDsa.Lang
