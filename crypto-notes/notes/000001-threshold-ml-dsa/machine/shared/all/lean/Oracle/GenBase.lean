import Oracle.GenBaseA
/-! Runs under oracle functions, and results of programs without coins, under subst. -/
namespace Threshold.LazyTools
open Skel Skel.Prog Skel.Dist Threshold.Orc Classical
variable {Q Q' A α β : Type}

theorem under_subst {O : Q → A} {O' : Q' → A} {f : Q → Prog Q' A A} (hf : ∀ q, Gives O' (f q) (O q)) (T : Prog Q A α)
    (g : α → Rat) : (under O' (subst f T)).E g = (under O T).E g := by
  induction T with
  | ret a => rfl
  | ask q k ih => rw [subst_ask, under_bind, gives_under (hf q), under_ask, ih]
  | coin d k ih => simp only [subst_coin, under_coin, ih]
theorem gives_subst {O : Q → A} {O' : Q' → A} {f : Q → Prog Q' A A} (hf : ∀ q, Gives O' (f q) (O q)) {T : Prog Q A α} {a : α} :
    Gives O' (subst f T) a ↔ Gives O T a := by
  induction T with
  | ret b => rfl
  | ask q k ih => rw [subst_ask, gives_then (hf q)]; exact ih _
  | coin d k => rfl

end Threshold.LazyTools
