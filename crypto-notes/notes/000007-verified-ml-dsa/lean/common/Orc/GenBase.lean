import Orc.GenBaseA
/-! Runs under oracle functions, under subst. -/
namespace MlDsa.Cover
open Skel Skel.Prog Skel.Dist MlDsa.Orc Classical
variable {Q Q' A α β : Type}

theorem gives_subst {O : Q → A} {O' : Q' → A} {f : Q → Prog Q' A A} (hf : ∀ q, Gives O' (f q) (O q)) {T : Prog Q A α} {a : α} :
    Gives O' (subst f T) a ↔ Gives O T a := by
  induction T with
  | ret b => rfl
  | ask q k ih => rw [subst_ask, gives_then (hf q)]; exact ih _
  | coin d k => rfl

end MlDsa.Cover
