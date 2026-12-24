import NistP.Small.Prep.Sound
import NistP.Small.Seam.Sound
import NistP.Kernel.For.Uses
/-! # What the checks of all fields share -/
namespace NistP.Small.Prep
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text
open NistP.SmallBase.Words.Modulus (Gives)
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

/-- Of the ways, the one that fits is checked. -/
@[kernel_rule] theorem any_rule {α : Type} {l : List α} {p n x} (_ : Isa.Kernel.Hint (l.findIdx p) n) (a : l[n]? = some x) (h : p x = true) : l.any p = true :=
  List.any_eq_true.2 ⟨x, List.mem_of_getElem? a, h⟩

theorem canon_of {p} {X : Format p} {L cin} {a b c : Fn} (pl : [a, b, c].all Seam.plain) (fit : ∀ G, Gives G ([a, b, c].map some) → Seam.Fit X L cin G) (F e v) (l : e.length = L)
    (r : X.rep cin e v) : X.rep 0 (a.eval F e) v :=
  ((fit ⟨fun i => ([a, b, c].getD i default).eval F, fun _ _ => True⟩ fun i g h x => by
    have h : [a, b, c][i]? = some g := by rw [List.getElem?_map] at h; cases k : [a, b, c][i]? <;> simp_all
    simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]
    exact Seam.eval_noApp (List.all_eq_true.1 pl g (List.mem_of_getElem? h)) x).2 e v l).1 r

theorem halves_set {p} {X : Format p} {D : Dump} {s} (h : Seam.Halves X D s) (k) : Seam.Halves X { D with constants := k } s := h

end NistP.Small.Prep
