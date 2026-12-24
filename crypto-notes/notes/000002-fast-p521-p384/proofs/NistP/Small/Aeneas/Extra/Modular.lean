import NistP.Small.Aeneas.Extra.Short
import NistP.Small.Aeneas.Kit
/-! # The constants for products modulo n, from the dump -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp
variable {L : Usize} {c : curve.Curve L}

/-- What Modular asks of a dump -/
def modular (D : Dump) : Bool :=
  let (w, n) := ((D.form.size + 7) / 8, D.constant 4)
  (D.constants.getD 49 0 * n + 1) % 2 ^ 64 == 0 && D.constant 9 == 2 ^ (128 * w) % n && 0 < D.form.size && D.form.size ≤ 72 && n < 2 ^ (64 * w) && n < 2 ^ 574 && 1 < n

theorem Params.modular [Routines] {C : Curve} {K : Kit C} (g : K.Good) (r : Params K c.c) (l : L.val = C.bytes) (h : modular K.D) : Modular c C.n := by
  have k := g.ok.of false
  have e (i) : num ((c.c.constants.val.drop (10 * i)).take 9) = K.D.constant i := by
    have n : ∀ l : List U64, num l = (nl l).foldr (· + 2 ^ 64 * ·) 0 := fun l => by induction l <;> simp_all [num, wl, nl, number]
    rw [n, Dump.constant, ← r.constants, Small.slot, nl, nl, List.map_take, List.map_drop]
  have s : L.val = K.D.form.size := l.trans k.size.symm
  have o : K.D.constant 4 = C.n := k.n
  simp only [Aeneas.modular, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, o, ← s] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, f⟩, i⟩, j⟩, z⟩ := h
  refine ⟨(e 4).trans o, ?_, (e 9).trans b, d, f, i, j, z⟩
  rw [← a, ← r.constants]
  simp [nl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 49 < c.c.constants.val.length by simp)]

end NistP.Small.Aeneas
