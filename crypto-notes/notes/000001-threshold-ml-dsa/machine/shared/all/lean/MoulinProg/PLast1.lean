import MoulinProg.POneHot
import MoulinProg.PLogA1
/-! The packed batch: the relations of round 11 in the log. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task pop oh mU mA mR nU nA live evalC Ref CF final evalC_cst evalC_smul)
open MM.Packed.Lay
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

attribute [local irreducible] oh nU nA live endAt final
theorem evA_fm' (T : Task) (a : Nat → FP) (c : Nat) (φ : CF) : evA a (Packed.Layout.form T (Packed.Real.fm T c φ)) =
    evalC (fun r => res T a (T.pmNo r.rnd (T.glob c r))) φ := by
  simp only [evA, Packed.Layout.form, Packed.Aff.fn, Packed.Real.fm, evalC, lsum_flatMap, lsum_map]
  congr 1
  refine lsum_congr fun t _ => ?_
  simp only [Packed.Layout.atom, res, lsum_cons, lsum_nil]; grind
/-- The values of side s, at the bit a, the relations from j on, and the products from x on. -/
structure SideIs (fx fy fl : Nat → FP) (ev : Ref → FP) (s a j x : Nat) : Prop where
  bit : fl a = evalC ev (endAt s 0)
  keep : fl j = 2 ^ 27 * (evalC ev (nU s) + evalC ev (endAt s 3) - 1) - 2 ^ 23 * (evalC ev (nA s) + evalC ev (endAt s 6) - 15) +
    lsum (List.range 3) (fun t => lsum (List.range 23) fun k => (2 : FP) ^ k * ev ⟨4, 100 + 153 * s + 23 * t + k⟩) +
    lsum (List.range 34) fun k => (2 : FP) ^ k * ev ⟨4, 169 + 153 * s + k⟩
  x0 : fx x = 2 ^ 27 * evalC ev (endAt s 1)
  y0 : fy x = evalC ev (endAt s 2)
  x1 : fx (x + 1) = 0 - 2 ^ 23 * evalC ev (endAt s 4)
  y1 : fy (x + 1) = evalC ev (endAt s 5)
  cell : ∀ k, k < 122 → fl (j + 1 + k) = 0 ∧ fx (x + 2 + 2 * k) = evalC ev (live s) ∧ fy (x + 2 + 2 * k) = evalC ev (oh 7 (mR s) k) ∧
    fx (x + 3 + 2 * k) = 0 ∧ fy (x + 3 + 2 * k) = 0
variable {R : Par} (hp : R.pk) (hR : R.Ok) (cs : List Common) {a : Nat → FP} {s k x : Nat} (hk : k < R.task.G) (hs : s < 2)
include hp hR hk hs
theorem last_at (hx : x < 124) : Task.Rel.num R.task (.last k s x) < R.task.cnt 11 ∧
    Packed.Real.at' R.task 11 (Task.Rel.num R.task (.last k s x)) = (Packed.Real.spec R.task (.last k s x) : Packed.RelSpec FP) :=
  ⟨by simp only [Task.Rel.num, Task.cnt]; split <;> omega, Packed.Real.at_eq (.last k s x) ⟨hk, hs, hx⟩⟩
theorem last_lin (hx : x < 124) : fL R.task (R.lay cs) a (lb R.task 11 + Task.Rel.num R.task (.last k s x)) =
    evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob k r))) (final s x).2 := by
  obtain ⟨j, e⟩ := last_at hp hR hk hs hx
  rw [rel_lin hp hR cs (by omega) j, if_neg fun m => by have := m.2.1; omega, e]
  simp only [Packed.Real.spec, evA_fm']; grind
theorem last_prod (hx : x < 123) {u : Nat} (hu : u < 2) {p : CF × CF} (h : (final s (x + 1)).1[u]? = some p) {t : Nat}
    (ht : t = xb R.task 11 + 246 * (2 * k + s) + 2 * x + u) :
    fX R.task (R.lay cs) a t = evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob k r))) p.1 ∧
    fY R.task (R.lay cs) a t = evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob k r))) p.2 := by
  obtain ⟨j, e⟩ := last_at hp hR hk hs (x := x + 1) (by omega)
  have n : Task.Rel.num R.task (.last k s (x + 1)) = 2 * R.task.G + (123 * (2 * k + s) + x) := by
    simp only [Task.Rel.num]; rw [if_neg (by omega)]; omega
  have q := rel_prod hp hR cs (a := a) (by omega) j (e := u) (by
    rw [n]; simp only [np]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial, if_neg (by omega)]; exact hu)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, p11⟩ := pre_vals hp hR
  rw [e, n, p11, show xb R.task 11 + 2 * (123 * (2 * k + s) + x) + u = t by omega] at q
  simp only [Packed.Real.spec, Packed.Layout.prodsOf, Packed.Real.fms, List.map_nil, List.nil_append, List.map_map,
    List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some, Function.comp, evA_fm', Prod.mk.injEq] at q
  exact q
theorem side_is : SideIs (fX R.task (R.lay cs) a) (fY R.task (R.lay cs) a) (fL R.task (R.lay cs) a)
    (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob k r))) s (lb R.task 11 + 2 * k + s) (lb R.task 11 + 2 * R.task.G + 123 * (2 * k + s))
    (xb R.task 11 + 246 * (2 * k + s)) := by
  have l := fun x hx => last_lin hp hR cs (a := a) hk hs (x := x) hx
  have p := fun x hx u hu p h t ht => last_prod hp hR cs (a := a) hk hs (x := x) hx (u := u) hu (p := p) h (t := t) ht
  generalize (fun r : Ref => res R.task a (R.task.pmNo r.rnd (R.task.glob k r))) = ev at l p
  have f := (final_keep ev s).1
  have z : evalC ev (CF.cst 0) = 0 := (evalC_cst ev 0).trans Lean.Grind.Ring.intCast_zero
  have p0 := p 0 (by omega) 0 (by omega) _ (by rw [f]; rfl) (xb R.task 11 + 246 * (2 * k + s)) (by omega)
  have p1 := p 0 (by omega) 1 (by omega) _ (by rw [f]; rfl) (xb R.task 11 + 246 * (2 * k + s) + 1) (by omega)
  refine ⟨?_, ?_, by rw [p0.1, evalC_smul, cast_two], p0.2, p1.1.trans (smul_neg ev _), p1.2, fun c hc => ?_⟩
  · have := l 0 (by omega)
    rwa [final_bit, show lb R.task 11 + Task.Rel.num R.task (.last k s 0) = lb R.task 11 + 2 * k + s from (Nat.add_assoc ..).symm] at this
  · have := l 1 (by omega)
    rw [show lb R.task 11 + Task.Rel.num R.task (.last k s 1) = lb R.task 11 + 2 * R.task.G + 123 * (2 * k + s) by
      simp only [Task.Rel.num]; rw [if_neg (by omega)]; omega] at this
    exact this.trans (final_keep ev s).2
  · have g := final_cell s c
    have q0 := p (c + 1) (by omega) 0 (by omega) _ (by rw [g]; rfl) (xb R.task 11 + 246 * (2 * k + s) + 2 + 2 * c) (by omega)
    have q1 := p (c + 1) (by omega) 1 (by omega) _ (by rw [g]; rfl) (xb R.task 11 + 246 * (2 * k + s) + 3 + 2 * c) (by omega)
    have := l (c + 2) (by omega)
    rw [g, show lb R.task 11 + Task.Rel.num R.task (.last k s (c + 2)) = lb R.task 11 + 2 * R.task.G + 123 * (2 * k + s) + 1 + c by
      simp only [Task.Rel.num]; rw [if_neg (by omega)]; omega] at this
    exact ⟨this.trans z, q0.1, q0.2, q1.1.trans z, q1.2.trans z⟩
end Threshold.JPf.Pk
