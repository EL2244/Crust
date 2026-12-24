import MoulinProg.POneHot
import MoulinProg.PLogA1
/-! The packed batch: words written in any order, and the values of the coin program. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open MM.Index (CF Prd evalC prog single cmpP oh wA wU mE mD)

/-- The first n words at o, and those among the next m with D, are the values f. -/
def Pts (a : Vec) (o n m : Nat) (f : Nat → FP) (D : Nat → Prop) : Prop :=
  W8 a o n f ∧ o + 8 * (n + m) ≤ a.size ∧ ∀ j, j < m → D j → W8 a (o + 8 * (n + j)) 1 fun _ => f (n + j)
section
variable {a b : Vec} {o n m : Nat} {f : Nat → FP} {D D' : Nat → Prop}
theorem Pts.but {q : Nat → Prop} (h : Pts a o n m f D) (hb : But q a b) (e : ∀ x, o ≤ x → x < o + 8 * (n + m) → ¬ q x) : Pts b o n m f D :=
  ⟨wd_but (s := 8) h.1 hb fun x h1 h2 => e x h1 (by omega), hb.size ▸ h.2.1, fun j hj d =>
    wd_but (s := 8) (h.2.2 j hj d) hb fun x h1 h2 => e x (by omega) (by omega)⟩
theorem Pts.put {j x : Nat} (h : Pts a o n m f D) (hj : j < m) (hx : x = n + j) (hb : But (Ico (o + 8 * x) (o + 8 * x + 8)) a b)
    (e : Num.le b.toList (o + 8 * x) 8 = (f x).val) : Pts b o n m f fun k => D k ∨ k = j := by
  subst hx
  refine ⟨wd_but (s := 8) h.1 hb fun x h1 h2 c => by unfold Ico at c; omega, hb.size ▸ h.2.1, fun k hk d => ?_⟩
  by_cases c : k = j
  · subst c
    refine ⟨by have := h.2.1; have := hb.size; omega, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact e
  · exact wd_but (s := 8) (h.2.2 k hk (d.resolve_right c)) hb fun x h1 h2 c => by unfold Ico at c; omega
theorem Pts.mono (h : Pts a o n m f D) (e : ∀ j, j < m → D' j → D j) : Pts a o n m f D' := ⟨h.1, h.2.1, fun j hj d => h.2.2 j hj (e j hj d)⟩
theorem Pts.all (h : Pts a o n m f D) (e : ∀ j, j < m → D j) : W8 a o (n + m) f := ⟨h.2.1, fun i hi => by
  by_cases c : i < n
  · exact h.1.2 i c
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    exact (h.2.2 j (by omega) (e j (by omega))).2 0 (by omega)⟩
end
theorem evA_form (T : Task) (a : Nat → FP) (φ : Packed.Form FP) : evA a (Packed.Layout.form T φ) =
    Packed.evalF (fun | .res i => res T a i | .mres p => a (T.mx p) + a (iretM T p)) φ := by
  simp only [evA, Packed.Layout.form, Packed.Aff.fn, Packed.evalF, lsum_flatMap]
  congr 1
  refine lsum_congr fun t _ => ?_
  cases t.2 <;> simp only [Packed.Layout.atom, res, lsum_cons, lsum_nil] <;> grind
theorem evA_fm (T : Task) (a : Nat → FP) (c : Nat) (φ : CF) :
    evA a (Packed.Layout.form T (Packed.Real.fm T c φ)) = evalC (fun r => res T a (T.pmNo r.rnd (T.glob c r))) φ := by
  rw [evA_form, Packed.Less.evalF_fm]
/-- Product u of a list of a coin. -/
theorem fms_get (T : Task) (a : Nat → FP) (c : Nat) (l : List Prd) (φ : Packed.Form FP) {u : Nat} (hu : u < l.length) :
    ((Packed.Layout.prodsOf T ⟨[], Packed.Real.fms T c l, φ⟩).map fun x => (evA a x.1, evA a x.2)).getD u (0, 0) =
      (evalC (fun r => res T a (T.pmNo r.rnd (T.glob c r))) (l.getD u (CF.cst 0, CF.cst 0)).1,
       evalC (fun r => res T a (T.pmNo r.rnd (T.glob c r))) (l.getD u (CF.cst 0, CF.cst 0)).2) := by
  simp only [Packed.Layout.prodsOf, Packed.Real.fms, List.map_nil, List.nil_append, List.map_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some, Function.comp, evA_fm]
theorem cmp_get {n v e : Nat} (w d : Nat → CF) (hv : v < n) :
    (cmpP n w d e).getD v (CF.cst 0, CF.cst 0) = (w v, if e = 0 then CF.sum (List.range v) d else d v) := by
  simp only [cmpP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv, Option.map_some, Option.getD_some]
theorem prog7 {s k b : Nat} (hs : s < 2) (hk : k < 16) (hb : b < 2) :
    prog 7 (32 * s + 2 * k + b) = cmpP 8 (wA s (15 - k)) (oh 3 (mE s (15 - k))) b := by
  rw [prog, if_pos ⟨rfl, by omega⟩, show (32 * s + 2 * k + b) / 32 = s by omega, show (32 * s + 2 * k + b) % 32 / 2 = k by omega,
    show (32 * s + 2 * k + b) % 2 = b by omega]
theorem prog8 {s k b : Nat} (hs : s < 2) (hk : k < 7) (hb : b < 2) :
    prog 8 (14 * s + 2 * k + b) = cmpP 64 (wU s (6 - k)) (fun v => oh 6 (mD (6 - k)) (Index.flip s 64 v)) b := by
  rw [prog, if_neg (by omega), if_pos ⟨rfl, by omega⟩, show (14 * s + 2 * k + b) / 14 = s by omega,
    show (14 * s + 2 * k + b) % 14 / 2 = k by omega, show (14 * s + 2 * k + b) % 2 = b by omega]
theorem prog_one {n k : Nat} : prog n (Index.wide n + k) = [(single n).getD k (CF.cst 0, CF.cst 0)] := by
  rw [prog, if_neg (by unfold Index.wide; split <;> omega), if_neg (by unfold Index.wide; (repeat' split) <;> omega), Nat.add_sub_cancel_left]
/-- The first product of the coins in round n, and the products of the relations with several products. -/
def x0 (T : Task) (n : Nat) : Nat := xb T n + if n = 5 then 10 * T.b else if n = 6 then T.b else 0
def wideP (n : Nat) : Nat := if n = 7 then 512 else if n = 8 then 1792 else 0
variable {R : Par} (hp : R.pk) (hR : R.Ok) (cs : List Common) {a : Nat → FP}
include hp hR
theorem coin_prod {n c x u t : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) (hc : c < R.task.G) (hx : x < Index.per n) (hu : u < (prog n x).length)
    (ht : t = xb R.task n + pre R.task n (R.task.glob c ⟨n, x⟩) + u) :
    fX R.task (R.lay cs) a t = evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((prog n x).getD u (CF.cst 0, CF.cst 0)).1 ∧
    fY R.task (R.lay cs) a t = evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((prog n x).getD u (CF.cst 0, CF.cst 0)).2 := by
  have m : R.task.IsMasked n (R.task.glob c ⟨n, x⟩) := R.task.glob_masked (r := ⟨n, x⟩) hc hx
  have e : Packed.Real.at' (F := FP) R.task n (R.task.glob c ⟨n, x⟩) = Packed.Real.spec R.task (.coin n c x) :=
    Packed.Real.at_eq (.coin n c x) ⟨h5, h10, hc, hx⟩
  have n1 : u < np R.task n (R.task.glob c ⟨n, x⟩) := by
    rw [Index.prog_len] at hu
    have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [np, Task.glob, Index.per, Nat.reduceEqDiff, true_and, false_and, if_true, if_false] at hu hx ⊢ <;>
      (repeat' split at hu) <;> (repeat' split) <;> omega
  have k := rel_prod hp hR cs (a := a) (by omega) m.2.2.1 n1
  rw [← ht, e, Packed.Real.spec, fms_get _ _ _ _ _ hu, Prod.mk.injEq] at k
  exact k
theorem coin7 {c x u : Nat} (hc : c < R.task.G) (hx : x < 64) (hu : u < 8) :
    fX R.task (R.lay cs) a (x0 R.task 7 + 512 * c + 8 * x + u) =
      evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((prog 7 x).getD u (CF.cst 0, CF.cst 0)).1 ∧
    fY R.task (R.lay cs) a (x0 R.task 7 + 512 * c + 8 * x + u) =
      evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((prog 7 x).getD u (CF.cst 0, CF.cst 0)).2 := by
  obtain ⟨-, -, -, -, -, p, -⟩ := pre_vals hp hR
  refine coin_prod hp hR cs (by omega) (by omega) hc (show x < 830 by omega) (by rw [Index.prog_len, if_pos ⟨rfl, hx⟩]; exact hu) ?_
  have e : R.task.glob c ⟨7, x⟩ = 64 * c + x := if_pos hx
  rw [e, p _ (by omega)]; simp only [x0, Nat.reduceEqDiff, if_false]; omega
theorem coin8 {c x u : Nat} (hc : c < R.task.G) (hx : x < 28) (hu : u < 64) :
    fX R.task (R.lay cs) a (x0 R.task 8 + 1792 * c + 64 * x + u) =
      evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((prog 8 x).getD u (CF.cst 0, CF.cst 0)).1 ∧
    fY R.task (R.lay cs) a (x0 R.task 8 + 1792 * c + 64 * x + u) =
      evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((prog 8 x).getD u (CF.cst 0, CF.cst 0)).2 := by
  obtain ⟨-, -, -, -, -, -, -, p, -⟩ := pre_vals hp hR
  refine coin_prod hp hR cs (by omega) (by omega) hc (show x < 66 by omega)
    (by rw [Index.prog_len, if_neg (by omega), if_pos ⟨rfl, hx⟩]; exact hu) ?_
  have e : R.task.glob c ⟨8, x⟩ = 28 * c + x := if_pos hx
  rw [e, p _ (by omega)]; simp only [x0, Nat.reduceEqDiff, if_false]; omega
theorem coin1 {n c k : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) (hc : c < R.task.G) (hk : k < mOf n) :
    fX R.task (R.lay cs) a (x0 R.task n + wideP n * R.task.G + mOf n * c + k) =
      evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((single n).getD k (CF.cst 0, CF.cst 0)).1 ∧
    fY R.task (R.lay cs) a (x0 R.task n + wideP n * R.task.G + mOf n * c + k) =
      evalC (fun r => res R.task a (R.task.pmNo r.rnd (R.task.glob c r))) ((single n).getD k (CF.cst 0, CF.cst 0)).2 := by
  obtain ⟨-, -, -, p5, p6, -, p7, -, p8, -⟩ := pre_vals hp hR
  have c6 : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  have k1 := coin_prod hp hR cs (a := a) (n := n) (c := c) (x := Index.wide n + k) (u := 0)
    (t := x0 R.task n + wideP n * R.task.G + mOf n * c + k) h5 h10 hc
    (by rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mOf, Index.wide, Index.per, Nat.reduceEqDiff, if_true, if_false] at hk ⊢ <;> omega)
    (by rw [prog_one]; exact Nat.one_pos) (by
      rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [mOf, wideP, x0, Index.wide, Index.per, Task.glob, Nat.reduceEqDiff, if_true, if_false] at hk ⊢
      · rw [Nat.add_assoc R.task.b, p5]; omega
      · rw [p6 6 _ (by omega)]; omega
      · rw [if_neg (by omega), Nat.add_assoc (64 * R.task.G), p7]; omega
      · rw [if_neg (by omega), Nat.add_assoc (28 * R.task.G), p8]; omega
      · rw [p6 9 _ (by omega)]; omega
      · rw [p6 10 _ (by omega)]; omega)
  rwa [prog_one] at k1
theorem coin_lin {n j : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) (hj : (if n < 7 then R.task.b else 0) + j < R.task.cnt n)
    (h0 : ∀ x, base R.task + rb R.task n ≤ x → x < nS R.task → a x = 0) :
    fL R.task (R.lay cs) a ((lb R.task n + if n < 7 then R.task.b else 0) + j) = 0 - a (imask R.task (R.task.st n - R.task.R + j)) := by
  generalize hy : (if n < 7 then R.task.b else 0) + j = y at hj
  have m : R.task.IsMasked n y := ⟨by omega, h10, hj, by split at hy <;> omega, by split at hy <;> omega, by omega⟩
  obtain ⟨ρ, ok, e1, e2⟩ := R.task.rel_cover (by omega) hj
  have e : (Packed.Real.at' (F := FP) R.task n y).lin = ([], 0) := by
    rw [← e1, ← e2, Packed.Real.at_eq ρ ok]
    cases ρ <;> first | rfl | (simp only [Task.Rel.round] at e1; omega)
  have l := rel_lin hp hR cs (a := a) (by omega) hj
  have r := iret_at hp hR m
  have r2 := rb_succ hp hR (n := n) (by omega) h10
  have r3 := rb_mono hp hR (m := n + 1) (n := 11) (by omega) (by omega)
  rw [if_pos m, e, res, h0 (iret _ _) (by omega) (by omega), evA_form] at l
  rw [Nat.add_assoc, hy, l, show R.task.st n - R.task.R + j = R.task.pmNo n y by
      simp only [Task.pmNo, Task.zj]; split at hy <;> split <;> omega]
  simp only [Packed.evalF, lsum_nil]
  grind
end Threshold.JPf.Pk
