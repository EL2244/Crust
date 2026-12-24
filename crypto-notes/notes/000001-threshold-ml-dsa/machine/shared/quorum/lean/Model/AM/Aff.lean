import Model.PP.CoreGen
import Model.PE.CoreA
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM MM.Packed E2E.PP
variable {E : Type} [Field E]

def K (w : Nat → E) : Nat → E → E := fun n _ => w n
theorem poly1 {h : E → E} (hh : IsPoly 1 h) (x y : E) : h x = h y := by
  obtain ⟨c, e⟩ := hh.exists_coeffs
  simp only [e, List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil]; grind
theorem aff_line {N : Nat} (f : (Nat → E → E) → E → E)
    (cg : ∀ B B' x, (∀ n, n < N → B n x = B' n x) → f B x = f B' x)
    (pl : ∀ B, (∀ n, n < N → IsPoly (0 + 1) (B n)) → IsPoly (0 + 1) (f B))
    (dp : ∀ d B B', (∀ n, n < N → DP d (B n) (B' n)) → DP d (f B) (f B'))
    (v b : Nat → E) (e : f (K b) 0 = f (K fun _ => 0) 0) (c x : E) : f (K fun n => v n + b n * c) x = f (K v) x := by
  have ct : ∀ w x y, f (K w) x = f (K w) y := fun w x y => poly1 (pl _ fun n _ => IsPoly.const 0 (w n)) x y
  have d1 := dp 2 (K v) (fun n y => v n + b n * y) fun n _ =>
    poly_cg (IsPoly.id.smul (b n)) fun y => by simp only [K]; grind
  have d2 := dp 1 (fun n y => v n * y) (fun n y => v n * y + b n) fun n _ =>
    poly_cg (IsPoly.const 0 (b n)) fun y => by grind
  have g1 : ∀ y, f (fun n y => v n + b n * y) y = f (K fun n => v n + b n * y) 0 := fun y =>
    (cg (fun n y => v n + b n * y) (K fun n => v n + b n * y) y fun _ _ => rfl).trans (ct _ _ _)
  have g2 : ∀ y, f (fun n y => v n * y) y = f (K fun n => v n * y) 0 := fun y =>
    (cg (fun n y => v n * y) (K fun n => v n * y) y fun _ _ => rfl).trans (ct _ _ _)
  have g3 : ∀ y, f (fun n y => v n * y + b n) y = f (K fun n => v n * y + b n) 0 := fun y =>
    (cg (fun n y => v n * y + b n) (K fun n => v n * y + b n) y fun _ _ => rfl).trans (ct _ _ _)
  have p1 := PE.poly2 d1 c
  have p2 := poly1 d2 1 0
  simp only [g1, g2, g3, ct v _ 0] at p1 p2
  have a1 : (fun n => v n + b n * 0) = v := funext fun _ => by grind
  have a2 : (fun n => v n * 1 + b n) = fun n => v n + b n * 1 := funext fun _ => by grind
  have a3 : (fun n => v n * 1) = v := funext fun _ => by grind
  have a4 : (fun n => v n * 0 + b n) = b := funext fun _ => by grind
  have a5 : (fun n => v n * 0) = fun _ => (0 : E) := funext fun _ => by grind
  rw [a1] at p1
  rw [a2, a3, a4, a5, e] at p2
  rw [ct _ x 0, ct v x 0]
  grind

variable {P : Prog E} {Φ : Fold E} (o : P.Ok Φ) (A : Nat → E → E) (ς γ γ1 γ2 : E) (s1 s2 : Nat → E) (v b : Nat → E)
include o
theorem lx_line (e : P.lx' Φ (fun _ _ => 0) (K b) γ γ1 γ2 0 = P.lx' Φ (fun _ _ => 0) (K fun _ => 0) γ γ1 γ2 0) (c x : E) :
    P.lx' Φ A (K fun n => v n + b n * c) γ γ1 γ2 x = P.lx' Φ A (K v) γ γ1 γ2 x := by
  have z := fun B => (Prog.lw_congr o A (fun _ _ => 0) (b := B) (b' := B) (x := x) (fun _ _ => rfl) 0 γ γ1 γ2 (fun _ => 0) fun _ => 0).1
  rw [z, z]
  exact aff_line (N := P.nW) (fun B => P.lx' Φ (fun _ _ => 0) B γ γ1 γ2)
    (fun _ _ _ h => (Prog.lw_congr o _ _ h 0 γ γ1 γ2 (fun _ => 0) fun _ => 0).1)
    (fun B h => Fold.lst_isPoly (Aff.isPoly o.r0'.1 h) (fun t => (ent_isPoly (Prog.second_isPoly o _ h γ) t).1) γ1 γ2)
    (fun _ _ _ h => (lw_dp o h 0 γ γ1 γ2 (fun _ => 0) fun _ => 0).1) v b e c x
theorem ly_line (e : P.ly' Φ (fun _ _ => 0) (K b) γ γ1 γ2 0 = P.ly' Φ (fun _ _ => 0) (K fun _ => 0) γ γ1 γ2 0) (c x : E) :
    P.ly' Φ A (K fun n => v n + b n * c) γ γ1 γ2 x = P.ly' Φ A (K v) γ γ1 γ2 x := by
  have z := fun B => (Prog.lw_congr o A (fun _ _ => 0) (b := B) (b' := B) (x := x) (fun _ _ => rfl) 0 γ γ1 γ2 (fun _ => 0) fun _ => 0).2.1
  rw [z, z]
  exact aff_line (N := P.nW) (fun B => P.ly' Φ (fun _ _ => 0) B γ γ1 γ2)
    (fun _ _ _ h => (Prog.lw_congr o _ _ h 0 γ γ1 γ2 (fun _ => 0) fun _ => 0).2.1)
    (fun B h => Fold.lst_isPoly (Aff.isPoly o.r0'.2 h) (fun t => (ent_isPoly (Prog.second_isPoly o _ h γ) t).2) γ1 γ2)
    (fun _ _ _ h => (lw_dp o h 0 γ γ1 γ2 (fun _ => 0) fun _ => 0).2.1) v b e c x
theorem lz_line (e : P.lz Φ (fun _ _ => 0) (K b) ς γ γ1 γ2 s1 s2 0 = P.lz Φ (fun _ _ => 0) (K fun _ => 0) ς γ γ1 γ2 s1 s2 0)
    (c x : E) : P.lz Φ A (K fun n => v n + b n * c) ς γ γ1 γ2 s1 s2 x = P.lz Φ A (K v) ς γ γ1 γ2 s1 s2 x := by
  have z := fun B => (Prog.lw_congr o A (fun _ _ => 0) (b := B) (b' := B) (x := x) (fun _ _ => rfl) ς γ γ1 γ2 s1 s2).2.2
  rw [z, z]
  exact aff_line (N := P.nW) (fun B => P.lz Φ (fun _ _ => 0) B ς γ γ1 γ2 s1 s2)
    (fun _ _ _ h => (Prog.lw_congr o _ _ h ς γ γ1 γ2 s1 s2).2.2)
    (fun B h => Fold.z2_fam (Fold.z1_fam (Prog.target_isPoly o _ h _ _)
      (fun t => (Aff.isPoly (o.ru t).2.1 h).add (IsPoly.const 0 _)) _)
      (fun t => (Aff.isPoly (o.ru t).2.2 h).add (IsPoly.const 0 _)) _)
    (fun _ _ _ h => (lw_dp o h ς γ γ1 γ2 s1 s2).2.2) v b e c x
omit o

theorem z2_bump (Φ : Fold E) (z : E) {w w' : Nat → E} {j0 : Nat} {u : E} (hj : j0 = 0 ∨ Φ.M2 < j0) (h1 : 1 ≤ Φ.M2)
    (hl : j0 < 2 * Φ.M2 + 1) (e : ∀ j, j ≠ j0 → j ≠ 1 → j < 2 * Φ.M2 + 1 → w' j = w j) (e0 : w' j0 = w j0 + u) (γ : E) :
    Φ.z2 z w' γ = Φ.z2 z w γ + lag Φ.e2 (List.range (2 * Φ.M2 + 1)) j0 γ * u := by
  unfold Fold.z2 interp
  have s : lsum (List.range (Φ.M2 - 1)) (fun i => w' (i + 2)) = lsum (List.range (Φ.M2 - 1)) fun i => w (i + 2) :=
    lsum_congr fun i hi => by have := List.mem_range.1 hi; exact e _ (by omega) (by omega) (by omega)
  have b : lsum (List.range (2 * Φ.M2 + 1)) (fun j => if j = j0 then lag Φ.e2 (List.range (2 * Φ.M2 + 1)) j0 γ * u else 0)
      = lag Φ.e2 (List.range (2 * Φ.M2 + 1)) j0 γ * u := by
    rw [lsum_single List.nodup_range (List.mem_range.2 hl) fun _ _ h => if_neg h, if_pos rfl]
  rw [← b, ← lsum_add]
  refine lsum_congr fun j hm => ?_
  have hm := List.mem_range.1 hm
  by_cases c1 : j = 1
  · have : j ≠ j0 := by omega
    simp only [if_pos c1, if_neg this, s]; grind
  · by_cases c0 : j = j0
    · subst c0; simp only [if_neg c1, if_true, e0]; grind
    · simp only [if_neg c1, if_neg c0, e j c0 c1 hm]; grind
theorem lag_ne {ι : Type} [DecidableEq ι] {e : ι → E} {S : List ι} (hS : Distinct e S) {j0 : ι} (h0 : j0 ∈ S) {γ : E}
    (h : ∀ j ∈ S, j ≠ j0 → γ ≠ e j) : lag e S j0 γ ≠ 0 :=
  lprod_ne_zero fun j hj => by
    have m := List.mem_filter.1 hj
    have ne : j ≠ j0 := by simpa using m.2
    have a := h j m.1 ne
    have b : e j0 - e j ≠ 0 := fun z => ne (hS.inj j m.1 j0 h0 (by grind))
    have c := Field.mul_inv_cancel b
    grind

end E2E.AD.MP
