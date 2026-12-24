import NistP.Models.Link.Code
import NistP.Models.Specs.DaddParabolaXyzz18m3s
/-!
# Statements that hold unless a denominator vanishes

Variable-time routines do not test for exceptional additions: such an addition makes a denominator zero, the zero is
carried to the result, and the caller decides by other means.  The statements here are conditional on that
denominator.
-/
namespace NistP.Link
open NistP.Sched

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

/-- The number of `E.cond e`: that of `e` plus `2 ^ 23`. -/
def condId (r : Nat) : Nat := r + 8388608

/-- `c :: a`: if `c ≠ 0`, the statement holds of `a`. -/
def E.cond (e : Entry C) : Entry C :=
  { id := condId e.id, pred := fun b Q a => a.headD 0 ≠ 0 → e.pred b Q a.tail }

/-- Horner's rule over points in XYZZ coordinates, four elements each, leads from `H` to `T`, unless a denominator is zero. -/
def Horner : List C.F → C.Point → C.Point → Prop
  | [], H, T => H = T
  | X :: Y :: ZZ :: ZZZ :: r, H, T => ZZ ≠ 0 → ∃ A, Rep.xyzz A X Y ZZ ZZZ ∧ Horner r (2 • H + A) T
  | _, _, _ => False

/-- `k` points, the highest first, whose sum with the weights `2 ^ j` is `B` plus the point, unless a denominator is zero. -/
def E.lanes (k : Nat) (B : C.Point) : Entry C :=
  { id := 70, pred := fun _ Q a => ∀ H, Horner a H (2 ^ k • H + (B + Q)) }

/-- `X, Y, ZZ, ZZZ` and the points that remain: Horner's rule will end at `B` plus the point. -/
def E.join (B : C.Point) : Entry C :=
  { id := 71, pred := fun _ Q a => a.getD 2 0 ≠ 0 →
      ∃ H, Rep.xyzz H (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) ∧ Horner (a.drop 4) H (B + Q) }

/-- `Z = 0`, or Jacobian coordinates of `B` plus the point. -/
def E.result (B : C.Point) : Entry C :=
  { id := 72, pred := fun _ Q a => a.getD 2 0 ≠ 0 → Rep.jac (B + Q) (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) }

theorem horner_of_sum (A : Nat → C.Point) (b : Nat → C.F) : ∀ (k : Nat),
    (∀ j < k, Rep.xyzz (A j) (b (4 * j)) (b (4 * j + 1)) (b (4 * j + 2)) (b (4 * j + 3))) → ∀ H,
    Horner ((List.range k).reverse.flatMap fun j => [b (4 * j), b (4 * j + 1), b (4 * j + 2), b (4 * j + 3)]) H
      (2 ^ k • H + ∑ j ∈ Finset.range k, 2 ^ j • A j)
  | 0, _, H => by simp [Horner]
  | k + 1, h, H => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]
    refine fun _ => ⟨A k, h k (by omega), ?_⟩
    have := horner_of_sum A b k (fun j hj => h j (by omega)) (2 • H + A k)
    rwa [show 2 ^ k • (2 • H + A k) + ∑ j ∈ Finset.range k, 2 ^ j • A j =
      2 ^ (k + 1) • H + ∑ j ∈ Finset.range (k + 1), 2 ^ j • A j by rw [Finset.sum_range_succ, pow_succ, mul_smul]; module]
      at this

theorem map_vars (a r : List C.F) (s n : Nat) (h : s + n = a.length) :
    (vars s n).map (Expr.eval (a ++ r)) = a.drop s := by
  apply List.ext_getElem (by simp [vars]; omega)
  intro i h1 h2
  have : s + i < a.length := by simp at h2; omega
  simp [vars, Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left this, this]

/-- From Jacobian coordinates `X, N, Z` to XYZZ coordinates `X', Y', ZZ, ZZZ` over a denominator with `ZZ = Z ^ 2 u`, both unless the
denominator is zero.  If `s`, the new coordinates stand for minus the point. -/
def condXyzz (s : Bool) : Spec where
  nArg := 8
  nPt := 1
  pre := [{ rep := condId Id.jacN, pt := [(1, 0)], args := [.var 2, .var 0, .var 1, .var 2] },
    { rep := 0, args := [.mul (.var 3) (.sq (.var 2)), .mul (.var 0) (.var 5)] },
    { rep := 0, args := [.smul 2 (.mul (.var 4) (.mul (.var 2) (.sq (.var 2)))), .mul (if s then .neg (.var 1) else .var 1) (.var 6)] },
    { rep := 0, args := [.mul (.var 5) (.sq (.var 5)), .sq (.var 6)] },
    { rep := 0, args := [.var 5, .mul (.sq (.var 2)) (.var 7)] }]
  post := [{ rep := condId Id.xyzz, pt := [(if s then -1 else 1, 0)], args := [.var 5, .var 3, .var 4, .var 5, .var 6] }]

theorem condXyzz_sound {s : Bool} (hj : Has I (E.cond (E.jacN C)) := by rfl) (hx : Has I (E.cond (E.xyzz C)) := by rfl)
    (he : Has I (E.eq C) := by rfl) : Lemma I x (condXyzz s) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨p0, p1, p2, p3, p4⟩ := List.forall_iff_forall_mem.2 hpre
  have q1 : Expr.eval a (.var 3) * (Expr.eval a (.var 2) * Expr.eval a (.var 2)) =
    Expr.eval a (.var 0) * Expr.eval a (.var 5) := he.elim p1 rfl rfl
  have q2 : ((2 : ℤ) : C.F) * (Expr.eval a (.var 4) * (Expr.eval a (.var 2) * (Expr.eval a (.var 2) * Expr.eval a (.var 2)))) =
    Expr.eval a (if s then .neg (.var 1) else .var 1) * Expr.eval a (.var 6) := he.elim p2 rfl rfl
  have q3 : Expr.eval a (.var 5) * (Expr.eval a (.var 5) * Expr.eval a (.var 5)) =
    Expr.eval a (.var 6) * Expr.eval a (.var 6) := he.elim p3 rfl rfl
  have q4 : Expr.eval a (.var 5) = Expr.eval a (.var 2) * Expr.eval a (.var 2) * Expr.eval a (.var 7) := he.elim p4 rfl rfl
  refine hx.intro rfl rfl fun hz => ?_
  change Expr.eval a (.var 5) ≠ 0 at hz
  have q0 : Rep.jacN _ (Expr.eval a (.var 0)) (Expr.eval a (.var 1)) (Expr.eval a (.var 2)) :=
    hj.elim p0 rfl rfl (left_ne_zero_of_mul (left_ne_zero_of_mul (q4 ▸ hz)))
  push_cast at q2
  change Rep.xyzz _ (Expr.eval a (.var 3)) (Expr.eval a (.var 4)) (Expr.eval a (.var 5)) (Expr.eval a (.var 6))
  cases s
  · change _ = Expr.eval a (.var 1) * _ at q2
    exact Lemmas.jacN_xyzz (two_ne C) q0 hz (by linear_combination q1) (by linear_combination q2) (by linear_combination q3)
  · change _ = -Expr.eval a (.var 1) * _ at q2
    have : Rep.xyzz _ (Expr.eval a (.var 3)) (Expr.eval a (.var 4)) (Expr.eval a (.var 5)) (Expr.eval a (.var 6)) :=
      Lemmas.jacN_xyzz (two_ne C) (Lemmas.jacN_opp q0) hz (by linear_combination q1) (by linear_combination q2)
        (by linear_combination q3)
    simp only [Lin.eval, one_smul, add_zero, ite_true, neg_smul] at this ⊢
    exact this

/-- Arguments: the state, then the `k` points. -/
def joinStart (k : Nat) : Spec where
  nArg := 4 + 4 * k
  nPt := 2
  pre := [{ rep := condId Id.xyzz, pt := [(1, 0)], args := .var 2 :: vars 0 4 }, { rep := 70, pt := [(1, 1)], args := vars 4 (4 * k) }]
  post := [{ rep := 71, pt := [(2 ^ k, 0), (1, 1)], args := vars 0 (4 + 4 * k) }]

theorem joinStart_sound {k : Nat} {B : C.Point} (hx : Has I (E.cond (E.xyzz C)) := by rfl)
    (hl : Has I (E.lanes k B) := by rfl) (hj : Has I (E.join B) := by rfl) : Lemma I x (joinStart k) := by
  refine .of rfl rfl rfl fun a P y ha hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 hpre
  obtain ⟨Q, S, rfl⟩ := List.length_eq_two.1 hP
  change a.length = 4 + 4 * k at ha
  have e0 := map_vars a [] 0 _ (by omega : 0 + (4 + 4 * k) = _)
  have e1 := map_vars a [] 4 _ ha.symm
  rw [List.append_nil] at e0 e1
  refine hj.intro (Q' := (2 ^ k : ℕ) • Q + S) (by simp [Lin.eval, joinStart, ← natCast_zsmul]) e0 fun hz => ?_
  have q0 := hx.elim (Q' := Q) p0 (by simp [Lin.eval, joinStart]) rfl (by simpa [Expr.eval] using hz)
  have q1 := hl.elim (Q' := S) p1 (by simp [Lin.eval, joinStart]) e1 Q
  refine ⟨Q, ?_, ?_⟩
  · have : (E.xyzz C).pred [] Q [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0] := by
      simpa [vars, Expr.eval, List.range'] using q0
    exact this
  rw [List.drop_zero, add_left_comm]; exact q1

theorem list_four {α : Type} : ∀ {l : List α}, l.length = 4 → ∃ a b c d, l = [a, b, c, d]
  | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩

theorem list_eight {α : Type} : ∀ {l : List α}, l.length = 8 → ∃ a b c d e f g h, l = [a, b, c, d, e, f, g, h]
  | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem join_step {X Y ZZ ZZZ X₂ Y₂ ZZ₂ ZZZ₂ X' Y' ZZ' ZZZ' : C.F} {g : List C.F} {T : C.Point}
    (hR : Formulas.dadd_parabola_xyzz_18m3s.prog.eval [X, Y, ZZ, ZZZ, X₂, Y₂, ZZ₂, ZZZ₂] = [X', Y', ZZ', ZZZ'])
    (q : ZZ ≠ 0 → ∃ H, Rep.xyzz H X Y ZZ ZZZ ∧ Horner (X₂ :: Y₂ :: ZZ₂ :: ZZZ₂ :: g) H T) (hz : ZZ' ≠ 0) :
    ∃ H, Rep.xyzz H X' Y' ZZ' ZZZ' ∧ Horner g H T := by
  have e : ZZ ≠ 0 ∧ ZZ₂ ≠ 0 := by
    refine Formulas.dadd_parabola_xyzz_18m3s.lines hR ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _
    rw [h] at hz
    exact mul_ne_zero_iff.1 (left_ne_zero_of_mul hz)
  obtain ⟨H, hH, r⟩ := q e.1
  rw [Horner] at r
  obtain ⟨A, hA, r⟩ := r e.2
  have c := fun χ => hz (Formulas.dadd_parabola_xyzz_18m3s.case1 (two_ne C) (three_ne C) hH hA hR χ).1
  have := Formulas.dadd_parabola_xyzz_18m3s.correct (two_ne C) (three_ne C) hH hA hR (fun h => c (.inl h))
    fun h => c (.inr h)
  rw [two_zsmul, ← two_nsmul] at this
  exact ⟨_, this, r⟩

/-- One step `2 H + A`; the coordinates of the `k` points that remain are not arguments of the step. -/
def joinStep (k : Nat) : Spec where
  nArg := 8
  nG := 4 * k
  nOut := 4
  nPt := 1
  pre := [{ rep := 71, pt := [(1, 0)], args := vars 0 (8 + 4 * k) }]
  post := [{ rep := 71, pt := [(1, 0)], args := vars (8 + 4 * k) 4 ++ vars 8 (4 * k) }]

theorem joinStep_sound {k : Nat} {B : C.Point} (hj : Has I (E.join B) := by rfl) :
    (joinStep k).Sound I x fun a b => Formulas.dadd_parabola_xyzz_18m3s.prog.eval a = b := by
  intro a g b P y ha hg hb _ _ hR hpre _
  change a.length = 8 at ha
  change g.length = 4 * k at hg
  change b.length = 4 at hb
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  have e0 := map_vars (a ++ g) [] 0 (8 + 4 * k) (by simp [ha, hg])
  rw [List.append_nil] at e0
  have q := hj.elim (hpre _ (List.mem_singleton_self _)) rfl e0
  have e1 : (vars (8 + 4 * k) 4 ++ vars 8 (4 * k)).map (Expr.eval (a ++ g ++ b ++ [])) = b ++ g := by
    rw [List.map_append, map_vars _ _ _ _ (by simp [ha, hg, hb]; omega), List.append_assoc (a ++ g),
      map_vars (a ++ g) _ _ _ (by simp [ha, hg]), List.drop_left' (by simp [ha, hg]), List.drop_left' ha]
  refine hj.intro rfl e1 ?_
  clear e0 e1 hpre
  obtain ⟨X, Y, ZZ, ZZZ, X₂, Y₂, ZZ₂, ZZZ₂, ea⟩ := list_eight ha
  obtain ⟨X', Y', ZZ', ZZZ', eb⟩ := list_four hb
  rw [ea] at q
  rw [ea, eb] at hR
  rw [eb]
  simp only [E.join, List.drop_zero, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    List.drop_succ_cons] at q ⊢
  exact join_step hR q

/-- Arguments `X, Y, ZZ, ZZZ` and `X ZZ, Y ZZZ, ZZ`. -/
def joinEnd : Spec where
  nArg := 7
  nPt := 1
  pre := [{ rep := 71, pt := [(1, 0)], args := vars 0 4 }, { rep := 0, args := [.var 4, .mul (.var 0) (.var 2)] },
    { rep := 0, args := [.var 5, .mul (.var 1) (.var 3)] }, { rep := 0, args := [.var 6, .var 2] }]
  post := [{ rep := 72, pt := [(1, 0)], args := vars 4 3 }]

theorem joinEnd_sound {B : C.Point} (hj : Has I (E.join B) := by rfl) (hr : Has I (E.result B) := by rfl)
    (he : Has I (E.eq C) := by rfl) : Lemma I x joinEnd := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨p0, p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  have q1 : Expr.eval a (.var 4) = Expr.eval a (.var 0) * Expr.eval a (.var 2) := he.elim p1 rfl rfl
  have q2 : Expr.eval a (.var 5) = Expr.eval a (.var 1) * Expr.eval a (.var 3) := he.elim p2 rfl rfl
  have q3 : Expr.eval a (.var 6) = Expr.eval a (.var 2) := he.elim p3 rfl rfl
  refine hr.intro rfl rfl fun hz => ?_
  change Expr.eval a (.var 6) ≠ 0 at hz
  obtain ⟨H, ⟨u, w, h, z, e0, e1, e2⟩, rfl⟩ := hj.elim p0 rfl rfl (show Expr.eval a (.var 2) ≠ 0 from q3 ▸ hz)
  change Expr.eval a (.var 2) ^ 3 = Expr.eval a (.var 3) ^ 2 at e0
  change Expr.eval a (.var 0) = u * Expr.eval a (.var 2) at e1
  change Expr.eval a (.var 1) = w * Expr.eval a (.var 3) at e2
  exact ⟨u, w, h, hz, show Expr.eval a (.var 4) = u * Expr.eval a (.var 6) ^ 2 by rw [q1, q3, e1]; ring,
    show Expr.eval a (.var 5) = w * Expr.eval a (.var 6) ^ 3 by rw [q2, q3, e2, e0]; ring⟩

end NistP.Link
