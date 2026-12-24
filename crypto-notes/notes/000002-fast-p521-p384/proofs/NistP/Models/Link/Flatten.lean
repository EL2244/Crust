import NistP.Arith.SlpEquiv
/-! # A chain of programs as one program -/
namespace NistP

universe u

def Expr.subst (ρ : Nat → Expr) : Expr → Expr
  | .var i => ρ i
  | .const c => .const c
  | .add a b => .add (a.subst ρ) (b.subst ρ)
  | .sub a b => .sub (a.subst ρ) (b.subst ρ)
  | .neg a => .neg (a.subst ρ)
  | .smul c a => .smul c (a.subst ρ)
  | .mul a b => .mul (a.subst ρ) (b.subst ρ)
  | .sq a => .sq (a.subst ρ)

/-- The variables of a program whose inputs are `a` and whose lines start at variable `n`. -/
def placed (a : List Expr) (n i : Nat) : Expr := if i < a.length then a.getD i (.const 0) else .var (n + (i - a.length))

/-- The lines, and the variables of the chain as expressions; `n` variables exist. -/
def Chain.lines (n : Nat) (vs : List Expr) : List (Slp × List Expr) → List Expr × List Expr
  | [] => ([], vs)
  | (f, a) :: r =>
    let a' := a.map (Expr.subst fun i => vs.getD i (.const 0))
    let o := f.outs.map fun i => if i < a'.length + f.lines.length then placed a' n i else .const 0
    let x := Chain.lines (n + f.lines.length) (vs ++ o) r
    (f.lines.map (Expr.subst (placed a' n)) ++ x.1, x.2)

def Chain.flat (t : Chain) : Slp :=
  let x := Chain.lines t.nIn ((List.range t.nIn).map .var) t.apps
  ⟨t.nIn, x.1 ++ t.outs.map (Expr.subst fun i => x.2.getD i (.const 0)),
    (List.range t.outs.length).map (t.nIn + x.1.length + ·)⟩

variable {R : Type u} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

theorem Expr.eval_subst {ρ : Nat → Expr} {E A : List R} (h : ∀ i, (ρ i).eval E = A.getD i ((0 : Int) : R)) (e : Expr) :
    (e.subst ρ).eval E = e.eval A := by
  induction e <;> simp only [Expr.subst, Expr.eval, *]

theorem Slp.runLines_append (l r : List Expr) (E : List R) :
    Slp.runLines E (l ++ r) = Slp.runLines (Slp.runLines E l) r := by
  induction l generalizing E with
  | nil => rfl
  | cons e l ih => exact ih _

/-- The expressions have the given values, whatever variables are added. -/
def Stands (E : List R) (vs : List Expr) (A : List R) : Prop := ∀ x, vs.map (·.eval (E ++ x)) = A

theorem Stands.getD {E A : List R} {vs : List Expr} (h : Stands E vs A) (x : List R) (i : Nat) :
    (vs.getD i (.const 0)).eval (E ++ x) = A.getD i ((0 : Int) : R) := by
  rw [← h x]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? <;> rfl

theorem Stands.placed {E A : List R} {a : List Expr} (h : Stands E a A) (x : List R) (i : Nat) :
    (placed a E.length i).eval (E ++ x) = (A ++ x).getD i ((0 : Int) : R) := by
  have hl : A.length = a.length := by rw [← h x, List.length_map]
  unfold NistP.placed
  split
  · rw [h.getD]; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
  · simp only [Expr.eval, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
    congr 2; omega

theorem Stands.run {E A : List R} {a : List Expr} (h : Stands E a A) (l : List Expr) (x : List R) :
    ∃ y, y.length = l.length ∧ Slp.runLines (E ++ x) (l.map (Expr.subst (NistP.placed a E.length))) = E ++ (x ++ y) ∧
      Slp.runLines (A ++ x) l = A ++ (x ++ y) := by
  induction l generalizing x with
  | nil => exact ⟨[], rfl, by simp [Slp.runLines], by simp [Slp.runLines]⟩
  | cons e l ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih (x ++ [e.eval (A ++ x)])
    refine ⟨e.eval (A ++ x) :: y, by simp [h1], ?_, ?_⟩
    · simpa [Slp.runLines, Expr.eval_subst (h.placed x)] using h2
    · simpa [Slp.runLines] using h3

theorem Chain.lines_run : ∀ (apps : List (Slp × List Expr)) (E A : List R) (vs : List Expr), Stands E vs A →
    (Slp.runLines E (Chain.lines E.length vs apps).1).length = E.length + (Chain.lines E.length vs apps).1.length ∧
    Stands (Slp.runLines E (Chain.lines E.length vs apps).1) (Chain.lines E.length vs apps).2 (Chain.run A apps)
  | [], _, _, _, h => ⟨rfl, h⟩
  | (f, a) :: r, E, A, vs, h => by
    have ha : Stands E (a.map (Expr.subst fun i => vs.getD i (.const 0))) (a.map (·.eval A)) := fun x => by
      rw [List.map_map]; exact List.map_congr_left fun e _ => Expr.eval_subst (h.getD x) e
    obtain ⟨y, h1, h2, h3⟩ := ha.run f.lines []
    simp only [List.append_nil, List.nil_append] at h2 h3
    have := Chain.lines_run r (E ++ y) (A ++ f.eval (a.map (·.eval A))) (vs ++ f.outs.map fun i =>
        if i < (a.map (Expr.subst fun i => vs.getD i (.const 0))).length + f.lines.length then
          placed (a.map (Expr.subst fun i => vs.getD i (.const 0))) E.length i else .const 0) fun x => by
      rw [List.map_append, List.append_assoc, h, Slp.eval, h3, List.map_map]
      refine congrArg _ (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp, List.length_map]
      split
      · rw [ha.placed, ← List.append_assoc]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega)]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    simp only [Chain.lines, Slp.runLines_append, h2, Chain.run, List.length_append, List.length_map, h1] at this ⊢
    exact ⟨by omega, this.2⟩

theorem Stands.runAll {E A : List R} {vs : List Expr} (h : Stands E vs A) : Slp.runLines E vs = E ++ A := by
  induction vs generalizing E A with
  | nil => rw [← h []]; simp [Slp.runLines]
  | cons e vs ih =>
    have h0 := h []
    cases A with
    | nil => simp at h0
    | cons c A =>
      simp only [List.map_cons, List.append_nil, List.cons.injEq] at h0
      rw [Slp.runLines, h0.1, ih (A := A) fun x => by
        have := h (c :: x); simp only [List.map_cons, List.cons.injEq] at this; simpa using this.2]
      simp

/-- The program computes what the chain computes. -/
theorem Chain.flat_eval (t : Chain) (a : List R) (h : a.length = t.nIn) : t.flat.eval a = t.eval a := by
  have h0 : Stands a ((List.range t.nIn).map .var) a := fun x => by
    apply List.ext_getElem (by simp [h])
    intro i h1 h2
    simp [Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, h2]
  obtain ⟨h1, h2⟩ := Chain.lines_run t.apps a a _ h0
  rw [h] at h1 h2
  have h3 : Stands _ (t.outs.map (Expr.subst fun i =>
      (Chain.lines t.nIn ((List.range t.nIn).map .var) t.apps).2.getD i (.const 0))) (t.eval a) := fun x => by
    rw [List.map_map]; exact List.map_congr_left fun e _ => Expr.eval_subst (h2.getD x) e
  simp only [Chain.flat, Slp.eval, Slp.runLines_append, h3.runAll]
  have hl : (t.eval a).length = t.outs.length := by simp [Chain.eval]
  apply List.ext_getElem (by simp [hl])
  intro i h4 h5
  simp [List.getD_eq_getElem?_getD, ← h1, h5]

end NistP
