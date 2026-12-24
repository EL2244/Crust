import NistP.Formulas.Slp
import Mathlib.Tactic.Common
import Mathlib.Data.List.GetD

/-!
# A program as a part of another one

If the lines of a short program are, after a renaming of variables, lines of a long one (`Slp.partOf`, decided by
evaluation), then what is proved of the short program holds for these variables of the long one (`Slp.exists_vars`).
-/
namespace NistP

universe u

def Expr.renamed (σ : ℕ → ℕ) : Expr → Expr
  | .var i => .var (σ i)
  | .const c => .const c
  | .add a b => .add (a.renamed σ) (b.renamed σ)
  | .sub a b => .sub (a.renamed σ) (b.renamed σ)
  | .neg a => .neg (a.renamed σ)
  | .smul c a => .smul c (a.renamed σ)
  | .mul a b => .mul (a.renamed σ) (b.renamed σ)
  | .sq a => .sq (a.renamed σ)

def Expr.under (n : ℕ) : Expr → Bool
  | .var i => i < n
  | .const _ => true
  | .add a b | .sub a b | .mul a b => a.under n && b.under n
  | .neg a | .smul _ a | .sq a => a.under n

/-- Under the renaming `σ` the lines of `s` are lines of `big`. -/
def Slp.partOf (s big : Slp) (σ : ℕ → ℕ) : Bool :=
  (List.range s.lines.length).all (fun j =>
    let e := s.lines.getD j default
    e.under (s.nIn + j) && big.nIn ≤ σ (s.nIn + j) && big.lines[σ (s.nIn + j) - big.nIn]? == some (e.renamed σ) &&
      (e.renamed σ).under (σ (s.nIn + j))) &&
  s.outs.all (· < s.nIn + s.lines.length)

variable {R : Type u} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

theorem Expr.eval_renamed {σ : ℕ → ℕ} {env E : List R} {n : ℕ}
    (h : ∀ i < n, env.getD i ((0 : Int) : R) = E.getD (σ i) ((0 : Int) : R)) {e : Expr} (he : e.under n = true) :
    e.eval env = (e.renamed σ).eval E := by
  induction e <;> simp_all [Expr.under, Expr.eval, Expr.renamed]

theorem Expr.renamed_id (e : Expr) : e.renamed id = e := by
  induction e <;> simp_all [Expr.renamed]

theorem Slp.runLines_concat (es : List Expr) (env : List R) :
    ∃ l, Slp.runLines env es = env ++ l ∧ l.length = es.length := by
  induction es generalizing env with
  | nil => exact ⟨[], by simp [Slp.runLines], rfl⟩
  | cons e es ih =>
    obtain ⟨l, h1, h2⟩ := ih (env ++ [e.eval env])
    exact ⟨e.eval env :: l, by simp [Slp.runLines, h1], by simp [h2]⟩

theorem Slp.runLines_old (es : List Expr) (env : List R) {i : ℕ} (h : i < env.length) (d : R) :
    env.getD i d = (Slp.runLines env es).getD i d := by
  obtain ⟨l, h1, -⟩ := Slp.runLines_concat es env
  rw [h1, List.getD_append _ _ _ _ h]

theorem Slp.runLines_line (es : List Expr) (env : List R) {j : ℕ} {e : Expr} (h : es[j]? = some e)
    (he : e.under (env.length + j) = true) :
    (Slp.runLines env es).getD (env.length + j) ((0 : Int) : R) = e.eval (Slp.runLines env es) := by
  induction es generalizing env j with
  | nil => simp at h
  | cons f es ih =>
    cases j with
    | zero =>
      obtain rfl : f = e := by simpa using h
      have := Expr.eval_renamed (σ := id) (fun i hi => Slp.runLines_old (f :: es) env hi _) he
      rw [Expr.renamed_id] at this
      rw [← this, Slp.runLines, ← Slp.runLines_old es _ (by simp)]
      simp
    | succ j =>
      have := ih (env ++ [f.eval env]) (j := j) (by simpa using h) (by simpa [Nat.add_assoc, Nat.add_comm 1] using he)
      simpa [Nat.add_assoc, Nat.add_comm 1, Slp.runLines] using this

private theorem run_part {σ : ℕ → ℕ} {E : List R} (es : List Expr) (env : List R)
    (h : ∀ j < es.length, (es.getD j default).under (env.length + j) = true ∧
      E.getD (σ (env.length + j)) ((0 : Int) : R) = ((es.getD j default).renamed σ).eval E)
    (inv : ∀ i < env.length, env.getD i ((0 : Int) : R) = E.getD (σ i) ((0 : Int) : R)) :
    ∀ i < env.length + es.length,
      (Slp.runLines env es).getD i ((0 : Int) : R) = E.getD (σ i) ((0 : Int) : R) := by
  induction es generalizing env with
  | nil => exact inv
  | cons e es ih =>
    have len : (env ++ [e.eval env]).length = env.length + 1 := by simp
    intro i hi
    refine ih (env ++ [e.eval env]) (fun j hj => ?_) (fun i hi => ?_) i (by rw [len]; simp at hi; omega)
    · rw [len, Nat.add_assoc, Nat.add_comm 1]; exact h (j + 1) (by simpa using hj)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (len ▸ hi) with hi | rfl
      · rw [List.getD_append _ _ _ _ hi]; exact inv i hi
      · have := h 0 (by simp)
        rw [Nat.add_zero] at this
        rw [this.2, ← Expr.eval_renamed inv this.1]; simp

/-- The variables of a program after it has run. -/
def Slp.vars (s : Slp) (inp : List R) (i : ℕ) : R := (Slp.runLines inp s.lines).getD i ((0 : Int) : R)

theorem Slp.eval_eq_vars (s : Slp) (inp : List R) : s.eval inp = s.outs.map (s.vars inp) := rfl

theorem Slp.vars_input (s : Slp) (inp : List R) {i : ℕ} (h : i < inp.length) :
    s.vars inp i = inp.getD i ((0 : Int) : R) := (Slp.runLines_old _ _ h _).symm

theorem Slp.partOf_sound {s big : Slp} {σ : ℕ → ℕ} (h : s.partOf big σ = true) {inp : List R}
    (hi : inp.length = big.nIn) :
    s.eval (((List.range s.nIn).map σ).map (big.vars inp)) = (s.outs.map σ).map (big.vars inp) := by
  simp only [Slp.partOf, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have len : (((List.range s.nIn).map σ).map (big.vars inp)).length = s.nIn := by simp
  have := run_part (σ := σ) (E := Slp.runLines inp big.lines) s.lines _ (fun j hj => by
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h.1 j hj
    rw [len]
    have e : σ (s.nIn + j) = inp.length + (σ (s.nIn + j) - big.nIn) := by omega
    exact ⟨a, by rw [e]; exact Slp.runLines_line _ _ c (e ▸ d)⟩) (fun i hi => by
    rw [len] at hi; simp [List.getD_eq_getElem?_getD, hi, Slp.vars])
  rw [List.map_map (l := s.outs), Slp.eval]
  exact List.map_congr_left fun o ho => this o (by rw [len]; exact h.2 o ho)

/-- The variables `V` of a run of `big` satisfy every program that is a part of it. -/
theorem Slp.exists_vars (big : Slp) {inp : List R} (hi : inp.length = big.nIn) :
    ∃ V : ℕ → R, inp = (List.range big.nIn).map V ∧ big.eval inp = big.outs.map V ∧
      ∀ (s : Slp) (σ : ℕ → ℕ) (I O : List ℕ), s.partOf big σ = true → (List.range s.nIn).map σ = I →
        s.outs.map σ = O → s.eval (I.map V) = O.map V := by
  refine ⟨big.vars inp, List.ext_getElem (by simp [hi]) fun i h _ => ?_, rfl, ?_⟩
  · simp [big.vars_input inp h, List.getD_eq_getElem?_getD, h]
  · rintro s σ _ _ h rfl rfl
    exact Slp.partOf_sound h hi

end NistP
