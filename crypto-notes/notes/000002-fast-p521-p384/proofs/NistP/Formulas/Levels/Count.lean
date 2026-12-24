import NistP.Formulas.Levels.Products
import NistP.Formulas.Rounds
import Mathlib.Data.Finset.Card

/-!
# `3 n - 5` multiplications for the products of all but one

`othersProg n` is a straight-line program of `3 n - 5` lines, each one product of two variables, that gives the
results of `others` on `n ≥ 2` numbers. This is an upper bound; that fewer products are impossible is not claimed.

`others` itself uses nothing but a multiplication, so it can be run on terms, the
product of two terms being the term `.mul a b`; its results then have `3 n - 5` different subterms of this form.
-/
namespace NistP

namespace Terms

/-- The product of two terms is not evaluated. -/
scoped instance : Mul Expr := ⟨.mul⟩
scoped instance : One Expr := ⟨.const 1⟩

/-- The different products inside a term that is made of variables, constants and products. -/
def nodes : Expr → Finset Expr
  | .mul a b => insert (.mul a b) (nodes a ∪ nodes b)
  | _ => ∅

/-- The different products inside a list of terms. -/
def allNodes (es : List Expr) : Finset Expr := es.foldr (fun e s => nodes e ∪ s) ∅

/-- The variables `k, …, k + n - 1`. -/
def vars (k n : ℕ) : List Expr := (List.range' k n).map .var

theorem mul_def (a b : Expr) : a * b = .mul a b := rfl

theorem reads_of_mem_nodes {e p : Expr} (h : e ∈ nodes p) : e.reads ⊆ p.reads ∧ sizeOf e ≤ sizeOf p := by
  induction p with
  | mul a b iha ihb =>
    simp only [nodes, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact ⟨List.Subset.refl _, le_rfl⟩
    · exact ⟨List.Subset.trans (iha h).1 (List.subset_append_left _ _), (iha h).2.trans (by simp; omega)⟩
    · exact ⟨List.Subset.trans (ihb h).1 (List.subset_append_right _ _), (ihb h).2.trans (by simp)⟩
  | _ => simp [nodes] at h

/-- All products of a run of `othersFrom`. -/
def fromNodes (r : List Expr × Expr × Expr) : Finset Expr := allNodes r.1 ∪ (nodes r.2.1 ∪ nodes r.2.2)

theorem fromNodes_spec (n : ℕ) : ∀ (k : ℕ) (p : Expr) (r : List Expr × Expr × Expr),
    r = othersFrom p (.var k) (vars (k + 1) n) → (∀ i ∈ p.reads, i < k) → ∀ j ∈ p.reads,
    (fromNodes r).card = (nodes p).card + 3 * n + 1 ∧ nodes p ⊆ fromNodes r ∧
    (k ∈ r.2.1.reads ∧ ∀ i ∈ r.2.1.reads, k ≤ i) ∧
    ∀ e ∈ fromNodes r, e ∈ nodes p ∨ p.reads ⊆ e.reads ∨ ∀ i ∈ e.reads, k ≤ i := by
  have fresh : ∀ (p q : Expr), Expr.mul p q ∉ nodes p := fun p q h => by
    have := (reads_of_mem_nodes h).2
    simp at this
    omega
  induction n with
  | zero =>
    rintro k p r rfl hp j hj
    have e : fromNodes (othersFrom p (.var k) (vars (k + 1) 0)) = insert (.mul p (.var k)) (nodes p) := by
      ext e
      simp [fromNodes, vars, othersFrom, allNodes, nodes, mul_def]
    rw [e, Finset.card_insert_of_notMem (fresh _ _)]
    refine ⟨rfl, Finset.subset_insert _ _, by simp [vars, othersFrom, Expr.reads], fun e he => ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact .inr (.inl (List.subset_append_left _ _))
    · exact .inl he
  | succ n ih =>
    rintro k p r rfl hp j hj
    obtain ⟨s, hs⟩ : ∃ s, s = othersFrom (.mul p (.var k)) (.var (k + 1)) (vars (k + 1 + 1) n) := ⟨_, rfl⟩
    have hq : ∀ i ∈ (Expr.mul p (.var k)).reads, i < k + 1 := fun i hi => by
      simp only [Expr.reads, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact (hp i hi).trans (Nat.lt_succ_self k)
      · exact Nat.lt_succ_self i
    obtain ⟨hc, hsub, ⟨hk, hge⟩, hall⟩ := ih (k + 1) _ s hs hq k (by simp [Expr.reads])
    have hn : nodes (.mul p (.var k)) = insert (.mul p (.var k)) (nodes p) := by simp [nodes]
    have hsub' : nodes p ⊆ fromNodes s := (hn ▸ Finset.subset_insert _ _ : nodes p ⊆ _).trans hsub
    have er : othersFrom p (.var k) (vars (k + 1) (n + 1))
        = (.mul p s.2.1 :: s.1, .mul (.var k) s.2.1, s.2.2) := by
      rw [hs]; rfl
    have e : fromNodes (.mul p s.2.1 :: s.1, .mul (.var k) s.2.1, s.2.2)
        = insert (.mul p s.2.1) (insert (.mul (.var k) s.2.1) (fromNodes s)) := by
      ext e
      have := @hsub' e
      simp only [fromNodes, allNodes, List.foldr_cons, nodes, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty] at this ⊢
      tauto
    have hjk := hp j hj
    have n₁ : Expr.mul (.var k) s.2.1 ∉ fromNodes s := fun h => by
      rcases hall _ h with h | h | h
      · have := hq (k + 1) ((reads_of_mem_nodes h).1 (by simp [Expr.reads, hk]))
        omega
      · have := h (a := j) (by simp [Expr.reads, hj])
        simp only [Expr.reads, List.mem_append, List.mem_singleton] at this
        rcases this with rfl | this
        · omega
        · have := hge _ this
          omega
      · have := h k (by simp [Expr.reads])
        omega
    have n₂ : Expr.mul p s.2.1 ∉ insert (Expr.mul (.var k) s.2.1) (fromNodes s) := fun h => by
      rcases Finset.mem_insert.1 h with h | h
      · obtain rfl : p = .var k := (Expr.mul.inj h).1
        simp [Expr.reads] at hj
        omega
      rcases hall _ h with h | h | h
      · have := hq (k + 1) ((reads_of_mem_nodes h).1 (by simp [Expr.reads, hk]))
        omega
      · have := h (a := k) (by simp [Expr.reads])
        simp only [Expr.reads, List.mem_append] at this
        rcases this with this | this
        · have := hp _ this
          omega
        · have := hge _ this
          omega
      · have := h j (by simp [Expr.reads, hj])
        omega
    rw [er, e, Finset.card_insert_of_notMem n₂, Finset.card_insert_of_notMem n₁, hc, hn,
      Finset.card_insert_of_notMem (fresh _ _)]
    refine ⟨by omega, hsub'.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)),
      ⟨by simp [Expr.reads], fun i hi => ?_⟩, fun e he => ?_⟩
    · simp only [Expr.reads, List.mem_append, List.mem_singleton] at hi
      rcases hi with rfl | hi
      · exact le_rfl
      · exact Nat.le_of_succ_le (hge i hi)
    · simp only [Finset.mem_insert] at he
      rcases he with rfl | rfl | he
      · exact .inr (.inl (List.subset_append_left _ _))
      · refine .inr (.inr fun i hi => ?_)
        simp only [Expr.reads, List.mem_append, List.mem_singleton] at hi
        rcases hi with rfl | hi
        · exact le_rfl
        · exact Nat.le_of_succ_le (hge i hi)
      · rcases hall e he with h | h | h
        · rcases Finset.mem_insert.1 (hn ▸ h) with rfl | h
          · exact .inr (.inl (List.subset_append_left _ _))
          · exact .inl h
        · exact .inr (.inl (List.Subset.trans (List.subset_append_left _ _) h))
        · exact .inr (.inr fun i hi => Nat.le_of_succ_le (h i hi))

end Terms

open Terms

theorem othersFrom_map {R S : Type*} [Mul R] [Mul S] (φ : R → S) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (p h : R) (t : List R) : othersFrom (φ p) (φ h) (t.map φ) =
      ((othersFrom p h t).1.map φ, φ (othersFrom p h t).2.1, φ (othersFrom p h t).2.2) := by
  induction t generalizing p h with
  | nil => simp [othersFrom, hφ]
  | cons h' t ih => simp only [List.map_cons, othersFrom, ← hφ, ih]

/-- `others` commutes with every map that respects products and `1`. -/
theorem others_map {R S : Type*} [Mul R] [One R] [Mul S] [One S] (φ : R → S)
    (hφ : ∀ a b, φ (a * b) = φ a * φ b) (h1 : φ 1 = 1) (hs : List R) :
    others (hs.map φ) = ((others hs).1.map φ, φ (others hs).2) := by
  match hs with
  | [] => simp [others, h1]
  | [h] => simp [others, h1]
  | h :: h' :: t => simp only [List.map_cons, others, othersFrom_map φ hφ]

/-- STATUS: Run on the variables `0 .. n - 1` as terms, `others` returns terms whose values at any `n` numbers
are the results of `others` on these numbers. -/
theorem others_terms {R : Type*} [CommRing R] (hs : List R) :
    others hs = ((others (vars 0 hs.length)).1.map (Expr.eval hs),
      (others (vars 0 hs.length)).2.eval hs) := by
  rw [← others_map (Expr.eval hs) (fun _ _ => rfl) Int.cast_one]
  congr 1
  refine List.ext_getElem (by simp [vars]) fun i h₁ h₂ => ?_
  simp [vars, Expr.eval, List.getD_eq_getElem?_getD, h₁]

/-- STATUS: For `n ≥ 2` variables the terms that `others` forms for the products of all but one and the product of
all contain exactly `3 n - 5` different products. -/
theorem others_count {n : ℕ} (hn : 2 ≤ n) :
    (allNodes ((others (vars 0 n)).2 :: (others (vars 0 n)).1)).card = 3 * n - 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h, -⟩ := fromNodes_spec m 1 (.var 0) _ rfl (by simp [Expr.reads]) 0 (by simp [Expr.reads])
  have e : vars 0 (m + 2) = .var 0 :: .var 1 :: vars (1 + 1) m := rfl
  rw [e, others]
  convert h using 2
  · ext e
    simp only [fromNodes, allNodes, List.foldr_cons, Finset.mem_union]
    tauto
  · simp [nodes]; omega

/-- Four numbers: seven multiplications, where the five results written out one by one have eleven. -/
example : (allNodes ((others (vars 0 4)).2 :: (others (vars 0 4)).1)).card = 7 := by decide
example : (((others (vars 0 4)).2 :: (others (vars 0 4)).1).map fun e => (nodes e).card).sum = 11 := by decide

/-- `othersFrom` as lines of a program: `p`, `h` and the list are numbers of variables, and `n` is the number of the
first new one. Returns the lines and the variables that hold the three results. -/
def linesFrom (n p h : ℕ) : List ℕ → List Expr × List ℕ × ℕ × ℕ
  | [] => ([.mul (.var p) (.var h)], [p], h, n)
  | h' :: t =>
    let r := linesFrom (n + 1) n h' t
    let m := n + 1 + r.1.length
    (.mul (.var p) (.var h) :: (r.1 ++ [.mul (.var p) (.var r.2.2.1), .mul (.var h) (.var r.2.2.1)]),
      m :: r.2.1, m + 1, r.2.2.2)

/-- The program for `n ≥ 2` inputs; its results are the `n` products of all but one, then the product of all. -/
def othersProg (n : ℕ) : Slp :=
  let r := linesFrom n 0 1 (List.range' 2 (n - 2))
  ⟨n, r.1, r.2.2.1 :: r.2.1 ++ [r.2.2.2]⟩

theorem linesFrom_shape (t : List ℕ) : ∀ n p h, (linesFrom n p h t).1.length = 3 * t.length + 1 ∧
    ∀ e ∈ (linesFrom n p h t).1, ∃ i j, e = .mul (.var i) (.var j) := by
  induction t with
  | nil => simp [linesFrom]
  | cons h' t ih =>
    intro n p h
    obtain ⟨l, s⟩ := ih (n + 1) n h'
    refine ⟨by simp [linesFrom, l]; omega, fun e he => ?_⟩
    simp only [linesFrom, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl | rfl
    exacts [⟨_, _, rfl⟩, s e he, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩]

section
variable {R : Type*} [CommRing R]

private theorem run_append (a b : List Expr) (env : List R) :
    Slp.runLines env (a ++ b) = Slp.runLines (Slp.runLines env a) b := by
  induction a generalizing env with
  | nil => rfl
  | cons e a ih => exact ih _

private theorem run_extends (a : List Expr) (env : List R) :
    ∃ l, Slp.runLines env a = env ++ l ∧ l.length = a.length := by
  induction a generalizing env with
  | nil => exact ⟨[], by simp [Slp.runLines], rfl⟩
  | cons e a ih =>
    obtain ⟨l, h, hl⟩ := ih (env ++ [e.eval env])
    exact ⟨e.eval env :: l, by simp [Slp.runLines, h], by simp [hl]⟩

theorem linesFrom_spec (t : List ℕ) : ∀ (env : List R) (p h : ℕ) (v : List R → ℕ → R),
    v = (fun E i => E.getD i ((0 : ℤ) : R)) → p < env.length → h < env.length → (∀ i ∈ t, i < env.length) →
    ∀ r, r = linesFrom env.length p h t → ∀ E, E = Slp.runLines env r.1 →
    (r.2.1.map (v E), v E r.2.2.1, v E r.2.2.2) = othersFrom (v env p) (v env h) (t.map (v env)) ∧
      (∀ i ∈ r.2.1, i < E.length) ∧ r.2.2.1 < E.length ∧ r.2.2.2 < E.length := by
  induction t with
  | nil =>
    rintro env p h v rfl hp hh - r rfl E rfl
    simp [linesFrom, othersFrom, Slp.runLines, Expr.eval, List.getElem?_append_left, hp, hh]
    omega
  | cons h' t ih =>
    rintro env p h v hv hp hh ht r rfl E rfl
    have old : ∀ (A l : List R) {i : ℕ}, i < A.length → v (A ++ l) i = v A i := fun A l i hi => by
      simp [hv, List.getElem?_append_left hi]
    obtain ⟨x, hx⟩ : ∃ x, x = v env p * v env h := ⟨_, rfl⟩
    have len : (env ++ [x]).length = env.length + 1 := by simp
    obtain ⟨s, hs⟩ : ∃ s, s = linesFrom (env.length + 1) env.length h' t := ⟨_, rfl⟩
    obtain ⟨l, hl, ll⟩ := run_extends s.1 (env ++ [x])
    obtain ⟨e, b₁, b₂, b₃⟩ := ih (env ++ [x]) env.length h' v hv (by omega)
      (len ▸ Nat.lt_succ_of_lt (ht _ (by simp))) (fun i hi => len ▸ Nat.lt_succ_of_lt (ht _ (by simp [hi])))
      s (len ▸ hs) _ hl.symm
    rw [old env _ (ht h' (by simp)), List.map_congr_left fun i hi => old env [x] (ht i (by simp [hi])),
      show v (env ++ [x]) env.length = x by simp [hv]] at e
    obtain ⟨A, hA⟩ : ∃ A, A = env ++ [x] ++ l := ⟨_, rfl⟩
    have lenA : A.length = env.length + 1 + s.1.length := by simp [hA, ll]; omega
    have vp : v A p = v env p := by rw [hA, List.append_assoc, old _ _ hp]
    have vh : v A h = v env h := by rw [hA, List.append_assoc, old _ _ hh]
    rw [← hA] at e b₁ b₂ b₃ hl
    have run : Slp.runLines env (linesFrom env.length p h (h' :: t)).1
        = A ++ [v env p * v A s.2.2.1, v env h * v A s.2.2.1] := by
      have ev : ∀ (B : List R) (i j : ℕ), (Expr.mul (.var i) (.var j)).eval B = v B i * v B j := by
        simp [hv, Expr.eval]
      simp only [linesFrom, ← hs, Slp.runLines, run_append, ev, ← hx, hl]
      rw [old A _ b₂, old A _ (i := h) (by omega), vp, vh, List.append_assoc]
      rfl
    rw [run]
    simp only [linesFrom, ← hs, ← lenA, List.map_cons, othersFrom, ← hx, ← e]
    refine ⟨?_, ?_, by simp, by simp; omega⟩
    · rw [old A _ b₃, List.map_congr_left fun i hi => old A _ (b₁ i hi)]
      simp [hv]
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · simp
      · have := b₁ i hi
        simp; omega

/-- STATUS: For `n ≥ 2` there is a straight-line program of exactly `3 n - 5` lines, each the product of two variables,
whose results on any `n` numbers are those of `others`: the products of all but one and the product of all. -/
theorem othersProg_spec {n : ℕ} (hn : 2 ≤ n) : (othersProg n).nIn = n ∧ (othersProg n).lines.length = 3 * n - 5 ∧
    (∀ e ∈ (othersProg n).lines, ∃ i j, e = .mul (.var i) (.var j)) ∧
    ∀ hs : List R, hs.length = n → (othersProg n).eval hs = (others hs).1 ++ [(others hs).2] := by
  obtain ⟨l, s⟩ := linesFrom_shape (List.range' 2 (n - 2)) n 0 1
  refine ⟨rfl, by simp [othersProg, l]; omega, s, ?_⟩
  rintro hs rfl
  obtain ⟨e, -⟩ := linesFrom_spec (List.range' 2 (hs.length - 2)) hs 0 1 _ rfl (by omega) (by omega)
    (fun i hi => by simp [List.mem_range'_1] at hi; omega) _ rfl _ rfl
  match hs, hn with
  | a :: b :: t, _ =>
    have et : (List.range' 2 ((a :: b :: t).length - 2)).map (fun i => (a :: b :: t).getD i ((0 : ℤ) : R)) = t :=
      List.ext_getElem (by simp) fun i h₁ h₂ => by simp [Nat.add_comm 2 i, h₂]
    rw [et] at e
    have e : _ = othersFrom a b t := e
    simp only [others, ← e, Slp.eval, othersProg, List.map_append, List.map_cons, List.map_nil]

end

example : (othersProg 4).eval [2, 3, 5, (7 : ℤ)] = [105, 70, 42, 30, 210] ∧ (othersProg 4).lines.length = 7 := by decide

end NistP
