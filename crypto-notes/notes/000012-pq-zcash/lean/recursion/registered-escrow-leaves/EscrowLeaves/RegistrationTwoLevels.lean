import EscrowLeaves.RegistrationBound
/-! The bound on registration when the table is digested in two levels, as the prototype does. -/
namespace RegistrationBound.TwoLevels
open Finset RandomOracle
set_option linter.unusedSectionVars false
variable {Sa A B Z K Cv Dg Dv Nu X O Y : Type}
/-- An index is a chunk and a place in it. Among the other G-points are (chunk) and (salt, chunk digests, context). -/
abbrev Pt2 (Sa A B Z Cv Dg Dv Nu X O : Type) :=
  Pt Sa (A × B) Z Cv Dg Dv Nu ((B → Cv × Dg) ⊕ (Sa × (A → Dv) × X) ⊕ O)
abbrev pH (c : B → Cv × Dg) : Pt2 Sa A B Z Cv Dg Dv Nu X O := .inr (.inr (.inr (.inl c)))
abbrev pT (s : Sa) (h : A → Dv) (x : X) : Pt2 Sa A B Z Cv Dg Dv Nu X O := .inr (.inr (.inr (.inr (.inl (s, h, x)))))
variable (R : Rd Sa (A × B) K Cv Dg Dv Y)

/-- The log holds the queries that digest (salt, table) to d, under some context. -/
def Dig (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) (sa : Sa) (t : A × B → Cv × Dg) (d : Dv) : Prop :=
  ∃ h x y, (pT sa h x, y) ∈ D ∧ R.d y = d ∧ ∀ a, ∃ y', (pH fun b => t (a, b), y') ∈ D ∧ R.d y' = h a
/-- Verify accepted (salt, table, nu, S), its queries being in the log -/
def Acc (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) (sa : Sa) (t : A × B → Cv × Dg) (ν : Nu)
    (S : Set (A × B)) : Prop :=
  ∃ d y2, Dig R D sa t d ∧ (pC d ν, y2) ∈ D ∧ R.sel y2 = some S ∧
    ∀ i ∉ S, ∃ z y, (pL sa i z, y) ∈ D ∧ t i = (R.c y, R.W sa i (R.s y))
def Bad (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) : Prop :=
  ∃ sa t ν S, Acc R D sa t ν S ∧ ∀ i ∈ S, ¬ good R D sa t i
def ColH (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) : Prop :=
  ∃ c y c' y', (pH c, y) ∈ D ∧ (pH c', y') ∈ D ∧ c ≠ c' ∧ R.d y = R.d y'
def ColT (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) : Prop :=
  ∃ s h x y s' h' x' y', (pT s h x, y) ∈ D ∧ (pT s' h' x', y') ∈ D ∧ (s, h, x) ≠ (s', h', x') ∧ R.d y = R.d y'
def Hit (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) : Prop :=
  ∃ sa t ν d y2, Dig R D sa t d ∧ (pC d ν, y2) ∈ D ∧ R.sel y2 = some {i | ¬ good R D sa t i}

/-- A cheater queries G at the indices of L, fills the table honestly outside S and not honestly on S, digests it, and
draws the challenge S. It wins. -/
theorem bad_of_guess (G : Pt2 Sa A B Z Cv Dg Dv Nu X O → Y) (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y))
    (sa : Sa) (t : A × B → Cv × Dg) (x : X) (ν : Nu) (S L : Set (A × B)) (z : A × B → Z) (h : A → Dv) (d : Dv)
    (hh : h = fun a => R.d (G (pH fun b => t (a, b)))) (hd : d = R.d (G (pT sa h x)))
    (hD : ∀ p y, (p, y) ∈ D ↔ y = G p ∧
      ((∃ a, p = pH fun b => t (a, b)) ∨ p = pT sa h x ∨ p = pC d ν ∨ ∃ i ∈ L, p = pL sa i (z i)))
    (ht : ∀ i ∉ S, i ∈ L ∧ t i = (R.c (G (pL sa i (z i))), R.W sa i (R.s (G (pL sa i (z i))))))
    (hf : ∀ i ∈ S, i ∈ L → t i ≠ (R.c (G (pL sa i (z i))), R.W sa i (R.s (G (pL sa i (z i))))))
    (hs : R.sel (G (pC d ν)) = some S) : Bad R D := by
  refine ⟨sa, t, ν, S, ⟨d, _, ⟨h, x, _, (hD _ _).2 ⟨rfl, .inr (.inl rfl)⟩, hd.symm,
    fun a => ⟨_, (hD _ _).2 ⟨rfl, .inl ⟨a, rfl⟩⟩, by rw [hh]⟩⟩, (hD _ _).2 ⟨rfl, .inr (.inr (.inl rfl))⟩, hs,
    fun i hi => ⟨z i, _, (hD _ _).2 ⟨rfl, .inr (.inr (.inr ⟨i, (ht i hi).1, rfl⟩))⟩, (ht i hi).2⟩⟩, ?_⟩
  rintro i hi ⟨z', y', m, h1, h2⟩
  obtain ⟨rfl, ⟨_, n⟩ | n | n | ⟨j, hj, n⟩⟩ := (hD _ _).1 m <;> cases n
  exact hf _ hi hj (Prod.ext h1.symm h2.symm)

theorem bad_hit {D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)} (h : Bad R D) : Hit R D := by
  obtain ⟨sa, t, ν, S, ⟨d, y2, a, b, c, e⟩, f⟩ := h
  refine ⟨sa, t, ν, d, y2, a, b, ?_⟩
  rw [c]; congr 1; ext i
  refine ⟨f i, fun h => ?_⟩
  by_contra hi
  obtain ⟨z, y, g1, g2⟩ := e i hi
  exact h ⟨z, y, g1, by rw [g2], by rw [g2]⟩

theorem dig_unique {D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)} (nH : ¬ ColH R D) (nT : ¬ ColT R D)
    {sa sa' : Sa} {t t' : A × B → Cv × Dg} {d : Dv} (u : Dig R D sa t d) (v : Dig R D sa' t' d) :
    sa = sa' ∧ t = t' := by
  obtain ⟨h, x, y, a, b, c⟩ := u
  obtain ⟨h', x', y', a', b', c'⟩ := v
  have e : (sa, h, x) = (sa', h', x') := by
    by_contra n; exact nT ⟨_, _, _, _, _, _, _, _, a, a', n, b.trans b'.symm⟩
  obtain ⟨rfl, rfl, rfl⟩ : sa = sa' ∧ h = h' ∧ x = x' := by simpa using e
  refine ⟨rfl, funext fun i => ?_⟩
  obtain ⟨y1, m, q⟩ := c i.1
  obtain ⟨y2, m', q'⟩ := c' i.1
  have : (fun b => t (i.1, b)) = fun b => t' (i.1, b) := by
    by_contra n; exact nH ⟨_, _, _, _, m, m', n, q.trans q'.symm⟩
  exact congrFun this i.2

variable [Fintype Sa] [Fintype A] [Fintype B] [Fintype Z] [Fintype Cv] [Fintype Dg] [Fintype Dv] [Fintype Nu]
  [Fintype X] [Fintype O] [Fintype Y] [Nonempty Y] [Nonempty A]

open Classical in
theorem one_query (e δ : ℝ) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hc : ∀ v, ((univ.filter fun y => R.c y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hd : ∀ v, ((univ.filter fun y => R.d y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hs : ∀ S, ((univ.filter fun y => R.sel y = some S).card : ℝ) ≤ e * Fintype.card Y)
    (j : ℕ) (D : Finset (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)) (hD : D.card ≤ j)
    (hP : ¬ (ColH R D ∨ ColT R D ∨ Hit R D)) (x : Pt2 Sa A B Z Cv Dg Dv Nu X O)
    {_ : DecidableEq (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y)}
    {_ : DecidablePred fun y => ColH R (insert (x, y) D) ∨ ColT R (insert (x, y) D) ∨ Hit R (insert (x, y) D)} :
    ((univ.filter fun y => ColH R (insert (x, y) D) ∨ ColT R (insert (x, y) D) ∨ Hit R (insert (x, y) D)).card : ℝ)
      ≤ max e ((j * Fintype.card A : ℕ) * δ) * Fintype.card Y := by
  have hY : (0:ℝ) ≤ Fintype.card Y := by positivity
  have m1 := mul_le_mul_of_nonneg_right (le_max_left e ((j * Fintype.card A : ℕ) * δ)) hY
  have m2 := mul_le_mul_of_nonneg_right (le_max_right e ((j * Fintype.card A : ℕ) * δ)) hY
  have hD' : D.card ≤ j * Fintype.card A := hD.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have m0 : ((∅ : Finset Y).card : ℝ) ≤ max e ((j * Fintype.card A : ℕ) * δ) * Fintype.card Y := by
    simp only [card_empty, Nat.cast_zero]; exact le_trans (by positivity) m1
  obtain ⟨y0⟩ := ‹Nonempty Y›
  obtain ⟨a0⟩ := ‹Nonempty A›
  obtain ⟨nH, nT, nX⟩ : ¬ ColH R D ∧ ¬ ColT R D ∧ ¬ Hit R D := by simpa only [not_or] using hP
  rcases x with ⟨sa0, i0, z0⟩ | q | ⟨d0, ν0⟩ | c0 | ⟨s0, h0, x0⟩ | o
  · refine le_trans (card_hit R.c δ hδ hc D _ hD'
      (fun p => match p.1 with | .inr (.inr (.inr (.inl c))) => (c i0.2).1 | _ => R.c y0) _ ?_) m2
    rintro y (a | a | ⟨sa, t, ν, d, y2, a, b, c⟩)
    · exact absurd (by simpa [ColH] using a) (by simpa [ColH] using nH)
    · exact absurd (by simpa [ColT] using a) (by simpa [ColT] using nT)
    · have a' : Dig R D sa t d := by simpa [Dig] using a
      obtain ⟨y', m, -⟩ := a'.choose_spec.choose_spec.choose_spec.2.2 i0.1
      refine ⟨_, m, ?_⟩
      by_contra hne
      refine nX ⟨sa, t, ν, d, y2, a', by simpa using b, ?_⟩
      rw [c]; congr 1; ext i
      refine not_congr ⟨?_, fun ⟨z, y', g, g'⟩ => ⟨z, y', mem_insert_of_mem g, g'⟩⟩
      rintro ⟨z, y', g, g'⟩
      rcases mem_insert.1 g with g | g
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at g
        obtain ⟨⟨-, rfl, -⟩, rfl⟩ := g
        exact absurd g'.1 hne
      · exact ⟨z, y', g, g'⟩
  · rw [filter_eq_empty_iff.2]
    · exact m0
    rintro y - (a | a | a)
    · exact absurd (by simpa [ColH] using a) (by simpa [ColH] using nH)
    · exact absurd (by simpa [ColT] using a) (by simpa [ColT] using nT)
    · exact absurd (by simpa [Hit, Dig, good] using a) (by simpa [Hit, Dig, good] using nX)
  · have key : ∀ y, ColH R (insert (pC d0 ν0, y) D) ∨ ColT R (insert (pC d0 ν0, y) D) ∨
        Hit R (insert (pC d0 ν0, y) D) → ∃ sa t, Dig R D sa t d0 ∧ R.sel y = some {i | ¬ good R D sa t i} := by
      rintro y (a | a | ⟨sa, t, ν, d, y2, a, b, c⟩)
      · exact absurd (by simpa [ColH] using a) (by simpa [ColH] using nH)
      · exact absurd (by simpa [ColT] using a) (by simpa [ColT] using nT)
      · have a' : Dig R D sa t d := by simpa [Dig] using a
        have c' : R.sel y2 = some {i | ¬ good R D sa t i} := by rw [c]; simp [good]
        rcases mem_insert.1 b with b | b
        · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at b
          obtain ⟨⟨rfl, -⟩, rfl⟩ := b
          exact ⟨sa, t, a', c'⟩
        · exact absurd ⟨sa, t, ν, d, y2, a', b, c'⟩ nX
    by_cases ex : ∃ sa t, Dig R D sa t d0
    · obtain ⟨sa1, t1, a1⟩ := ex
      refine le_trans ?_ ((hs {i | ¬ good R D sa1 t1 i}).trans m1)
      norm_cast
      apply card_le_card
      intro y hy
      obtain ⟨sa, t, a, c⟩ := key y (mem_filter.1 hy).2
      obtain ⟨rfl, rfl⟩ := dig_unique R nH nT a a1
      exact mem_filter.2 ⟨mem_univ _, c⟩
    · rw [filter_eq_empty_iff.2]
      · exact m0
      intro y _ h
      obtain ⟨sa, t, a, -⟩ := key y h
      exact ex ⟨sa, t, a⟩
  · refine le_trans (card_hit R.d δ hδ hd (D ×ˢ (univ : Finset A)) _
      (by rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ hD)
      (fun p => match p.1.1 with | .inr (.inr (.inr (.inr (.inl q)))) => q.2.1 p.2 | _ => R.d p.1.2) _ ?_) m2
    rintro y (⟨c, y1, c', y', a, b, n, d⟩ | a | ⟨sa, t, ν, d, y2, ⟨h, x, y1, a, a', a''⟩, b, c⟩)
    · rcases mem_insert.1 a with a | a <;> rcases mem_insert.1 b with b | b
      · have := a.trans b.symm
        simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at this
        exact absurd this.1 n
      · exact ⟨(_, a0), mem_product.2 ⟨b, mem_univ _⟩, by rw [← (Prod.mk.inj a).2]; exact d⟩
      · exact ⟨(_, a0), mem_product.2 ⟨a, mem_univ _⟩, by rw [← (Prod.mk.inj b).2]; exact d.symm⟩
      · exact absurd ⟨c, y1, c', y', a, b, n, d⟩ nH
    · exact absurd (by simpa [ColT] using a) (by simpa [ColT] using nT)
    · have m : (pT sa h x, y1) ∈ D := by simpa using a
      by_contra hne
      refine nX ⟨sa, t, ν, d, y2, ⟨h, x, y1, m, a', fun k => ?_⟩, by simpa using b, by rw [c]; simp [good]⟩
      obtain ⟨y', g, g'⟩ := a'' k
      rcases mem_insert.1 g with g | g
      · exact absurd ⟨(_, k), mem_product.2 ⟨m, mem_univ _⟩, by rw [← (Prod.mk.inj g).2]; exact g'⟩ hne
      · exact ⟨y', g, g'⟩
  · refine le_trans (card_hit R.d δ hδ hd D _ hD'
      (fun p => match p.1 with | .inr (.inr (.inl q)) => q.1 | _ => R.d p.2) _ ?_) m2
    rintro y (a | ⟨s, h, x, y1, s', h', x', y', a, b, n, d⟩ | ⟨sa, t, ν, d, y2, ⟨h, x, y1, a, a', a''⟩, b, c⟩)
    · exact absurd (by simpa [ColH] using a) (by simpa [ColH] using nH)
    · rcases mem_insert.1 a with a | a <;> rcases mem_insert.1 b with b | b
      · have := a.trans b.symm
        simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at this
        exact absurd (Prod.ext this.1.1 (Prod.ext this.1.2.1 this.1.2.2)) n
      · exact ⟨_, b, by rw [← (Prod.mk.inj a).2]; exact d⟩
      · exact ⟨_, a, by rw [← (Prod.mk.inj b).2]; exact d.symm⟩
      · exact absurd ⟨s, h, x, y1, s', h', x', y', a, b, n, d⟩ nT
    · have b' : (pC d ν, y2) ∈ D := by simpa using b
      rcases mem_insert.1 a with a | a
      · exact ⟨_, b', by rw [← (Prod.mk.inj a).2]; exact a'⟩
      · exact absurd ⟨sa, t, ν, d, y2, ⟨h, x, y1, a, a', by simpa using a''⟩, b', by rw [c]; simp [good]⟩ nX
  · rw [filter_eq_empty_iff.2]
    · exact m0
    rintro y - (a | a | a)
    · exact absurd (by simpa [ColH] using a) (by simpa [ColH] using nH)
    · exact absurd (by simpa [ColT] using a) (by simpa [ColT] using nT)
    · exact absurd (by simpa [Hit, Dig, good] using a) (by simpa [Hit, Dig, good] using nX)

open Classical in
/-- With n chunks: Pr_G[some accepted registration has no good index in S] ≤ Q e + n Q^2 δ / 2 -/
theorem regGood (e δ : ℝ) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hc : ∀ v, ((univ.filter fun y => R.c y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hd : ∀ v, ((univ.filter fun y => R.d y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hs : ∀ S, ((univ.filter fun y => R.sel y = some S).card : ℝ) ≤ e * Fintype.card Y)
    (Adv : List (Pt2 Sa A B Z Cv Dg Dv Nu X O × Y) → Pt2 Sa A B Z Cv Dg Dv Nu X O) (Q : ℕ) :
    ((univ.filter fun G : Pt2 Sa A B Z Cv Dg Dv Nu X O → Y => Bad R (run Adv G Q).toFinset).card : ℝ)
      ≤ (Q * e + Q ^ 2 * (Fintype.card A * δ) / 2) * Fintype.card (Pt2 Sa A B Z Cv Dg Dv Nu X O → Y) := by
  have u := union_bound Adv (fun D => ColH R D ∨ ColT R D ∨ Hit R D)
    (fun j => max e ((j * Fintype.card A : ℕ) * δ)) (fun j => le_max_of_le_left he) (by simp [ColH, ColT, Hit])
    (fun j D hD _ hP x _ => one_query R e δ he hδ hc hd hs j D hD hP x) Q
  have s : ∑ j ∈ range Q, max e ((j * Fintype.card A : ℕ) * δ) ≤ Q * e + Q ^ 2 * (Fintype.card A * δ) / 2 := by
    clear u
    simp only [Nat.cast_mul, mul_assoc]
    have h0 : 0 ≤ Fintype.card A * δ := by positivity
    generalize Fintype.card A * δ = ε at h0
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [sum_range_succ]; push_cast
      have h1 : 0 ≤ Q * ε := by positivity
      have : max e (Q * ε) ≤ e + Q * ε := max_le (by linarith) (by linarith)
      nlinarith
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_right s (by positivity)))
  norm_cast
  apply card_le_card
  intro G hG
  simp only [mem_filter, mem_univ, true_and] at hG ⊢
  exact Or.inr (Or.inr (bad_hit R hG))

/-- The answers as in Section C, with secrets from any finite set K. -/
noncomputable def rdWide {I K V : Type} (g u : ℕ) (W : Sa → I → K → Dg) :
    Rd Sa I K V Dg V ((Fin g → Bool) × (Fin u → I) × K × V × V) where
  s y := y.2.2.1
  c y := y.2.2.2.1
  d y := y.2.2.2.2
  sel := selC g u _
  W := W

open Classical in
/-- For 8 chunks of 512 entries, values of 256 bits, secrets and contexts from any finite sets, and any hash W, the
fraction of oracles is at most Q e_reg + Q^2 / 2^254. -/
theorem regGood_prototype {V : Type} [Fintype V] [Nonempty V] [Fintype K] [Nonempty K]
    (hA : Fintype.card A = 8) (hB : Fintype.card B = 2 ^ 9) (hV : Fintype.card V = 2 ^ 256)
    (g u : ℕ) (W : Sa → A × B → K → Dg) (Adv) (Q : ℕ) :
    ((univ.filter fun G : Pt2 Sa A B Z V Dg V Nu X O → _ =>
        Bad (rdWide g u W) (run Adv G Q).toFinset).card : ℝ)
      ≤ (Q * (u.factorial / 2 ^ (12 * u + g)) + Q ^ 2 / 2 ^ 254) *
        Fintype.card (Pt2 Sa A B Z V Dg V Nu X O → (Fin g → Bool) × (Fin u → A × B) × K × V × V) := by
  have c : ∀ {A B K V : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype V] [Nonempty V] (v : V),
      ((univ.filter fun y : A × B × K × V × V => y.2.2.2.1 = v).card : ℝ)
        ≤ 1 / Fintype.card V * Fintype.card (A × B × K × V × V) ∧
      ((univ.filter fun y : A × B × K × V × V => y.2.2.2.2 = v).card : ℝ)
        ≤ 1 / Fintype.card V * Fintype.card (A × B × K × V × V) := by
    intro A B K V _ _ _ _ _ v
    have e : (1 / Fintype.card V * Fintype.card (A × B × K × V × V) : ℝ) = (univ : Finset (A × B × K × V)).card := by
      have : (Fintype.card V : ℝ) ≠ 0 := by simp
      simp; field_simp
    rw [e]
    constructor <;> norm_cast
    · refine card_le_card_of_injOn (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.2)) (by simp) ?_
      rintro ⟨_, _, _, _, _⟩ h ⟨_, _, _, _, _⟩ h' q
      simp_all
    · refine card_le_card_of_injOn (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.1)) (by simp) ?_
      rintro ⟨_, _, _, _, _⟩ h ⟨_, _, _, _, _⟩ h' q
      simp_all
  have hI : Fintype.card (A × B) = 2 ^ 12 := by rw [Fintype.card_prod, hA, hB]; norm_num
  have : Nonempty (A × B) := Fintype.card_pos_iff.1 (by rw [hI]; norm_num)
  have := regGood (rdWide g u W) (u.factorial / (2 ^ g * (Fintype.card (A × B) : ℝ) ^ u)) (1 / Fintype.card V)
    (by positivity) (by positivity) (fun v => (c v).1) (fun v => (c v).2)
    (fun S => by convert e_reg g u (K × V × V) S using 3; rfl) Adv Q
  refine le_trans (b := (Q * (u.factorial / (2 ^ g * (Fintype.card (A × B) : ℝ) ^ u)) +
      Q ^ 2 * (Fintype.card A * (1 / Fintype.card V)) / 2) *
    Fintype.card (Pt2 Sa A B Z V Dg V Nu X O → (Fin g → Bool) × (Fin u → A × B) × K × V × V))
    (by convert this) (le_of_eq ?_)
  rw [hI, hA, hV, pow_add, pow_mul, mul_comm ((2:ℝ) ^ g), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    show (2:ℝ) ^ 256 = 2 ^ 254 * 4 by rw [show 256 = 254 + 2 from rfl, pow_add]; norm_num]
  generalize (2:ℝ) ^ 254 = a
  ring

open Classical in
/-- The event occurs at the prototype's sizes: whatever W is, a constant oracle lets a cheater of at most
4,106 queries win. It queries every index, and puts another commitment v' at the eleven that stay unopened. -/
theorem bad_closed {V : Type} (W : V → Fin 8 × Fin 512 → K → Dg) (k : K) (v v' : V) (hv : v' ≠ v) (ν : Nu) (x : X) :
    ∃ (G : Pt2 V (Fin 8) (Fin 512) V V Dg V Nu X O → _) (Adv : _) (Q : ℕ), Q ≤ 4106 ∧
      (∀ i, ∃ z y, (pL v i z, y) ∈ run Adv G Q) ∧ Bad (rdWide 22 11 W) (run Adv G Q).toFinset := by
  let f : Fin 11 → Fin 8 × Fin 512 := fun n => (0, n.castLE (by norm_num))
  have inj : Function.Injective f := fun a b h => Fin.castLE_injective _ (Prod.mk.inj h).2
  let y : (Fin 22 → Bool) × (Fin 11 → Fin 8 × Fin 512) × K × V × V := (fun _ => false, f, k, v, v)
  let t : Fin 8 × Fin 512 → V × Dg := fun i => (if i ∈ Set.range f then v' else v, W v i k)
  let ps : Finset (Pt2 V (Fin 8) (Fin 512) V V Dg V Nu X O) :=
    (univ.image fun a => pH fun b => t (a, b)) ∪ (insert (pT v (fun _ => v) x) (insert (pC v ν)
      (univ.image fun i => pL v i v)))
  have r : ∀ (e : ℕ → Pt2 V (Fin 8) (Fin 512) V V Dg V Nu X O) Q p y',
      (p, y') ∈ run (fun l => e l.length) (fun _ => y) Q ↔ y' = y ∧ ∃ j < Q, p = e j := by
    intro e Q p y'
    induction Q with
    | zero => simp [run]
    | succ Q ih =>
      simp only [run, List.mem_cons, Prod.mk.injEq, ih, run_len, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, j, b, c⟩)
        exacts [⟨b, Q, .inr rfl, a⟩, ⟨a, j, .inl b, c⟩]
      · rintro ⟨a, j, b | rfl, c⟩
        exacts [.inr ⟨a, j, b, c⟩, .inl ⟨c, a⟩]
  refine ⟨fun _ => y, fun l => ps.toList.getD l.length (pC v ν), ps.toList.length, ?_, fun i => ?_, ?_⟩
  · rw [length_toList]
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))).trans ?_)
    simp
  · have m : pL v i v ∈ ps.toList := by simp [ps]
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    exact ⟨v, y, (r (fun j => ps.toList.getD j (pC v ν)) _ _ _).2
      ⟨rfl, j, hj, by rw [List.getD_eq_getElem _ _ hj, e]⟩⟩
  · refine bad_of_guess _ (fun _ => y) _ v t x ν (Set.range f) Set.univ (fun _ => v) (fun _ => v) v rfl rfl
      (fun p y' => ?_) (fun i hi => ⟨trivial, Prod.ext (if_neg hi) rfl⟩)
      (fun i hi _ e => hv ((if_pos hi).symm.trans (congrArg Prod.fst e))) (if_pos ⟨fun _ => rfl, inj⟩)
    rw [List.mem_toFinset, r fun j => ps.toList.getD j (pC v ν)]
    refine and_congr_right fun _ => Iff.trans (b := p ∈ ps.toList) ⟨?_, fun h => ?_⟩ ?_
    · rintro ⟨j, hj, rfl⟩
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      exact ⟨j, hj, (List.getD_eq_getElem _ _ hj).symm⟩
    · simp only [ps, mem_toList, mem_union, mem_image, mem_insert, mem_univ, true_and, Set.mem_univ,
        eq_comm (b := p)]

/-- At the prototype's (u, g) = (11, 22) and 2^124 queries, the bound is below 0.053. -/
theorem prototype_num : (2:ℝ) ^ 124 * (Nat.factorial 11 / 2 ^ (12 * 11 + 22)) + (2 ^ 124) ^ 2 / 2 ^ 254 < 0.053 := by
  norm_num [Nat.factorial]
end RegistrationBound.TwoLevels
#print axioms RegistrationBound.TwoLevels.regGood_prototype
#print axioms RegistrationBound.TwoLevels.bad_closed
#print axioms RegistrationBound.TwoLevels.prototype_num
