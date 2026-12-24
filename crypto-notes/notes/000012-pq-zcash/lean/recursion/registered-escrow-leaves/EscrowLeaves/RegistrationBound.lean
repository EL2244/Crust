import LowDegreePcd.RandomFunctionQueries
/-! Classical bound, over a uniformly random G. -/
namespace RegistrationBound
open Finset RandomOracle
set_option linter.unusedSectionVars false
variable {Sa I Z K Cv Dg Dv Nu O Y : Type}
/-- G-points: (L,salt,i,z), (D,salt,(c_i,a_i)_i), (C,d,nu), anything else (GGM nodes, other uses of G) -/
abbrev Pt (Sa I Z Cv Dg Dv Nu O : Type) := (Sa × I × Z) ⊕ (Sa × (I → Cv × Dg)) ⊕ (Dv × Nu) ⊕ O
abbrev pL (s : Sa) (i : I) (z : Z) : Pt Sa I Z Cv Dg Dv Nu O := .inl (s, i, z)
abbrev pD (s : Sa) (t : I → Cv × Dg) : Pt Sa I Z Cv Dg Dv Nu O := .inr (.inl (s, t))
abbrev pC (d : Dv) (ν : Nu) : Pt Sa I Z Cv Dg Dv Nu O := .inr (.inr (.inl (d, ν)))

/-- how an answer is read; sel y = some S iff zero bits and distinct indices -/
structure Rd (Sa I K Cv Dg Dv Y : Type) where
  s : Y → K
  c : Y → Cv
  d : Y → Dv
  sel : Y → Option (Set I)
  W : Sa → I → K → Dg
variable (R : Rd Sa I K Cv Dg Dv Y)

def good (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) (sa : Sa) (t : I → Cv × Dg) (i : I) : Prop :=
  ∃ z y, (pL sa i z, y) ∈ D ∧ R.c y = (t i).1 ∧ R.W sa i (R.s y) = (t i).2
/-- Verify accepted (salt, table, nu, S), its queries being in the log -/
def Acc (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) (sa : Sa) (t : I → Cv × Dg) (ν : Nu) (S : Set I) : Prop :=
  ∃ y1 y2, (pD sa t, y1) ∈ D ∧ (pC (R.d y1) ν, y2) ∈ D ∧ R.sel y2 = some S ∧
    ∀ i ∉ S, ∃ z y, (pL sa i z, y) ∈ D ∧ t i = (R.c y, R.W sa i (R.s y))
def Bad (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) : Prop :=
  ∃ sa t ν S, Acc R D sa t ν S ∧ ∀ i ∈ S, ¬ good R D sa t i
def Col (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) : Prop :=
  ∃ sa t y sa' t' y', (pD sa t, y) ∈ D ∧ (pD sa' t', y') ∈ D ∧ (sa, t) ≠ (sa', t') ∧ R.d y = R.d y'
def Hit (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) : Prop :=
  ∃ sa t ν y1 y2, (pD sa t, y1) ∈ D ∧ (pC (R.d y1) ν, y2) ∈ D ∧ R.sel y2 = some {i | ¬ good R D sa t i}

/-- A cheater queries G at the indices of L, fills the table honestly outside S and not honestly on S, and draws the
challenge S. It wins. -/
theorem bad_of_guess (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) (sa : Sa) (t : I → Cv × Dg) (ν : Nu) (S L : Set I)
    (y1 y2 : Y) (z : I → Z) (y : I → Y)
    (hD : ∀ p, p ∈ D ↔ p = (pD sa t, y1) ∨ p = (pC (R.d y1) ν, y2) ∨ ∃ i ∈ L, p = (pL sa i (z i), y i))
    (ht : ∀ i ∉ S, i ∈ L ∧ t i = (R.c (y i), R.W sa i (R.s (y i))))
    (hf : ∀ i ∈ S, i ∈ L → t i ≠ (R.c (y i), R.W sa i (R.s (y i)))) (hs : R.sel y2 = some S) : Bad R D := by
  refine ⟨sa, t, ν, S, ⟨y1, y2, by simp [hD], by simp [hD], hs,
    fun i hi => ⟨z i, y i, (hD _).2 (Or.inr (Or.inr ⟨i, (ht i hi).1, rfl⟩)), (ht i hi).2⟩⟩, ?_⟩
  rintro i hi ⟨z', y', h, h1, h2⟩
  simp only [hD, Prod.mk.injEq, reduceCtorEq, false_and, false_or, Sum.inl.injEq] at h
  obtain ⟨j, hj, ⟨-, rfl, -⟩, rfl⟩ := h
  exact hf _ hi hj (Prod.ext h1.symm h2.symm)

theorem bad_hit {D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)} (h : Bad R D) : Hit R D := by
  obtain ⟨sa, t, ν, S, ⟨y1, y2, a, b, c, e⟩, f⟩ := h
  refine ⟨sa, t, ν, y1, y2, a, b, ?_⟩
  rw [c]; congr 1; ext i
  refine ⟨f i, fun h => ?_⟩
  by_contra hi
  obtain ⟨z, y, g1, g2⟩ := e i hi
  exact h ⟨z, y, g1, by rw [g2], by rw [g2]⟩

open Classical in
theorem card_hit {α V : Type} [Fintype Y] (f : Y → V) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ v, ((univ.filter fun y => f y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (D : Finset α) (j : ℕ) (hD : D.card ≤ j) (g : α → V) (P : Y → Prop) {_ : DecidablePred P} (hP : ∀ y, P y → ∃ p ∈ D, f y = g p) :
    ((univ.filter P).card : ℝ) ≤ j * δ * Fintype.card Y := by
  have : univ.filter P ⊆ D.biUnion fun p => univ.filter fun y => f y = g p := by
    intro y hy
    obtain ⟨p, hp, e⟩ := hP y (mem_filter.1 hy).2
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨mem_univ _, e⟩⟩
  have c := (Nat.cast_le (α := ℝ)).2 ((card_le_card this).trans card_biUnion_le)
  push_cast at c
  have c2 := sum_le_sum (s := D) fun p _ => hf (g p)
  rw [sum_const, nsmul_eq_mul] at c2
  have : (D.card : ℝ) ≤ j := by exact_mod_cast hD
  have h3 : 0 ≤ δ * Fintype.card Y := by positivity
  nlinarith

variable [Fintype Sa] [Fintype I] [Fintype Z] [Fintype Cv] [Fintype Dg] [Fintype Dv] [Fintype Nu]
  [Fintype O] [Fintype Y] [Nonempty Y]

open Classical in
theorem one_query (e δ : ℝ) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hc : ∀ v, ((univ.filter fun y => R.c y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hd : ∀ v, ((univ.filter fun y => R.d y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hs : ∀ S, ((univ.filter fun y => R.sel y = some S).card : ℝ) ≤ e * Fintype.card Y)
    (j : ℕ) (D : Finset (Pt Sa I Z Cv Dg Dv Nu O × Y)) (hD : D.card ≤ j)
    (hP : ¬ (Col R D ∨ Hit R D)) (x : Pt Sa I Z Cv Dg Dv Nu O)
    {_ : DecidableEq (Pt Sa I Z Cv Dg Dv Nu O × Y)}
    {_ : DecidablePred fun y => Col R (insert (x, y) D) ∨ Hit R (insert (x, y) D)} :
    ((univ.filter fun y => Col R (insert (x, y) D) ∨ Hit R (insert (x, y) D)).card : ℝ)
      ≤ max e (j * δ) * Fintype.card Y := by
  have hY : (0:ℝ) ≤ Fintype.card Y := by positivity
  have m1 := mul_le_mul_of_nonneg_right (le_max_left e (j * δ)) hY
  have m2 := mul_le_mul_of_nonneg_right (le_max_right e (j * δ)) hY
  obtain ⟨y0⟩ := ‹Nonempty Y›
  rcases x with ⟨sa0, i0, z0⟩ | ⟨sa0, t0⟩ | ⟨d0, ν0⟩ | o
  · refine le_trans (card_hit R.c δ hδ hc D j hD
      (fun p => match p.1 with | .inr (.inl q) => (q.2 i0).1 | _ => R.c y0) _ ?_) m2
    rintro y (⟨sa, t, y1, sa', t', y', a, b, c⟩ | ⟨sa, t, ν, y1, y2, a, b, c⟩)
    · exact absurd (Or.inl ⟨sa, t, y1, sa', t', y', by simpa using a, by simpa using b, c⟩) hP
    · have a' : (pD sa t, y1) ∈ D := by simpa using a
      refine ⟨_, a', ?_⟩
      by_contra hne
      refine hP (Or.inr ⟨sa, t, ν, y1, y2, a', by simpa using b, ?_⟩)
      rw [c]; congr 1; ext i
      refine not_congr ⟨?_, fun ⟨z, y', g, g'⟩ => ⟨z, y', mem_insert_of_mem g, g'⟩⟩
      rintro ⟨z, y', g, g'⟩
      rcases mem_insert.1 g with g | g
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at g
        obtain ⟨⟨-, rfl, -⟩, rfl⟩ := g
        exact absurd g'.1 hne
      · exact ⟨z, y', g, g'⟩
  · refine le_trans (card_hit R.d δ hδ hd D j hD
      (fun p => match p.1 with | .inr (.inr (.inl q)) => q.1 | _ => R.d p.2) _ ?_) m2
    rintro y (⟨sa, t, y1, sa', t', y', a, b, c, d⟩ | ⟨sa, t, ν, y1, y2, a, b, c⟩)
    · rcases mem_insert.1 a with a | a <;> rcases mem_insert.1 b with b | b
      · have := a.trans b.symm
        simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at this
        exact absurd (Prod.ext this.1.1 this.1.2) c
      · exact ⟨_, b, by rw [← (Prod.mk.inj a).2]; exact d⟩
      · exact ⟨_, a, by rw [← (Prod.mk.inj b).2]; exact d.symm⟩
      · exact absurd (Or.inl ⟨sa, t, y1, sa', t', y', a, b, c, d⟩) hP
    · have b' : (pC (R.d y1) ν, y2) ∈ D := by simpa using b
      rcases mem_insert.1 a with a | a
      · exact ⟨_, b', by rw [← (Prod.mk.inj a).2]⟩
      · refine absurd (Or.inr ⟨sa, t, ν, y1, y2, a, b', ?_⟩) hP
        rw [c]; simp [good]
  · by_cases ex : ∃ sa t y1, (pD sa t, y1) ∈ D ∧ R.d y1 = d0
    · obtain ⟨sa1, t1, y3, a1, d1⟩ := ex
      refine le_trans ?_ ((hs {i | ¬ good R D sa1 t1 i}).trans m1)
      norm_cast
      apply card_le_card
      intro y hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases (mem_filter.1 hy).2 with ⟨sa, t, y1, sa', t', y', a, b, c⟩ | ⟨sa, t, ν, y1, y2, a, b, c⟩
      · exact absurd (Or.inl ⟨sa, t, y1, sa', t', y', by simpa using a, by simpa using b, c⟩) hP
      · have a' : (pD sa t, y1) ∈ D := by simpa using a
        have c' : R.sel y2 = some {i | ¬ good R D sa t i} := by rw [c]; simp [good]
        rcases mem_insert.1 b with b | b
        · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at b
          by_cases q : (sa, t) = (sa1, t1)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
            rw [← b.2]; exact c'
          · exact absurd (Or.inl ⟨sa, t, y1, sa1, t1, y3, a', a1, q, b.1.1.trans d1.symm⟩) hP
        · exact absurd (Or.inr ⟨sa, t, ν, y1, y2, a', b, c'⟩) hP
    · rw [filter_eq_empty_iff.2]
      · simp only [card_empty, Nat.cast_zero]; exact le_trans (by positivity) m1
      rintro y - (⟨sa, t, y1, sa', t', y', a, b, c⟩ | ⟨sa, t, ν, y1, y2, a, b, c⟩)
      · exact hP (Or.inl ⟨sa, t, y1, sa', t', y', by simpa using a, by simpa using b, c⟩)
      · have a' : (pD sa t, y1) ∈ D := by simpa using a
        have c' : R.sel y2 = some {i | ¬ good R D sa t i} := by rw [c]; simp [good]
        rcases mem_insert.1 b with b | b
        · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at b
          exact ex ⟨sa, t, y1, a', b.1.1⟩
        · exact hP (Or.inr ⟨sa, t, ν, y1, y2, a', b, c'⟩)
  · rw [filter_eq_empty_iff.2]
    · simp only [card_empty, Nat.cast_zero]; exact le_trans (by positivity) m1
    rintro y - (⟨sa, t, y1, sa', t', y', a, b, c⟩ | ⟨sa, t, ν, y1, y2, a, b, c⟩)
    · exact hP (Or.inl ⟨sa, t, y1, sa', t', y', by simpa using a, by simpa using b, c⟩)
    · exact hP (Or.inr ⟨sa, t, ν, y1, y2, by simpa using a, by simpa using b, by rw [c]; simp [good]⟩)

open Classical in
/-- Pr_G[some accepted Reg has no good index in S] ≤ Q e + Q^2 δ / 2 -/
theorem regGood (e δ : ℝ) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hc : ∀ v, ((univ.filter fun y => R.c y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hd : ∀ v, ((univ.filter fun y => R.d y = v).card : ℝ) ≤ δ * Fintype.card Y)
    (hs : ∀ S, ((univ.filter fun y => R.sel y = some S).card : ℝ) ≤ e * Fintype.card Y)
    (A : List (Pt Sa I Z Cv Dg Dv Nu O × Y) → Pt Sa I Z Cv Dg Dv Nu O) (Q : ℕ) :
    ((univ.filter fun G : Pt Sa I Z Cv Dg Dv Nu O → Y => Bad R (run A G Q).toFinset).card : ℝ)
      ≤ (Q * e + Q ^ 2 * δ / 2) * Fintype.card (Pt Sa I Z Cv Dg Dv Nu O → Y) := by
  have u := union_bound A (fun D => Col R D ∨ Hit R D) (fun j => max e (j * δ))
    (fun j => le_max_of_le_left he) (by simp [Col, Hit])
    (fun j D hD _ hP x _ => one_query R e δ he hδ hc hd hs j D hD hP x) Q
  have s : ∑ j ∈ range Q, max e (j * δ) ≤ Q * e + Q ^ 2 * δ / 2 := by
    clear u
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [sum_range_succ]; push_cast
      have : max e (Q * δ) ≤ e + Q * δ := max_le (by have : 0 ≤ Q * δ := by positivity
                                                     linarith) (by linarith)
      nlinarith
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_right s (by positivity)))
  norm_cast
  apply card_le_card
  intro G hG
  simp only [mem_filter, mem_univ, true_and] at hG ⊢
  exact Or.inr (bad_hit R hG)

open Classical in
/-- e_reg = u! / (2^g |I|^u): answers (g bits, u indices, rest) -/
noncomputable def selC (g u : ℕ) (Rest : Type) (y : (Fin g → Bool) × (Fin u → I) × Rest) : Option (Set I) :=
  if (∀ k, y.1 k = false) ∧ Function.Injective y.2.1 then some (Set.range y.2.1) else none

open Classical in
theorem e_reg (g u : ℕ) (Rest : Type) [Fintype Rest] [Nonempty I] (S : Set I) :
    ((univ.filter fun y => selC g u Rest y = some S).card : ℝ)
      ≤ (u.factorial / (2 ^ g * (Fintype.card I : ℝ) ^ u)) *
        Fintype.card ((Fin g → Bool) × (Fin u → I) × Rest) := by
  have hI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have e : (u.factorial / (2 ^ g * (Fintype.card I : ℝ) ^ u)) *
        Fintype.card ((Fin g → Bool) × (Fin u → I) × Rest) = (u.factorial * Fintype.card Rest : ℕ) := by
    simp; field_simp
  rw [e]; norm_cast
  rcases (univ.filter fun y => selC g u Rest y = some S).eq_empty_or_nonempty with h | ⟨y0, h0⟩
  · rw [h]; simp
  have key : ∀ y, selC g u Rest y = some S →
      (∀ k, y.1 k = false) ∧ Function.Injective y.2.1 ∧ Set.range y.2.1 = S := by
    intro y hy; unfold selC at hy
    split_ifs at hy with c
    exact ⟨c.1, c.2, Option.some.inj hy⟩
  obtain ⟨-, i0, r0⟩ := key y0 (mem_filter.1 h0).2
  have : (univ.filter fun y => selC g u Rest y = some S) ⊆
      univ.image fun q : Equiv.Perm (Fin u) × Rest => ((fun _ => false), y0.2.1 ∘ q.1, q.2) := by
    intro y hy
    obtain ⟨a, b, c⟩ := key y (mem_filter.1 hy).2
    have : ∀ k, ∃ l, y0.2.1 l = y.2.1 k := fun k => by
      have : y.2.1 k ∈ Set.range y0.2.1 := by rw [r0, ← c]; exact ⟨k, rfl⟩
      exact this
    choose σ hσ using this
    have inj : Function.Injective σ := fun k l h => b (by rw [← hσ, ← hσ, h])
    refine mem_image.2 ⟨(Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), y.2.2), mem_univ _, ?_⟩
    exact Prod.ext (funext fun k => (a k).symm) (Prod.ext (funext fun k => hσ k) rfl)
  refine (card_le_card this).trans (card_image_le.trans ?_)
  simp [Fintype.card_perm]

/-- The answers of Section C: g bits and u indices for the tag C, a secret and a commitment for L, a digest for D. -/
noncomputable def rdPage {V : Type} (g u : ℕ) (W : Sa → I → V → Dg) :
    Rd Sa I V V Dg V
      ((Fin g → Bool) × (Fin u → I) × V × V × V) where
  s y := y.2.2.1
  c y := y.2.2.2.1
  d y := y.2.2.2.2
  sel := selC g u _
  W := W

open Classical in
/-- Lemma 5 for 4,096 secrets and values of 256 bits: the fraction of oracles is at most Q e_reg + Q^2 / 2^257. -/
theorem regGood_page {V : Type} [Fintype V] [Nonempty V] (hI : Fintype.card I = 2 ^ 12) (hV : Fintype.card V = 2 ^ 256)
    (g u : ℕ) (W : Sa → I → V → Dg) (A) (Q : ℕ) :
    ((univ.filter fun G : Pt Sa I Z V Dg V Nu O → _ =>
        Bad (rdPage g u W) (run A G Q).toFinset).card : ℝ)
      ≤ (Q * (u.factorial / 2 ^ (12 * u + g)) + Q ^ 2 / 2 ^ 257) *
        Fintype.card (Pt Sa I Z V Dg V Nu O →
          (Fin g → Bool) × (Fin u → I) × V × V × V) := by
  have c : ∀ {A B V : Type} [Fintype A] [Fintype B] [Fintype V] [Nonempty V] (v : V),
      ((univ.filter fun y : A × B × V × V × V => y.2.2.2.1 = v).card : ℝ)
        ≤ 1 / Fintype.card V * Fintype.card (A × B × V × V × V) ∧
      ((univ.filter fun y : A × B × V × V × V => y.2.2.2.2 = v).card : ℝ)
        ≤ 1 / Fintype.card V * Fintype.card (A × B × V × V × V) := by
    intro A B V _ _ _ _ v
    have e : (1 / Fintype.card V * Fintype.card (A × B × V × V × V) : ℝ) = (univ : Finset (A × B × V × V)).card := by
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
  have : Nonempty I := Fintype.card_pos_iff.1 (by rw [hI]; norm_num)
  have := regGood (rdPage g u W) (u.factorial / (2 ^ g * (Fintype.card I : ℝ) ^ u)) (1 / Fintype.card V)
    (by positivity) (by positivity) (fun v => (c v).1) (fun v => (c v).2)
    (fun S => by convert e_reg g u (V × V × V) S using 3; rfl) A Q
  refine le_trans (b := (Q * (u.factorial / (2 ^ g * (Fintype.card I : ℝ) ^ u)) + Q ^ 2 * (1 / Fintype.card V) / 2) *
    Fintype.card (Pt Sa I Z V Dg V Nu O → (Fin g → Bool) × (Fin u → I) × V × V × V)) (by convert this) (le_of_eq ?_)
  rw [hI, hV, pow_add, pow_mul, mul_comm ((2:ℝ) ^ g), pow_succ (2:ℝ) 256, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  generalize (2:ℝ) ^ 256 = a
  ring

/-- (m,u,g) = (12,11,22): 2^-129 < e_reg < 2^-128 -/
theorem e_reg_num : Nat.factorial 11 * 2 ^ 128 < 2 ^ 22 * (2 ^ 12) ^ 11 ∧
    2 ^ 22 * (2 ^ 12) ^ 11 < Nat.factorial 11 * 2 ^ 129 := by norm_num [Nat.factorial]
/-- (m,u,g) = (12,9,16): 2^-106 < e_reg < 2^-105 -/
theorem e_reg_num' : Nat.factorial 9 * 2 ^ 105 < 2 ^ 16 * (2 ^ 12) ^ 9 ∧
    2 ^ 16 * (2 ^ 12) ^ 9 < Nat.factorial 9 * 2 ^ 106 := by norm_num [Nat.factorial]
end RegistrationBound
#print axioms RegistrationBound.regGood
#print axioms RegistrationBound.regGood_page
#print axioms RegistrationBound.bad_of_guess
#print axioms RegistrationBound.e_reg_num
