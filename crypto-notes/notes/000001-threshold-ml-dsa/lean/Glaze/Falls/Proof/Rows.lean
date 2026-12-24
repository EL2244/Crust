import Glaze.Falls.Statement.Rows
import Adaptive.Proof.Views

/-! # Rows and covers whose missing leaf is written at the fall: the proof

Fix a list of acts and its last book. Writing the missing leaves by this book is one to one on tapes, and it turns the coins
of the simulator into leaves on which the real prover gives the same outputs at each act of the list. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Falls.Rows

open Finset Polynomial Adaptive
open scoped Classical

variable {N : ℕ} {F Pair Digit Row Cover : Type} [Field F] {s : Setting N F Pair Digit}

namespace Setting

theorem total_add (f g : F[X]) : s.total (f + g) = s.total f + s.total g := by simp [total, sum_add_distrib]

theorem total_sub (f g : F[X]) : s.total (f - g) = s.total f - s.total g := by simp [total, sum_sub_distrib]

theorem total_C_mul (a : F) (f : F[X]) : s.total (C a * f) = a * s.total f := by simp [total, mul_sum]

theorem Fits.pos (hs : s.Fits) : 1 ≤ s.k := by
  by_contra h
  have : IsEmpty (Fin s.k) := ⟨fun i => by have := i.2; omega⟩
  exact hs.2 (by simp [total])

theorem zero_first (c : Fin (2 * s.k - 2)) : s.zero.eval (s.first c) = 0 := Lagrange.eval_nodal_at_node (mem_univ c)

theorem degree_zero' : s.zero.degree = (2 * s.k - 2 : ℕ) := by
  rw [zero, Lagrange.degree_nodal, card_univ, Fintype.card_fin]

theorem cover_first (hs : s.Fits) (u : Fin (2 * s.k - 2) → F) (σ : F) (c : Fin (2 * s.k - 2)) :
    (s.cover u σ).eval (s.first c) = u c := by
  rw [cover, eval_add, eval_mul, zero_first, mul_zero, add_zero,
    Lagrange.eval_interpolate_at_node _ hs.1.injOn (mem_univ c)]

theorem cover_total (hs : s.Fits) (u : Fin (2 * s.k - 2) → F) (σ : F) : s.total (s.cover u σ) = σ := by
  rw [cover, total_add, total_C_mul, div_mul_cancel₀ _ hs.2, add_sub_cancel]

theorem cover_degree (hs : s.Fits) (u : Fin (2 * s.k - 2) → F) (σ : F) : (s.cover u σ).degree < (2 * s.k - 1 : ℕ) := by
  have lt : ((2 * s.k - 2 : ℕ) : WithBot ℕ) < (2 * s.k - 1 : ℕ) := by
    have := hs.pos
    exact_mod_cast (by omega : 2 * s.k - 2 < 2 * s.k - 1)
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · have := Lagrange.degree_interpolate_lt u (s := univ) hs.1.injOn
    rw [card_univ, Fintype.card_fin] at this
    exact this.trans lt
  · rw [← smul_eq_C_mul]
    exact ((degree_smul_le _ _).trans_eq degree_zero').trans_lt lt

theorem eq_zero_of_first (hk : 1 ≤ s.k) (hs : Function.Injective s.first) {D : F[X]} (hD : D.degree < (2 * s.k - 1 : ℕ)) (h0 : ∀ c, D.eval (s.first c) = 0) :
    D = C (D.coeff (2 * s.k - 2)) * s.zero := by
  have monic : s.zero.Monic := Lagrange.nodal_monic
  have nat : s.zero.natDegree = 2 * s.k - 2 := natDegree_eq_of_degree_eq_some degree_zero'
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (univ : Finset (Fin (2 * s.k - 2))) hs.injOn ?_ fun c _ => by
    rw [eval_sub, eval_mul, zero_first, mul_zero, h0, sub_zero]
  rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul]
  rcases hm.eq_or_lt with rfl | lt
  · have := monic.coeff_natDegree
    rw [nat] at this
    rw [this, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (p := s.zero) (nat.trans_lt lt), mul_zero, sub_zero]
    exact (degree_lt_iff_coeff_zero _ _).1 hD m (by omega)

theorem cover_unique (hs : s.Fits) {u : Fin (2 * s.k - 2) → F} {σ : F} {M : F[X]} (hM : M.degree < (2 * s.k - 1 : ℕ))
    (hu : ∀ c, M.eval (s.first c) = u c) (hσ : s.total M = σ) : M = s.cover u σ := by
  have e := eq_zero_of_first hs.pos hs.1 ((degree_sub_le M (s.cover u σ)).trans_lt (max_lt hM (cover_degree hs u σ))) fun c => by
    rw [eval_sub, hu, cover_first hs, sub_self]
  have t := congrArg s.total e
  rw [total_sub, cover_total hs, hσ, sub_self, total_C_mul] at t
  rw [(mul_eq_zero.1 t.symm).resolve_right hs.2, C_0, zero_mul] at e
  exact sub_eq_zero.1 e

end Setting

theorem coverClaim : CoverClaim := fun _ _ _ _ _ s hs u σ _ =>
  ⟨fun e => e ▸ ⟨s.cover_degree hs u σ, s.cover_first hs u σ, s.cover_total hs u σ⟩, fun h => s.cover_unique hs h.1 h.2.1 h.2.2⟩

/-- Rows, weights and lasting parts have their degrees, and an opened cover is committed and weighs committed rows alone. -/
structure Book.Good (b : Book s Row Cover) : Prop where
  rows : ∀ p r f, b.rows p r = some f → f.degree < s.k
  opened : ∀ p m o, b.opened p m = some o → b.covers p m ≠ none ∧ (∀ r, (o.1 r).degree < s.k) ∧
    (∀ r, b.rows p r = none → o.1 r = 0) ∧ o.2.degree < (2 * s.k - 1 : ℕ)

/-- The second book keeps all entries of the first, and adds none on the pairs of a fallen prover. -/
structure Book.Ext (b B : Book s Row Cover) : Prop where
  fallen : b.fallen ⊆ B.fallen
  rows : ∀ p r f, b.rows p r = some f → B.rows p r = some f
  covers : ∀ p m σ, b.covers p m = some σ → B.covers p m = some σ
  opened : ∀ p m o, b.opened p m = some o → B.opened p m = some o
  frozen : ∀ p, s.prover p ∈ b.fallen → B.rows p = b.rows p ∧ B.covers p = b.covers p ∧ B.opened p = b.opened p

theorem Book.Ext.refl (b : Book s Row Cover) : b.Ext b :=
  ⟨Subset.refl _, fun _ _ _ => id, fun _ _ _ => id, fun _ _ _ => id, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Book.Ext.trans {a b c : Book s Row Cover} (h : a.Ext b) (h' : b.Ext c) : a.Ext c :=
  ⟨h.fallen.trans h'.fallen, fun p r f e => h'.rows p r f (h.rows p r f e), fun p r f e => h'.covers p r f (h.covers p r f e),
    fun p r f e => h'.opened p r f (h.opened p r f e), fun p hp =>
      let x := h.frozen p hp
      let y := h'.frozen p (h.fallen hp)
      ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩⟩

theorem book_refused {a : Act s Row Cover} {as : List (Act s Row Cover)} (h : ¬ (book as).Takes a) : book (a :: as) = book as :=
  if_neg h

theorem put_some {α β γ : Type} {g : α → β → Option γ} {p : α} {r : β} (hn : g p r = none) (y : γ) (q : α) (x : β) (f : γ)
    (e : g q x = some f) : (if q = p ∧ x = r then some y else g q x) = some f := by
  rw [if_neg, e]
  rintro ⟨rfl, rfl⟩
  rw [hn] at e
  cases e

theorem put_other {α β γ : Type} (g : α → β → Option γ) {p q : α} (r : β) (y : γ) (h : q ≠ p) :
    (fun x => if q = p ∧ x = r then some y else g q x) = g q := funext fun _ => if_neg fun e => h e.1

theorem ext_step (a : Act s Row Cover) (as : List (Act s Row Cover)) : (book as).Ext (book (a :: as)) := by
  by_cases h : (book as).Takes a
  swap
  · rw [book_refused h]; exact .refl _
  have ne : ∀ {p q : Pair}, s.prover p ∉ (book as).fallen → s.prover q ∈ (book as).fallen → q ≠ p :=
    fun hp hq e => hp (e ▸ hq)
  cases a <;> simp only [book, h, if_true]
  · exact .refl _
  · exact ⟨Subset.refl _, put_some h.2 _, fun _ _ _ => id, fun _ _ _ => id, fun q hq => ⟨put_other _ _ _ (ne h.1 hq), rfl, rfl⟩⟩
  · exact ⟨Subset.refl _, fun _ _ _ => id, put_some h.2 _, fun _ _ _ => id, fun q hq => ⟨rfl, put_other _ _ _ (ne h.1 hq), rfl⟩⟩
  · exact ⟨Subset.refl _, fun _ _ _ => id, fun _ _ _ => id, put_some h.2.2 _,
      fun q hq => ⟨rfl, rfl, put_other _ _ _ (ne h.1 hq)⟩⟩
  · exact ⟨subset_insert _ _, fun _ _ _ => id, fun _ _ _ => id, fun _ _ _ => id, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem good_book (as : List (Act s Row Cover)) : (book as).Good := by
  induction as with
  | nil => exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  | cons a as ih =>
    by_cases h : (book as).Takes a
    swap
    · rwa [book_refused h]
    cases a <;> simp only [book, h, if_true]
    · exact ih
    · rename_i p r f
      refine ⟨fun q x g e => ?_, fun q m o e => ?_⟩
      · dsimp only at e
        split_ifs at e
        · cases e; exact mem_degreeLT.1 f.2
        · exact ih.rows q x g e
      · obtain ⟨h1, h2, h3, h4⟩ := ih.opened q m o e
        refine ⟨h1, h2, fun x hx => h3 x ?_, h4⟩
        dsimp only at hx
        split_ifs at hx
        exact hx
    · refine ⟨ih.rows, fun q m o e => ?_⟩
      obtain ⟨h1, h2⟩ := ih.opened q m o e
      refine ⟨?_, h2⟩
      dsimp only
      split_ifs
      exacts [Option.some_ne_none _, h1]
    · rename_i p m W L T
      refine ⟨ih.rows, fun q x o e => ?_⟩
      dsimp only at e
      split_ifs at e with c
      · obtain ⟨rfl, rfl⟩ := c
        cases e
        refine ⟨h.2.1, fun r => ?_, fun r hr => if_pos hr, mem_degreeLT.1 L.2⟩
        dsimp only [Book.weights]
        split_ifs
        · rw [degree_zero]; exact WithBot.bot_lt_coe _
        · exact mem_degreeLT.1 (W r).2
      · exact ih.opened q x o e
    · exact ⟨ih.rows, ih.opened⟩

variable [Fintype Digit] [Fintype Row]

/-- The sums of the polynomials that opened, by a book. -/
def Book.sums (b : Book s Row Cover) (p : Pair) (m : Cover) : Option F :=
  (b.opened p m).map fun o => (b.covers p m).getD 0 + s.total (b.weighted p o.1 o.2)

theorem Book.Ext.weighted {b B : Book s Row Cover} (h : b.Ext B) (p : Pair) {W : Row → F[X]}
    (hW : ∀ r, b.rows p r = none → W r = 0) (L : F[X]) : B.weighted p W L = b.weighted p W L := by
  unfold Book.weighted
  refine congrArg (· + L) (sum_congr rfl fun r _ => ?_)
  cases e : b.rows p r with
  | none => rw [hW r e, zero_mul, zero_mul]
  | some f => rw [h.rows p r f e]

theorem Book.Ext.sums {b B : Book s Row Cover} (h : b.Ext B) (hb : b.Good) {p : Pair} {m : Cover} (e : b.opened p m ≠ none) :
    B.sums p m = b.sums p m := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨h1, -, h3, -⟩ := hb.opened p m o ho
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h1
  simp only [Book.sums, ho, h.opened p m o ho, hσ, h.covers p m σ hσ, Option.map_some, h.weighted p h3]

theorem told_leaks (as : List (Act s Row Cover)) : told (leaks as) = (book as).sums := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    funext p m
    have same : (book (a :: as)).opened p m = (book as).opened p m → (book (a :: as)).sums p m = (book as).sums p m := fun e => by
      by_cases hn : (book as).opened p m = none
      · simp only [Book.sums, e, hn, Option.map_none]
      · exact (ext_step a as).sums (good_book as) hn
    by_cases h : (book as).Takes a
    swap
    · rw [book_refused h, ← ih]
      simp only [leaks, leak, h, if_false, told]
    cases a with
    | opens q x W L T =>
      simp only [leaks, leak, h, if_true, told]
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ := c
        simp only [Book.sums, book, h, if_true, and_self, Option.map_some]
        rfl
      · rw [ih, same]
        simp only [book, h, if_true]
        exact if_neg fun e => c ⟨e.1.symm, e.2.symm⟩
    | _ =>
      rw [same (by simp only [book, h, if_true]), ← ih]
      simp only [leaks, leak, h, if_true, told]

variable {t : Tape s Row Cover} {B : Book s Row Cover} {sums : Pair → Cover → Option F} {p : Pair}

theorem write_off (t : Tape s Row Cover) (B : Book s Row Cover) (sums : Pair → Cover → Option F) (p : Pair) (i : Row ⊕ Cover)
    (c : s.Col) {x : Digit} (h : x ≠ s.Δ p c) : write t B sums p i c x = t p i c x := by
  unfold write
  split
  · exact if_neg h
  · rfl

theorem write_slot {i : Row ⊕ Cover} {g : F[X]} (h : value t B sums p i = some g) (c : s.Col) :
    write t B sums p i c (s.Δ p c) = g.eval (s.col c) - diff t p i c - ∑ y ∈ univ.erase (s.Δ p c), t p i c y := by
  simp only [write, h, if_true]

theorem sum_write {i : Row ⊕ Cover} {g : F[X]} (h : value t B sums p i = some g) (c : s.Col) :
    ∑ x, write t B sums p i c x = g.eval (s.col c) - diff t p i c := by
  rw [← add_sum_erase _ _ (mem_univ (s.Δ p c)), write_slot h,
    sum_congr rfl fun x hx => write_off t B sums p i c (ne_of_mem_erase hx), sub_add_cancel]

theorem tag_write {i : Row ⊕ Cover} {g : F[X]} (h : value t B sums p i = some g) (c : s.Col) :
    ∑ x, s.ι x * write t B sums p i c x = s.ι (s.Δ p c) * g.eval (s.col c) - key t p i c := by
  rw [← add_sum_erase _ _ (mem_univ (s.Δ p c)), write_slot h,
    sum_congr rfl fun x hx => congrArg (s.ι x * ·) (write_off t B sums p i c (ne_of_mem_erase hx)), key]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

theorem Book.Good.weighted (hB : B.Good) (p : Pair) {W : Row → F[X]} (hW : ∀ r, (W r).degree < s.k) {L : F[X]}
    (hL : L.degree < (2 * s.k - 1 : ℕ)) : (B.weighted p W L).degree < (2 * s.k - 1 : ℕ) := by
  refine (degree_add_le _ _).trans_lt (max_lt ?_ hL)
  refine mem_degreeLT.1 (Submodule.sum_mem _ fun r _ => mem_degreeLT.2 ?_)
  cases e : B.rows p r with
  | none => rw [Option.getD_none, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  | some f =>
    rw [Option.getD_some]
    by_cases h0 : W r = 0
    · rw [h0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    by_cases h1 : f = 0
    · rw [h1, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    have a := (natDegree_lt_iff_degree_lt h0).2 (hW r)
    have b := (natDegree_lt_iff_degree_lt h1).2 (hB.rows p r f e)
    refine (natDegree_lt_iff_degree_lt (mul_ne_zero h0 h1)).1 (natDegree_mul_le.trans_lt (by omega))

/-- On the written leaves the real cover is the polynomial of the book. -/
theorem cover_write (hs : s.Fits) (hB : B.Good) {m : Cover} {σ : F} (h : B.covers p m = some σ) :
    value t B B.sums p (.inr m) = some (s.cover (fun c => ∑ x, write t B B.sums p (.inr m) (.inl c) x) σ) := by
  obtain ⟨g, hg, d, e⟩ : ∃ g, value t B B.sums p (.inr m) = some g ∧ g.degree < (2 * s.k - 1 : ℕ) ∧ s.total g = σ := by
    cases ho : B.opened p m with
    | none => exact ⟨drawn t p m σ, by simp only [value, h, ho, Option.map_some], s.cover_degree hs _ _, s.cover_total hs _ _⟩
    | some o =>
      obtain ⟨-, h2, -, h4⟩ := hB.opened p m o ho
      refine ⟨drawn t p m ((B.sums p m).getD 0) - B.weighted p o.1 o.2, by simp only [value, h, ho, Option.map_some],
        (degree_sub_le _ _).trans_lt (max_lt (s.cover_degree hs _ _) (hB.weighted p h2 h4)), ?_⟩
      rw [s.total_sub, drawn, s.cover_total hs]
      simp [Book.sums, h, ho]
  rw [hg]
  exact congrArg some (s.cover_unique hs d (fun c => by rw [sum_write hg]; exact (sub_zero _).symm) e)

theorem write_congr {b : Book s Row Cover} {sums' : Pair → Cover → Option F} (h1 : B.rows p = b.rows p)
    (h2 : B.covers p = b.covers p) (h3 : B.opened p = b.opened p) (h4 : sums p = sums' p) :
    write t B sums p = write t b sums' p := by
  have : value t B sums p = value t b sums' p := funext fun i => by
    cases i <;> simp only [value, Book.weighted, h1, h2, h3, h4]
  funext i c x
  simp only [write, this]

/-- One act: on the leaves that a later book writes, the real prover answers as the simulator does. -/
theorem step_write (hs : s.Fits) (hB : B.Good) (a : Act s Row Cover) (as : List (Act s Row Cover))
    (hE : (book (a :: as)).Ext B) : real as a (write t B B.sums) = ideal as a t := by
  by_cases h : (book as).Takes a
  swap
  · simp only [real, ideal, leak, h, if_false, simulator]
  have hE' := (ext_step a as).trans hE
  cases a with
  | look p =>
    simp only [real, ideal, leak, h, if_true, simulator]
    congr 1
    funext q i c x
    simp only [held]
    split_ifs with e
    · obtain ⟨rfl, e⟩ := e
      exact write_off _ _ _ _ _ _ e
    · rfl
  | row p r f =>
    simp only [real, ideal, leak, h, if_true, simulator]
    have e : value t B B.sums p (.inl r) = some f.1 := hE.rows p r f (by simp [book, h])
    congr 1
    funext c
    rw [sum_write e, sub_sub_cancel]
  | cover p m σ =>
    simp only [real, ideal, leak, h, if_true, simulator]
    have e := cover_write (t := t) hs hB (hE.covers p m σ (by simp [book, h]))
    congr 1
    funext c
    rw [sum_write e c, sub_sub_cancel]
  | opens p m W L T =>
    simp only [real, ideal, leak, h, if_true, simulator]
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h.2.1
    have hc := hE'.covers p m σ hσ
    have ho := hE.opened p m ((book as).weights p W, L) (by simp [book, h])
    have hw := hE'.weighted p (W := (book as).weights p W) (fun r hr => if_pos hr) L
    have e := cover_write (t := t) hs hB hc
    have e' : value t B B.sums p (.inr m) = some (drawn t p m (σ + s.total ((book as).weighted p ((book as).weights p W) L)) -
        (book as).weighted p ((book as).weights p W) L) := by
      simp only [value, Book.sums, hc, ho, hw, Option.map_some, Option.getD_some]
    rw [hσ, Option.getD_some, Option.some.inj (e.symm.trans e'), sub_add_cancel]
    congr 1
    funext c
    have rows : ∀ r, ((book as).weights p W r).eval (s.col c) * ∑ x, s.ι x * write t B B.sums p (.inl r) c x =
        s.ι (s.Δ p c) * ((book as).weights p W r * ((book as).rows p r).getD 0).eval (s.col c) -
          ((book as).weights p W r).eval (s.col c) * key t p (.inl r) c := fun r => by
      cases hr : (book as).rows p r with
      | none => simp [Book.weights, hr]
      | some f =>
        rw [tag_write (i := .inl r) (hE'.rows p r f hr), Option.getD_some, eval_mul]
        ring
    rw [tag_write e', sum_congr rfl fun r _ => rows r]
    simp only [Book.weighted, eval_sub, eval_add, eval_finsetSum, sum_sub_distrib, ← mul_sum]
    ring
  | fall j =>
    simp only [real, ideal, leak, h, if_true, simulator]
    congr 1
    funext p
    simp only [own]
    split_ifs with e
    · obtain ⟨h1, h2, h3⟩ := hE.frozen p (by simp [book, h, e])
      simp only [book, h, if_true] at h1 h2 h3
      refine write_congr (by simp [Book.of, e, h1]) (by simp [Book.of, e, h2]) (by simp [Book.of, e, h3]) ?_
      rw [told_leaks]
      funext m
      simp only [Book.sums, Book.weighted, h1, h2, h3]
    · rfl

theorem replay_write (hs : s.Fits) (hB : B.Good) (as : List (Act s Row Cover)) (hE : (book as).Ext B) :
    replay real (write t B B.sums) as = replay ideal t as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [replay, replay, step_write hs hB a as hE, ih ((ext_step a as).trans hE)]

theorem write_injective (hs : s.Fits) (B : Book s Row Cover) (sums : Pair → Cover → Option F) :
    Function.Injective fun t : Tape s Row Cover => write t B sums := fun a b e => by
  have e' : ∀ p i c x, write a B sums p i c x = write b B sums p i c x := fun p i c x => by rw [show write a B sums = _ from e]
  have off : ∀ p i c x, x ≠ s.Δ p c → a p i c x = b p i c x := fun p i c x h => by
    rw [← write_off a B sums p i c h, e', write_off b B sums p i c h]
  have slot : ∀ p i c g g', value a B sums p i = some g → value b B sums p i = some g' →
      g.eval (s.col c) - diff a p i c = g'.eval (s.col c) - diff b p i c := fun p i c g g' h h' => by
    rw [← sum_write h, ← sum_write h']
    exact sum_congr rfl fun x _ => e' p i c x
  have none' : ∀ p i c x, value a B sums p i = none → value b B sums p i = none → a p i c x = b p i c x :=
    fun p i c x h h' => by simpa only [write, h, h'] using e' p i c x
  funext p i c x
  by_cases hx : x = s.Δ p c
  swap
  · exact off p i c x hx
  subst hx
  cases i with
  | inl r =>
    cases hr : B.rows p r with
    | none => exact none' p _ c _ hr hr
    | some f => exact sub_right_injective (slot p (.inl r) c f f hr hr)
  | inr m =>
    cases hm : B.covers p m with
    | none => exact none' p _ c _ (by simp [value, hm]) (by simp [value, hm])
    | some σ =>
      obtain ⟨τ, w, hv⟩ : ∃ τ w, ∀ t : Tape s Row Cover, value t B sums p (.inr m) = some (drawn t p m τ - w) := by
        cases ho : B.opened p m with
        | none => exact ⟨σ, 0, fun t => by simp [value, hm, ho]⟩
        | some o => exact ⟨_, _, fun t => by simp only [value, hm, ho, Option.map_some]; rfl⟩
      have first : ∀ c, a p (.inr m) (.inl c) (s.Δ p (.inl c)) = b p (.inr m) (.inl c) (s.Δ p (.inl c)) := fun c => by
        have := slot p (.inr m) (.inl c) _ _ (hv a) (hv b)
        simpa only [diff, sub_zero, eval_sub, Setting.col, Sum.elim_inl, drawn, s.cover_first hs, sub_left_inj] using this
      cases c with
      | inl c => exact first c
      | inr c =>
        have := slot p (.inr m) (.inr c) _ _ (hv a) (hv b)
        rw [show drawn a p m τ = drawn b p m τ by simp only [drawn, first]] at this
        exact sub_right_injective this

/-- For a fixed list of acts a bijection of tapes turns the real system into the ideal one. -/
theorem shift [Fintype F] [Fintype Pair] [Fintype Cover] (hs : s.Fits) (as : List (Act s Row Cover)) :
    ∃ φ : Tape s Row Cover ≃ Tape s Row Cover, ∀ t, replay real t as = replay ideal (φ t) as := by
  let ψ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (write_injective hs (book as) (book as).sums))
  refine ⟨ψ.symm, fun t => ?_⟩
  rw [← replay_write hs (good_book as) as (.refl _)]
  exact congrArg (replay real · as) (ψ.apply_symm_apply t).symm

theorem claim : Claim := fun _ _ _ _ _ _ _ _ _ _ _ _ _ env n W hs =>
  chance_eq _ _ (fun _ => True) rfl (fun as _ => shift hs as) env n W fun _ _ => trivial

end Glaze.Falls.Rows

end
