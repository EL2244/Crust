import Mathlib
/-! Field barrier for linear folds. -/
open Finset
namespace LinearFoldBarrier
variable {F : Type*} [Field F]

/-- z = sum_t c_t • W_(c_<t), for the run with challenge list l. -/
def form {M : Type*} [AddCommGroup M] [Module F M] : List F → (List F → M) → M
  | [], _ => 0
  | a :: l, k => a • k [] + form l (fun v => k (a :: v))

section basic
variable {M : Type*} [AddCommGroup M] [Module F M]

/-- The recursive definition is the closed formula. -/
theorem form_eq_sum (l : List F) (k : List F → M) :
    form l k = ∑ t : Fin l.length, l[t] • k (l.take t) := by
  induction l generalizing k with
  | nil => simp [form]
  | cons a l ih => simp [form, ih, Fin.sum_univ_succ]

theorem form_add (l : List F) (k k' : List F → M) :
    form l (fun v => k v + k' v) = form l k + form l k' := by
  simp [form_eq_sum, sum_add_distrib]

theorem form_smul_right (l : List F) (d : List F → F) (x : M) :
    form l (fun v => d v • x) = form l d • x := by
  simp [form_eq_sum, sum_smul, mul_smul]

theorem form_congr (l : List F) (k k' : List F → M)
    (h : ∀ v, v.length < l.length → k v = k' v) : form l k = form l k' := by
  simp only [form_eq_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [h]
  have := t.2
  simp only [List.length_take]
  omega

theorem form_zero (l : List F) : form l (fun _ => (0 : M)) = 0 := by
  simp [form_eq_sum]
end basic

variable {ι : Type*}

open Classical in
/-- restriction of a weighted family of forms to the subtree below the child a of the root -/
theorem sub_tree (A : Finset ι) (lam : ι → F) (hd : ι → F) (tl : ι → List F) (e : F)
    (h : ∀ k : List F → F, ∑ i ∈ A, lam i * form (hd i :: tl i) k = e * k []) :
    (∑ i ∈ A, lam i * hd i = e) ∧
    ∀ a, ∀ k : List F → F, ∑ i ∈ A.filter (fun i => hd i = a), lam i * form (tl i) k = 0 := by
  constructor
  · have := h (fun v => match v with | [] => 1 | _ :: _ => 0)
    simpa [form, form_zero] using this
  · intro a k
    have := h (fun v => match v with | [] => 0 | b :: w => if b = a then k w else 0)
    simp only [form, smul_eq_mul, mul_zero, zero_add] at this
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    by_cases hi : hd i = a <;> simp [hi, form_zero]

theorem split (A : Finset ι) (c : ι → List F) (n : ℕ) (hl : ∀ i ∈ A, (c i).length = n + 1) :
    ∀ i ∈ A, c i = (c i).headD 0 :: (c i).tail := by
  intro i hi
  have := hl i hi
  cases hc : c i with
  | nil => simp [hc] at this
  | cons a l => simp

open Classical in
theorem sum_by_head (A : Finset ι) (lam hd : ι → F) (w : F → F) :
    ∑ i ∈ A, lam i * w (hd i)
      = ∑ a ∈ A.image hd, (∑ i ∈ A.filter (fun i => hd i = a), lam i) * w a := by
  rw [← sum_fiberwise_of_maps_to (g := hd) (t := A.image hd) (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]

/-- A non-root inner prefix: all coefficients vanish, total weight nonzero: 2^n runs. -/
theorem inner_count (n : ℕ) : ∀ (A : Finset ι) (lam : ι → F) (c : ι → List F),
    (∀ i ∈ A, (c i).length = n) → (∀ i ∈ A, ∀ a ∈ c i, a ≠ 0) →
    (∀ k : List F → F, ∑ i ∈ A, lam i * form (c i) k = 0) →
    ∑ i ∈ A, lam i ≠ 0 → 2 ^ n ≤ A.card := by
  classical
  induction n with
  | zero =>
    intro A lam c _ _ _ h
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp at h
    · simpa using hA
  | succ n ih =>
    intro A lam c hl hnz hf hs
    set hd : ι → F := fun i => (c i).headD 0
    set tl : ι → List F := fun i => (c i).tail
    have hsp : ∀ i ∈ A, c i = hd i :: tl i := split A c n hl
    obtain ⟨h1, h2⟩ := sub_tree A lam hd tl 0 (fun k => by
      rw [zero_mul, ← hf k]; exact sum_congr rfl fun i hi => by rw [← hsp i hi])
    set Lam : F → F := fun a => ∑ i ∈ A.filter (fun i => hd i = a), lam i
    have hch : ∀ a, Lam a ≠ 0 → 2 ^ n ≤ (A.filter (fun i => hd i = a)).card := by
      intro a ha
      refine ih _ lam tl ?_ ?_ (by convert h2 a) ha
      · intro i hi
        have := hl i (mem_filter.1 hi).1
        simp [tl, this]
      · intro i hi b hb
        exact hnz i (mem_filter.1 hi).1 b (List.mem_of_mem_tail hb)
    have e1 : ∑ a ∈ A.image hd, Lam a * 1 ≠ 0 := by
      have := sum_by_head A lam hd (fun _ => 1)
      simp only [mul_one] at this ⊢
      intro h; apply hs; rw [this]; convert h
    have e2 : ∑ a ∈ A.image hd, Lam a * a = 0 := by
      have := sum_by_head A lam hd (fun a => a)
      rw [h1] at this; convert this.symm
    obtain ⟨a, ha, hLa⟩ := exists_ne_zero_of_sum_ne_zero e1
    rw [mul_one] at hLa
    have ha0 : a ≠ 0 := by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      exact hnz i hi _ (by rw [hsp i hi]; simp)
    have : ∃ b, b ≠ a ∧ Lam b ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [sum_eq_single_of_mem a ha (fun b _ hb => by rw [hno b hb, zero_mul])] at e2
      exact mul_ne_zero hLa ha0 e2
    obtain ⟨b, hba, hLb⟩ := this
    have hd' : Disjoint (A.filter (fun i => hd i = a)) (A.filter (fun i => hd i = b)) := by
      rw [disjoint_filter]; intro i _ h1 h2; exact hba (h2.symm.trans h1)
    have hc := card_le_card (union_subset (filter_subset (fun i => hd i = a) A)
      (filter_subset (fun i => hd i = b) A))
    rw [card_union_of_disjoint hd'] at hc
    have := hch a hLa; have := hch b hLb
    omega

/-- Tree count: if a combination of the runs' forms equals k_root, there are >= 2^(L-1) runs. -/
theorem root_count (L : ℕ) (A : Finset ι) (lam : ι → F) (c : ι → List F)
    (hl : ∀ i ∈ A, (c i).length = L) (hnz : ∀ i ∈ A, ∀ a ∈ c i, a ≠ 0)
    (hf : ∀ k : List F → F, ∑ i ∈ A, lam i * form (c i) k = k []) :
    2 ^ (L - 1) ≤ A.card := by
  classical
  cases L with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using hf (fun _ => 1)
    · simpa using hA
  | succ n =>
    set hd : ι → F := fun i => (c i).headD 0
    set tl : ι → List F := fun i => (c i).tail
    have hsp : ∀ i ∈ A, c i = hd i :: tl i := split A c n hl
    obtain ⟨h1, h2⟩ := sub_tree A lam hd tl 1 (fun k => by
      rw [one_mul, ← hf k]; exact sum_congr rfl fun i hi => by rw [← hsp i hi])
    have e2 := sum_by_head A lam hd (fun a => a)
    rw [h1] at e2
    obtain ⟨a, -, hLa⟩ := exists_ne_zero_of_sum_ne_zero (e2 ▸ one_ne_zero)
    refine le_trans (inner_count n _ lam tl ?_ ?_ (h2 a) (left_ne_zero_of_mul hLa))
      (card_le_card (filter_subset _ _))
    · intro i hi
      have := hl i (mem_filter.1 hi).1
      simp [tl, this]
    · intro i hi b hb
      exact hnz i (mem_filter.1 hi).1 b (List.mem_of_mem_tail hb)

/-- a run's form as a linear functional -/
def formL (l : List F) : (List F → F) →ₗ[F] F where
  toFun := form l
  map_add' k k' := form_add l k k'
  map_smul' x k := by
    have := form_smul_right l k x
    simp only [smul_eq_mul, RingHom.id_apply] at this ⊢
    rw [mul_comm, ← this]; congr 1; ext v; simp [mul_comm]

/-- Span statement. -/
theorem root_not_mem_span [Fintype ι] (L : ℕ) (c : ι → List F)
    (hl : ∀ i, (c i).length = L) (hnz : ∀ i, ∀ a ∈ c i, a ≠ 0)
    (hq : Fintype.card ι < 2 ^ (L - 1)) :
    (LinearMap.proj [] : (List F → F) →ₗ[F] F) ∉
      Submodule.span F (Set.range fun i => formL (c i)) := by
  intro h
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 h
  have := root_count L univ lam c (fun i _ => hl i) (fun i _ => hnz i) (fun k => by
    have := LinearMap.congr_fun hlam k
    simpa [formL, LinearMap.sum_apply] using this)
  simp only [card_univ] at this
  omega

/-- A direction that moves the root and no run's answer. -/
theorem exists_dir [Fintype ι] (L : ℕ) (c : ι → List F)
    (hl : ∀ i, (c i).length = L) (hnz : ∀ i, ∀ a ∈ c i, a ≠ 0)
    (hq : Fintype.card ι < 2 ^ (L - 1)) :
    ∃ d : List F → F, d [] = 1 ∧ ∀ i, form (c i) d = 0 := by
  have h := root_not_mem_span L c hl hnz hq
  have h2 := mt (mem_span_of_iInf_ker_le_ker (L := fun i => formL (c i))) h
  obtain ⟨d, hd1, hd2⟩ := SetLike.not_le_iff_exists.1 h2
  have hd0 : d [] ≠ 0 := by simpa using hd2
  refine ⟨fun v => d v • (d [])⁻¹, by simp [hd0], fun i => ?_⟩
  have : form (c i) d = 0 := (Submodule.mem_iInf _).1 hd1 i
  rw [form_smul_right, this, zero_smul]

/-- challenge prefixes at which the prover commits -/
abbrev Pre (F : Type*) (L : ℕ) := {v : List F // v.length < L}

instance [Finite F] (L : ℕ) : Finite (Pre F L) := List.finite_length_lt F L

section game
variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y] {L : ℕ}

def ext (W : Pre F L → V) : List F → V := fun v => if h : v.length < L then W ⟨v, h⟩ else 0

/-- Final answers z of the first n complete runs of an adaptive extractor, which sees the handles
φ(W_v) at ALL prefixes for free and all earlier answers. -/
def ans (φ : V →ₗ[F] Y) (next : (Pre F L → Y) → List V → List F) (W : Pre F L → V) : ℕ → List V
  | 0 => []
  | n + 1 => form (next (fun v => φ (W v)) (ans φ next W n)) (ext W) :: ans φ next W n

/-- Barrier, information-theoretic part: W uniform in V at every prefix; any adaptive deterministic extractor with nonzero challenges and q < 2^(L-1) complete runs outputs W_1 for at most a 1/|ker φ| fraction of the provers. -/
theorem barrier [Finite F] [Finite V] (hL : 0 < L) (φ : V →ₗ[F] Y)
    (next : (Pre F L → Y) → List V → List F)
    (hl : ∀ U a, (next U a).length = L) (hnz : ∀ U a, ∀ x ∈ next U a, x ≠ 0)
    (q : ℕ) (hq : q < 2 ^ (L - 1)) (out : (Pre F L → Y) → List V → V) :
    Nat.card {W : Pre F L → V // out (fun v => φ (W v)) (ans φ next W q) = W ⟨[], hL⟩}
      * Nat.card (LinearMap.ker φ) ≤ Nat.card (Pre F L → V) := by
  have hdir : ∀ (U : Pre F L → Y) (a : Fin q → List V), ∃ d : List F → F,
      d [] = 1 ∧ ∀ i, form (next U (a i)) d = 0 := fun U a =>
    exists_dir L _ (fun i => hl _ _) (fun i => hnz _ _) (by simpa using hq)
  choose d hd1 hd2 using hdir
  let D : (Pre F L → V) → List F → F := fun W => d (fun v => φ (W v)) (fun j => ans φ next W j)
  let sh : (Pre F L → V) → LinearMap.ker φ → Pre F L → V := fun W x v => W v + D W v.1 • (x : V)
  have hU : ∀ W x, (fun v => φ (sh W x v)) = fun v => φ (W v) := by
    intro W x; ext v
    have : φ (x : V) = 0 := x.2
    simp [sh, this]
  have hA : ∀ W x j, j ≤ q → ans φ next (sh W x) j = ans φ next W j := by
    intro W x j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [ans]
      rw [ih (by omega), hU]
      congr 1
      rw [form_congr _ (ext (sh W x)) (fun v => ext W v + D W v • (x : V))
        (fun v hv => by rw [hl] at hv; simp [ext, hv, sh]), form_add, form_smul_right]
      have := hd2 (fun v => φ (W v)) (fun j => ans φ next W j) ⟨j, hj⟩
      simp only at this
      rw [show form (next (fun v => φ (W v)) (ans φ next W j)) (D W) = 0 from this]
      simp
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun p => sh p.1.1 p.2) ?_
  rintro ⟨⟨W, hW⟩, x⟩ ⟨⟨W', hW'⟩, x'⟩ h
  simp only at h
  have u : (fun v => φ (W v)) = fun v => φ (W' v) := by rw [← hU W x, h, hU]
  have a : ∀ j, j ≤ q → ans φ next W j = ans φ next W' j := fun j hj => by
    rw [← hA W x j hj, h, hA W' x' j hj]
  have hD : D W = D W' := by
    simp only [D]; rw [u]; congr 1; ext1 j; exact a j j.2.le
  have r : W ⟨[], hL⟩ = W' ⟨[], hL⟩ := by rw [← hW, ← hW', u, a q le_rfl]
  have hx : x = x' := by
    have := congrFun h ⟨[], hL⟩
    have e : D W' [] = 1 := hd1 _ _
    simp only [sh, hD, e, r, one_smul] at this
    exact Subtype.ext (add_left_cancel this)
  subst hx
  have : W = W' := by
    ext v
    have := congrFun h v
    simp only [sh, hD] at this
    exact add_right_cancel this
  subst this; rfl

/-- Any other opening of U_1 gives a nonzero kernel element (binding break). -/
theorem other_opening {E : Type*} [AddCommGroup E] [Module F E] (φ : E →ₗ[F] Y) (w w' : E)
    (h : φ w' = φ w) (hne : w' ≠ w) : w' - w ≠ 0 ∧ φ (w' - w) = 0 :=
  ⟨sub_ne_zero.2 hne, by rw [map_sub, h, sub_self]⟩
end game
end LinearFoldBarrier
#print axioms LinearFoldBarrier.form_eq_sum
#print axioms LinearFoldBarrier.root_count
#print axioms LinearFoldBarrier.root_not_mem_span
#print axioms LinearFoldBarrier.barrier
