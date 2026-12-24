import Moulin.Proof.Renyi.AdTame

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

namespace Upd

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP

lemma sum_upd {M : Type} [AddCommMonoid M] (f : Option (V × Bool) → J → M) (d : Dst J V) (j : J)
    (hd : d j = none) (hf : f none j = 0) (x : Option (V × Bool)) :
    ∑ j', f (Function.update d j x j') j' = ∑ j', f (d j') j' + f x j := by
  have key : ∀ j', f (Function.update d j x j') j' = f (d j') j' + if j' = j then f x j else 0 := by
    intro j'
    by_cases h : j' = j
    · subst h; simp [hd, hf]
    · simp [h]
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

lemma prod_upd {M : Type} [CommMonoid M] (f : Option (V × Bool) → J → M) (d : Dst J V) (j : J)
    (hd : d j = none) (hf : f none j = 1) (x : Option (V × Bool)) :
    ∏ j', f (Function.update d j x j') j' = (∏ j', f (d j') j') * f x j := by
  have key : ∀ j', f (Function.update d j x j') j' = f (d j') j' * if j' = j then f x j else 1 := by
    intro j'
    by_cases h : j' = j
    · subst h; simp [hd, hf]
    · simp [h]
  simp only [key, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

lemma nfree_upd (d : Dst J V) (j : J) (hd : d j = none) (x : V × Bool) :
    nfree (Function.update d j (some x)) + 1 = nfree d := by
  unfold nfree
  have e : (univ.filter fun j' => (Function.update d j (some x) j').isNone) =
      (univ.filter fun j' => (d j').isNone).erase j := by
    ext j'
    by_cases h : j' = j
    · subst h; simp
    · simp [h]
  rw [e, card_erase_of_mem (by simp [hd])]
  have : 0 < (univ.filter fun j' => (d j').isNone).card := card_pos.2 ⟨j, by simp [hd]⟩
  omega

lemma nused_upd (d : Dst J V) (j : J) (hd : d j = none) (x : V × Bool) :
    nused (Function.update d j (some x)) = nused d + 1 := by
  unfold nused
  have e : (univ.filter fun j' => (Function.update d j (some x) j').isSome) =
      insert j (univ.filter fun j' => (d j').isSome) := by
    ext j'
    by_cases h : j' = j
    · subst h; simp
    · simp [h]
  rw [e, card_insert_of_notMem (by simp [hd])]

lemma isAcc_none : isAcc (none : Option (V × Bool)) = false := rfl
lemma isRej_none : isRej (none : Option (V × Bool)) = false := rfl

lemma mem_accC {d : Dst J V} {i : ι} : i ∈ AccC Y d ↔ ∃ j, isAcc (d j) = true ∧ i ∈ Y.I j := by
  simp [AccC, mem_biUnion]

lemma mem_rejC {d : Dst J V} {i : ι} : i ∈ RejC Y d ↔ ∃ j, isRej (d j) = true ∧ i ∈ Y.I j := by
  simp [RejC, mem_biUnion]

lemma disj_I_of_ne {j j' : J} (h : j' ≠ j) {i : ι} (hi : i ∈ Y.I j) : i ∉ Y.I j' := fun h' =>
  Finset.disjoint_left.1 (Y.disj j' j h) h' hi

lemma not_mem_accC {d : Dst J V} {j : J} (hd : d j = none) {i : ι} (hi : i ∈ Y.I j) :
    i ∉ AccC Y d := by
  rw [mem_accC]; rintro ⟨j', hj', hi'⟩
  by_cases h : j' = j
  · subst h; rw [hd] at hj'; exact absurd hj' (by simp [isAcc_none])
  · exact disj_I_of_ne h hi hi'

lemma not_mem_rejC {d : Dst J V} {j : J} (hd : d j = none) {i : ι} (hi : i ∈ Y.I j) :
    i ∉ RejC Y d := by
  rw [mem_rejC]; rintro ⟨j', hj', hi'⟩
  by_cases h : j' = j
  · subst h; rw [hd] at hj'; exact absurd hj' (by simp [isRej_none])
  · exact disj_I_of_ne h hi hi'

lemma I_sub_unt {d : Dst J V} {j : J} (hd : d j = none) : Y.I j ⊆ Unt Y d := by
  intro i hi
  simp only [Unt, mem_compl, mem_union, not_or]
  exact ⟨not_mem_accC hd hi, not_mem_rejC hd hi⟩

lemma accC_acc (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    AccC Y (Function.update d j (some (a, true))) = Y.I j ∪ AccC Y d := by
  ext i
  simp only [mem_accC, mem_union]
  constructor
  · rintro ⟨j', hj', hi⟩
    by_cases h : j' = j
    · subst h; exact Or.inl hi
    · rw [Function.update_of_ne h] at hj'; exact Or.inr ⟨j', hj', hi⟩
  · rintro (hi | ⟨j', hj', hi⟩)
    · exact ⟨j, by simp [isAcc], hi⟩
    · have h : j' ≠ j := by rintro rfl; rw [hd] at hj'; exact absurd hj' (by simp [isAcc_none])
      exact ⟨j', by rw [Function.update_of_ne h]; exact hj', hi⟩

lemma rejC_acc (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    RejC Y (Function.update d j (some (a, true))) = RejC Y d := by
  ext i
  simp only [mem_rejC]
  constructor
  · rintro ⟨j', hj', hi⟩
    by_cases h : j' = j
    · subst h; simp [isRej] at hj'
    · rw [Function.update_of_ne h] at hj'; exact ⟨j', hj', hi⟩
  · rintro ⟨j', hj', hi⟩
    have h : j' ≠ j := by rintro rfl; rw [hd] at hj'; exact absurd hj' (by simp [isRej_none])
    exact ⟨j', by rw [Function.update_of_ne h]; exact hj', hi⟩

lemma accC_rej (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    AccC Y (Function.update d j (some (a, false))) = AccC Y d := by
  ext i
  simp only [mem_accC]
  constructor
  · rintro ⟨j', hj', hi⟩
    by_cases h : j' = j
    · subst h; simp [isAcc] at hj'
    · rw [Function.update_of_ne h] at hj'; exact ⟨j', hj', hi⟩
  · rintro ⟨j', hj', hi⟩
    have h : j' ≠ j := by rintro rfl; rw [hd] at hj'; exact absurd hj' (by simp [isAcc_none])
    exact ⟨j', by rw [Function.update_of_ne h]; exact hj', hi⟩

lemma rejC_rej (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    RejC Y (Function.update d j (some (a, false))) = Y.I j ∪ RejC Y d := by
  ext i
  simp only [mem_rejC, mem_union]
  constructor
  · rintro ⟨j', hj', hi⟩
    by_cases h : j' = j
    · subst h; exact Or.inl hi
    · rw [Function.update_of_ne h] at hj'; exact Or.inr ⟨j', hj', hi⟩
  · rintro (hi | ⟨j', hj', hi⟩)
    · exact ⟨j, by simp [isRej], hi⟩
    · have h : j' ≠ j := by rintro rfl; rw [hd] at hj'; exact absurd hj' (by simp [isRej_none])
      exact ⟨j', by rw [Function.update_of_ne h]; exact hj', hi⟩

lemma unt_acc (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    Unt Y d = Y.I j ∪ Unt Y (Function.update d j (some (a, true))) := by
  have hs := I_sub_unt (Y := Y) hd
  ext i
  simp only [Unt, accC_acc d j hd a, rejC_acc d j hd a, mem_compl, mem_union, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hi : i ∈ Y.I j
    · exact Or.inl hi
    · exact Or.inr ⟨⟨hi, h1⟩, h2⟩
  · rintro (hi | ⟨⟨-, h1⟩, h2⟩)
    · have := hs hi; simpa [Unt] using this
    · exact ⟨h1, h2⟩

lemma unt_rej (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    Unt Y d = Y.I j ∪ Unt Y (Function.update d j (some (a, false))) := by
  have hs := I_sub_unt (Y := Y) hd
  ext i
  simp only [Unt, accC_rej d j hd a, rejC_rej d j hd a, mem_compl, mem_union, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hi : i ∈ Y.I j
    · exact Or.inl hi
    · exact Or.inr ⟨h1, hi, h2⟩
  · rintro (hi | ⟨h1, -, h2⟩)
    · have := hs hi; simpa [Unt] using this
    · exact ⟨h1, h2⟩

lemma disj_unt_acc (d : Dst J V) (j : J) (a : V) :
    Disjoint (Y.I j) (Unt Y (Function.update d j (some (a, true)))) := by
  rw [Finset.disjoint_left]; intro i hi h
  simp only [Unt, mem_compl, mem_union, not_or, mem_accC] at h
  exact h.1 ⟨j, by simp [isAcc], hi⟩

lemma vt_supp (A : Acts Y V) (ρ : ℝ) (j : J) (a : V) {i : ι} (hi : i ∉ Y.I j) : A.vt ρ j a i = 0 := by
  simp [Acts.vt, A.supp j a i hi]

noncomputable def uf (ρ : ℝ) (A : Acts Y V) (o : Option (V × Bool)) (j : J) : ι → ℝ :=
  match o with
  | some (a, true) => A.vt ρ j a
  | _ => 0

lemma uD_eq (ρ : ℝ) (A : Acts Y V) (d : Dst J V) : uD ρ A d = ∑ j, uf ρ A (d j) j := rfl

lemma uD_supp (ρ : ℝ) (A : Acts Y V) (d : Dst J V) {i : ι} (hi : i ∉ AccC Y d) : uD ρ A d i = 0 := by
  rw [uD_eq, Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rcases h : d j with _ | ⟨a, _ | _⟩
  · simp [uf]
  · simp [uf]
  · simp only [uf]
    refine vt_supp A ρ j a fun hij => hi ?_
    rw [mem_accC]; exact ⟨j, by simp [h, isAcc], hij⟩

lemma uD_acc (ρ : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    uD ρ A (Function.update d j (some (a, true))) = uD ρ A d + A.vt ρ j a := by
  rw [uD_eq, uD_eq, sum_upd (uf ρ A) d j hd rfl]; rfl

lemma uD_rej (ρ : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V) :
    uD ρ A (Function.update d j (some (a, false))) = uD ρ A d := by
  rw [uD_eq, uD_eq, sum_upd (uf ρ A) d j hd rfl]; simp [uf]

lemma uD_init (ρ : ℝ) (A : Acts Y V) : uD ρ A (init ι J V).1 = 0 := by
  rw [uD_eq]; simp [init, uf]

noncomputable def wf (ρ Smax gb : ℝ) (A : Acts Y V) (y : ι → ℝ) (o : Option (V × Bool)) (j : J) : ℝ :=
  match o with
  | some (a, false) => W1 ρ Smax gb A j a y
  | _ => 1

lemma WD_eq (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (y : ι → ℝ) :
    WD ρ Smax gb A d y = ∏ j, wf ρ Smax gb A y (d j) j := rfl

lemma WD_rej (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V)
    (y : ι → ℝ) :
    WD ρ Smax gb A (Function.update d j (some (a, false))) y = WD ρ Smax gb A d y * W1 ρ Smax gb A j a y := by
  rw [WD_eq, WD_eq, prod_upd (wf ρ Smax gb A y) d j hd rfl]; rfl

lemma WD_acc (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V)
    (y : ι → ℝ) :
    WD ρ Smax gb A (Function.update d j (some (a, true))) y = WD ρ Smax gb A d y := by
  rw [WD_eq, WD_eq, prod_upd (wf ρ Smax gb A y) d j hd rfl]; simp [wf]

lemma WD_init (ρ Smax gb : ℝ) (A : Acts Y V) (y : ι → ℝ) : WD ρ Smax gb A (init ι J V).1 y = 1 := by
  rw [WD_eq]; simp [init, wf]

lemma dep_mono {S T : Finset ι} (h : S ⊆ T) {f : (ι → ℝ) → ℝ} (hf : Dep S f) : Dep T f :=
  fun y y' hy => hf y y' fun a ha => hy a (h ha)

lemma dot_eq_of_agree {u y y' : ι → ℝ} (h : ∀ i, u i ≠ 0 → y i = y' i) : y ⬝ᵥ u = y' ⬝ᵥ u := by
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  by_cases hu : u i = 0
  · simp [hu]
  · rw [h i hu]

lemma dep_wl {T : Finset ι} {u : ι → ℝ} (hu : ∀ i, i ∉ T → u i = 0) : Dep T (wl u) := by
  intro y y' hy
  unfold wl
  rw [dot_eq_of_agree fun i hi => hy i (by by_contra h; exact hi (hu i h))]

lemma dep_W1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) : Dep (Y.I j) (W1 ρ Smax gb A j a) := by
  have hw := dep_wl (T := Y.I j) (u := A.vt ρ j a) fun i hi => vt_supp A ρ j a hi
  intro y y' hy
  simp only [W1, ut1, psi1, hw y y' hy]

lemma dep_WD (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) : Dep (RejC Y d) (WD ρ Smax gb A d) := by
  intro y y' hy
  rw [WD_eq, WD_eq]
  refine prod_congr rfl fun j _ => ?_
  rcases h : d j with _ | ⟨a, _ | _⟩
  · rfl
  · simp only [wf]
    exact dep_W1 ρ Smax gb A j a y y' fun i hi => hy i (by rw [mem_rejC]; exact ⟨j, by simp [h, isRej], hi⟩)
  · rfl

lemma merge_sub_of_zero {T : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ T, v i = 0) (w z : ι → ℝ) :
    merge T (w - v) z = merge T w z - v := by
  funext i; unfold merge
  by_cases h : i ∈ T
  · simp [h, hv i h]
  · simp [h]

lemma merge_sub_of_zero_off {T : Finset ι} {v : ι → ℝ} (hv : ∀ i, i ∉ T → v i = 0) (y z : ι → ℝ) :
    merge T y (z - v) = merge T y z - v := by
  funext i; unfold merge
  by_cases h : i ∈ T
  · simp [h]
  · simp [h, hv i h]

lemma dot_merge_on {T : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ T, u i = 0) (y z : ι → ℝ) :
    merge T y z ⬝ᵥ u = y ⬝ᵥ u :=
  dot_eq_of_agree fun i hi => by
    unfold merge; split
    · rename_i h; exact absurd (hu i h) hi
    · rfl

lemma dot_merge_off {T : Finset ι} {u : ι → ℝ} (hu : ∀ i, i ∉ T → u i = 0) (y z : ι → ℝ) :
    merge T y z ⬝ᵥ u = z ⬝ᵥ u :=
  dot_eq_of_agree fun i hi => by
    unfold merge; split
    · rfl
    · rename_i h; exact absurd (hu i h) hi

lemma sq_add_disj {u v : ι → ℝ} (h : ∀ i, u i = 0 ∨ v i = 0) : sq (u + v) = sq u + sq v := by
  unfold sq; rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases h i with h | h <;> simp [h]

lemma disj_uD_vt (ρ : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V) (i : ι) :
    uD ρ A d i = 0 ∨ A.vt ρ j a i = 0 := by
  by_cases hi : i ∈ Y.I j
  · exact Or.inl (uD_supp ρ A d (not_mem_accC hd hi))
  · exact Or.inr (vt_supp A ρ j a hi)

lemma TP_acc (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V)
    (G : (ι → ℝ) → ℝ) (w : ι → ℝ) :
    TP ρ Smax gb A (Function.update d j (some (a, true))) G w = TP ρ Smax gb A d G (w - A.vt ρ j a) := by
  unfold TP
  rw [rejC_acc d j hd a, uD_acc ρ A d j hd a]
  unfold mg
  congr 1; funext z
  beta_reduce
  have hv : ∀ i ∈ RejC Y d, A.vt ρ j a i = 0 := fun i hi =>
    vt_supp A ρ j a fun hij => not_mem_rejC hd hij hi
  rw [merge_sub_of_zero hv, WD_acc ρ Smax gb A d j hd a]
  have e : merge (RejC Y d) w z - A.vt ρ j a - uD ρ A d = merge (RejC Y d) w z - (uD ρ A d + A.vt ρ j a) := by
    abel
  rw [e, dep_WD ρ Smax gb A d (merge (RejC Y d) w z - A.vt ρ j a) (merge (RejC Y d) w z) fun i hi => by
    simp [hv i hi]]

lemma TQ_acc (d : Dst J V) (j : J) (hd : d j = none) (a : V) (G : (ι → ℝ) → ℝ) :
    TQ Y (Function.update d j (some (a, true))) G = TQ Y d G := by
  unfold TQ; rw [rejC_acc d j hd a]

lemma TP_rej (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) (hd : d j = none) (a : V)
    {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    TP ρ Smax gb A (Function.update d j (some (a, false))) G =
      mg (Y.I j) (fun z => W1 ρ Smax gb A j a z * TP ρ Smax gb A d G z) := by
  have hdep : Dep (RejC Y d)ᶜ (W1 ρ Smax gb A j a) :=
    dep_mono (fun i hi => by simpa using fun h => not_mem_rejC hd hi h) (dep_W1 ρ Smax gb A j a)
  have e1 : (fun z => W1 ρ Smax gb A j a z * TP ρ Smax gb A d G z) =
      mg (RejC Y d) (fun z => W1 ρ Smax gb A j a z * (WD ρ Smax gb A d z * G (z - uD ρ A d))) := by
    funext z; unfold TP; rw [mg_mul_left hdep]
  rw [e1, mg_mg _ _ (((tame_W1 ρ Smax gb A j a).mul ((tame_WD ρ Smax gb A d).mul (hG.comp_sub _))))]
  unfold TP
  rw [rejC_rej d j hd a, uD_rej ρ A d j hd a]
  congr 1; funext z
  rw [WD_rej ρ Smax gb A d j hd a]; ring

lemma TQ_rej (d : Dst J V) (j : J) (hd : d j = none) (a : V) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    TQ Y (Function.update d j (some (a, false))) G = mg (Y.I j) (TQ Y d G) := by
  unfold TQ; rw [rejC_rej d j hd a, mg_mg _ _ hG]

lemma TP_init (ρ Smax gb : ℝ) (A : Acts Y V) (G : (ι → ℝ) → ℝ) :
    TP ρ Smax gb A (init ι J V).1 G = G := by
  have h0 : RejC Y (init ι J V).1 = ∅ := by
    ext i; simp [mem_rejC, init, isRej_none]
  unfold TP; rw [h0, mg_empty, uD_init]
  funext z; rw [WD_init]; simp

lemma TQ_init (G : (ι → ℝ) → ℝ) : TQ Y (init ι J V).1 G = G := by
  have h0 : RejC Y (init ι J V).1 = ∅ := by
    ext i; simp [mem_rejC, init, isRej_none]
  unfold TQ; rw [h0, mg_empty]

lemma unt_init : Unt Y (init ι J V).1 = univ := by
  ext i; simp [Unt, mem_accC, mem_rejC, init, isAcc_none, isRej_none]

lemma ell_acc (ρ : ℝ) (A : Acts Y V) (s : St ι J V) (j : J) (hd : s.1 j = none) (a : V) (z : ι → ℝ) :
    ell ρ A (accU Y s j a z) = ell ρ A s * lr (A.vt ρ j a) z := by
  unfold ell accU lr
  simp only
  rw [uD_acc ρ A s.1 j hd a, ← Real.exp_add]
  congr 1
  have h1 : merge (Y.I j) s.2 z ⬝ᵥ uD ρ A s.1 = s.2 ⬝ᵥ uD ρ A s.1 :=
    dot_merge_on (fun i hi => uD_supp ρ A s.1 (not_mem_accC hd hi)) _ _
  have h2 : merge (Y.I j) s.2 z ⬝ᵥ A.vt ρ j a = z ⬝ᵥ A.vt ρ j a :=
    dot_merge_off (fun i hi => vt_supp A ρ j a hi) _ _
  have h3 := sq_add_disj (disj_uD_vt ρ A s.1 j hd a)
  have h4 : A.vt ρ j a ⬝ᵥ A.vt ρ j a = sq (A.vt ρ j a) := by simp [sq, dotProduct, pow_two]
  rw [dotProduct_add, h1, h2, h3, h4, dotProduct_comm z]
  ring

lemma ell_rej (ρ : ℝ) (A : Acts Y V) (s : St ι J V) (j : J) (hd : s.1 j = none) (a : V) :
    ell ρ A (rejU s j a) = ell ρ A s := by
  unfold ell rejU
  simp only
  rw [uD_rej ρ A s.1 j hd a]

lemma ell_init (ρ : ℝ) (A : Acts Y V) : ell ρ A (init ι J V) = 1 := by
  unfold ell; rw [uD_init]; simp [sq]

end Upd

end Moulin.Proof.Renyi.Ad
