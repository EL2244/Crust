import Seed.OwnKeys.Proof.Bad
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

/-! ## Planting values in a table, and keeping the old ones -/
section Plant
variable {X Y ι : Type} (P : ι → Option X) (idx : X → ι) (f : ι → Y → Y)
def plant (T : X → Y) (y : ι → Y) : X → Y := fun p => if P (idx p) = some p then f (idx p) (y (idx p)) else T p
def keep (T : X → Y) (y : ι → Y) : ι → Y := fun i => (P i).elim (y i) T
theorem plant_inj (hP : ∀ i p, P i = some p → idx p = i) (hf : ∀ i, Function.Injective (f i)) {T T' : X → Y} {y y' : ι → Y}
    (h1 : plant P idx f T y = plant P idx f T' y') (h2 : keep P T y = keep P T' y') : T = T' ∧ y = y' := by
  constructor
  · funext p
    by_cases h : P (idx p) = some p
    · simpa [keep, h] using congrFun h2 (idx p)
    · simpa [plant, h] using congrFun h1 p
  · funext i
    cases h : P i with
    | none => simpa [keep, h] using congrFun h2 i
    | some p =>
      have e := hP i p h
      have := congrFun h1 p
      simp only [plant, e, h, if_true] at this
      exact hf i this
end Plant

/-- Coefficients of the polynomial that is 1 at 0 and 0 on S. -/
theorem exists_coef (h0 : ∀ j, x j ≠ 0) (S : Finset (Fin N)) (t : ℕ) (hS : #S < t) :
    ∃ c : Fin N → F, ∀ j ∈ S, 1 + ∑ i : Fin N with i.val + 1 < t, x j ^ (i.val + 1) * c i = 0 := by
  let p : Polynomial F := ∏ j ∈ S, (1 - Polynomial.C (x j)⁻¹ * Polynomial.X)
  have hd : p.natDegree ≤ #S := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun j _ => by compute_degree
  have hN : #S ≤ N := by simpa using card_le_univ S
  refine ⟨fun i => p.coeff (i + 1), fun j hj => ?_⟩
  have he : p.eval (x j) = 0 := by
    rw [Polynomial.eval_prod]; exact prod_eq_zero hj (by simp [h0 j])
  have hc : p.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]; simp
  rw [Polynomial.eval_eq_sum_range' (n := N + 1) (by omega), sum_range_succ', hc, ← Fin.sum_univ_eq_sum_range
    (fun i => p.coeff (i + 1) * x j ^ (i + 1))] at he
  rw [← he, add_comm, pow_zero, mul_one, sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
theorem poly_shift (t : ℕ) (σ : V) (a : Fin N → V) (c : Fin N → F) (z : F)
    (h : 1 + ∑ i : Fin N with i.val + 1 < t, z ^ (i.val + 1) * c i = 0) :
    poly t σ (fun i => a i + c i • σ) z = poly t 0 a z := by
  have := congrArg (· • σ) h
  simp only [add_smul, one_smul, zero_smul, sum_smul] at this
  simp only [poly, smul_add, sum_add_distrib, smul_smul, zero_add]
  rw [add_left_comm, this, add_zero]

/-! ## States along a path -/
structure Inv (s : State N W Lb EK) : Prop where
  held : s.held ≠ none → s.table ≠ none
  salt : s.table ≠ none → s.salt ≠ none
  few : ∀ y ∈ s.table, Few s.opened y.1 y.2
  own : ∀ y ∈ s.table, ∀ a ∈ s.salt, ∀ j, y.1 j = .own → j ∉ a.2
  other : ∀ y ∈ s.table, ∀ j e, y.1 j = .other e → j ∈ s.opened
structure Below (s s' : State N W Lb EK) : Prop where
  opened : s.opened ⊆ s'.opened
  salt : ∀ a ∈ s.salt, a ∈ s'.salt
  early : s.salt = none → ∀ a ∈ s'.salt, s.opened ⊆ a.2
  table : ∀ a ∈ s.table, a ∈ s'.table
  held : ∀ a ∈ s.held, a ∈ s'.held
theorem inv_st (xs : List (Call N V W L Lb EK C)) : Inv (st xs) := by
  induction xs with
  | nil => constructor <;> simp [st, after]
  | cons u xs ih =>
    rw [st_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    cases u <;> simp only [Call.step] <;> (try split_ifs with h) <;> try exact ⟨h1, h2, h3, h4, h5⟩
    · have ht : (st xs).table = none := by by_contra e; exact h2 e h
      constructor <;> simp_all
    · exact ⟨h1, h2, h, h4, fun y hy j e he => mem_insert_of_mem (h5 y hy j e he)⟩
    · obtain ⟨_, hf, a, ha, hj⟩ := h
      refine ⟨by simp, fun _ => by rw [Option.mem_def.1 ha]; simp, ?_, ?_, ?_⟩
      · rintro y ⟨⟩; exact hf
      · rintro y ⟨⟩ a' ha' j; rw [Option.mem_unique ha' ha]; exact (hj j).1
      · rintro y ⟨⟩ j; exact (hj j).2
    · exact ⟨fun _ => h.2, h2, h3, h4, h5⟩
theorem below_step (u : Call N V W L Lb EK C) (s : State N W Lb EK) : Below s (u.step s) := by
  cases u <;> simp only [Call.step] <;> (try split_ifs with h) <;> constructor <;> simp_all [subset_insert]
theorem Below.trans {s s' s'' : State N W Lb EK} (h : Below s s') (h' : Below s' s'') : Below s s'' := by
  refine ⟨h.opened.trans h'.opened, fun a ha => h'.salt a (h.salt a ha), fun hs a ha => ?_,
    fun a ha => h'.table a (h.table a ha), fun a ha => h'.held a (h.held a ha)⟩
  cases e : s'.salt with
  | none => exact h.opened.trans (h'.early e a ha)
  | some b => rw [Option.mem_unique ha (h'.salt b e)]; exact h.early hs b e
theorem below_st {xs ys : List (Call N V W L Lb EK C)} (h : ys <:+ xs) : Below (st ys) (st xs) := by
  obtain ⟨zs, rfl⟩ := h
  induction zs with
  | nil => constructor <;> simp_all
  | cons u zs ih => exact ih.trans (below_step u _)
theorem exists_challenge {xs ys : List (Call N V W L Lb EK C)} (h : ys <:+ xs) (hy : (st ys).held = none) {a}
    (hx : (st xs).held = some a) : ∃ zs, .challenge a.1 a.2.1 a.2.2 :: zs <:+ xs ∧ ys <:+ zs ∧ (st zs).held = none ∧
      (st zs).table ≠ none := by
  obtain ⟨zs, rfl⟩ := h
  induction zs with
  | nil => rw [List.nil_append, hy] at hx; cases hx
  | cons u zs ih =>
    by_cases e : (st (zs ++ ys)).held = none
    · rw [List.cons_append, st_cons] at hx
      cases u <;> simp only [Call.step] at hx <;> (try split_ifs at hx with h) <;> try (rw [e] at hx; cases hx)
      cases hx
      exact ⟨zs ++ ys, List.suffix_refl _, List.suffix_append _ _, e, h.2⟩
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 e
      have : b = a := Option.mem_unique ((below_step u _).held b hb) hx
      obtain ⟨ws, h1, h2⟩ := ih (this ▸ hb)
      exact ⟨ws, h1.trans (List.suffix_cons _ _), h2⟩

/-! ## Readers under two sets of hash functions -/
section Judge
variable (H H' : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb) (b : Sealed N V W L C) (κ : Fin N → Option W)
theorem judge_eq (d : Bool) (test test' : V → W → Prop)
    (h1 : ∀ j κ, (shareFrom H l b j κ).isSome = (shareFrom H' l b j κ).isSome)
    (h2 : test (found x H tb l b κ) (b.2.1 - (H.mask (l, found x H tb l b κ)).1) ↔
      test' (found x H' tb l b κ) (b.2.1 - (H'.mask (l, found x H' tb l b κ)).1))
    (h3 : test (found x H tb l b κ) (b.2.1 - (H.mask (l, found x H tb l b κ)).1) →
      (H.mask (l, found x H tb l b κ)).1 = (H'.mask (l, found x H' tb l b κ)).1) :
    judge x H tb l b κ d test = judge x H' tb l b κ d test' := by
  have e : ∀ j, ((κ j).bind (shareFrom H l b j)).isSome = ((κ j).bind (shareFrom H' l b j)).isSome := fun j => by
    cases κ j with
    | none => rfl
    | some z => exact h1 j z
  have e' : ∀ j, (κ j).bind (shareFrom H l b j) = none ↔ (κ j).bind (shareFrom H' l b j) = none := fun j => by
    rw [← Option.not_isSome_iff_eq_none, e, Option.not_isSome_iff_eq_none]
  unfold found at h2 h3
  unfold judge
  simp only [e'] 
  refine if_congr Iff.rfl rfl (if_congr (by simp only [e]) ?_ rfl)
  by_cases ht : test (found x H tb l b κ) (b.2.1 - (H.mask (l, found x H tb l b κ)).1)
  · unfold found at ht
    rw [if_pos ht, if_pos (h2.1 ht), h3 ht]
  · unfold found at ht
    rw [if_neg ht, if_neg fun h => ht (h2.2 h)]
theorem share_congr (h : ∀ j c, H.wrap ((l, b.2), j, c) = H'.wrap ((l, b.2), j, c)) : shareFrom H l b = shareFrom H' l b := by
  funext j z; simp only [shareFrom, h]
theorem share_some (h : ∀ j c, (H.wrap ((l, b.2), j, c)).2 = (H'.wrap ((l, b.2), j, c)).2) (j z) :
    (shareFrom H l b j z).isSome = (shareFrom H' l b j z).isSome := by
  unfold shareFrom
  cases b.1 j with
  | none => rfl
  | some s => simp only [Option.bind_some, h]; split_ifs <;> rfl
theorem seal_congr (σ : V) (M : W) (h1 : H.expand σ = H'.expand σ) (h2 : H.mask (l, σ) = H'.mask (l, σ))
    (h : ∀ j c, H.wrap ((l, b.2), j, c) = H'.wrap ((l, b.2), j, c)) (e : sealWith x k H tb l σ M = b) :
    sealWith x k H' tb l σ M = b := by
  have e2 : (M + (H.mask (l, σ)).1, (H.mask (l, σ)).2) = b.2 := by rw [← e]; rfl
  rw [← e]
  simp only [sealWith, ← h1, ← h2, e2, h]
end Judge
end Seed.OwnKeys
