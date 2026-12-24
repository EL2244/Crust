import Seed.OwnKeys.Proof.Ideal
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

/-- The ideal game does not read σ. -/
theorem ideal_setS (ω : Draw N V W L Lb Sd C) (σ : V) (xs : List (Call N V W L Lb EK C)) (u) :
    ideal x k (σ, ω.2) xs u = ideal x k ω xs u := rfl

theorem card_le_of_mul {a b c m : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (h : a * c ≤ m * b) : a ≤ m / c * b := by
  rw [div_eq_mul_inv, mul_right_comm]
  calc a = a * c * c⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hc hc', mul_one]
    _ ≤ _ := by gcongr

theorem none_le {Ω : Type} (A : Finset Ω) {P : Ω → Prop} {i : DecidablePred P} (h : ∀ ω, ¬ P ω) (c : ℝ≥0∞) :
    (#(@filter _ P i A) : ℝ≥0∞) ≤ c := by rw [filter_false_of_mem fun ω _ => h ω]; simp

theorem badS (𝒜 : Adversary N V W L Lb Sd EK C) (q : ℕ) (hq : 𝒜.Calls counted q) :
    prob (ideal x k) 𝒜 (fun _ ω xs => Ever xs (hitS x k ω)) ≤ q * (1 / Fintype.card V) := by
  have := hits_le (ideal x k) (hitS x k) (fun _ _ => False) (fun _ => 0) counted (1 / Fintype.card V)
    (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 q hq
  · simpa [Ever] using this
  have key : ∀ B : Draw N V W L Lb Sd C → Finset V, (∀ ω σ, B (σ, ω.2) = B ω) → (∀ ω, #(B ω) ≤ 1) →
      (∀ ω, hitS x k ω xs u → ω.1 ∈ B ω) → (#{ω ∈ A | hitS x k ω xs u} : ℝ≥0∞) ≤ 1 / Fintype.card V * #A := by
    intro B hB hm hh
    have h := card_meets_le (fun ω : Draw N V W L Lb Sd C => ω.1) (fun ω σ => (σ, ω.2)) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) A (fun ω hω σ => hA ω hω _ fun _ _ _ => rfl) B (fun ω _ σ => hB ω σ) 1 fun ω _ => hm ω
    refine le_trans ?_ (card_le_of_mul (by simp) (by simp) (by simpa using h))
    exact_mod_cast card_le_card fun ω hω => mem_filter.2 ⟨(mem_filter.1 hω).1, hh ω (mem_filter.1 hω).2⟩
  simp only [zero_mul, add_zero, zero_add]
  cases u with
  | expand p => simpa using key (fun _ => {p}) (fun _ _ => rfl) (by simp) fun ω h => by simpa using h.symm
  | mask p => simpa using key (fun _ => {p.2}) (fun _ _ => rfl) (by simp) fun ω h => by simpa using h.symm
  | verdict l b S g d =>
    simpa using key (fun ω => ((simView ω.2 (ekOf k ω.2) (st xs)).map fun tb =>
        found x (simH x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (st xs)) tb l b
          (simKeys x k ω.2 (ekOf k ω.2) (ctOf k ω.2) (decOf k ω.2) (st xs) tb b S g)).toFinset)
      (fun _ _ => rfl) (fun ω => by cases simView ω.2 (ekOf k ω.2) (st xs) <;> simp) fun ω ⟨tb, h1, h2⟩ => by
        rw [Option.mem_def.1 h1]; simp [h2]
  | _ => exact none_le A (fun _ h => h) _

theorem opened_mono (u : Call N V W L Lb EK C) (s : State N W Lb EK) : s.opened ⊆ (u.step s).opened := by
  cases u <;> simp only [Call.step] <;> (try split_ifs) <;> simp [subset_insert]
theorem opened_suffix {xs ys : List (Call N V W L Lb EK C)} (h : ys <:+ xs) : (st ys).opened ⊆ (st xs).opened := by
  obtain ⟨zs, rfl⟩ := h
  induction zs with
  | nil => exact Subset.refl _
  | cons u zs ih => exact ih.trans (opened_mono u _)

def setR (j : Fin N) (ω : Draw N V W L Lb Sd C) (r : W) : Draw N V W L Lb Sd C :=
  (ω.1, {ω.2 with r := Function.update ω.2.r j r})
theorem simH_setR (j : Fin N) (ω : Draw N V W L Lb Sd C) (r : W) (s : State N W Lb EK) (hj : j ∉ s.opened) (ek ct) :
    simH x k (setR j ω r).2 ek ct s = simH x k ω.2 ek ct s := by
  have h : ∀ i ∈ s.opened, Function.update ω.2.r j r i = ω.2.r i := fun i hi =>
    Function.update_of_ne (fun e : i = j => hj (e ▸ hi)) _ _
  refine Hashes.ext' (fun p => ?_) (fun p => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · refine if_congr (and_congr_right fun hi => ?_) rfl rfl
    rw [show (setR j ω r).2.r p.1 = _ from h _ hi]
  · refine if_congr (and_congr_right fun hi => ?_) rfl rfl
    rw [show (setR j ω r).2.r p.2.1 = _ from h _ hi]
/-- The ideal game does not read the release of an unopened party. -/
theorem ideal_setR (j : Fin N) (ω : Draw N V W L Lb Sd C) (r : W) (xs : List (Call N V W L Lb EK C)) (u)
    (hj : j ∉ (st (u :: xs)).opened) : ideal x k (setR j ω r) xs u = ideal x k ω xs u := by
  have h := simH_setR x k j ω r _ hj (ekOf k ω.2) (ctOf k ω.2)
  cases u with
  | corrupt i =>
    show (if _ then some (Function.update ω.2.r j r i) else none) = if _ then some (ω.2.r i) else none
    split_ifs with hi
    · rw [Function.update_of_ne fun e : i = j => hj (e ▸ hi)]
    · rfl
  | verdict l b S g d =>
    unfold ideal
    rw [simulate_verdict, simulate_verdict]
    unfold simKeys
    show (if _ then _ else Option.map (fun tb => judge x (simH x k (setR j ω r).2 (ekOf k ω.2) (ctOf k ω.2) _) tb l b
      (fun j' => if _ then _ else keyFrom k (simH x k (setR j ω r).2 (ekOf k ω.2) (ctOf k ω.2) _) tb b g j') d
      fun σ M => _ ∧ sealWith x k (simH x k (setR j ω r).2 (ekOf k ω.2) (ctOf k ω.2) _) tb l σ M = b) _) = _
    rw [h]; rfl
  | announce p => exact congrFun (congrArg Hashes.announce h) p
  | seed p => exact congrFun (congrArg Hashes.seed h) p
  | _ => rfl

theorem badR (𝒜 : Adversary N V W L Lb Sd EK C) (q : ℕ) (hq : 𝒜.Calls counted q) :
    prob (ideal x k) 𝒜 (fun _ ω xs => Ever xs (hitR ω)) ≤ q * (N / Fintype.card W) := by
  have := hits_le (ideal x k) hitR (fun _ _ => False) (fun _ => 0) counted (N / Fintype.card W)
    (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 q hq
  · simpa [Ever] using this
  have key : ∀ g : Fin N → Option W, (∀ ω : Draw N V W L Lb Sd C, hitR ω xs u → ∃ j ∉ (st xs).opened, g j = some (ω.2.r j)) →
      (#{ω ∈ A | hitR ω xs u} : ℝ≥0∞) ≤ N / Fintype.card W * #A := by
    intro g hh
    have one : ∀ j, (#{ω ∈ A | j ∉ (st xs).opened ∧ g j = some (ω.2.r j)} : ℝ≥0∞) * Fintype.card W ≤ 1 * #A := by
      intro j
      by_cases hj : j ∈ (st xs).opened
      · simp [hj]
      have h := card_meets_le (fun ω : Draw N V W L Lb Sd C => ω.2.r j) (setR j) (fun _ _ => by simp [setR])
        (fun _ => by simp [setR]) (fun _ _ _ => by simp [setR]) A
        (fun ω hω r => hA ω hω _ fun u' ys hs => ideal_setR x k j ω r ys u' fun h => hj (opened_suffix hs h))
        (fun _ => (g j).toFinset) (fun _ _ _ => rfl) 1 fun ω _ => by cases g j <;> simp
      simpa [hj] using h
    refine card_le_of_mul (by simp) (by simp) ?_
    calc (#{ω ∈ A | hitR ω xs u} : ℝ≥0∞) * Fintype.card W
        ≤ (∑ j, (#{ω ∈ A | j ∉ (st xs).opened ∧ g j = some (ω.2.r j)} : ℝ≥0∞)) * Fintype.card W := by
          gcongr
          have : {ω ∈ A | hitR ω xs u} ⊆ univ.biUnion fun j => {ω ∈ A | j ∉ (st xs).opened ∧ g j = some (ω.2.r j)} :=
            fun ω hω => by
              obtain ⟨j, h⟩ := hh ω (mem_filter.1 hω).2
              exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨(mem_filter.1 hω).1, h⟩⟩
          exact_mod_cast (card_le_card this).trans card_biUnion_le
      _ ≤ ∑ _j : Fin N, 1 * (#A : ℝ≥0∞) := by rw [sum_mul]; exact sum_le_sum fun j _ => one j
      _ = _ := by simp
  simp only [zero_mul, add_zero, zero_add]
  cases u with
  | announce p => simpa using key (fun _ => some p.2) fun ω h => ⟨p.1, h.1, congrArg some h.2⟩
  | seed p => simpa using key (fun _ => some p.2.2) fun ω h => ⟨p.2.1, h.1, congrArg some h.2⟩
  | verdict l b S g d => simpa using key g fun ω h => h
  | _ => exact none_le A (fun _ h => h) _

def setV (ω : Draw N V W L Lb Sd C) (v : L) : Draw N V W L Lb Sd C := (ω.1, {ω.2 with wv := (ω.2.wv.1, v)})
theorem held_suffix {xs ys : List (Call N V W L Lb EK C)} (h : ys <:+ xs) (hx : (st xs).held = none) : (st ys).held = none := by
  obtain ⟨zs, rfl⟩ := h
  induction zs with
  | nil => exact hx
  | cons u zs ih =>
    refine ih ?_
    rw [List.cons_append, st_cons] at hx
    cases u <;> simp only [Call.step] at hx <;> (try split_ifs at hx) <;> simp_all
/-- Before the challenge the ideal game does not read v. -/
theorem ideal_setV (ω : Draw N V W L Lb Sd C) (v : L) (xs : List (Call N V W L Lb EK C)) (u)
    (hh : (st (u :: xs)).held = none) : ideal x k (setV ω v) xs u = ideal x k ω xs u := by
  have h : ∀ ek ct, simH x k (setV ω v).2 ek ct (st (u :: xs)) = simH x k ω.2 ek ct (st (u :: xs)) := fun ek ct => by
    refine Hashes.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun p => ?_
    simp only [simH, simHead, hh, Option.map_none, reduceCtorEq, false_and, if_false]; rfl
  cases u with
  | verdict l b S g d =>
    unfold ideal
    rw [simulate_verdict, simulate_verdict]
    unfold simKeys simSealed simHead
    rw [h, hh]; rfl
  | challenge l M₀ M₁ =>
    show Option.map _ (Option.map _ (st _).held) = Option.map _ (Option.map _ (st _).held)
    rw [hh]; rfl
  | wrap p => exact congrFun (congrArg Hashes.wrap (h _ _)) p
  | _ => rfl

theorem badV (𝒜 : Adversary N V W L Lb Sd EK C) (q : ℕ) (hq : 𝒜.Calls counted q) :
    prob (ideal x k) 𝒜 (fun _ ω xs => Ever xs (hitV ω)) ≤ Fintype.card V / Fintype.card L + q * (1 / Fintype.card L) := by
  let φ : List (Call N V W L Lb EK C) → ℝ≥0∞ := fun xs =>
    if (st xs).held = none then (Fintype.card V + xs.countP counted : ℕ) / Fintype.card L else 0
  have := hits_le (ideal x k) hitV (fun _ _ => False) φ counted (1 / Fintype.card L)
    (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 q hq
  · simpa [Ever, φ, st, after] using this
  have plain : (∀ ω : Draw N V W L Lb Sd C, ¬ hitV ω xs u) → ((st (u :: xs)).held = none → (st xs).held = none) →
      (#{ω ∈ A | hitV ω xs u} : ℝ≥0∞) + φ (u :: xs) * #A ≤ (φ xs + (counted u).toNat * (1 / Fintype.card L)) * #A := by
    intro h1 h2
    rw [filter_false_of_mem fun ω _ => h1 ω, card_empty, Nat.cast_zero, zero_add]
    gcongr
    simp only [φ]
    split_ifs with a b b
    · rw [List.countP_cons, one_div, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]
      gcongr
      cases counted u <;> simp [add_assoc]
    · exact absurd (h2 a) b
    · simp
    · simp
  have suf := held_suffix (List.suffix_cons u xs)
  cases u with
  | challenge l M₀ M₁ =>
    by_cases hh : (st xs).held = none
    swap
    · exact plain (fun ω h => hh h.1) suf
    by_cases ht : (st xs).table = none
    · exact plain (fun ω h => h.2.1 ht) suf
    let B : Draw N V W L Lb Sd C → Finset L := fun ω =>
      univ.image (fun σ => (ω.2.H.mask (l, σ)).2) ∪ (xs.filterMap Call.names).toFinset
    have hB : ∀ ω, #(B ω) ≤ Fintype.card V + xs.countP counted := fun ω => by
      refine (card_union_le _ _).trans (add_le_add (card_image_le.trans_eq card_univ) ((List.toFinset_card_le _).trans ?_))
      rw [List.length_filterMap_eq_countP]
      exact List.countP_mono_left fun u _ hu => by cases u <;> simp_all [Call.names]
    have h := card_meets_le (fun ω : Draw N V W L Lb Sd C => ω.2.wv.2) setV (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) A (fun ω hω v => hA ω hω _ fun u' ys hs => ideal_setV x k ω v ys u' (held_suffix hs hh))
      B (fun _ _ _ => rfl) _ fun ω _ => hB ω
    have h3 : (#{ω ∈ A | hitV ω xs (.challenge l M₀ M₁)} : ℝ≥0∞) ≤ φ xs * #A := by
      simp only [φ, hh, if_true]
      refine le_trans ?_ (card_le_of_mul (by simp) (by simp) h)
      refine Nat.cast_le.2 (card_le_card fun ω hω => mem_filter.2 ⟨(mem_filter.1 hω).1, ?_⟩)
      rcases (mem_filter.1 hω).2.2.2 with ⟨σ, e⟩ | ⟨u, hu, e⟩
      · exact mem_union_left _ (mem_image.2 ⟨σ, mem_univ _, e⟩)
      · exact mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨u, hu, e⟩))
    have h4 : φ (.challenge l M₀ M₁ :: xs) = 0 := by simp [φ, st_cons, Call.step, hh, ht]
    rw [h4, zero_mul, add_zero]
    exact h3.trans (by gcongr; exact le_self_add)
  | _ => exact plain (fun ω h => h) suf
end Seed.OwnKeys
