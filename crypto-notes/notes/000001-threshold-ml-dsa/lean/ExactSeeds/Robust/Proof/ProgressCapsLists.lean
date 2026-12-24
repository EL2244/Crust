import ExactSeeds.Robust.Statement.Progress
import ExactSeeds.Robust.Proof.RulesStep
/-! Progress: sums over lists and sets for the size of an account, and views on one attempt. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Caps
open Classical Finset Function Common Engine
open RobustTools (Quad Claim)
open Shares (Rg Seat Place)

section Sums
variable {α β γ : Type}
/-- Costs that pairwise disjoint sets of weights cover sum to at most all weights. -/
theorem sum_le (f : α → Finset β) (w : β → ℕ) (g : α → ℕ) : ∀ (l : List α) (S : Finset β),
    l.Pairwise (fun a b => Disjoint (f a) (f b)) → (∀ a ∈ l, f a ⊆ S ∧ g a ≤ ∑ b ∈ f a, w b) → (l.map g).sum ≤ ∑ b ∈ S, w b
  | [], _, _, _ => by simp
  | a :: l, S, d, h => by
    obtain ⟨d₁, d₂⟩ := List.pairwise_cons.1 d
    have ha := h a List.mem_cons_self
    have := sum_le f w g l (S \ f a) d₂ fun b hb =>
      ⟨subset_sdiff.2 ⟨(h b (List.mem_cons_of_mem _ hb)).1, (d₁ b hb).symm⟩, (h b (List.mem_cons_of_mem _ hb)).2⟩
    rw [List.map_cons, List.sum_cons, ← sum_sdiff ha.1]
    omega
theorem sum_into (s : Finset α) (T : Finset β) (g : α → β) (w : β → ℕ) (inj : Set.InjOn g s) (into : ∀ a ∈ s, g a ∈ T) :
    ∑ a ∈ s, w (g a) ≤ ∑ b ∈ T, w b := by
  rw [← sum_image inj]
  exact sum_le_sum_of_subset (image_subset_iff.2 into)
theorem sum_onto [Fintype α] [Fintype β] (g : α → β) (h : Surjective g) (w : β → ℕ) : ∑ b, w b ≤ ∑ a, w (g a) := by
  have := sum_into univ univ (surjInv h) (fun a => w (g a)) (injective_surjInv h).injOn fun _ _ => mem_univ _
  simpa only [surjInv_eq h] using this
theorem split_sum (L : List α) {p p' : α → Bool} (h : ∀ z, p' z = !p z) (f : α → ℕ) :
    ((L.filter p).map f).sum + ((L.filter p').map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases q : p a <;> simp [q, h a, ← ih] <;> omega
theorem inner_sum {δ : Type} (l : List α) (N : α → List β) {p p' : β → Bool} (h : ∀ z, p' z = !p z) (g : α → β → γ) (k : γ → δ) (f : δ → ℕ) :
    ((((l.flatMap fun y => ((N y).filter p).map (g y)) ++ l.flatMap fun y => ((N y).filter p').map (g y)).map k).map f).sum =
      (l.map fun y => ((N y).map fun z => f (k (g y z))).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := split_sum (N a) h fun z => f (k (g a z))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, comp_def] at ih ⊢
    omega
theorem len_sum (l : List α) : l.length = (l.map fun _ => 1).sum := by simp
theorem toList_len (s : Finset α) (f : α → List β) : (s.toList.flatMap f).length = ∑ a ∈ s, (f a).length := by
  rw [List.length_flatMap, sum_map_toList]
end Sums
theorem all_length {η K : Type} [CommRing K] (x : Claim η K) : x.all.length = x.inner.length + x.rows.length := by simp [Claim.all]
theorem products_length {η K : Type} [CommRing K] (x : Claim η K) :
    x.products.length = (x.inner.map (·.prods.length)).sum + (x.rows.map (·.prods.length)).sum := by
  have e : (x.inner.mapIdx fun i q => q.less i).map (·.prods.length) = x.inner.map (·.prods.length) :=
    List.ext_getElem (by simp) fun i _ _ => by simp [Quad.less]
  have k (L : List (Quad (η × (ℕ → K)) K)) : L.zipIdx.map (fun y => y.1.prods.length) = L.map (·.prods.length) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [Claim.products, List.length_flatMap]
  simp only [List.length_map]
  rw [Claim.all, k, List.map_append, List.sum_append, e]

variable {Γ : Profile} {G : Engine Γ} {t : Vec 6 Fq} {u : G.Sight} {a : ℕ}
theorem step_zero (s : u.Single) (h : (∃ g, spot (u.step t) = some (a, g)) ∨ u.step t = .release a) : a = 0 := by
  unfold Sight.Single at s
  unfold Sight.step at h
  rcases q : u.task with ⟨r, l⟩ | l <;> rw [q] at s h
  · dsimp only at s h
    obtain ⟨g, h⟩ | h := h
    · obtain ⟨_, _, _, _, _, _, -, -, b, -⟩ := step_tail h
      omega
    · obtain ⟨_, _, _, _, _, _, _, -, -, b, -⟩ := step_tail_release h
      omega
  · rcases v : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [v] at h <;> simp [spot] at h <;> omega
theorem clock_zero (s : u.Single) {n} (h : u.clock t = some (a, n)) : a = 0 := by
  unfold Sight.clock at h
  split at h
  · split_ifs at h
    cases h
    rfl
  · rename_i e
    cases h
    exact step_zero s (.inl ⟨_, by rw [e]; rfl⟩)
  · cases h
theorem active_zero (s : u.Single) (h : u.Active a) : a = 0 := by
  obtain ⟨r, l, q, lt, -⟩ := h
  unfold Sight.Single at s
  rw [q] at s
  dsimp only at s
  omega
/-- A view on one attempt holds places at the first position only. -/
theorem holds_zero (s : u.Single) {x} (h : u.Holds t a x) : a = 0 := by
  rcases x with ⟨c, x⟩ | _ | _
  · cases c <;> cases x
    exacts [active_zero s h.2, active_zero s h.1, active_zero s h.1, active_zero s h.1,
      let ⟨_, e⟩ := h; step_zero s (.inl ⟨_, by rw [e]; rfl⟩), let ⟨_, _, e, _⟩ := h; step_zero s (.inl ⟨_, by rw [e]; rfl⟩), step_zero s (.inr h)]
  · obtain ⟨⟨a', n⟩, e, k⟩ := Option.bind_eq_some_iff.1 h.2.1
    dsimp only at k
    split_ifs at k
    exact (Prod.mk.inj (Option.some.inj k)).1 ▸ clock_zero s e
  · exact clock_zero s h.2.1
/-- Its tests cover rows of their first attempt only. -/
theorem covers_zero (s : u.Single) {x} (h : u.check t = some x) {i c y} (k : x.covers i c y) : i = 0 := by
  have : ∃ k a, x = u.test k a := by
    unfold Sight.check at h
    split at h
    · exact ⟨_, _, (Option.some.inj h).symm⟩
    · split_ifs at h
      exact ⟨_, _, (Option.some.inj h).symm⟩
    · cases h
  obtain ⟨k', a, rfl⟩ := this
  unfold Sight.Single at s
  unfold Sight.test at k
  rcases q : u.task with ⟨r, l⟩ | l <;> rw [q] at s k
  · exact k.1
  · obtain ⟨z, hz, -⟩ := k
    have := (List.getElem?_eq_some_iff.1 hz).1
    dsimp only at s
    exact Fin.ext (by omega)
theorem holds_of_mem {c : Rg} {d : G.Elem c} {p} (h : p ∈ u.places t d) : u.Holds t p.1 (.plain c p.2) := by
  cases d
  case packed => exact (mem_filter.1 (mem_filter.1 h).1).2.1
  case summed => exact (mem_filter.1 (mem_filter.1 h).1).2.1
  case bare =>
    simp only [Sight.places] at h
    split_ifs at h
    exacts [(mem_filter.1 h).2.1, absurd h (notMem_empty _)]
  all_goals exact absurd h (notMem_empty _)
/-- A place stands in one element of a round. -/
theorem elem_unique {c : Rg} {d d' : G.Elem c} {p} (h : p ∈ u.places t d) (h' : p ∈ u.places t d') : d = d' := by
  obtain ⟨a, x⟩ := p
  have kind : (¬ Sums c x ∧ c ≠ .long) ∨ (¬ Packs c x ∧ c ≠ .long) ∨ (c = .long ∧ ¬ Packs c x ∧ ¬ Sums c x) := by
    cases c <;> cases x <;> simp [Packs, Sums]
  rcases kind with ⟨n, l⟩ | ⟨n, l⟩ | ⟨l, n, n'⟩
  · cases d <;> cases d' <;> simp [Sight.places, Sight.among, n, l] at h h'
    rw [← h.2, ← h'.2]
  · cases d <;> cases d' <;> simp [Sight.places, Sight.among, n, l] at h h'
    rw [← h.2, ← h'.2]
  · cases d <;> cases d' <;>
      simp only [Sight.places, Sight.among, if_pos l, mem_filter, n, n', and_false, false_and, notMem_empty] at h h'
    rw [← h.2.2, ← h'.2.2]
end ExactSeeds.Robust.Proof.Caps
