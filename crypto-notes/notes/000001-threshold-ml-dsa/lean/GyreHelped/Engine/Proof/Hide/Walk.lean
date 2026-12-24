import GyreHelped.Engine.Proof.Hide.Fold
/-! # The plan of pairs along a view, part by part

Good nodes of the check of pairs, one part at a time: a fold is good if its round of shows is, its coin's sharings are equal in
both components, and the rest is good after its answers; the last opening is good if its four blocks are equal in both
components. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
variable {κ : ℕ} {α : Type}

theorem coversUsed_append_shown (pre : List (Input κ)) (o : List (Fin κ → Fq)) :
    coversUsed (pre ++ [.shown o]) = coversUsed pre + o.length := by
  simp [coversUsed, List.reverse_append, add_comm]
theorem coversUsed_append_other (pre : List (Input κ)) (e : Input κ) (he : ∀ o, e ≠ .shown o) (ht : e ≠ .taken) :
    coversUsed (pre ++ [e]) = coversUsed pre := by
  cases e <;> simp_all [coversUsed, Input.shows]

theorem good_list {cd : ℕ → Fq} {pre : List (Input κ)} {v : List ((Fq × Fq) × ℕ)} {k : List Fq[X] → Plan κ (Fq × Fq) α}
    {V : List (Input κ)} (hv : ∀ x ∈ v, x.1.1 = x.1.2)
    (h : ∀ ps V', V = .listed ps :: V' → ps.length = v.length → Good cd (pre ++ [.listed ps]) (k ps) V') :
    Good cd pre (.list v k) V :=
  good_of hv fun e V' hV => by
    cases e with
    | listed ps =>
      rw [Plan.after_list_listed]
      by_cases hl : ps.length = v.length
      · rw [if_pos hl]; exact h ps V' hV hl
      · rw [if_neg hl]; exact good_stop _ _ _
    | _ => exact good_stop _ _ _

theorem good_coin {cd : ℕ → Fq} {pre : List (Input κ)} {t : Tag} {k : Ext Fq → Plan κ (Fq × Fq) α} {V : List (Input κ)}
    (h : ∀ r V', V = .coin r :: V' → Good cd (pre ++ [.coin r]) (k r) V') : Good cd pre (.coin t k) V :=
  good_of trivial fun e V' hV => by
    cases e with
    | coin r => exact h r V' hV
    | _ => exact good_stop _ _ _

theorem good_echo {cd : ℕ → Fq} {pre : List (Input κ)} {k : Plan κ (Fq × Fq) α} {V : List (Input κ)}
    (h : ∀ V', V = .echoed :: V' → Good cd (pre ++ [.echoed]) k V') : Good cd pre (.echo k) V :=
  good_step .echoed trivial rfl (fun e he => by cases e <;> first | rfl | exact absurd rfl he) h
theorem good_take {cd : ℕ → Fq} {pre : List (Input κ)} {k : Plan κ (Fq × Fq) α} {V : List (Input κ)}
    (h : ∀ V', V = .taken :: V' → Good cd (pre ++ [.taken]) k V') : Good cd pre (.take k) V :=
  good_step .taken trivial rfl (fun e he => by cases e <;> first | rfl | exact absurd rfl he) h
theorem good_deal {cd : ℕ → Fq} {pre : List (Input κ)} {r c : ℕ} {k : Plan κ (Fq × Fq) α} {V : List (Input κ)}
    (h : ∀ V', V = .dealt :: V' → Good cd (pre ++ [.dealt]) k V') : Good cd pre (.deal r c k) V :=
  good_step .dealt trivial rfl (fun e he => by cases e <;> first | rfl | exact absurd rfl he) h
theorem good_pass (cd : ℕ → Fq) (pre V : List (Input κ)) (a : α) : Good cd pre (.pass a : Plan κ (Fq × Fq) α) V :=
  good_of trivial fun e V' _ => by rw [Plan.after_pass]; exact good_stop _ _ _

theorem good_coinPlan (g : Geometry) {cd : ℕ → Fq} {pre : List (Input g.κ)} (τ' : ℕ → Fq × Fq) (i : ℕ) (t : Tag)
    {k : Ext Fq → Plan g.κ (Fq × Fq) α} {V : List (Input g.κ)} (hc : ∀ jj < coinShares g.κ, (τ' (i + jj)).1 = (τ' (i + jj)).2)
    (h : ∀ ps r V', V = .listed ps :: .coin r :: V' → Good cd (pre ++ [.listed ps, .coin r]) (k r) V') :
    Good cd pre (coinPlan g τ' i t k) V := by
  unfold coinPlan
  refine good_list (fun x hx => ?_) fun ps V' hV _ => good_coin fun r V'' hV' => ?_
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨jj, hjj, rfl⟩ := hx
    exact hc jj hjj
  · subst hV; subst hV'
    simpa using h ps r V'' rfl

/-- A fold of the check of pairs is good along the view if its round of shows is, its coin's sharings are equal in both
components, and what follows its answers is good. -/
theorem good_fold (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] (Fq × Fq)) (τ' : ℕ → Fq × Fq) (f K lo : ℕ)
    (a b : Ext (Fq × Fq)) (i len : ℕ) (u v : ℕ → Ext (Fq × Fq)) (z : Ext (Fq × Fq))
    (k : ℕ → Ext Fq → (ℕ → Ext (Fq × Fq)) → (ℕ → Ext (Fq × Fq)) → Ext (Fq × Fq) → Plan g.κ (Fq × Fq) α)
    {cd : ℕ → Fq} {pre : List (Input g.κ)} {V : List (Input g.κ)}
    (hshow : ∀ idx < (foldShows τ' K lo a b i len u v).length,
      ((foldShows τ' K lo a b i len u v).getD idx ⟨[], 0⟩).value.2 -
        ((foldShows τ' K lo a b i len u v).getD idx ⟨[], 0⟩).value.1 = cd (coversUsed pre + idx))
    (hcoin : ∀ jj < coinShares g.κ, (τ' (i + 16 * (foldShown K lo).length + jj)).1 =
      (τ' (i + 16 * (foldShown K lo).length + jj)).2)
    (hk : ∀ o ps r V', V = .shown o :: .echoed :: .listed ps :: .coin r :: V' →
      o.length = (foldShows τ' K lo a b i len u v).length → ¬ IsNode lo (2 * K + 1 - 2 * lo) r →
      Good cd (pre ++ [.shown o, .echoed, .listed ps, .coin r])
        (k (i + 16 * (foldShown K lo).length + coinShares g.κ) r (atF K lo len u a r) (atF K lo len v b r)
          (interp lo (2 * K + 1 - 2 * lo) (foldHv pub τ' K lo i z o) r)) V') :
    Good cd pre (fold g pub τ' f K lo a b i len u v z k) V := by
  rw [fold_eq]
  refine good_of (fun idx hidx => hshow idx hidx) fun e V₁ hV => ?_
  cases e with
  | shown o =>
    rw [Plan.after_show_shown]
    by_cases hl : o.length = (foldShows τ' K lo a b i len u v).length
    · rw [if_pos hl]
      refine good_echo fun V₂ hV₂ => good_coinPlan g τ' _ _ hcoin fun ps r V₃ hV₃ => ?_
      by_cases hn : IsNode lo (2 * K + 1 - 2 * lo) r
      · rw [if_pos hn]; exact good_stop _ _ _
      · rw [if_neg hn]
        subst hV; subst hV₂; subst hV₃
        simpa using hk o ps r V₃ rfl hl hn
    · rw [if_neg hl]; exact good_stop _ _ _
  | _ => exact good_stop _ _ _
end Hide
end GyreHelped.Engine
