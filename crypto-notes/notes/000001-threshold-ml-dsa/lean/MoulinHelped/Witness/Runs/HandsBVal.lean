import MoulinHelped.Witness.Runs.KeyVal
open Moulin
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem make_values_gen (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t)
    (hcore : (t.core false).Nonempty) (hcoreS : t.core false ⊆ G.members t.committee)
    (hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1) (δ : Row → ℕ → Pair) (sg : ℕ → Fp)
    (hsg : ∀ n, sg n ≠ 0) :
    ∃ T : Table G, ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧
      ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = sg n := by
  obtain ⟨T, hT⟩ := exists_totals hS hG hC t ht hF hcore hcoreS δ (fun n => if n < t.plan.signs then sg n else 0)
  refine ⟨T, not_bad_of _ ht _ (fun n hn => ?_) (fun c hc => ?_), fun n hn => ?_⟩
  · rw [hT n (by omega), if_pos hn]; exact hsg n
  · rw [hT _ (by omega), if_neg (by omega)]
  · rw [hT n (by omega), if_pos hn]

theorem make_core_sub (t : Task G) {ρ : ℕ} (htm : t = .keygen ρ) : t.core false ⊆ G.members t.committee := by
  subst htm
  intro x hx
  simp only [Task.core, List.mem_toFinset] at hx
  have h1 := List.mem_of_mem_take hx
  have h2 := (List.mem_filter.1 h1).1
  simp only [Task.dealtTo, Task.dealers, if_false, Bool.false_eq_true] at h2
  have h3 := List.mem_of_mem_take h2
  exact (mem_sort _).1 h3

theorem make_core_nonempty (hC : G.corrupt = ∅) (t : Task G) {ρ : ℕ} (htm : t = .keygen ρ) (hne : t.parties.Nonempty) :
    (t.core false).Nonempty := by
  subst htm
  obtain ⟨x, hx⟩ := hne
  have hs : (Task.keygen ρ : Task G).parties.sort (· ≤ ·) ≠ [] := by
    intro h; have := (mem_sort (· ≤ ·)).2 hx; rw [h] at this; simp at this
  obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil hs
  refine ⟨y, ?_⟩
  simp only [Task.core, Task.dealtTo, Task.dealers, Task.holders, if_false, Bool.false_eq_true, hyl, hC, notMem_empty,
    not_false_eq_true, List.filter_cons, decide_true, if_true, List.take_succ_cons, List.mem_toFinset]
  exact List.mem_cons_self

theorem make_values_key (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) {ρ} (htm : t = .keygen ρ) (ht : t.Ok) (hF : t.plan.Fits t)
    (hcore : (t.core false).Nonempty) (hcoreS : t.core false ⊆ G.members t.committee)
    (hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1) (δ : Row → ℕ → Pair) (sg : ℕ → Fp)
    (hsg : ∀ n, sg n ≠ 0) :
    ∃ T : Table G, ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n := by
  obtain ⟨T, hb, hT⟩ := make_values_gen hS hG hC t ht hF hcore hcoreS hlen δ sg hsg
  obtain ⟨T', -, -, -, d, e⟩ := exists_seen hS hG t htm ht hF δ T (fun _ _ h => absurd (hC ▸ h) (notMem_empty _)) sg
    fun n hn => hT n (by rw [htm]; exact hn)
  exact ⟨T', bad_congr d hb, e⟩

end MoulinHelped.Witness
