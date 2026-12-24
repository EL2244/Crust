import Shamir.Protocol.OffsetsDefs
/-! The change of the streams is supported on hidden streams. -/
namespace Faest.Shamir.Off
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {G : Committee n} {A : Step G} {corrupt : Members n} {inputs : Party → Nat}

theorem total_ne {ι : Type} {l : List ι} {f : ι → K} (h : total l f ≠ 0) : ∃ i ∈ l, f i ≠ 0 :=
  Classical.byContradiction fun no => h (total_eq_zero fun i m => Classical.byContradiction fun e => no ⟨i, m, e⟩)

theorem sum_ne {m : Nat} {f : Fin m → K} (h : sum f ≠ 0) : ∃ i, f i ≠ 0 := let ⟨i, _, e⟩ := total_ne h; ⟨i, e⟩

theorem times_ne {b : Bool} {v : K} (h : times b v ≠ 0) : b = true ∧ v ≠ 0 := by
  cases b <;> simp_all [times]

theorem o_ne (g : A.Good corrupt inputs) {t i} (h : A.o t i ≠ 0) : A.H i = true := by
  have e := g.o t i
  cases a : A.H i
  · rw [a] at e; exact absurd e h
  · rfl

theorem z_ne (g : A.Good corrupt inputs) {t i} (h : A.z t i ≠ 0) : A.H i = true := by
  have e := g.z t i
  cases a : A.H i
  · rw [a] at e; exact absurd e h
  · rfl

theorem alpha_ne (g : A.Good corrupt inputs) {b j k i} (h : A.alpha b j k i ≠ 0) : A.H j = true ∧ A.H i = true := by
  unfold Step.alpha at h
  split at h
  · obtain ⟨a, m, e⟩ := total_ne h
    obtain ⟨e1, e2⟩ := times_ne e
    constructor
    · cases x : A.H j
      · rw [g.invOut a j _ (List.mem_range.1 m) x] at e1; cases e1
      · rfl
    · cases x : A.H i
      · exact absurd (g.target _ _ _ x) e2
      · rfl
  · exact absurd rfl h

theorem beta_ne (g : A.Good corrupt inputs) {t k j} (h : A.beta t k j ≠ 0) : corrupt j = false := by
  unfold Step.beta at h
  split at h
  · split at h
    · rename_i c
      obtain ⟨e1, e2⟩ := times_ne h
      have ex : A.x ⟨k, c⟩ t = true := by
        cases x : A.x ⟨k, c⟩ t
        · rw [x] at e2; exact absurd rfl e2
        · rfl
      rw [← of_decide_eq_true e1]; exact (g.x _ _ ex).2
    · exact absurd rfl h
  · obtain ⟨i, e⟩ := sum_ne h
    exact g.honest _ (alpha_ne g e).1

theorem spread_ne (g : A.Good corrupt inputs) {u : Fin n → K} (hu : ∀ i, u i ≠ 0 → A.H i = true) {a b} (h : A.spread u a b ≠ 0) :
    A.H a = true ∧ A.H b = true ∧ ∃ i, u i ≠ 0 := by
  unfold Step.spread at h
  split at h
  · split at h
    · rename_i e; exact ⟨e ▸ g.lead, hu _ h, _, h⟩
    · split at h
      · rename_i e; exact ⟨hu _ h, e ▸ g.lead, _, h⟩
      · exact absurd rfl h
  · exact absurd rfl h

theorem one_ne (g : A.Good corrupt inputs) {v i p} (h : (G.scheme.one A.H).scale v i p ≠ 0) : A.H i = true ∧ v ≠ 0 := by
  obtain ⟨a, b⟩ := times_ne h
  refine ⟨?_, b⟩
  cases x : A.H i
  · rw [(g.laws.sets _ g.size).oneOutside i p x] at a; cases a
  · rfl

theorem seededZero_ne (g : A.Good corrupt inputs) {t i} (h : A.seededZero t i ≠ 0) : A.H i = true := by
  unfold Step.seededZero at h
  split at h
  · by_cases e : A.o t i = 0
    · have : sum ((G.scheme.one A.H).scale (sum (A.o t)) i) ≠ 0 := fun x => h (by rw [e, x]; rfl)
      obtain ⟨p, x⟩ := sum_ne this
      exact (one_ne g x).1
    · exact o_ne g e
  · exact absurd rfl h

theorem hidden_of {s : StreamId n} (h : ∀ i, s.heldBy i = true → corrupt i = false) : hidden corrupt s = true := by
  simp only [hidden, List.all_eq_true]
  intro i _
  cases x : s.heldBy i
  · simp
  · simp [h i x]

theorem hidden_pair {j i : Fin n} (a : corrupt j = false) (b : corrupt i = false) (l : Fin n) (h : j = l ∨ i = l) : corrupt l = false := by
  rcases h with rfl | rfl <;> assumption

theorem own_mem (j : Fin n) : .own j ∈ G.ids := by
  simp only [Committee.ids, List.mem_append, List.mem_flatMap]
  exact .inl ⟨j, List.mem_finRange j, List.mem_cons_self ..⟩

theorem pair_mem {j i : Fin n} (h : j ≠ i) : .share j i ∈ G.ids ∧ .pad j i ∈ G.ids := by
  simp only [Committee.ids, List.mem_append, List.mem_flatMap]
  have e : ¬ i = j := fun e => h e.symm
  constructor <;>
    exact .inl ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp [e]⟩)⟩

theorem group_mem (g : A.Good corrupt inputs) (s : G.seeded = true) : .group A.Hv ∈ G.ids := by
  simp only [Committee.ids, List.mem_append, s, ite_true]
  refine .inr (List.mem_map_of_mem ?_)
  simp only [Committee.quorums, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨⟨A.Hv.toNat, A.Hv.isLt, by simp⟩, by rw [g.Hv, g.size]⟩

theorem court_self (l : G.scheme.Laws) (j : Fin n) : G.scheme.court j j = true := by
  have := l.minority
  simp only [Scheme.court, decide_eq_true_eq]
  rw [Nat.add_sub_cancel_left, Nat.mod_self]; omega

theorem support (g : A.Good corrupt inputs) {s t k p} (h : A.delta s t k p ≠ 0) : hidden corrupt s = true ∧ s ∈ G.ids := by
  cases s with
  | own j =>
    simp only [Step.delta] at h
    split at h
    · obtain ⟨i, e⟩ := sum_ne h
      exact ⟨hidden_of fun l x => by rw [← of_decide_eq_true x]; exact g.honest _ (alpha_ne g e).1, own_mem j⟩
    · exact absurd rfl h
  | share j i =>
    simp only [Step.delta] at h
    split at h
    · rename_i c
      obtain ⟨a, b⟩ := one_ne g h
      have ne : j ≠ i := by rintro rfl; have := c.2; rw [court_self g.laws] at this; cases this
      exact ⟨hidden_of fun l x => hidden_pair (beta_ne g b) (g.honest _ a) l (of_decide_eq_true x), (pair_mem ne).1⟩
    · exact absurd rfl h
  | pad j i =>
    simp only [Step.delta] at h
    split at h
    · rename_i c
      have fin (a : A.H j = true) (b : A.H i = true) : hidden corrupt (.pad j i) = true ∧ .pad j i ∈ G.ids :=
        ⟨hidden_of fun l x => hidden_pair (g.honest _ a) (g.honest _ b) l (of_decide_eq_true x), (pair_mem c.2).2⟩
      split at h
      · obtain ⟨a, b, _⟩ := spread_ne g (fun _ x => seededZero_ne g x) h
        exact fin a b
      · split at h
        · obtain ⟨a, b, _⟩ := spread_ne g (fun _ x => z_ne g x) h
          exact fin a b
        · exact fin (alpha_ne g h).1 (alpha_ne g h).2
    · exact absurd rfl h
  | group Q =>
    simp only [Step.delta] at h
    split at h
    · rename_i c
      obtain ⟨c1, rfl, c3, c4⟩ := c
      exact ⟨hidden_of fun l x => g.honest l (by rw [← g.Hv]; exact x), group_mem g c1⟩
    · exact absurd rfl h

end Faest.Shamir.Off
