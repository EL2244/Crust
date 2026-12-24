import MoulinHelped.Proof.Findings.Plan
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
variable {G : Setup}

theorem ended_parts {t : Task G} {h : RoundLog G} {w : Party G → Response G} (hw : ¬ (h.ended t w).Nonempty) :
    ¬ (sortMessages t w shownWord).Nonempty ∧
    (t.sortedParties.filter fun i => i ∈ G.corrupt ∧ ((∃ j, t.SharesKeys i j ∧ (h.shownOwn t w i).streams j ≠ h.streams i j) ∨
      i ∈ t.rounders ∧ ∃ c < t.candidates, (h.shownOwn t w i).dither c ≠ h.dither i c)) = [] ∧
    ((t.sortedParties.product t.sortedParties).filterMap fun (x : Party G × Party G) =>
      if x.1 < x.2 ∧ t.SharesKeys x.1 x.2 ∧ (h.shownOwn t w x.1).streams x.2 ≠ ((h.shownOwn t w x.2).streams x.1).swap
      then some ({x.1, x.2} : Finset (Party G)) else none) = [] := by
  have hy : ¬ (sortMessages t w shownWord).Nonempty := fun e => hw (by unfold RoundLog.ended; simp only [e, if_true])
  refine ⟨hy, ?_⟩
  unfold RoundLog.ended at hw
  simp only [hy, if_false] at hw
  split_ifs at hw with hnp
  · exact absurd (by unfold Finding.Nonempty; exact hnp.elim Or.inl (fun p => Or.inr (Or.inl p))) hw
  · push Not at hnp
    exact hnp

theorem mem_list {t : Task G} {i : Party G} : i ∈ t.sortedParties ↔ i ∈ t.parties := by simp [Task.sortedParties]

theorem all_shown {t : Task G} {w : Party G → Response G} (hy : ¬ (sortMessages t w shownWord).Nonempty) :
    ∀ i ∈ t.parties, ∃ k d, w i = .disclosed k d := by
  intro i hi
  have hil : i ∈ t.sortedParties := mem_list.2 hi
  simp only [Finding.Nonempty, sortMessages, ne_eq, not_or, not_not, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff] at hy
  obtain ⟨hn, hp, hs, -⟩ := hy
  cases hwi : w i with
  | disclosed k d => exact ⟨k, d, rfl⟩
  | quiet => exact absurd (hs i hil) (by simp [hwi])
  | sent b => exact absurd (hn i hil) (by simp [hwi, shownWord])
  | complaint j =>
    by_cases hj : j ∈ t.parties.erase i
    · exact absurd (hp i hil) (by simp [hwi, hj])
    · exact absurd (hn i hil) (by simp only [Finset.mem_erase] at hj; simpa [hwi, shownWord] using fun a b => hj ⟨a, b⟩)

def differs (t : Task G) (h : RoundLog G) (w : Party G → Response G) (i : Party G) : ℕ :=
  (List.zipWith (fun s y => s.body (h.shownOwn t w i) ≠ y.1 i) (replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast)))
    h.rounds).tail.findIdx id

theorem ended_last {t : Task G} {h : RoundLog G} {w : Party G → Response G} (hw : ¬ (h.ended t w).Nonempty) :
    t.sortedParties.filter (fun i => differs t h w i + 1 < h.rounds.length ∧ ∀ j ∈ t.parties, differs t h w i ≤ differs t h w j) = [] := by
  have hy : ¬ (sortMessages t w shownWord).Nonempty := fun e => hw (by unfold RoundLog.ended; simp only [e, if_true])
  unfold RoundLog.ended at hw
  simp only [hy, if_false] at hw
  split_ifs at hw with hnp
  · exact absurd (by unfold Finding.Nonempty; exact hnp.elim Or.inl (fun p => Or.inr (Or.inl p))) hw
  · simp only [Finding.Nonempty, ne_eq, not_or, not_not] at hw
    exact hw.1

theorem mem_old_of_rounder {t : Task G} {i : Party G} (hi : i ∈ t.rounders) : i ∈ t.parties := by
  unfold Task.rounders at hi
  exact t.holders_subset ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi)))

theorem all_late {t : Task G} {h : RoundLog G} {w : Party G → Response G} (hw : ¬ (h.ended t w).Nonempty) :
    ∀ i ∈ t.parties, h.rounds.length ≤ differs t h w i + 1 := by
  intro i hi
  obtain ⟨m, hm, hmin⟩ := t.parties.exists_min_image (differs t h w) ⟨i, hi⟩
  have hl := ended_last hw
  rw [List.filter_eq_nil_iff] at hl
  have := hl m (mem_list.2 hm)
  have hm' : h.rounds.length ≤ differs t h w m + 1 := by
    by_contra hc
    exact this (by simp only [decide_eq_true_eq]; exact ⟨by omega, hmin⟩)
  exact hm'.trans (by have := hmin i hi; omega)

theorem flatMap_decide (l : List Prop) : l.flatMap (fun a => [decide a]) = l.map fun a => decide a := by
  induction l <;> simp [*]

theorem bind_decide (l : List Prop) : (do let a ← l; pure (decide a) : List Bool) = l.map fun a => decide a := by
  simpa using flatMap_decide l

theorem replay_of {R : List (Outgoing G (PartyState G))} {F : List ((Party G → Message G) × View G)} {o : PartyState G} {i : Party G}
    (hd : F.length ≤ (List.zipWith (fun s y => s.body o ≠ y.1 i) R F).tail.findIdx id + 1) :
    ∀ n, 1 ≤ n → n < F.length → ∃ s, R[n]? = some s ∧ ∃ y ∈ F[n]?, s.body o = y.1 i := by
  intro n h1 h2
  rw [bind_decide] at hd
  set Z := List.zipWith (fun s y => s.body o ≠ y.1 i) R F with hZ
  have hlen : (Z.tail.map fun a => decide a).findIdx id ≤ Z.length - 1 := by
    simpa using List.findIdx_le_length (p := id) (xs := Z.tail.map fun a => decide a)
  have hZl : Z.length = min R.length F.length := by simp [hZ]
  have hR : n < R.length := by omega
  have hlt : n - 1 < (Z.tail.map fun a => decide a).findIdx id := by omega
  have hf := List.not_of_lt_findIdx hlt
  refine ⟨R[n], by simp [hR], F[n], by simp [h2], ?_⟩
  simp only [List.getElem_map, List.getElem_tail, id, decide_eq_false_iff_not, hZ, List.getElem_zipWith, not_not] at hf
  have e : n - 1 + 1 = n := by omega
  simpa only [e] using hf

theorem emptyClean : EmptyClean := by
  intro G t h w hw
  obtain ⟨hy, hn, hp⟩ := ended_parts hw
  have hl := all_late hw
  rw [List.filter_eq_nil_iff] at hn
  rw [List.filterMap_eq_nil_iff] at hp
  refine ⟨all_shown hy, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have hi' := Finset.mem_inter.1 hi
    by_contra hne
    exact hn i (mem_list.2 hi'.1) (by simp only [decide_eq_true_eq]; exact ⟨hi'.2, Or.inl ⟨j, hj, hne⟩⟩)
  · intro i hi c hc
    have hi' := Finset.mem_inter.1 hi
    by_contra hne
    exact hn i (mem_list.2 (mem_old_of_rounder hi'.1)) (by simp only [decide_eq_true_eq]; exact ⟨hi'.2, Or.inr ⟨hi'.1, c, hc, hne⟩⟩)
  · intro i hi j hj
    have hj' := hj.1
    have hjo : j ∈ t.parties := Finset.mem_of_mem_erase hj'
    have key : ∀ a b, a ∈ t.parties → b ∈ t.parties → a < b → t.SharesKeys a b →
        (h.shownOwn t w a).streams b = ((h.shownOwn t w b).streams a).swap := by
      intro a b ha hb hab hs
      have := hp (a, b) (List.mem_product.2 ⟨mem_list.2 ha, mem_list.2 hb⟩)
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_and, not_not] at this
      exact this hab hs
    rcases lt_trichotomy i j with hij | hij | hij
    · exact key i j hi hjo hij hj
    · exact absurd hij (Finset.ne_of_mem_erase hj').symm
    · have hji : t.SharesKeys j i := ⟨Finset.mem_erase.2 ⟨ne_of_gt hij, hi⟩, hj.2.elim (fun e => .inr (.inl e)) fun e => e.elim .inl fun e => .inr (.inr e)⟩
      rw [key j i hjo hi hij hji, Prod.swap_swap]
  · intro i hi n h1 h2
    exact replay_of (hl i hi) n h1 h2

theorem endsSplit : EndsSplit := by
  intro G t h c
  unfold RoundLog.discloseAndReplay RoundLog.ended
  rw [map_eq_bind_pure_comp]
  congr 1
  funext y
  dsimp only [Function.comp_apply]
  rw [apply_ite pure, apply_ite pure]
  congr
  all_goals first
    | (funext x; simp only [decide_eq_decide]; exact Iff.rfl)
    | (funext x; exact if_congr Iff.rfl rfl rfl)

end MoulinHelped.Find
