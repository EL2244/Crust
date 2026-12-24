import MoulinMajority.Sealed.Identify.Proof.MissPlan
/-! # Each session that passed its commit point has a later run -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof MoulinMajority.Live
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {s : State G} {wide : Bool → X Vals}

/-- The numbers of the sessions of the later runs. -/
def nums (s : State G) : List ℕ := s.runs.map (·.own.1)
theorem set_nums {l : List (OnlineRun G)} {c : ℕ} {a b : OnlineRun G} (h : l[c]? = some a) (e : b.own.1 = a.own.1) :
    (l.set c b).map (·.own.1) = l.map (·.own.1) := by
  rw [List.map_set, e]
  refine List.ext_getElem? fun n => ?_
  by_cases u : c = n
  · subst u
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, h]; rfl
  · rw [List.getElem?_set_ne u]
theorem ends_nums {c a p} (h : s.runs[c]? = some a) : nums (s.ends g c a p).2 = nums s := by
  unfold State.ends nums; dsimp only; split
  · simp only [State.sends, called_runs]; exact set_nums h rfl
  · simp only [called_runs]
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    cases s.runs[n]? with
    | none => rfl
    | some b => by_cases u : c = n <;> simp [u]
  · rw [called_runs]
theorem enter_nums (e : Entry G) : ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, nums r.2 = nums s ++ [e.runNo] := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  rw [hr, ends_nums (add_get ..)]
  simp only [nums, State.add, List.map_append]; rfl
theorem answer_nums (x : OnlineMove G) : ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, nums s ⊆ nums r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : nums s ⊆ nums s') : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, nums s ⊆ nums r.2 :=
    fun r hr => by rw [Up.fixed_pure, PMF.mem_support_pure_iff] at hr; rwa [hr]
  have goes {c a p} {s' : State G} (h : nums s ⊆ nums s') (ha : s'.runs[c]? = some a) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, nums s ⊆ nums r.2 := fun r hr => by
    rw [fixed_settle g _ _ _ ha, PMF.mem_support_pure_iff] at hr
    rwa [hr, ends_nums ha]
  cases x with
  | ora z => exact same (List.Subset.refl _)
  | look => exact same (List.Subset.refl _)
  | next c r p =>
    rw [answer_next]; split
    · exact same (List.Subset.refl _)
    rename_i a ha
    have put : nums s ⊆ nums (s.put c (a.took r)) := by rewrite [show nums (s.put c (a.took r)) = nums s from set_nums ha rfl]; exact List.Subset.refl _
    split
    exacts [same (List.Subset.refl _), same put, goes put (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same (List.Subset.refl _)
    rename_i a ha
    split
    · split_ifs
      · refine goes ?_ (waved_get ..)
        simp only [nums, State.waved, List.map_append]
        rw [set_nums (b := a.left _ ts) ha rfl]; exact List.subset_append_left ..
      · exact same (List.Subset.refl _)
    · exact same (List.Subset.refl _)
theorem present_iff {z : World G × State G × Bool} : Present z ↔ ∀ no < z.1.committed.length, no ∈ nums z.2.1 := by
  simp only [Present, nums, List.mem_map]
theorem present_steady (hG : G.Ok) : Steady (midMode (G := G) g) fun z => z.1.Sane Task.plan ∧ (z.2.2 = false → Present z) := by
  rintro x ⟨w, s, l⟩ ⟨hw, h⟩ r hr
  refine ⟨(keeps G _ hG (planned G hG)).2.1 x w _ hw ((keeps G _ hG (planned G hG)).2.2 _ _ x _ r hr), fun ur => ?_⟩
  obtain rfl : l = false := by
    cases l
    · rfl
    · exact absurd (mid_lost_stays x (w, s, true) rfl r hr) (by simp [ur])
  replace h := present_iff.1 (h rfl)
  refine present_iff.2 ?_
  have e := Live.step_parts g x w (s, false)
  erw [e] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have F := (fronts_holds G w s.takes x hG hw).2 y hy
  cases y with
  | said b w' => cases (PMF.mem_support_pure_iff ..).1 hr; exact fun no lt => h no (F.2.1.passed ▸ lt)
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact fun no lt => answer_nums y v hv (h no lt)
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim] at hr
    obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    obtain ⟨v', hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
    have en := enter_nums _ v' hv
    intro no lt
    show no ∈ nums v'.2
    rw [en]
    split_ifs at h1 with lk
    · cases (PMF.mem_support_pure_iff ..).1 h1
      exact List.mem_append_left _ (h no (pw ▸ lt))
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      have st := (first_mid hq).1
      have lt' : no < w'.committed.length + 1 := by simpa [World.with] using lt
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt' with u | rfl
      · exact List.mem_append_left _ (by rw [show q.2.1 = s from st]; exact h no (pw ▸ u))
      · refine List.mem_append_right _ (List.mem_singleton.2 ?_)
        have out : I ∉ w'.committed.map (·.1) := fun m => lk (by
          obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
          exact List.lookup_isSome_iff.2 ⟨y, my, by simp⟩)
        simp only [World.entryAt, World.with, List.map_append, List.map_cons, List.map_nil]
        rw [List.idxOf_append_of_notMem out, List.length_map]; simp
theorem presents : Presents := fun G _ _ hG h un =>
  ((present_steady hG).free h ⟨(keeps G _ hG (planned G hG)).1, fun _ _ lt => nomatch lt⟩).2 un
end MoulinMajority.Sealed.Identify.Miss
