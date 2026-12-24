import RimeCapped.Levers.Proof.Any.Rejection.ToSimAct
/-! # The simulator follows the early game: calls of H, books, refinements and flags -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Follow
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject.Follow (merged afterRead merged_after mean_ro)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {p : PMF (Option Out)}

theorem follows_hash (y : Bytes) : Follows A g key κ p (.hash y : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K _ L L' _ H
  rw [mean_host]
  simp only [plan, earlyAct, Sim.answer, mean_map, bind_map_left, worthAt]
  rw [mean_ro, worth_read, L.table]
  refine mean_mono _ fun o ho => H _ _ τ rs W _ ⟨(merged_after ho).symm, fun z hz => ?_, fun z hz hz' => ?_⟩ L'
  · unfold afterRead
    rcases hw : W y with _ | o'
    · by_cases e : z = y
      · subst e
        have : merged W T z = preload g z := by simp [merged, hw, L.seeds z hz]
        rw [this, preload, if_pos hz] at ho
        simp only [simOf, hw, Option.elim_none]
        rw [preload, if_pos hz, ← (PMF.mem_support_pure_iff ..).1 ho]; exact update_self ..
      · simp only [simOf, hw, Option.elim_none]; exact (update_of_ne e ..).trans (L.seeds z hz)
    · simp only [simOf, hw, Option.elim_some]; exact L.seeds z hz
  · have hz : z ≠ y ∧ z ∉ t.met := by simpa [Shared.hashed] using hz
    refine ⟨?_, (L.fresh z hz.2 hz').2⟩
    unfold afterRead
    simp only [simOf]
    rcases W y with _ | o'
    · exact (update_of_ne hz.1 ..).trans (L.fresh z hz.2 hz').1
    · exact (L.fresh z hz.2 hz').1
theorem follows_deal (rest : Vec 6 Fq) : Follows A g key κ p (.deal rest : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K _ L L' _ H
  rw [mean_host]
  simp only [plan, Sim.answer, pure_bind, simOf, Option.isSome_map]
  split_ifs <;> simp only [earlyAct, mean_pure] <;> exact H _ _ τ rs W T ⟨L.1, L.2, L.3⟩ L'
theorem follows_books (i) : Follows A g key κ p (.books i : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K _ L L' _ H
  rw [mean_host]
  simp only [plan, earlyAct, Sim.answer, mean_pure, bind_map_left, worthAt]
  rw [worth_box]
  exact (H _ _ τ rs W T L L').trans (Eq.ge (mean_pure' ..))
theorem follows_slot (i) : Follows A g key κ p (.slot i : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K _ L L' _ H
  rw [mean_host]
  simp only [plan, earlyAct, Sim.answer, mean_pure, bind_map_left, worthAt]
  rw [worth_box]
  refine (H _ _ τ rs W T (by exact ⟨L.1, L.2, L.3⟩) (by exact L')).trans (le_of_eq ?_)
  simp only [Box.answer, mean_pure', deskOf]
  split_ifs <;> rfl
theorem follows_close (i ℓ) : Follows A g key κ p (.close i ℓ : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K _ L L' _ H
  rw [mean_host]
  simp only [plan, earlyAct, Sim.answer, mean_pure, bind_map_left, worthAt]
  rw [worth_box]
  refine (H _ _ τ rs W T (by exact ⟨L.1, L.2, L.3⟩) (by exact L')).trans (le_of_eq ?_)
  simp only [Box.answer, mean_pure', deskOf]
  split_ifs with c
  · rfl
  · have : update t.books i ((t.books i).closed {ℓ}) = t.books := by
      rw [update_eq_self_iff]; simp [Books.closed, sdiff_singleton_eq_erase, erase_eq_of_notMem c]
    rw [this]; rfl

theorem late_refine {d : Desk G} {n : Name G} {u : Box.Entry G} (hu : d.entries n = some u) (h : u.refined = none)
    (plan : ∀ m, ∀ x ∈ d.armed m, x.plan = none) (I : G.ρ.Places) :
    lateBox A key (.refine n I) (d.on _ ()) = (idealFiner u.k I).map fun r => (r, (d.refined n u I r).on _ ()) := by
  have e : ((u.lead.bind d.armed).bind (·.plan)) = none := by
    rcases hl : u.lead.bind d.armed with _ | x
    · rfl
    · obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.1 hl; exact plan m x hm
  have no {β γ : Type} (a : Option β) (p : γ) (f : β → γ) : (a.filter fun _ => false).elim p f = p := by cases a <;> rfl
  have f : (d.entries n).filter (·.refined = none) = some u := by simp [hu, h]
  simp only [Box.answer, f, Option.elim_some, Bool.false_eq_true, false_and, decide_false, no, pure_bind, e, Option.filter_none, Option.elim_none]
  rfl
theorem armedOf_plan {s : Log G} {τ rs} (m : Name G) : ∀ x ∈ armedOf A key s τ rs m, x.plan = none := fun x hx => by
  obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
theorem follows_refine (n how) : Follows A g key κ p (.refine n how : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K w L L' _ H
  have stay := H false ((t, a), b) τ rs W T L L'
  rw [mean_host]
  simp only [plan, Sim.answer]
  rw [show (simOf A key (t, a) τ W).log = recast t.log a τ from rfl, recast_filter _ _ _ _ (· = .drawn)]
  rcases hu : (t.log.attempts n).filter _ with _ | u
  · simpa only [Option.elim_none, Option.map_none, earlyAct, mean_pure, pure_bind] using stay
  obtain ⟨hu, st⟩ := Option.filter_eq_some_iff.1 hu
  replace st : u.stage = .drawn := of_decide_eq_true st
  have un := w.unkept n u hu (by simp [st])
  have ut := w.untried n u hu st
  simp only [Option.elim_some, Option.map_some, recast_choose]
  rcases t.log.choose u how with _ | _ | ⟨e, I⟩
  · simpa only [Option.elim_none, earlyAct, mean_pure, pure_bind] using stay
  · simp only [Option.elim_none, Option.elim_some, earlyAct, mean_pure, pure_bind]
    refine (H _ ((t.dropped n u, a), b) τ rs W T ⟨L.1, L.2, L.3⟩
      (L'.put' hu (by simp [st]) (by simp) rfl (fun _ _ => rfl) (by simp) (by simp) (by simp [st]))).trans_eq ?_
    unfold worthAt
    congr 2
    · simp only [simOf, Shared.dropped, ← recast_put']; rfl
    · simp only [deskOf, Shared.dropped]
      rw [entries_same hu (by simp [entry, st, un])]; rfl
  · simp only [Option.elim_some, earlyAct, mean_map, bind_assoc, bind_map_left, pure_bind, worthAt]
    rw [worth_box, late_refine (u := entry τ (a n) u) (by simp [deskOf, hu]) (by simp [entry, un, ut]) (fun m => armedOf_plan m), mean_map]
    refine mean_mono _ fun r _ => (H _ ((t.refined κ n u e I r.isSome, update a n ((a n).1, r.getD 0)), b) τ rs W T ⟨L.1, L.2, L.3⟩
      (L'.put' hu (by simp [st]) ?_ rfl (fun _ h => update_of_ne h ..) ?_ ?_ (by simp [st]))).trans_eq ?_
    · cases r <;> simp
    · cases r <;> simp
    · cases r <;> simp
    unfold worthAt
    congr 2
    · simp only [simOf, Shared.refined, ← recast_put]; cases r <;> rfl
    · simp only [deskOf, Shared.refined, Desk.refined]
      rw [entries_put (a := a) fun _ h => update_of_ne h ..]
      cases r <;> simp [entry, st] <;> rfl
end RimeCapped.Levers.Any.Teams.Follow
