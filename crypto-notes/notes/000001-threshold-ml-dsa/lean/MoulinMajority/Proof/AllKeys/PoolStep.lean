import MoulinMajority.Proof.Simulation.All
noncomputable section
namespace MoulinMajority.AllKeys.Totals
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem link_step (hG : G.Ok) (x : Move G) (z z') (F : x.Reply × World G × State G × Bool → ℝ≥0∞)
    (F' : x.Reply × World G × State G × List Box.KeyState → ℝ≥0∞) (link : UpLinked g z z') (live : ¬ Void z)
    (dead : ∀ r y, Void y → F (r, y) = 0) (rel : ∀ r y y', UpLinked g y y' → F (r, y) ≤ F' (r, y')) :
    avg (step Task.plan (midMode g) x z) F ≤ avg (step Task.plan (simMode g) x z') F' := by
  have fronts := fronts_holds; have firsts := firsts_holds; have enters := enters_holds; have kept := kept_holds
  have quiet := says_of enters; have stores := stores_of enters
  have make := firstMake; have batch := firstBatch; have hand := firstHand
  obtain ⟨w, s, b⟩ := z
  obtain ⟨w', s', l⟩ := z'
  obtain ⟨ds, p, γ, e0, W, J, e1, e2⟩ := link
  dsimp only at W J e0 e1 e2
  subst e0 e1 e2
  obtain ⟨k1, k2, k3, k4⟩ := (kept G g hG).2 w s ds W
  have enter {w₁ : World G} {ds p γ l a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (J : Joined g w₁ s ds p γ l) :
      avg (((laterOn G g midWide).enter (w₁.entryAt I a κ) (s, false)).map fun r => (f r.1, w₁, r.2)) F ≤
      avg (((onSign G g).enter (World.entryAt { w₁ with committed := p } I a κ) (s.less γ l, l)).map
        fun r => (f r.1, { w₁ with committed := p }, r.2)) F' := by
    rw [Up.mean_map, Up.mean_map]
    refine (Up.mean_map ..).trans_le ((enter_link quiet stores befores hG J enters R _ _ fun r s γ l m J => ?_).trans_eq
      (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p, γ, rfl, ((kept G g hG).2 w₁ _ ds R.well).2.2.1 a κ I _ R _ m, J, rfl, rfl⟩
  refine (congrArg (avg · F) ((parts G).1 _ (midMode g) x w (s, false) link_mid_plain)).trans_le (le_of_le_of_eq ?_
    (congrArg (avg · F') ((parts G).1 _ (simMode g) x { w with committed := p } (s.less γ l, l) sim_plain)).symm)
  rw [show (fun t j => (onSign G g).takes t j (s.less γ l, l)) = s.takes from less_takes, (parts G).2 w _ x p]
  refine (Up.mean_bind ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((Up.mean_bind ..).trans (Up.mean_map ..)).symm)
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  cases y with
  | said r w₁ =>
    exact (Up.mean_pure' ..).trans_le ((rel _ _ _ ⟨ds, p, γ, rfl, k1 w₁ fr.1 fr.2.1, J.goes fr.2.1, rfl, rfl⟩).trans_eq
      (Up.mean_pure' ..).symm)
  | late y f =>
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
    refine (Up.mean_map ..).trans_le ((answer_link quiet stores befores hG W J truth y _ _ fun r s γ l m J => ?_).trans_eq
      (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p, γ, rfl, k4 y _ _ m, J, rfl, rfl⟩
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I J.rids
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, ps.grows.passed]
    refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (Up.mean_bind ..).symm)
    split_ifs at R ⊢ with c
    · refine (Up.mean_pure' ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure' ..).symm)
      exact enter f R (J.goes ps.grows)
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
      by_cases sd : w₁.Sound Task.plan a.transcript
      · have first : FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 h5 => by
          rcases ht : a'.transcript.task with _ | _ | _
          exacts [make firsts G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            batch firsts G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            hand firsts G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht])]
        refine (Up.mean_congr _ fun r hr => ?_).trans_le ((first w w₁ s ds p γ l a κ I W J (fun h => live (.inr h)) ps
          (Option.not_isSome_iff_eq_none.1 c) sd rfl (R sd) (fun v => avg (((laterOn G g midWide).enter ((w₁.with I v).entryAt I a κ)
            (s, false)).map fun r => (f r.1, w₁.with I v, r.2)) F) _ fun v v' l' dr => ?_).trans_eq (Up.mean_map ..).symm)
        · obtain ⟨v, z⟩ := r
          obtain rfl : z = (s, false) := (mid_first_state w₁ a κ _ _ hr).trans (if_pos sd)
          rfl
        · obtain ⟨γ', J', e⟩ := joined_first hG W J ps.grows ps.run.2.2 dr
          obtain ⟨⟨aim, π, u, rfl⟩, -⟩ := dr
          have := enter f (R sd aim π u) J'
          rw [e] at this; exact this
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        obtain rfl : z = (s, true) := (mid_first_state w₁ a κ _ _ hr).trans (if_neg sd)
        exact (Up.mean_map ..).trans_le (Up.mean_le _ fun y hy => (dead _ _ (void_enter (.inl rfl) y hy)).le)
end MoulinMajority.AllKeys.Totals
