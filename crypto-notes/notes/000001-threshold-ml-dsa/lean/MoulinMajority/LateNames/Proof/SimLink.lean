import MoulinMajority.LateNames.Proof.SimBase
/-! # From the middle game to the simulator, with late names -/
open Common.Hop
noncomputable section
namespace MoulinMajority.LateNames
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal

theorem link_move (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept')
    (quiet : Says) (stores : Stores) (befores : Befores) (make : FirstMake) (batch : FirstBatch) (hand : FirstHand)
    (G : Setup) (g : Oracles) (hG : G.Ok) : ∀ (x : Move G) (z : World G × State G × Bool) (z' : World G × State G × List Box.KeyState) F F',
      UpLinked g z z' → ¬ Void z → (∀ r z, Void z → F (r, z) = 0) → (∀ r z z', UpLinked g z z' → F (r, z) ≤ F' (r, z')) →
      avg (step Task.plan (midMode g) x z) F ≤ avg (step Task.plan (simMode g) x z') F' := by
  rintro x ⟨w, s, b⟩ ⟨w', s', l⟩ F F' ⟨ds, p, γ, e0, W, J, e1, e2⟩ live dead rel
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
theorem linksLate (G : Setup) (g : Oracles) (A : Prog (Move G) Move.Reply Win) (hG : G.Ok) :
    worthLate Task.plan (midMode g) (lined g) A (GameState.init.2, false) ≤ worthLate Task.plan (simMode g) (simPay g) A (GameState.init.2, []) := by
  refine val_le_live (h := stepLate Task.plan (midMode g)) (h' := stepLate Task.plan (simMode g)) (UpLinked g) Void (fun _ _ d => if_pos d) (fun x z d => void_stays parts x (z.1.late Task.plan x, z.2) d) (fun o z z' h => wins G g z z' o hG h)
    (fun x z z' F F' ⟨ds, p, γ, e0, W, J, e1, e2⟩ live dead rel => link_move parts fronts_holds firsts_holds enters_holds truth kept_holds
      (says_of enters_holds) (stores_of enters_holds) befores firstMake firstBatch firstHand G g hG x (z.1.late Task.plan x, z.2) (z'.1.late Task.plan x, z'.2) F F'
      ⟨ds, p, γ, e0, late_well hG W, J.goes (late_goes W.sane.toTidy fun _ _ => true), (congrArg (World.late Task.plan · x) e1).trans (late_put_committed p), e2⟩ live dead rel) A (.empty, GameState.init.2, false) (.empty, GameState.init.2, [])
    ⟨[], [], 0, rfl, (kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩, rfl, rfl⟩
end MoulinMajority.LateNames
