import MoulinHelped.Proof.Fast.GapTop
open Common.Hop MoulinMajority MoulinHelped.Brief
noncomputable section
namespace MoulinHelped.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open MoulinHelped.Brief (Caller Box boxL boxR)
open scoped ENNReal
variable {G : Setup} {g : Oracles}

/-- One move of Moves. -/
theorem moves_step (parts : Parts) (fronts : Fronts) (firsts : Firsts) (kept : Kept') (calm : Calm) (entering : Entering)
    (sending : Sending) (firstly : Firstly) (hG : G.Ok) : ∀ (x : Move G) (y y' : St G × Brief.Box G) (F F' : x.Reply × St G × Brief.Box G → ℝ≥0∞),
    Linked g y y' → ¬ Dead y → (∀ r y, Dead y → F (r, y) = 0) → (∀ r y y', Linked g y y' → F (r, y) ≤ F' (r, y')) →
    avg (kernel g false World.ideal boxL x y) F ≤ avg (kernel g true (Aim.unguarded World.ideal) boxR x y') F' := by
  rintro x ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ F F' ⟨ds, p, γ, rfl, W, J, rfl⟩ live dead rel
  dsimp only at W J
  obtain ⟨k1, k2, k3, k4⟩ := (kept G g hG).2 w s ds W
  have enter {w₁ : World G} {ds p γ e e' a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (J : Tied g w₁ s ds p γ e e') :
      avg (entersAt g mute a κ I f (w₁, s, false)) (fun r => F (r.1, r.2, e)) ≤
        avg (entersAt g mute a κ I f ({ w₁ with committed := p }, less s γ, false)) fun r => F' (r.1, r.2, e') := by
    rw [entersAt, entersAt, Up.mean_map, Up.mean_map]
    exact entering G g w₁ s ds p γ e e' a κ I _ _ hG R J fun r s' γ' m J' =>
      rel _ _ _ ⟨ds, p, γ', rfl, ((kept G g hG).2 w₁ _ ds R.well).2.2.1 a κ I _ _ R _ m, J', rfl⟩
  rw [kernel_eq, kernel_eq, show (less s γ).takes = s.takes from rfl, (parts G).2 w _ x p, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun y hy => ?_
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  rw [restOn, restOn, Up.mean_map, Up.mean_map]
  cases y with
  | said r w₁ =>
    refine (ret_mean ..).trans_le (ge_of_eq_of_ge (ret_mean ..) ?_)
    exact rel r _ _ ⟨ds, p, γ, rfl, k1 w₁ fr.1 fr.2.1, J.passed fr.2.1.passed, rfl⟩
  | late y f =>
    simp only [MoveOutcome.put, rest, Bool.false_eq_true, if_false]
    rw [lawWith_map, lawWith_map, Up.mean_map, Up.mean_map]
    have rel' (r : y.Reply) (s' γ' e e') (W' : Well w g s' ds) (J' : Tied g w s' ds p γ' e e') :
      F (f r, (w, s', false), e) ≤ F' (f r, ({ w with committed := p }, less s' γ', false), e') := rel _ _ _ ⟨ds, p, γ', rfl, W', J', rfl⟩
    have c := calm G g w s ds p γ b b' y hG W J
    have well (ρ) := k4 y (fun _ => drawWideMask) _ (fits_fixedPad g ρ)
    have send := fun F => sending G g w s ds p γ b b' y F hG W J
    have quiet (e : flightOf g s y = none) : avg ((fixed g (State.answer mute y s)).map (·, b)) (fun r => F (f r.1.1, (w, r.1.2, false), r.2)) ≤
        avg ((fixed g (State.answer mute y (less s γ))).map (·, b')) fun r => F' (f r.1.1, ({ w with committed := p }, r.1.2, false), r.2) := by
      obtain ⟨-, r, s', γ', e1, e2, J'⟩ := c e
      rw [e1, e2, Up.mean_map, Up.mean_map, Up.mean_pure, Up.mean_pure]
      exact rel' _ _ _ _ _ (well none _ (e1 ▸ (PMF.mem_support_pure_iff ..).2 rfl)) J'
    cases y with
    | fastSign n ts msg v =>
      exact lands_le (fun ρ => brief_lands g _ _ s .. ▸ well ρ) (by rw [← brief_lands, ← brief_lands]; exact c) send rel'
    | fastNext n r v =>
      exact lands_le (fun ρ => onward_lands g _ _ s .. ▸ well ρ) (by rw [← onward_lands, ← onward_lands]; exact c) send rel'
    | _ => exact quiet rfl
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have sane := ps.sane
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_rids I J.rids
    have len : p.length = w₁.committed.length := by simpa [ps.grows.passed] using congrArg List.length J.rids
    simp only [MoveOutcome.put, rest, ps.run.2.2, Option.elim, look, ps.grows.passed, firstLaw_eq, enters_eq, Bool.false_eq_true, false_or,
      show World.Sound Task.plan { w₁ with committed := p } a.transcript = w₁.Sound Task.plan a.transcript from rfl]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at R
      rw [if_pos c, if_pos c, lawWith_sample, lawWith_sample, Up.mean_map, Up.mean_map]
      exact enter f R (J.passed ps.grows.passed)
    rw [if_neg c] at R sane
    rw [if_neg c, if_neg c]
    by_cases sd : w₁.Sound Task.plan a.transcript
    swap
    · rw [if_pos sd, lawWith_sample, Up.mean_map]
      exact le_of_eq_of_le ((Up.mean_congr _ fun r hr => dead _ _ (.inl (passes_lost (.inr sd) r hr))).trans (Up.mean_const ..)) zero_le
    have owes : w₁.Owes ds := by rw [World.Owes, ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    obtain ⟨-, -, index, -⟩ := firsts G w₁ ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    have ready (aim π) : Ready (w₁.with I (w₁.added a κ aim π)) g s (ds ++ [w₁.due a κ s]) a κ I := by
      have := R sd aim π 0
      rwa [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
        add_zero] at this
    have side (h : Brief.Host G) (aim : Aim G) (w₂ : World G) (n) (s₂ : State G) (b₂) (Φ : (x.Reply × St G) × Brief.Box G → ℝ≥0∞)
        (sd : w₂.Sound Task.plan a.transcript) (ix : ∃ n ∈ w₂.index a.transcript, n < G.maxRuns) :
        avg (lawWith h (.ask (.inl n) fun _ => sample ((firstAt aim w₂ a κ I (s₂, false)).bind (entersAt g mute a κ I f)) : Brief.Caller G _) b₂) Φ =
          avg (h (.inl n) b₂) fun e => avg (aim w₂ a κ) fun o => avg (unif (Table G)) fun π =>
            avg (entersAt g mute a κ I f (w₂.with I (w₂.added a κ o π), s₂, false)) fun r => Φ (r, e.2) := by
      refine (Up.mean_bind ..).trans (congrArg _ (funext fun e => ?_))
      rw [lawWith_sample, Up.mean_map, Up.mean_bind, firstAt, if_pos sd, Up.mean_map, adds_eq _ ix]
    rw [if_neg (not_not.2 sd), if_neg (not_not.2 sd), ← ps.grows.passed, len, side _ _ _ _ _ _ _ sd index, side _ _ { w₁ with committed := p } _ _ _ _ sd index]
    refine firstly G g w w₁ s ds p γ b b' a κ I hG W J (fun t => live (.inr t)) ps (Option.not_isSome_iff_eq_none.1 c) sd ready
      (fun v e => avg (entersAt g mute a κ I f (w₁.with I v, s, false)) fun r => F (r.1, r.2, e))
      (fun v e => avg (entersAt g mute a κ I f (World.with { w₁ with committed := p } I v, less s γ, false)) fun r => F' (r.1, r.2, e))
      fun aim π v' e e' γ' J' same => ?_
    rw [← same]
    exact enter f (ready aim π) J'
end MoulinHelped.Gap
