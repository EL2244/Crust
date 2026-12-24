import HelpedWhiteout.Proof.MaskStep
/-! # From the veiled game to the summed game, by the box of sums -/
noncomputable section
namespace HelpedWhiteout.Mask
open Common Common.Hop Classical Finset Function Sessions
variable {G : Setting} {w : ℕ}

theorem box_eq (b : Bool) : Sums.game G.N (Share G) Place (Request G × Bytes) b =
    Hop.box (fun _ => unif (Share G)) ⟨fun _ => none, [], [], 0⟩ (boxHost b) fun _ => True := rfl
/-- Each of the two games is the box around the layer. -/
theorem coded_eq (few : #G.C < G.T) (b : Bool) (B : Sessions.Caller G w) :
    (gameOf dealt (coded b) .empty unlost).chance B =
      (Sums.game G.N (Share G) Place (Request G × Bytes) b).chance ((layer G w).run B) := by
  rw [box_eq, Hop.box, comp_on]
  refine on_eq spot back spot_injective back_law
    (fun s t => s.1 = t.1.1 ∧ s.2.1 = t.1.2.1 ∧ s.2.1.Inv ∧ Tied s.2.1 t.2 ∧ Near b t.2 s.2.2 t.1.2.2)
    (fun g => ?_) (fun g x s t r => ?_) (fun g f s t r => ?_) B
  · refine (Both.same dealt).bind ?_
    rintro x _ rfl
    exact .pure ⟨rfl, rfl, rfl, .empty, ⟨nofun, by simp [Log.empty], nofun⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨u, L, K'⟩ := s
    obtain ⟨⟨_, _, K⟩, t⟩ := t
    obtain ⟨⟨⟩, ⟨⟩, inv, tie, n⟩ := r
    show Both (fixed _ (_ <$> _)) (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun r => (r.1, u, r.2)) <$> Sessions.step (masked u.1 u.2) x (L, K)).serve (Hop.under Pt.Ans (boxHost b)) t)) _
    rw [fixed_map, fixed_map, fixed_serve]
    have := Both.knows (link_step (g := g) u.1 u.2 few inv tie n x) (leaves_fixed _ (step_inv (coded b u.1 u.2) x (L, K') inv))
    refine Both.map ?_
    show Both _ (lawWith (below g b) (_ <$> _) t) _
    rw [lawWith_map]
    exact Both.mapR (this.mono fun x y c => ⟨c.1.1, rfl, c.1.2.1, c.2, c.1.2.2⟩)
  · obtain ⟨u, L, K'⟩ := s
    obtain ⟨⟨_, _, K⟩, t⟩ := t
    obtain ⟨⟨⟩, ⟨⟩, -, -, n⟩ := r
    have nd : NoDraw (verified (onH (G := G)) (.of u.1.a u.1.t) f) := noDraw_verified (fun _ => noDraw_call _) _ _
    refine Eq.trans ?_ ((fixed_bind ..).trans (congrArg (PMF.bind · _) (fixed_serve ..))).symm
    show fixed _ (_ <$> verified onH _ f) = (lawWith (below g b) (second _) t).bind _
    rw [below_second, fixed_map, fixed_map, fixed_eval _ nd, fixed_eval _ nd, eval_verified, eval_verified, PMF.pure_map, PMF.pure_map,
      PMF.pure_map, PMF.pure_bind]
    refine congrArg PMF.pure (Eq.trans (decide_eq_decide.2 ?_)
      ((congrArg _ (@decide_eq_true _ (propDecidable _) trivial)).trans (Bool.and_true _)).symm)
    exact and_congr Iff.rfl (not_congr (iff_of_eq n.lost))
end HelpedWhiteout.Mask
namespace HelpedWhiteout.Sessions.Plan
theorem masks_of (h : OnlySums) : Masks := fun G few w B =>
  ((Mask.coded_eq few true B).trans ((h ..).trans (Mask.coded_eq few false B).symm)).le
end HelpedWhiteout.Sessions.Plan
