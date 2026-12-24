import MoulinUnaided.Proof.EngineWitness.TextLive
/-! # All programs give outputs on one value of the random cells -/
open Moulin.Engine MoulinUnaided.Engine.Witness
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names
open Moulin.Engine (Task Form Cell Heard Layout OnePolynomial)
open MoulinUnaided.Engine.Witness (truly Crew)
variable {G : Engine.Setup} {P : Placing}

theorem lives_minus {t : Engine.Task G} (ht : t.Ok) (hP : P.Ok (kindOf t)) (r) (D : Scene G) (g x) (hD : Start D) (e1 : D.t = t)
    (e2 : D.L = P.layout (kindOf t) r t.to) (hz : fresh D x = fun _ => -1) : ¬ Halts D g x := by
  let X : Crew G := ⟨fun j => ⟨x j, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ => (0, 0, 1, 0), g⟩
  have hv : X.val D = D.L.exact fun _ => -1 := congrArg _ hz
  have poly ρ := Calm.one_poly X hD (ρ := ρ)
  subst e1
  show (X.ran D).1 ≠ none
  have hg : D.t.to.isSome = true → X.g0 D = X.g := fun h => if_pos h
  let V₀ := P.view (kindOf D.t) r (X.shown D) (X.g0 D)
  let φ := minus.φ (kindOf D.t) ()
  have hq (s) (hs : s.Uses (kindOf D.t)) : V₀.sq s = 1 := by
    show X.shown D _ _ = 1
    rw [Crew.shown, if_pos (by rw [e2]; exact ⟨s, hs, rfl⟩), hv]
    exact (neg_mul_neg _ _).trans (one_mul _)
  have he (f) : onL (X.val D) (P.form (kindOf D.t) f) = φ f := by
    rw [hv, e2]; exact form_ev P hP _ f
  obtain ⟨sh, es, -⟩ := far_re (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀
  have all (x) (hx : (V₀.re sh).Shows x) : sh x = φ ((V₀.re sh).told x) := by
    have := upto_far (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀ fun x hx h => absurd (flight_le hx).1 (not_le.2 h)
    rw [es] at this
    exact this x hx (by
      have : x.round (kindOf D.t) ≤ (kindOf D.t).last := (flight_le hx).2
      show x.round (kindOf D.t) < _; omega)
  rw [Calm.ran_eq, program, e2, run_eq,
    if_pos (show V₀.Squares from fun s hs => by rw [hq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩)]
  refine steps_live (φ := φ) _ _ 4 V₀ _ le_rfl he (fun _ ρ hρ => ?_) (fun _ _ => ?_) fun _ _ => ?_ <;> rw [es]
  · have ky : (kindOf D.t).Deals := by
      unfold kindOf
      cases e : D.t.kind <;> simp [Task.to, e, Kind.Deals] at hρ ⊢
    have h0 := hg (by rw [Option.mem_def.1 hρ]; rfl)
    have := poly ρ hρ
    rw [e2, ← h0, ← funext (told_Y (V := V₀.re sh) (g := X.g0 D) ht r _ _ rfl rfl)] at this
    rw [← h0, funext fun l => (all (.Y l) ky).trans (he _).symm]
    exact this
  · have gd (c) (hc : c.Uses (kindOf D.t)) : sh (.good c) = 1 :=
      (all (.good c) hc).trans (good_one (V := V₀.re sh) (fun m hm => all _ hm) hq hc)
    refine ⟨fun c hc => .inr (gd c hc), fun hk => ?_⟩
    rw [View.goods, List.filter_eq_self.2 fun c _ => decide_eq_true (gd (.key c) hk)]
    simp
  · exact cubes_of (Z := minus) (V := V₀.re sh) (ω := ()) (fun m hm => all _ hm) all fun _ _ => neg_ne_zero.2 one_ne_zero
end Moulin.Proof.Wit
