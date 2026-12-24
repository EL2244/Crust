import Freshet.Dealing.Proof.RealToLazy
/-! # The real game to the lazy game, for each event that reads no holding -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-- The event does not read what honest parties hold from honest dealers. -/
def Blind (E : Ending G → Prop) : Prop := ∀ a pub F ok s H, E ⟨a, pub, F, ok, s⟩ → E ⟨a, pub, F, ok, s.reHold H⟩

theorem play_any (hG : G.Valid) {E : Ending G → Prop} (hE : Blind E) (a : Rho × Mat) (𝒜 : Adversary G) :
    Cp (fun r r' => E r.1 → E r'.1.1.toEnding ∨ r'.1.2) (lawWith orc (aheadPlay a 𝒜) fun _ => none)
      (lawWith orc (withBad (eagerPlayT a 𝒜)) fun _ => none) := by
  unfold withBad aheadPlay eagerPlayT
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [lawWith_seq, lawWith_seq]
  let W : Fin G.U → Party G → Rec G := fun _ _ => Classical.arbitrary _
  refine Cp.bind ((relE_empty a.2 W).shared_run (by simpa using Prog.Calls.each fun _ => calls_h G.Γ.keygen))
    fun k k' ⟨e1, e2⟩ => ?_
  rw [← e1, lawWith_seq, lawWith_seq]
  have h0 : Rel a.2 (State.empty, k.2) (LState.empty, k'.2) :=
    ⟨W, e2, ⟨fun _ _ _ => ⟨0, 0, 0, 0, 0, []⟩, by
      show State.empty = State.reHold State.empty _
      unfold State.reHold State.empty Process.reHold Process.empty; simp⟩,
      fun _ _ => ⟨False.elim, fun h => (h rfl).elim⟩, ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => nomatch h⟩,
      fun _ _ _ _ _ h => nomatch h⟩
  refine Cp.bind (serve_coupled hG dealStep (prepStep hG) stepsPrep (sparesStep hG) (actStep hG) stepsAct a _ _ h0)
    fun r r' ⟨hi, e⟩ => ?_
  rcases e with hb | ⟨e3, W', hW⟩
  · refine Coupled.of_forall _ fun y hy _ _ => Or.inr ?_
    obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact badR_of_bad (Bad.mono (t := (r'.1.2.1, r'.2)) (t' := (r'.1.2.1, x.2)) (Same.refl _) (grows_run _ _ x hx)
      (Grows.refl _) hb) hi w hw
  · rw [lawWith_seq, lawWith_seq, ← e3]
    refine Cp.bind (hW.tabs.shared_run (calls_passes a _ _)) fun x x' ⟨e4, _⟩ => ?_
    refine Cp.pure_left fun y hy w => Or.inl ?_
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨H, hH⟩ := hW.state
    dsimp only at hH ⊢
    rw [hH, ← e4]; exact hE _ _ _ _ _ H w

/-- **The real game to the lazy game.** -/
theorem real_le_lazy (hG : G.Valid) {E : Ending G → Prop} (hE : Blind E) (𝒜 : Adversary G) :
    chance 𝒜 E ≤ lazyChance 𝒜 E + lazyChanceTO 𝒜 badR := by
  have hL := sentLaw hG
  let pA : O G (Ending G) := sample (unif (Rho × Mat)) >>= fun a => aheadPlay a 𝒜
  let pE : O G (LEndingT G × Prop) := sample (unif (Rho × Mat)) >>= fun a => withBad (eagerPlayT a 𝒜)
  have c : Cp (fun r r' => E r.1 → E r'.1.1.toEnding ∨ r'.1.2) (lawWith orc pA fun _ => none)
      (lawWith orc pE fun _ => none) :=
    Cp.bind (Coupled.refl _) fun a a' e => by subst e; exact play_any hG hE a 𝒜
  have le := c (fun r => ind (E r.1)) (fun r => ind (E r.1.1.toEnding) + ind r.1.2) (fun _ => ind_le_one _)
    fun r r' e => (ind_mono e).trans (ind_or_le _ _)
  rw [one_mul, add_zero, mean_add, ← lazy_true pA E, ← lazy_true pE fun e => E e.1.toEnding,
    ← lazy_true pE fun e => e.2] at le
  have e1 : lazy Point.law (E <$> pA) (fun _ => none) = lazy Point.law (E <$> game 𝒜) (fun _ => none) :=
    lazy_eq_of_fixed _ fun g => by
      simp only [pA, game, Hop.fixed_map, Hop.fixed_bind, fixed_ahead]
  have e2 : lazy Point.law ((fun e => E e.1.toEnding) <$> pE) (fun _ => none) =
      lazy Point.law (E <$> lazyGame 𝒜) (fun _ => none) :=
    lazy_eq_of_fixed _ fun g => by
      simp only [pE, withBad, lazyGame, ← LazyViews.lPlayT_toEnding, Hop.fixed_map, Hop.fixed_bind, fixed_eager hL,
        PMF.map_bind, Hop.fixed_eval g (noDraw_badR _), PMF.pure_map]
      simp only [PMF.map_comp]; rfl
  have e3 : lazy Point.law ((fun e => e.2) <$> pE) (fun _ => none) =
      lazy Point.law ((do lPlayT (← sample (unif (Rho × Mat))) 𝒜) >>= badR) (fun _ => none) :=
    lazy_eq_of_fixed _ fun g => by
      simp only [pE, withBad, Hop.fixed_map, Hop.fixed_bind, fixed_eager hL, PMF.map_bind, PMF.map_comp, PMF.bind_bind]
      exact congrArg _ (funext fun a => congrArg _ (funext fun e => PMF.map_id _))
  rw [e1, e2, e3] at le
  exact toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) le
end Freshet.Dealing.RealLazy
