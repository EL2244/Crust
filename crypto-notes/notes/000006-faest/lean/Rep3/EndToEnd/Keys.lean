import Rep3.EndToEnd.KeysLazy
import Rep3.EndToEnd.KeysLaw
import Potluck.Threshold.Assemble
/-! From the comparison with all keys fixed to the game with an ideal box. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
namespace Keys
variable {α : Type} (D : Scenario) (M : Simulation D.C) (strong : Bool) (A : Adversary D.C) (κ : KeyFn D.C)

theorem sizes (h : D.Standard) : D.C.P.lam = 128 ∧ D.C.P.nx ≤ D.C.P.lam := by
  obtain ⟨s, T, b, e, h⟩ := h
  rw [e]
  exact ⟨h, (by intro s; cases s <;> decide : ∀ s : ParamSet, s.params.nx ≤ s.params.lam) s⟩

noncomputable def hybrid (owner : Option (Owner D.C)) (kg : Output) : Rat :=
  ((((A (D.told owner)).simulate (D.parties owner) {}).lift (S := Needs D.C) (D.fixKeys κ)).simulate
    (D.idealBoxes M (D.runWith kg)) fun _ => ({}, none)).expect fun r => ind (D.wins owner strong r.1.1 r.1.2 = true ∨ D.Clash r.2)

noncomputable def static (o : Owner D.C) (leak : Result) : Rat :=
  (((A (D.told (D.owned o))).simulate (D.simulatedParties M o.pk leak) {}).simulate (D.fixedOracles κ o) {}).expect
    fun r => ind (D.staticWins o strong r.1.1 r.2 = true)

theorem drawOwner_simulate {S S' : Sig} {σ : Type} (h : Handler S S' σ) (s) :
    D.drawOwner.simulate h s = D.drawOwner.bind fun a => .pure (a, s) := by
  have k : (D.C.keyGen).simulate h s = D.C.keyGen.bind fun a => .pure (a, s) := rfl
  unfold Scenario.drawOwner
  split
  · simp only [bind_eq, pure_eq, simulate_bind, k, bind_assoc', pure_bind', Thr.Asm.simulate_deal (G := trio D.C), simulate_pure]
  · rfl

theorem mean_hybrid : Mean (fun κ : KeyFn D.C => (D.drawOwner (S := Sig.empty)).expect fun owner =>
    (generation D).expect (hybrid D M strong A κ owner)) (D.idealWins M strong A) := by
  simp only [Scenario.idealWins, Scenario.experiment, bind_eq, pure_eq, simulate_bind, drawOwner_simulate, simulate_pure,
    expect_bind, expect_pure, upfront]
  refine .expected _ fun owner => .expected _ fun kg => ?_
  have m := mean_keys (α := (Bits × List Bits) × Memory D.C) D (D.idealBoxes M (D.runWith kg))
      (fun r s => ind (D.wins owner strong r.1 r.2 = true ∨ D.Clash s)) ((A (D.told owner)).simulate (D.parties owner) {}) [] fun _ => ({}, none)
  exact m

theorem expect_hashing (p : Prog D.C.O α) (f) :
    ((Static.hashing (G := trio D.C) p).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect f = Thr.ex D.H p f := by
  rw [Static.hashing, lift_lift]; rfl

theorem leak_withhold (h c : Option Party) (o : Output) :
    (withhold h o).leak c = (fun r : Result => (r.1, if h = c then [] else r.2)) (o.leak c) := by
  cases c
  · exact congrArg (Prod.mk _) (ite_self _).symm
  · rfl

theorem read_withhold {C : Ctx} {helper kg i pk x h} (r : ∀ h, readKey C (Output.to kg i) = some h → h = (pk, x))
    (e : readKey C ((withhold helper kg).to i) = some h) : h.1 = pk ∧ (helper ≠ some i → h.2 = x) := by
  simp only [readKey, withhold, Output.to] at r e
  generalize List.dropWhile _ _ = l at r e
  cases l with
  | nil => cases e
  | cons _ l =>
    obtain rfl := Option.some.inj e
    have := Prod.mk.inj (r _ rfl)
    exact ⟨this.1, fun c => by simpa only [ite_eq_right c] using this.2⟩

theorem static_eq : (((Static.experiment D.setup strong (D.forger M A)).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)).expect
      fun b => ind (b = true)) =
    (D.C.keyGen (S := Sig.empty)).expect fun kp => ((trio D.C).deal (S := Sig.empty) ⟨kp.1⟩).expect fun share =>
      (D.generated (S := Sig.empty) kp.2 share (D.retries + 1)).expect fun kg =>
        static D M strong A κ ⟨kp.1, kp.2, share⟩ ((withhold D.helper kg).leak D.corrupt) := by
  have hk : D.C.keyGen.lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ) = D.C.keyGen := rfl
  have hd (k) : ((trio D.C).deal k).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ) = (trio D.C).deal k := rfl
  have hl (pk f) : Thr.ex D.H (D.C.label pk) f = f (withHash D.H (D.C.label pk)) := rfl
  have hm (pk msg l f) : Thr.ex D.H (mapList (D.C.verifyBits' pk msg) l) f = f (l.map fun σ => withHash D.H (D.C.verifyBits' pk msg σ)) := by
    simp only [withHash_eq]; exact Thr.Asm.ex_mapList (G := trio D.C) D.H (Thr.Asm.noCoin_verify D.C pk msg) l f
  simp only [Static.experiment, Static.play, bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, expect_pure, hk, hd,
    expect_hashing, hl, hm, lift_simulate]
  refine congrArg _ (funext fun kp => congrArg _ (funext fun share => ?_))
  have told : (if D.dealt then some (kp.2, D.corrupt.bind (D.setup.leak share)) else none) = D.told (D.owned ⟨kp.1, kp.2, share⟩) := by
    unfold Scenario.owned
    split
    · cases e : D.corrupt <;> simp [Scenario.told, Static.Setup.leak, Scenario.setup, e]
    · rfl
  simp only [leak_withhold]
  rw [generated_leak D kp.2 (share := share) (share' := fun i => (D.setup.leak share i).getD default)
    (fun c e => by simp [Static.Setup.leak, Scenario.setup, e]) _
    fun r => static D M strong A κ ⟨kp.1, kp.2, share⟩ (r.1, if D.helper = D.corrupt then [] else r.2)]
  simp only [Scenario.forger, leak_withhold, bind_eq, pure_eq, simulate_bind, simulate_pure, generated_simulate, expect_bind, expect_pure, told,
    Group.wins, List.all_map]
  rfl

end Keys
open Keys

theorem staticStep (D : Scenario) (M : Simulation D.C) (h : D.Standard) (f : D.FixedStep M) : D.StaticStep M := by
  intro strong A
  have fixed (κ) (o : Owner D.C) (kg : Output) (leak)
      (H : D.dealt = false → leak = kg.leak D.corrupt ∧ ∀ i h, readKey D.C (kg.to i) = some h →
        h.1 = o.pk ∧ (D.helper ≠ some i → h.2 = o.share i)) :
      hybrid D M strong A κ (D.owned o) kg ≤ static D M strong A κ o leak := by
    unfold hybrid; rw [lift_simulate]; exact f κ o kg leak H strong _
  have m := mean_prf D (fun b => ind (b = true)) (Static.experiment D.setup strong (D.forger M A)) []
  simp only [Thr.probWith_eq, Static.game, Static.withPrf, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure]
  refine (mean_hybrid D M strong A).le m fun κ => ?_
  rw [show patch [] κ = κ from rfl, static_eq]
  unfold Scenario.drawOwner
  unfold Scenario.owned at fixed
  split
  next d =>
    simp only [ite_eq_left d] at fixed
    simp only [bind_eq, pure_eq, expect_bind, expect_pure]
    exact expect_mono _ fun kp => expect_mono _ fun share => expect_le _ fun kg =>
      le_expect_on (all_of_forall (fun _ => trivial) _) fun _ _ => fixed κ _ kg _ fun e => by simp [d] at e
  next d =>
    simp only [ite_eq_right d] at fixed
    rw [pure_eq, expect_pure, generation, keyGen_law D (sizes D h).1 (sizes D h).2]
    exact expect_mono _ fun kp => expect_mono _ fun share => expect_mono_on (generated_reads D kp.2 share _) fun kg r =>
      fixed κ ⟨kp.1, kp.2, share⟩ (withhold D.helper kg) _ fun _ => ⟨rfl, fun i _ => read_withhold (r i)⟩

end Faest.Rep3.E2E
