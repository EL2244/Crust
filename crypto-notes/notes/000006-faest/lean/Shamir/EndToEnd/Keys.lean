import Shamir.EndToEnd.KeysLazy
import Shamir.EndToEnd.KeysLaw
import Potluck.Threshold.Assemble
/-! From the comparison with all keys fixed to the game with an ideal box. -/
namespace Faest.Shamir.E2E
open Prog hiding pure bind
open Rep3 (Output withHash)
open Rep3.E2E (withHash_eq)
open Rep3.E2E.Keys (Mean patch)
namespace Keys
variable {α : Type} (D : Scenario) (M : Simulation D.G) (strong : Bool) (A : Adversary D.G) (κ : KeyFn D.G)

theorem sizes (h : D.Standard) : D.C.P.lam = 128 ∧ D.C.P.nx ≤ D.C.P.lam := by
  obtain ⟨⟨s, T, b, e, h⟩, -⟩ := h
  rw [Scenario.C, e]
  exact ⟨h, (by intro s; cases s <;> decide : ∀ s : ParamSet, s.params.nx ≤ s.params.lam) s⟩

noncomputable def hybrid (owner : Option (Owner D.G)) (kg : Output) : Rat :=
  ((((A (D.told owner)).simulate (D.parties owner) {}).lift (S := Needs D.G) (D.fixKeys κ)).simulate
    (D.idealBoxes M (D.runWith kg)) fun _ => ({}, none)).expect fun r => ind (D.wins owner strong r.1.1 r.1.2 = true ∨ D.Clash r.2)

noncomputable def static (o : Owner D.G) (leak : Output) : Rat :=
  (((A (D.told (D.owned o))).simulate (D.simulatedParties M o.pk leak) {}).simulate (D.fixedOracles κ o) {}).expect
    fun r => ind (D.staticWins o strong r.1.1 r.2 = true)

theorem drawOwner_simulate {S S' : Sig} {σ : Type} (h : Handler S S' σ) (s) :
    D.drawOwner.simulate h s = D.drawOwner.bind fun a => .pure (a, s) := by
  have k : (D.C.keyGen).simulate h s = D.C.keyGen.bind fun a => .pure (a, s) := rfl
  unfold Scenario.drawOwner
  split
  · simp only [bind_eq, pure_eq, simulate_bind, k, bind_assoc', pure_bind', Thr.Asm.simulate_deal (G := D.G), simulate_pure]
  · rfl

theorem mean_hybrid : Mean (fun κ : KeyFn D.G => (D.drawOwner (S := Sig.empty)).expect fun owner =>
    (generation D).expect (hybrid D M strong A κ owner)) (D.idealWins M strong A) := by
  simp only [Scenario.idealWins, Scenario.experiment, bind_eq, pure_eq, simulate_bind, drawOwner_simulate, simulate_pure,
    expect_bind, expect_pure, upfront]
  refine .expected _ fun owner => .expected _ fun kg => ?_
  have m := mean_keys (α := (Bits × List Bits) × Memory D.G) D (D.idealBoxes M (D.runWith kg))
      (fun r s => ind (D.wins owner strong r.1 r.2 = true ∨ D.Clash s)) ((A (D.told owner)).simulate (D.parties owner) {}) [] fun _ => ({}, none)
  exact m

theorem expect_hashing (p : Prog D.C.O α) (f) :
    ((Static.hashing (G := D.G) p).lift (S := Static.PrfSig D.G) (D.fixPrf κ)).expect f = Thr.ex D.H p f := by
  rw [Static.hashing, lift_lift]; rfl

theorem deal_lift {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (k) : (D.G.deal k).lift g = D.G.deal k := by
  simp only [Group.deal, bind_eq, pure_eq, lift_bind, lift_pure, (Thr.samples_random _).lift, (((Thr.samples_random _).vec _).vec _).lift]

theorem static_eq (lam : D.C.P.lam = 128) :
    (((Static.experiment D.setup strong (D.forger M A)).lift (S := Static.PrfSig D.G) (D.fixPrf κ)).expect fun b => ind (b = true)) =
    (D.C.keyGen (S := Sig.empty)).expect fun kp => (D.G.deal (S := Sig.empty) ⟨kp.1⟩).expect fun share =>
      (D.generated (S := Sig.empty) kp.2 share (D.retries + 1)).expect fun kg =>
        static D M strong A κ ⟨kp.1, kp.2, share⟩ ((D.roles .keyGen).only D.corrupted kg) := by
  have hk : D.C.keyGen.lift (S := Static.PrfSig D.G) (D.fixPrf κ) = D.C.keyGen := rfl
  have hl (pk f) : Thr.ex D.H (D.C.label pk) f = f (withHash D.H (D.C.label pk)) := rfl
  have hm (pk msg l f) : Thr.ex D.H (mapList (D.C.verifyBits' pk msg) l) f = f (l.map fun σ => withHash D.H (D.C.verifyBits' pk msg σ)) := by
    simp only [withHash_eq]; exact Thr.Asm.ex_mapList (G := D.G) D.H (Thr.Asm.noCoin_verify D.C pk msg) l f
  simp only [Static.experiment, Static.play, bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, expect_pure, hk, deal_lift,
    expect_hashing, hl, hm, lift_simulate]
  refine congrArg _ (funext fun kp => congrArg _ (funext fun share => ?_))
  have told : (if D.dealt then some (kp.2, D.setup.leak share) else none) = D.told (D.owned ⟨kp.1, kp.2, share⟩) := by
    unfold Scenario.owned
    split <;> rfl
  rw [generated_leak D lam kp.2 (share := share) (share' := fun i => (D.setup.leak share i).getD default)
    (fun c e => by simp [Static.Setup.leak, Scenario.setup, e]) _
    fun r => static D M strong A κ ⟨kp.1, kp.2, share⟩ r]
  simp only [Scenario.forger, bind_eq, pure_eq, simulate_bind, simulate_pure, generated_simulate, expect_bind, expect_pure, told,
    Group.wins, List.all_map]
  rfl

end Keys
open Keys

theorem staticStep (D : Scenario) (M : Simulation D.G) (h : D.Standard) (f : D.FixedStep M) : D.StaticStep M := by
  intro strong A
  have fixed (κ) (o : Owner D.G) (kg leak : Output)
      (H : D.dealt = false → leak = (D.roles .keyGen).only D.corrupted kg ∧
        ∀ i h, readKey i ((D.roles .keyGen).only (· = i) kg) = some h → h = (o.pk, o.share i)) :
      hybrid D M strong A κ (D.owned o) kg ≤ static D M strong A κ o leak := by
    unfold hybrid; rw [lift_simulate]; exact f κ o kg leak H strong _
  have m := mean_prf D (fun b => ind (b = true)) (Static.experiment D.setup strong (D.forger M A)) []
  simp only [Thr.probWith_eq, Static.game, Static.withPrf, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure]
  refine (mean_hybrid D M strong A).le m fun κ => ?_
  rw [show patch [] κ = κ from rfl, static_eq D M strong A κ (sizes D h).1]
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
    exact expect_mono _ fun kp => expect_mono _ fun share => expect_mono_on (generated_reads D (sizes D h).1 kp.2 share _) fun kg r =>
      fixed κ ⟨kp.1, kp.2, share⟩ kg _ fun _ => ⟨rfl, r⟩

end Faest.Shamir.E2E
