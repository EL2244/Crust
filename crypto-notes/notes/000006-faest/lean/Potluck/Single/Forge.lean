import Potluck.Single.ForgeFinal
import Potluck.Single.Sound
import Potluck.Single.Count
import Faest.Proof.SufMisc
import Faest.Proof.AmbH0
/-! The probability of a forgery, or of a guessed key, in the simulated game. -/
namespace Faest.Single.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat} {strong : Bool}

/-- Probability of an event in the simulated run, over the choice of the key. -/
noncomputable def pr (strong : Bool) (A : C.PreForger)
    (E : PK C.P → (RunOut C × List C.SprCall) × Cache C.P.M → Prop) : Rat :=
  (C.keyGen (S := Sig.empty)).expect fun kp => wp (fullRun strong A kp.2) [] fun r => ind (E kp.2 r)

theorem wp_fullRun (strong) (A : C.PreForger) (pk f) :
    wp ((Single.simRun C strong A pk).lift C.sprAnswer) [] f = wp (fullRun strong A pk) [] fun r => f (r.1.1, r.2) := by
  rw [forget_calls _ [], wp_bind]; rfl

theorem pr_or {E E' : PK C.P → (RunOut C × List C.SprCall) × Cache C.P.M → Prop} {x y : Rat}
    (h : pr strong A E ≤ x) (h' : pr strong A E' ≤ y) : pr strong A (fun pk r => E pk r ∨ E' pk r) ≤ x + y := by
  have : pr strong A (fun pk r => E pk r ∨ E' pk r) ≤ pr strong A E + pr strong A E' := by
    unfold pr
    rw [← expect_add]
    refine expect_mono _ fun kp => ?_
    rw [← wp_add]
    exact wp_mono _ _ fun r => ind_or_le _ _
  grind

theorem pr_and (p : Prop) [Decidable p] {E : PK C.P → (RunOut C × List C.SprCall) × Cache C.P.M → Prop} {x : Rat}
    (h : p → pr strong A E ≤ x) : pr strong A (fun pk r => p ∧ E pk r) ≤ if p then x else 0 := by
  split
  · rename_i hp
    exact Rat.le_trans (expect_mono _ fun _ => wp_mono _ _ fun _ => ind_mono And.right) (h hp)
  · rename_i hp
    exact expect_le _ fun _ => wp_le _ _ fun _ => ind_le_of Rat.le_refl fun h => absurd h.1 hp

theorem pr_cache (hA : C.PreBounded A q qs qp) (strong) {P : PK C.P → Cache C.P.M → Prop} {ε : Rat}
    (h : ∀ pk (p : Prog C.O (RunOut C)), C.QB p (counts C q (qs + qp)) → wp p [] (fun r => ind (P pk r.2)) ≤ ε) :
    pr strong A (fun pk r => P pk r.2) ≤ ε := by
  refine expect_le _ fun kp => ?_
  have := h kp.2 _ (Single.simRun_QB hA strong kp.2)
  rwa [wp_fullRun] at this

theorem pr_key (strong) (A : C.PreForger) :
    pr strong A (fun pk r => C.validKey pk (keyOf pk r.1.1) = true) ≤ C.advOW (Single.inverter C strong A) := by
  unfold advOW pr
  rw [prob_eq]
  simp only [bind_eq, pure_eq, expect_bind]
  refine expect_mono _ fun kp => step_le_of_eq ?_
  rw [← wp_fullRun strong A kp.2 fun r => ind (C.validKey kp.2 (keyOf kp.2 r.1) = true)]
  unfold Single.inverter tested
  simp only [bind_eq, pure_eq, expect_bind, simulate_bind, simulate_pure, wp]
  rfl

theorem pr_inj (strong) (A : C.PreForger) :
    pr strong A (fun _ r => BreaksInj r.1.1 r.2) ≤ C.advInj (Single.injAdv C strong A) := by
  have e : C.advInj (Single.injAdv C strong A) =
      (C.keyGen (S := Sig.empty)).expect fun kp => wp (fullRun strong A kp.2) [] fun r =>
        wp (C.hash .H4 (C.zH4 r.1.1.1.1.σ.ivpre r.1.1.2.1) 128) r.2 fun iv =>
          ind (C.InjWin iv.1 (if r.1.1.1.1.won then C.injList r.1.1.1.1.σ r.1.1.2.2.2 else [])) := by
    unfold advInj Single.injAdv
    rw [probROM_eq]
    simp only [bind_eq, pure_eq, bind_assoc', pure_bind', wp_bind, wp_keyGen, wp_fullRun, wp_pure,
      decide_eq_true_eq]
    rfl
  rw [e]
  refine expect_mono _ fun kp => wp_mono _ _ fun r => ind_le_of
    (wp_nonneg _ _ fun _ => ind_nonneg _) fun ⟨h1, h2, h3⟩ => ?_
  rw [wp_of_evalIn h1, ite_eq_left h2, ind_true h3]
  exact Rat.le_refl

theorem pr_spr (A : C.PreForger) (hs : strong = true) :
    pr strong A (fun _ r => C.SprWin r.1.2 r.2 (preimageOf r.1.1.1.1.signed r.1.1.1.1.σ r.1.1.2.1 r.1.1.2.2.1)) ≤
      C.advSPR (Single.sprAdv C A) := by
  subst hs
  have e : Single.sprAdv C A = C.keyGen.bind fun kp => (Single.simRun C true A kp.2).bind fun r =>
    .pure (preimageOf r.1.1.signed r.1.1.σ r.2.1 r.2.2.1) := rfl
  have kg (s : List C.SprCall) : (C.keyGen (S := C.SprSig)).simulate C.sprOracles s =
    (C.keyGen (S := C.O)).bind fun kp => .pure (kp, s) := rfl
  unfold advSPR pr
  rw [probROM_eq, e]
  simp only [bind_eq, pure_eq, simulate_bind, simulate_pure, kg, bind_assoc', pure_bind',
    wp_bind, wp_keyGen, wp_pure]
  refine expect_mono _ fun kp => wp_mono _ _ fun r => ind_le_of
    (wp_nonneg _ _ fun _ => ind_nonneg _) fun ⟨iv, h1, h2, h3, h4⟩ => ?_
  rw [wp_of_evalIn h1, ind_true (by simp [h2, h3, h4])]
  exact Rat.le_refl

theorem collides_bound (hP : ParamsOK C.P) (strong : Bool) {α : Type} {p : Prog C.O α} {h} (hp : C.QB p h) :
    wp p [] (fun r => ind (Collides C strong r.2)) ≤
      if strong then C.epsCol h else (h .H20 : Rat) * h .H20 / 2 ^ (2 * C.P.lam) := by
  cases strong
  · simp only [Collides, Bool.false_eq_true, ite_false]
    exact collT_bound .H20 (by unfold Params.M; omega) hp
  · simp only [Collides, ite_true]
    exact colS_bound hP hp

theorem wp_simPlay (strong) (A : C.PreForger) (pk) (f : Outcome C × SimSt C → Rat) :
    wp (simPlay C strong A pk) [] (fun r => f r.1) = wp (fullRun strong A pk) [] fun r => f r.1.1.1 := by
  rw [← wp_fullRun strong A pk fun r => f r.1.1, Single.simRun_lift]
  simp only [wp_bind, wp_pure, wp_const]

end Forge

open Prog hiding pure bind
open Forge in
theorem forge_bound {C : Ctx} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat} (hC : C.OK)
    (hA : C.PreBounded A q qs qp) (strong) :
    (C.keyGen (S := Sig.empty)).expect (fun kp => wp (simPlay C strong A kp.2) [] fun r => ind (¬ Crowded C r.1.2 ∧
      (r.1.1.won = true ∨ kp.1 ∈ r.1.1.guesses ++ C.candidates (gateQueries C r.1.2) r.1.2.2))) ≤
    C.advOW (inverter C strong A) + binding C strong A + epsForge C strong (counts C q (qs + qp)) := by
  have h := pr_or (pr_key strong A) <| pr_or (pr_and (C.P.em = true) fun _ => pr_inj strong A) <|
    pr_or (pr_cache hA strong (P := Unsound' C) fun pk _ hp => soundness' hC pk hp) <|
    pr_or (pr_cache hA strong (P := fun _ => Collides C strong) fun _ _ hp => collides_bound hC.params strong hp) <|
    pr_or (pr_and (strong = true) (pr_spr A)) <|
    pr_and (C.P.em = false) fun hem =>
      pr_cache hA strong (P := fun _ => C.AmbH0) fun _ _ hp => Ctx.ambH0_bound hC hem hp
  refine Rat.le_trans (Rat.le_trans ?_ h) (step_le_of_eq ?_) <;> clear h
  · refine expect_mono_on (Ctx.keyGen_valid (C := C) (S := Sig.empty)) fun kp hk => ?_
    rw [wp_simPlay strong A kp.2 fun r => ind (¬ Crowded C r.2 ∧
      (r.1.won = true ∨ kp.1 ∈ r.1.guesses ++ C.candidates (gateQueries C r.2) r.2.2))]
    exact wp_mono_on (fullRun_cases hC.params strong A kp.2) fun r hr => ind_mono fun ⟨hc, hw⟩ =>
      hw.elim (fun hw => hr hw hc) fun hm => .inl (keyOf_of_mem hc hk hm)
  · have e (x : Rat) : (if C.P.em = false then x else 0) = if C.P.em = true then 0 else x := by
      cases C.P.em <;> rfl
    have ac (a b c d e f : Rat) : a + (b + (c + (d + (e + f)))) = a + (b + e) + (c + f + d) := by grind
    rw [e]
    exact ac _ _ _ _ _ _

end Faest.Single
