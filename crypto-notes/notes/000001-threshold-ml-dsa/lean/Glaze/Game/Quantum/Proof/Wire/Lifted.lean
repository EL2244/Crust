import Glaze.Game.Quantum.Proof.Wire.LiftedLayers
import Glaze.Game.Quantum.Proof.Wire.Countable
import Glaze.Game.Quantum.Proof.Joined.Secure
/-! # All oracles in superposition: the adversary over ideal coins, and the bound in the whole game -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine Joining Raising
open MoulinUnaided.EngineWire (Suite)
open MoulinUnaided.Joined (via_calls)
open Sess (Costs)
namespace Raising
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {r : ℕ}
  {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l : ℕ}
theorem pointwise_raised : Law.Pointwise (Sum.elim isHashed fun _ => true) (Sum.elim Move.isOracle fun _ => true) 1
    ((holding' ν).comp (overBundles M Φ r)).host :=
  pointwise_of (Pass.profile_comp (profile_holding ν) profile_bundles) le_rfl
variable (u : AllCounts 𝒜 q d h l)
include u
attribute [local irreducible] unfolded Law.Calls Sess.Costs in
theorem raised_counts : (raised r 𝒜 ν).Counts q d (h + 520 * l) (2 * l) := by
  refine ⟨through_caps (pointwise_raised ν) u.1 fun j => Costs.calls ?_, fun j => Costs.calls ?_⟩
  · have := costs_unfolded ((flat_holding ν _ 1).comp (fund_bundles (M := M) (Φ := Φ) (r := r) Move.isOracle false 1 fun _ => rfl))
      (fun i => costs_of_counts (b := 520) (u.1.2 i).skel (u.2 i) fun x => by
        rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) j
    rw [Nat.zero_add] at this
    exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
  · have := costs_unfolded ((flat_holding ν _ 0).comp (fund_bundles (M := M) (Φ := Φ) (r := r) (!Move.isOracle ·) true 0 fun _ => rfl))
      (fun i => (Costs.of_marked (u.2 i) 2).of_le fun x => by
        rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _) j
    rw [Nat.zero_add] at this
    rw [raised, through_skel]
    exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
theorem raised_same (x) : Same ((overPoints M Φ r).run (𝒜.plays ν) x) ((raised r 𝒜 ν).plays (raisedLaw (M := M) (Φ := Φ) r ν) x) := by
  have := through_same (pointwise_raised (r := r) ν) u.1 x
  rw [composes, holding_run] at this
  exact Prog.Same.trans (same_layers _ x) this
theorem bounds_plays : ((Gains.quantum q d h).under (max · 1) 0).Bounds isHashed (𝒜.plays ν) := by
  have := (passes _ _ _ _ _ _ _ _ (holding' ν) _ isHashed _ (profile_holding ν)).1 ⟨()⟩ 𝒜.shadow (.quantum q d h) 0 (fun i => ?_)
    ((meets _ _ _ _ _).2 𝒜 q d h u.1)
  · rwa [holding_run] at this
  · have all (p : Prog _ (Two (Heard (rest C R M).face Φ) V) (Forgery (types Γ))) :
        (holding' (I := (rest C R M).I × Moulin.Engine.Crs (setup Γ C R)) ν).Mine (Sum.elim isHashed fun _ => true) (onBelow isHashed) p () 0 := by
      induction p with
      | ret a => trivial
      | draw l k ih => exact fun b _ => ih b
      | ask x k ih =>
        show ite _ _ _
        split_ifs with hx
        · exact ih
        · rcases x with x | z
          · have e : isHashed x = false := by simpa using hx
            exact ⟨(congrArg Bool.toNat e).le, fun y => by rw [Nat.zero_sub]; exact ih y⟩
          · exact absurd rfl hx
    exact all _
omit u
theorem signed_quantum (q d h : ℕ) : Signed ((Gains.quantum q d h).under (max · 1) 0) := fun k n m μ hμ => by
  simp only [Gains.under, Gains.quantum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
theorem loss_under (v : Gains) (m : ℕ) : tossLoss (v.under (max · 1) 0) m = tossLoss v m := by
  simp only [tossLoss, tossRoot, tossPlain, Gains.under, max_self, mul_zero, add_zero]
theorem total_mono {A : OnWire.Attacker M Φ} {v m} {x y : ℝ} (e : x ≤ y) : allTotal r A v m x ≤ allTotal r A v m y := by
  have : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  unfold allTotal; gcongr
variable [c : ∀ z, Countable (V z)]
theorem countable_raised (z) : Countable (((holding' ν).comp (overBundles M Φ r)).V z) := by
  rcases z with z | z | z | z
  · exact c z
  · have := countable_value Φ; have := countable_matrices Φ
    show Countable (Bundle.Ans Φ.plan z)
    cases z <;> infer_instance
  exacts [z.elim, z.elim]
theorem countable_stripped (z) : Countable (Two ((holding' ν).comp (overBundles M Φ r)).V (Ora₄.Ans (ρ := Γ.ρ)) z) := by
  rcases z with z | z
  exacts [countable_raised ν z, countable_deal z]
end Raising

theorem allLifted : AllLifted := ⟨fun _ _ _ _ _ _ _ => ⟨profile_points, profile_bundles, same_layers⟩,
  fun _ _ _ _ _ _ _ _ _ ν _ _ _ _ _ u => ⟨raised_counts ν u, raised_same ν u⟩⟩
attribute [local irreducible] OnWire.forgery OnEngine.advantage tossLoss allAdvantages in
theorem allToCoins_of (h : GainedToCoins) : AllToCoins := fun Γ P M C R Φ r _ _ ν 𝒜 q d h' _ u m row few b => by
  have := h Γ P M C R Φ r _ _ m row few (signed_quantum q d h') (bounds_plays ν u) b
  rw [advantage_same (raised_same ν u)] at this
  unfold allTotal at this ⊢
  rwa [loss_under] at this
theorem allCovered : AllCovered := fun Γ P M C R Φ A h l c => by
  let 𝒜 : Networked M Φ Nothing := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1,
    fun i => _root_.Quantum.after (JointTest.Quantum.Proof.up (A i)) .ret⟩
  have up {o o'} (e : ∀ x, o' (.inl x) = o x) {i k} (h : Law.Calls o (A i) k) : Law.Calls o' (JointTest.Quantum.Proof.up (A i)) k :=
    via_calls (c := o) (c' := o') (h := fun y => call (R := Two _ Nothing) (.inl y)) (fun x => And.intro (congrArg Bool.toNat (e x)).le fun _ => trivial) h
  refine ⟨𝒜, funext fun i => ?_, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (up (fun _ => rfl) (c i).1) le_rfl
    fun _ _ _ => trivial)⟩, fun i => ?_⟩
  · exact (congrArg (aside _) ((shadow_after ..).trans (bind_ret _))).trans (JointTest.Quantum.Proof.aside_up ..)
  · exact (congrArg (Law.Calls _ · l) ((skel_after ..).trans (bind_ret _))).mpr
      (up (o' := Sum.elim OnWire.isMove fun _ => false) (fun _ => rfl) (c i).2)
theorem advantage_nonneg {Γ : Setting} (C n Qr B) : 0 ≤ advantage₃ (Γ := Γ) C n Qr B := ENNReal.toReal_nonneg
attribute [local irreducible] allTotal OnWire.forgery OnEngine.advantage Draws.advantage raised raisedLaw unseeded recast wholeForger
  wholeBound Quantal.Counts in
theorem allSecure_of (hC : AllToCoins) (hU : Unforgeable) (hS : Seeds) (hD : Sampled) : AllSecure := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets A B h'
  have few := Hybrid.few_of fit.row sub
  have := countable_raised (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have := countable_stripped (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  have t := hC Γ _ _ C R Φ r Z V ν 𝒜 q d h l u m fit.row few b
  have s := hS Γ P.draws oneKey k C n Qr _ _ (raisedLaw r ν) (raised r 𝒜 ν) q d h' _ fit.row fit.dealer few (raised_counts ν u)
  have a := hD Γ P e C n Qr _ _ (strippedLaw (Φ := Φ) r ν) _ q d h' _ fit.row fit.dealer e0 e1 meets s.2
  have w := hU Γ n Qr C U j _ _ (strippedLaw (Φ := Φ) r ν) _ q d h' _ fit tame sub a.2
  have top {x : ℝ} (le : advantage₃ C n Qr ((stripped r 𝒜 ν).plays (strippedLaw (Φ := Φ) r ν)) ≤ wholeBound n Qr q d h' (2 * l) Γ.ρ.N Γ.ρ.m x) :
      OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l x) := by
    refine t.trans (Raising.total_mono (le_of_near s.1 (by unfold OnEngine.advantage; exact ENNReal.toReal_nonneg) (a.1.trans ?_)))
    have z : 0 ≤ advantage₃ C n Qr ((stripped r 𝒜 ν).plays (strippedLaw (Φ := Φ) r ν)) := advantage_nonneg ..
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z le (by norm_num)) (Real.exp_pos _).le) _
  exact ⟨top w.1, top w.2, a.2⟩
attribute [local irreducible] allTotal OnWire.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger byBorn in
theorem allAssembled_of (hS : AllSecure) (hN : WholeNamed) (hP : AllPlayed) : AllAssembled := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets L run T Bound
  have := countable_stripped (M := All.model P.draws oneKey k n Qr) (Φ := Φ) (r := r) ν
  obtain ⟨s₁, s₂, c⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets
  obtain ⟨n₁, n₂, -⟩ := hN Γ n Qr C U j _ _ (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) q d _ _ fit tame sub c
  have w := (hP Γ _ _ C R Φ r Z V ν 𝒜 q d h l u).2.2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
end Glaze.Game.Quantum.Tossing
