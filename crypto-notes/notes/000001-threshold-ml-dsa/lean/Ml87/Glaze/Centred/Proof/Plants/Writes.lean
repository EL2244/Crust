import Ml87.Glaze.Centred.Proof.Plants.WritesDraw
import Ml87.Glaze.Centred.Proof.Plants.WritesCoin
import Ml87.Glaze.Centred.Proof.Plants.Pays
-- A copy of `Glaze.Centred.Proof.Plants.Writes` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

theorem step (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) (un : Unweighted Γ.Δ) (sub : C ⊆ U.1) (y : Inner π Γ) : Step (D := D) test C U n Qr y := by
  rcases h : Plain y with _ | _; swap
  · exact step_plain h
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _ <;> (try cases h)
  cases x <;> (try cases h)
  exacts [step_coin sub _, step_draw sz lt un _ _, step_commit _, step_agree lt sub _ _, step_check lt sub _ _, step_store _ _ _ _ _]
/-- The calls that read the deals of the game. -/
def far : Sub π Γ (Ext D R) → Bool | .ext (.inl (.inl _)) => false | .ext _ => true | _ => false
theorem calm (y) : (machine test C U n Qr 3 z X y m).Calls far 0 := by
  have pb (y) : (pub y : Code π D R _).Calls far 0 := .call_zero rfl _
  have sf (y) : (safe y : Code π D R _).Calls far 0 := .call_zero rfl _
  have st (P v) : (stopIf P v : Code π D R _).Calls far 0 := .ite (.map (.call_zero rfl _)) trivial
  have ft (i cm y) : (fetch C i cm y : Code π D R _).Calls far 0 := .ite (sf _) (q_bind (sf _) fun _ => by cases y <;> exact pb _)
  have ag (i r o l) (m : Mach π D R) : (agreeing C U 3 X i r o l m).Calls far 0 := by
    rw [agreeing, if_neg (by norm_num)]; split
    · exact .map (ft ..)
    · refine .map ?_; unfold cell; exact q_elim (.map (.sample _ _)) fun _ => .pure ..
  refine .ite (.map (.call_zero rfl _)) (.map ?_)
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _
  case act =>
    cases x <;> simp only [answer, acting, fixing_low (le_refl 3), numbering, write, Nat.reduceLeDiff, if_true, if_false]
    all_goals repeat' first
      | exact Prog.Calls.pure .. | exact Prog.Calls.sample _ _ | exact q_closed _ | exact pb _ | exact sf _ | exact st .. | exact ft .. | exact ag ..
      | exact q_asking (by norm_num) .. | exact Prog.Calls.call_zero rfl _ | refine q_across fun _ => ?_ | refine q_bind ?_ fun _ => ?_ | refine q_elim ?_ fun _ => ?_ | refine q_serve (fun _ _ => ?_) _ _
      | refine q_members fun _ => ?_ | refine q_each fun _ => ?_ | refine Prog.Calls.map ?_ | split
  case ask => exact q_asking (by norm_num) ..
  case certified => trivial
  case close => exact .map (by rw [if_pos (by norm_num)]; exact Prog.Calls.accepts (k := 0) (fun _ => .call_zero rfl _) ..)
  all_goals exact .map (.call_zero rfl _)
theorem under_far (x : Sub π Γ (Ext D R)) (e : far x = false) : under test C n Qr 5 z u X x = under test C n Qr 5 z u X₀ x := funext fun s => by
  cases x with
  | safe | stop => simp only [under, world]
  | ext x =>
    rcases x with (h | _) | _
    · have : offering (D := D) test C n Qr (fun k => (X k).1) (.inl h) = offering test C n Qr (fun k => (X₀ k).1) (.inl h) := rfl
      simp only [under, world, outside, this]
    all_goals exact Bool.noConfusion e
theorem joint_three (y s) : joint (D := D) test C U n Qr 3 5 z u X y s = atop (under test C n Qr 5 z u X₀) (machine test C U n Qr 3 z X) y s :=
  congrArg (PMF.map _) (ends_congr under_far (calm y) _)
theorem run_le (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) (un : Unweighted Γ.Δ) (sub : C ⊆ U.1) (p : Caller π Γ) (paid : Paid cost p q) {s}
    (I : Core C μ ν xs m b T m' T') (neat : Neat C 5 (m, (b, T), s)) (size : (names T').encard + q ≤ Q) :
    val (joint (D := D) test C U n Qr 2 5 z u X₀) early₁ p (fun r => ind r.1) (m, (b, T), s) ≤
      both C μ ν (fun X => val (joint test C U n Qr 3 5 z u X) early₁ p (fun r => ind r.1) (m', (b, T'), s)) + left Q q m := by
  have one (p : Caller π Γ) (j X t) : val (joint (D := D) (R := R) test C U n Qr j 5 z u X) early₁ p (fun r => ind r.1) t ≤ 1 := val_le _ (fun _ => ind_le_one _) fun _ => ind_le_one _
  induction p generalizing q μ ν xs m b T m' T' s with
  | ret a => simp only [val_ret, both, mean_const]; exact le_self_add
  | draw l k ih =>
    simp only [val_draw, both, mean_comm ν l, mean_comm μ l]
    rw [← mean_add_const]
    exact mean_mono _ fun a ha => ih a (paid a ha) I neat size
  | ask y k ih =>
    have hc : cost y ≤ q := paid.1
    simp only [val_ask]
    rw [joint, mean_atop]
    by_cases a : m.Allows C n Qr y; swap
    · rw [machine, if_pos ⟨by norm_num, a⟩, val_stop, early_false]; exact zero_le
    let F (r : Out π D R R₀ y.Ans) := if Neat C 5 (r.1.2, r.2) then val (joint (D := D) test C U n Qr 2 5 z u X₀) early₁ (k r.1.1) (fun r => ind r.1) (r.1.2, r.2) else 0
    let F' (X) (r : Out π D R R₀ y.Ans) := if (names r.2.1.2).encard + (q - cost y : ℕ) ≤ Q then
      val (joint (D := D) test C U n Qr 3 5 z u X) early₁ (k r.1.1) (fun r => ind r.1) (r.1.2, r.2) else 1
    have N : Next C Q (q - cost y) F F' := ⟨fun r => by simp only [F]; split <;> [exact one ..; exact zero_le], fun v m b s w T l e => ?_, fun v m b T s m' T' μ ν xs I => ?_⟩
    · refine (val_mono_on (F' := F) _ fun r hr => (if_pos (neat.step (j := 2) (by norm_num) y (r.1.1, r.1.2, r.2)
        ((PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩))).ge).trans ((step sz lt un sub y R R₀ z u X₀ Q _ F F' m b T s m' T' μ ν xs N I neat.1 neat.2
          (names_tie I.tie ▸ (add_le_add_right (Nat.cast_le.2 hc) _).trans size) a).trans (add_le_add (mean_mono _ fun x _ => mean_mono _ fun ψ _ => ?_) (by rw [Nat.sub_add_cancel hc])))
      beta_reduce; rw [joint_three (X₀ := X₀), mean_atop]
      refine val_mono_on _ fun r hr => (if_pos ?_).le
      refine (add_le_add_left (ends_grows (μ := fun s => (names s.1.2).encard) world_names (pays ..) _ r hr) _).trans (le_trans (le_of_eq ?_) size)
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hc]
    · simp only [F, show ∀ T, Neat C 5 (m, (b, T), s) = (Tidy C m b ∧ b.Fine C 5) from fun _ => rfl]; split
      · exact (read_early' w l (k v) early₁ ind m b T s).trans (by rw [ro_none _ e, mean_map])
      · exact (mean_const ..).symm
    · simp only [F, F']; split; swap
      · exact zero_le
      next h =>
      split
      · next g => exact ih v (paid.2 v) I h g
      · simp only [both, mean_const]; exact (one ..).trans le_self_add
theorem mean_draws (G : (Fin R → Full Γ) → ℝ≥0∞) : mean (each R fun _ => fullDraw C) G =
    both C (indep fun _ => drawing (deal Γ.ρ)) (indep fun _ => ownNoise Γ.ρ) G := by
  have curry : pi (fun _ : Fin R => pi fun _ : Party Γ.ρ => ownNoise Γ.ρ) = (pi fun _ : Fin R × Party Γ.ρ => ownNoise Γ.ρ).map (Equiv.curry ..) := by
    ext z; rw [map_equiv_apply]; simp only [pi_apply, Fintype.prod_prod_type]; rfl
  have one : fullDraw C = (drawing (deal Γ.ρ)).bind fun x => (Subgaussian.pi fun _ => ownNoise Γ.ρ).map fun ψ => ((x.1, ⟨x.2.1.piece, update x.2.1.estimate ∅
      (if Γ.ρ.α₀ = none then 0 else ∑ U, x.2.1.piece U + ∑ l ∈ Cᶜ, ψ l)⟩, x.2.2), ψ) := by
    rw [← indep_pi]; rfl
  simp only [← pi_eq_each, one, pi_bind, pi_map, curry, both, indep_pi, mean_bind, mean_map]; rfl
theorem _root_.Glaze.Game.Generated.Plants.writes : Writes := by
  intro Γ π D test C U n Qr R R₀ z u p Q row lt un sub paid
  refine mean_le _ fun X₀ _ => ?_
  rw [worth, mean_draws]
  refine (run_le (Q := Q) (xs := fun k => (X₀ k).1) (Keys.sizes row) lt un sub p paid ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => (by cases h), fun k _ => anew_indep _ k, fun k i _ => anew_indep _ (k, i)⟩ neat_start (by simp [names])).trans (add_le_add le_rfl (le_of_eq ?_))
  simp only [left, start, Nat.sub_zero, div_eq_mul_inv]; ring

end Glaze.Game.Generated.Plants.Writing
