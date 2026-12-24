import Glaze.Finer.Game.Proof.Generated.PlantSimulatedKeys
import Glaze.Finer.Game.Proof.Generated.PlantSimulatedCosts
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulated` for cells of 11 bits and more signers.
/-! # The last level is the simulator beside the game with many deals -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ}
  {m : Mach Γ R} {g : Plays Γ R} {l : Party Γ.ρ}

theorem turn (lt : Γ.ρ.T < Γ.ρ.N) (u : Unweighted Γ.Δ) (fm : ∀ r, Formed C (X r)) (hl : l ∉ C) (y) : Turn test C n Qr R₀ X y := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact turn_hash z
  · exact turn_ora z
  · cases x with
    | coins x y => exact turn_coins hl c x y
    | _ => exact turn_ask c Bool.false_ne_true
  cases x
  exacts [turn_read _, turn_sign _, turn_check _ _, turn_toss, turn_deal _, turn_digests _, turn_coin _, turn_commit _ _ _, turn_open lt fm _,
    turn_test u _, turn_load _, turn_session u _ _]
theorem run_le {α σ : Type} (all : ∀ y, Turn test C n Qr R₀ X y) (H : Host Γ σ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞}
    {φ' : ((α × Desk Γ R) × Plays Γ R) × σ → ℝ≥0∞} (stop : ∀ r, r.1.2.stop → φ r = 0)
    (le : ∀ a m g h, Ties test C X m g → φ ((a, m), h) ≤ φ' (((a, secs m, lab m), g), h)) (D : Prog (Inner Γ) Inner.Ans α) (t : Ties test C X m g) (h : σ) :
    mean (lawWith H (D.serve (machine test C n Qr R₀ 5 X) m) h) φ ≤ mean (lawWith H
      ((D.serve (feign test C fun r => early C (X r).1) (secs m, lab m)).serve (offers test C n Qr X) g) h) φ' := by
  induction D using Prog.induction_do generalizing m g h with
  | hp a => simp only [serve_pure, mean_lawWith_pure]; exact le a m g h t
  | hs β p k ih =>
    simp only [serve_seq, serve_sample, serve_map, _root_.bind_map_left, mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b t h
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    have zero (r : (y.Ans × Mach Γ R) × σ) (s : r.1.2.stop) : mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 5 X) r.1.2) r.2) φ = 0 :=
      le_zero_iff.1 (mean_le _ fun z hz => (stop z (lawWith_leaves (run_stop X _ _ s) _ z hz)).le)
    by_cases a : m.Allows C n Qr R₀ y
    · refine (all y m g t a).le H h ?_
      rintro ⟨a, m'⟩ ⟨⟨_, _⟩, g'⟩ h' (s | ⟨⟨⟩, ⟨⟩, t'⟩)
      · exact (zero ((a, m'), h') s).le.trans zero_le
      · exact ih a t' h'
    · exact (mean_le _ fun r hr => (zero r (lawWith_leaves (machine_stop X y m (.inr a)) _ r hr)).le).trans zero_le
theorem start : Ties test C X ({} : Mach Γ R) fun _ => none :=
  ⟨nofun, nofun, fun _ _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨by simp, fun e => (e rfl).elim⟩, fun _ => nofun, nofun, fun _ e => (e rfl).elim, nofun⟩
theorem _root_.Glaze.Game.Generated.Plant.simulated : Simulated := by
  intro Γ test C n Qr R R₀ A _ lt u few _
  obtain ⟨l, hl⟩ : ∃ l, l ∉ C := by
    by_contra! all
    have := card_le_card (show univ ⊆ C from fun l _ => all l)
    rw [card_univ, Fintype.card_fin] at this; omega
  beta_reduce
  rw [chance_eq]
  simp only [offered, World.Pr, Env.pr_eq_mean, mean_lawWith_seq, mean_lawWith_sample, ← draws_eq, mean_map, planting_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) ?_
  refine mean_mono _ fun h _ => mean_mono _ fun X hX => ?_
  rw [serve_map, mean_lawWith_map]
  refine run_le (turn lt u (formed C hX) hl) _ final.stop ?_ _ start h
  rintro ⟨x, M, σ⟩ m g h t
  by_cases w : m.Won C x M
  · obtain ⟨r, c, hr, e, z⟩ := t.game hl (t.named hl w.2.1)
    have clear (i) (hi : i ∉ C) : Clear Γ.Δ test (X r).1.2.1 i := by
      obtain ⟨_, a, b⟩ := t.passed i x (w.2.2.1 i hi)
      cases hr.symm.trans a; exact b
    simp only [show (lab m).number x.first = some r from hr, Option.elim_some, e,
      verdict_eq (w' := m.log x) few (t.plain x) z.pub z.events w.2.2.2 clear]
    exact mean_mono _ fun _ _ => ind_mono And.left
  · exact (mean_le _ fun _ _ => (ind_neg fun a => w a.2).le).trans zero_le
theorem _root_.Glaze.Game.Generated.Plant.costs : Costs := costs'

end Glaze.Game.Generated.Plant.Simulating
