import Glaze.Game.Proof.RimeKeys.SimulatedKeys
import Glaze.Game.Proof.RimeKeys.SimulatedCosts
/-! # The last level is the simulator beside the game with many keys -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Offer OnOffer moveAt offering shifting begun₃ begun early Drawn Early Unweighted)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Simulating (Side reset Plain corrupts step_reset step_notes corrupt_eq started_iff allows_iff verdict_eq answer_step)
open Generated.Plant.Writing (Host)
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j i : Party Γ.ρ} {n : Numbers} {Qr run : ℕ} {runs : Party Γ.ρ → ℕ}
  {X : Fin R → Made Γ.ρ} {m m' : Mach Γ R} {g : Plays Γ R} {κ : Keys Γ} {r : Fin R}

theorem turn (sq : Γ.ρ.T = Γ.ρ.N) (u : Unweighted Γ.Δ) (y) : Turn test C j n Qr runs X y := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact turn_hash z
  · exact turn_ora z
  · cases x with
    | coins x y => exact turn_coins c x y
    | _ => exact turn_ask c Bool.false_ne_true
  cases x
  exacts [turn_read _, turn_sign _, turn_check _ _, turn_toss, turn_coin _, turn_hide _ _ _, turn_open sq _, turn_keep _, turn_load sq _,
    turn_session u _ _]
theorem run_le {α σ : Type} (all : ∀ y, Turn test C j n Qr runs X y) (H : Host Γ σ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞}
    {φ' : ((α × Desk Γ R) × Plays Γ R) × σ → ℝ≥0∞} (f : Final φ)
    (le : ∀ a m κ g h, Ties C j X m g → φ ((a, m), h) ≤ φ' (((a, secs m, lab m κ), g), h)) (D : Prog (Inner Γ) Inner.Ans α) (t : Ties C j X m g)
    (ag : Agree C κ m.board.keys) (h : σ) : mean (lawWith H (D.serve (machine test C j n Qr runs 4 X) m) h) φ ≤ mean (lawWith H
      ((D.serve (feign test C j fun r => shown C j (X r)) (secs m, lab m κ)).serve (offers C n Qr X) g) h) φ' := by
  induction D using Prog.induction_do generalizing m κ g h with
  | hp a => simp only [serve_pure, mean_lawWith_pure]; exact le a m κ g h t
  | hs β p k ih =>
    simp only [serve_seq, serve_sample, serve_map, _root_.bind_map_left, mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b t ag h
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    by_cases a : m.Allows C j n Qr runs y
    · refine (all y m κ g t ag a).le H h ?_
      rintro ⟨a, m'⟩ ⟨⟨_, _⟩, g'⟩ h' (s | ⟨⟨⟩, ⟨κ', ⟨⟩, ag'⟩, t'⟩)
      · exact (f.zero H X _ s h').le.trans zero_le
      · exact ih a t' ag' h'
    · exact (mean_le _ fun r hr => (f.zero H X _ (lawWith_leaves (machine_stop X y (.inr a)) _ r hr) _).le).trans zero_le
theorem start : Ties C j X ({} : Mach Γ R) fun _ => none :=
  ⟨nofun, nofun, fun _ _ => rfl, nofun, nofun, nofun, fun _ _ e => (e rfl).elim, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, nofun, fun _ => nofun,
    fun _ e => (e rfl).elim, nofun, fun _ _ e => (e rfl).elim⟩
theorem _root_.Glaze.Game.RimeKeys.Plant.simulated : Simulated := by
  intro Γ test C j n Qr tests runs A sq _ hj _
  have u : Unweighted Γ.Δ := fun S i e v => (sq.2.2 ..).trans (sq.2.2 ..).symm
  have few : #C < Γ.ρ.T := by
    have := card_lt_card (show C ⊂ univ from ⟨subset_univ _, fun c => hj (c (mem_univ j))⟩)
    rwa [card_univ, Fintype.card_fin, ← sq.2.1] at this
  beta_reduce
  rw [chance_eq]
  simp only [offered, World.Pr, Env.pr_eq_mean, mean_lawWith_seq, mean_lawWith_sample, planting_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) ?_
  refine mean_mono _ fun h _ => mean_mono _ fun X _ => ?_
  rw [serve_map, mean_lawWith_map]
  refine run_le (κ := fun _ => none) (turn sq.2.1 u) _ final ?_ _ start (fun _ _ _ _ _ => rfl) h
  rintro ⟨x, M, σ⟩ m κ g h t
  by_cases w : m.Won j x M
  · obtain ⟨r, c, hr, p, e, z⟩ := t.game w.2.1
    obtain ⟨l, ev, th⟩ := z.events
    have := verdict_eq (test := fun _ => True) (n := n) (Qr := Qr) (d := (X r).drawn.2.1) (M := M) (σ := σ) (w' := ⟨c.log.pub, l⟩) few (th.plain (t.plain x))
      z.pub ev (fun i run q ⟨o, k, s⟩ => w.2.2 i run q ⟨o, k, th.sub _ s⟩) fun _ _ _ _ _ _ => trivial
    simp only [Generated.verdict, Option.elim_some, eq_true (show ∀ i ∉ C, Generated.Clear Γ.Δ (fun _ => True) (X r).drawn.2.1 i from
      fun _ _ _ _ _ _ => trivial)] at this
    simp only [show (lab m κ).number x.first = some r from hr, Option.elim_some, e, forgery, eq_true p]
    exact (mean_mono _ fun _ _ => ind_mono And.left).trans_eq
      (congrArg (fun p => mean (lawWith (world₃ Γ).env.answer p h) fun r => ind r.1) this.symm)
  · exact (mean_le _ fun _ _ => (ind_neg fun a => w a.2).le).trans zero_le
theorem _root_.Glaze.Game.RimeKeys.Plant.costs : Costs := costs'

end Glaze.Game.RimeKeys.Plant.Simulating
