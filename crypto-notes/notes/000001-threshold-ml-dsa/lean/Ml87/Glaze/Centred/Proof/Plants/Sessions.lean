import Ml87.Glaze.Centred.Proof.Plants.SessionsKeys
-- A copy of `Glaze.Centred.Proof.Plants.Sessions` at the constants of ML-DSA-87.
/-! # The game with many deals runs the keys -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {test : ℕ → Pair → Prop} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}

theorem turn (s : Keys.Sizes Γ.ρ) (un : Unweighted Γ.Δ) (sub : C ⊆ U.1) (y) : Turn D C U test n Qr z u X y := by
  have few : #C < Γ.ρ.T := by have := card_le_card sub; have := U.2; have := s.pos; omega
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simpa using few.trans_le s.le)
  rcases y with y | y | ⟨c, x⟩ | ⟨l, run, x⟩ | _ | _
  · exact turn_hash y
  · exact turn_ora y
  · exact turn_ask c x
  · cases x
    exacts [turn_read _, turn_describe, turn_toss, turn_deal _ _ _, turn_take _ _ _, turn_greet _ _, turn_coin _, turn_meet _ _, turn_draw _ _, turn_commit _,
      turn_agree _ _, turn_check _ _, turn_open s sub _, turn_store _ _ _ _ _, turn_sign _, turn_verify _ _ _ _, turn_load _, turn_session un _ _]
  · exact turn_certified _ _
  · exact turn_close few hi _ _ _ _ _
variable (C test X) in
def Beside (s s' : State π D R R₀) : Prop := Neat C 5 s ∧ s'.2.1 = s.2.1 ∧ s'.2.2.2 = s.2.2.2 ∧ ∃ c, s'.1 = shade s.1 c ∧ Tie C test X s.1 c s'.2.2.1 s.2.1.2
theorem _root_.Glaze.Game.Generated.Plants.sessions : Sessions := by
  intro Γ π D test C U n Qr R R₀ z u p Q row _ un sub paid
  rw [add_zero]
  refine mean_mono _ fun X _ => (follows (I := fun _ => Beside C test X) (pot := fun _ _ _ => 0) early_le (fun _ => ind_le_one _) (fun _ _ _ _ _ => le_self_add) ?_ paid
    ⟨neat_start, rfl, rfl, fun _ => {}, rfl, by constructor <;> simp [start, Plain]⟩).trans_eq (add_zero _)
  rintro y _ ⟨m, b, g, H⟩ ⟨_, _, g', _⟩ G G' - ⟨neat, ⟨⟩, ⟨⟩, c, ⟨⟩, tie⟩ one le
  let F (r : y.Ans × State π D R R₀) := if Neat C 5 r.2 then G r else 0
  have keep : mean (joint test C U n Qr 5 5 z u X y (m, b, g, H)) (Sum.elim early₁ G) = mean (joint test C U n Qr 5 5 z u X y (m, b, g, H)) (Sum.elim early₁ F) :=
    mean_congr _ fun r hr => by cases r; exacts [rfl, (if_pos (neat.step (by norm_num) y _ hr)).symm]
  rw [add_zero, keep, joint, joint, mean_atop, mean_atop, machine, machine]
  by_cases al : m.Allows C n Qr y
  · rw [if_neg fun a => a.2 al, if_neg fun a => a.2 al, val_map, val_map]
    refine turn (Keys.sizes row) un sub y m c g' b.2 b.1 neat.1 tie al.2 b.1 g H _ _ (fun r => ?_) ?_
    · simp only [F]; split; exacts [one _, zero_le]
    · rintro ⟨a, m₁⟩ ⟨_, _⟩ b₁ g₁ g₁' H₁ ⟨⟨⟩, c₁, ⟨⟩, t₁⟩
      simp only [F]; split
      · next nt => exact (le a _ (_, b₁, g₁', H₁) ⟨nt, rfl, rfl, c₁, after_shade .., t₁⟩).trans_eq (add_zero _)
      · exact zero_le
  · rw [if_pos ⟨by norm_num, al⟩, val_stop]; exact (ind_neg nofun).trans_le zero_le

end Glaze.Game.Generated.Plants.Keyed
