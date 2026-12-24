import Ml87.Glaze.Groups.Proof.Pool.SimDefs
import Ml87.Glaze.Centred.Game.Proof.Pool.SimTop
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameRead
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameLoops
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimTools` for keys on small groups.
/-! # Couplings up to a flag, and flags that stay up -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
export Glaze.Game.Hybrid (Coupled.bind' coupled_run under_keeps leaves_bind leaves_map leaves_map' leaves_pure coupled_maps coupled_mono
  coupled_support peek mem_peek ro_peek Grows Grows.refl Grows.put Till Stays Till.mono Till.pure Till.map Till.left Till.of_eq Sim Sim.pure Sim.seq
  Sim.each Sim.next lawWith_each_pure lawWith_under peek_eq ro_eq lawWith_cell coupled_each lawWith_each_grow lawWith_each_fixed Alike)
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))
/-- The flags of the tosses, and those of the base. -/
def TossSt.Bad (s : TossSt Γ) : Prop := s.early ∨ s.reused ∨ s.tied
def BaseSt.Bad (s : BaseSt Γ) : Prop := s.2.1.dup ∨ s.2.2.Bad
theorem toss_stays (set : Bool) (x : TossOp Γ) (s : TossSt Γ) (h : s.Bad) : ∀ r ∈ (tossHost set x s).support, r.2.Bad := by
  intro r hr
  rcases x with z | ⟨id, tr, B, l, sd, off⟩
  · cases z
    case tie seed l =>
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      unfold TossSt.Bad at *; simp only; tauto
    case turn | shifts =>
      simp only [tossHost] at hr
      split at hr
      · split_ifs at hr
        · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact h
        · (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h)
      · (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h)
    all_goals (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h)
  · simp only [tossHost] at hr
    split_ifs at hr
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      unfold TossSt.Bad TossSt.fixed at *; simp only; tauto
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
theorem sec_stays (x : SecOp Γ) (s : SecSt Γ) (h : s.dup) : ∀ r ∈ (secHost x s).support, r.2.dup := by
  intro r hr
  cases x
  case ask z =>
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact .inl h
  case make n =>
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact .inl h
  case «show» n => obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  all_goals (rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h)
theorem base_stays (priv set : Bool) (x) (s : BaseSt Γ) (h : s.Bad) : ∀ r ∈ (base C priv set x s).support, r.2.Bad := by
  intro r hr
  rcases x with x | x | x | x <;> obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [h, h, h.imp_left (sec_stays x _ · w hw), h.imp_right (toss_stays set x _ · w hw)]
/-- The flag on nodes stays up in each step of the upper layer. -/
theorem upper_clash (Qa : ℕ) (x : Mid Γ) (s : Up Γ) (h : s.clash) : Leaves (·.2.clash) (upper ν C Qa x s) := by
  have done (tr id p) (s : Up Γ) (h : s.clash) : Leaves (·.clash) (completing C tr id p s) := by
    refine leaves_bind fun seen => ?_
    split_ifs
    · exact leaves_bind fun _ => h
    · exact h
  cases x
  case ideal c x =>
    simp only [upper]
    split_ifs
    · split
      · exact leaves_map fun _ => h
      · cases c
        · exact h
        · exact leaves_map fun _ => h
      · exact leaves_map' (leaves_map fun _ => h)
    · exact h
  case ask i sent x =>
    simp only [upper]
    split_ifs
    · exact h
    · cases x
      case toss | name => simp only [asking]; exact h
      case join id S B =>
        simp only [asking]
        split_ifs
        · refine leaves_bind fun a => ?_
          cases a
          · exact h
          · exact leaves_bind fun _ => h
        · exact h
      all_goals
        simp only [asking]
        generalize s.seats i _ = o
        rcases o with _ | p
        all_goals (try dsimp only)
        all_goals (try split_ifs)
        all_goals first
          | exact h
          | exact leaves_map fun _ => h
          | exact leaves_bind fun _ => leaves_bind fun _ => h
          | exact leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ => Or.inl h
          | (refine leaves_bind fun _ => leaves_bind fun _ => ?_
             split_ifs <;> exact leaves_bind fun _ => leaves_pure (by split_ifs <;> exact h))
  case pool i tr id x =>
    simp only [upper]
    split_ifs
    · exact h
    · cases s.seats i id
      · exact h
      · cases x <;> simp only [Option.elim_some, pooling] <;> first
          | exact h
          | (split_ifs <;> first
              | exact h
              | (refine leaves_map fun o => ?_; cases o <;> exact h)
              | exact leaves_map' (done _ _ _ _ h)
              | exact leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ => leaves_map' (done _ _ _ _ h)
              | (refine leaves_bind fun _ => ?_
                 split_ifs <;> repeat first | exact h | refine leaves_bind fun _ => ?_))
          | (refine leaves_bind fun _ => ?_
             split_ifs
             · refine leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ => ?_
               split_ifs <;> repeat first | exact h | refine leaves_bind fun _ => ?_
             · exact h)
  all_goals first | exact h | exact leaves_map fun _ => h
theorem flat_stays (Qa : ℕ) (priv set split : Bool) (x : Mid Γ) (s) (h : s.1.clash ∨ s.2.2.Bad) :
    ∀ r ∈ (flat ν C Qa priv set split x s).support, r.2.1.clash ∨ r.2.2.2.Bad := by
  intro r hr
  rcases h with h | h
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact .inl (lawWith_leaves (upper_clash ν C Qa x s.1 h) _ w hw)
  · exact .inr (under_keeps (P := fun t : CoinSt Γ × BaseSt Γ => t.2.Bad)
      (fun y t ht => under_keeps (P := BaseSt.Bad) (base_stays C priv set) y t ht) x s h r hr)
/-- A flag below the caller. -/
def Below.Bad (s : Below Γ) : Prop := s.2.1.clash ∨ s.2.2.2.Bad
theorem top_stays (Qa : ℕ) (x) (s : Below Γ) (h : s.Bad) : ∀ r ∈ (topHost ν C Qa x s).support, r.2.Bad := by
  intro r hr
  rcases x with x | x <;> obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [flat_stays ν C Qa _ _ _ x s.2 h w hw, h]
theorem left_stays (Qa Qs : ℕ) (k) (x) (s : Left Γ ν) (h : s.Bad) : ∀ r ∈ (left ν C Qa Qs k x s).support, r.2.Bad :=
  under_keeps (P := Below.Bad) (top_stays ν C Qa) x s h

end Glaze.Game.Joined.Hybrid
