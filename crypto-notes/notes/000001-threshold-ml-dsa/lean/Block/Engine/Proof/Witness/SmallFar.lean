import Block.Engine.Proof.Witness.SmallNull
import Moulin.Proof.Engine.FactsCong
import MoulinUnaided.Proof.EngineWitness.SmallFar
open Shared.Games.Engine MoulinBlock.Engine Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (cen_eq_zero_iff cong_pos natAbs_le_size)
export MoulinUnaided.Engine (Witness.Small.far_mem_wide Witness.Small.mem_value)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset
open Moulin.Sampler (c m r weights)
open Shared.Games.Engine (sizeOf signed one_le_Z draw_apply c_succ c_anti size_low size_high)
variable {G : Setup}

theorem can_far (i : ℕ) (l : ℕ := 0) : Can (portLaw false) (MoulinBlock.Engine.draw (G := G) (.wide i l)) ((weights i l).sum * 96) := by
  rw [Can, ← lawD_eq, lawD_draw, Dist.pmf_wide]; exact mem_value far_mem_wide _
attribute [local irreducible] poly co In elt family
def farTape (a b : ℤ) (y : ℤ := 0) : Tape G :=
  ⟨⟨0, 0, 0, 0, 0, ![fun _ => y, 0, fun _ => a], 0, 0, 0⟩, 0, 0, 0, fun | .ck => b | _ => 0, 0, 0, 0, 0⟩
theorem can_farTape (j : Party G) {blk : Bool} {a b y : ℤ} (ha : Can (portLaw false) (MoulinBlock.Engine.draw (G := G) (.wide 6 0)) a)
    (hb : Can (portLaw false) (MoulinBlock.Engine.draw (G := G) (.wide 3 0)) b)
    (hy : Can (portLaw false) (MoulinBlock.Engine.draw (G := G) (projMask blk)) y) : farTape a b y ∈ (lawD false (taped j blk)).support := by
  rw [lawD_eq]
  have six {p : PartyProg G ℤ} (h : Can (portLaw false) p 0) :
      Can (portLaw false) (family fun _ : Fin 2 => family fun _ : Fin 1 => elt 1 p) 0 := Can.family fun _ => can_ones h
  have hx : Can (portLaw false) (drawn j blk) (farTape a b y).x := by
    refine Can.bind _ (can_secrets j _ (can_draw_zero _)) (Can.bind _ (can_ones (can_draw_zero _))
      (Can.bind _ (can_ones (can_draw_zero _)) (Can.bind _ (can_ones (can_draw_zero _))
      (Can.bind (![fun _ => y, 0, fun _ => a] : Fin 3 → Fin 256 → ℤ) (Can.family fun i => Can.family fun _ => ?_)
      (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_cube_zero (by norm_num))
      (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_draw_zero _)
      (Can.bind 0 (Can.family fun _ => Can.elt_zero (by norm_num) (Can.below ⟨le_rfl, by norm_num⟩))
      (Can.bind 0 (can_loose rfl) (Can.of_eq ?_)))))))))
    · fin_cases i
      exacts [hy, can_draw_zero _, ha]
    have h (c : ℕ) : nth (nth (fun _ : Fin 3 => (moved 0 0 : Fin 8 → ℤ)) ((c - 12) / 8)) ((c - 12) % 8) = 0 := by
      rw [funext moved_zero]
      unfold nth
      split_ifs <;> rfl
    simp only [farTape, FirstDraws.mk.injEq, true_and, and_true]
    refine ⟨funext fun x => by cases x <;> simp, funext fun c => ?_⟩
    simp [h, co_zero]
  have hm : Can (portLaw false) (secrets j (.wide 3 0)) ((farTape (G := G) a b y).mw, 0) := by
    refine Can.bind _ (Can.family fun x => ?_) (Can.bind _ (Can.family fun x => can_if (stride_dvd_line x) _ _) (Can.pure _))
    cases x with
    | ck =>
      refine can_pos trivial (Can.elt one_pos (In_all _) fun i _ => ?_)
      change Can _ _ (co (b : O) i)
      rw [co_intCast]
      split_ifs
      · exact hb
      · exact can_draw_zero _
    | _ => exact can_if (stride_dvd_part _) _ _
  exact Can.bind _ hx (Can.bind _ (six (can_draw_zero _)) (Can.bind 0 (Can.unif _) (Can.bind _ (can_ones (can_draw_zero _))
    (Can.bind _ hm (Can.bind _ (six (can_cube_zero (by norm_num))) (Can.bind _ (six (can_draw_zero _)) (Can.pure _)))))))
theorem far_first (D : Scene G) (y : ℤ) (r : Fin 256) : (farTape (G := G) 0 0 y).pr D 0 r = y := by
  have : D.proj ((farTape (G := G) 0 0 y).v D) 0 r = 0 := by
    refine sum_eq_zero fun s hs => sum_eq_zero fun n _ => ?_
    clear hs
    have h0 : (farTape (G := G) 0 0 y).v D s = 0 := by
      cases s
      case ph k =>
        show (0 : O) - cen π0 (pos Q (D.s.a k * 0 + 0)) = 0
        rw [mul_zero, add_zero, cen_eq_zero_iff.2 ((cong_pos Q 0).of_dvd (by norm_num)), sub_zero]
      all_goals rfl
    rw [h0, co_zero, mul_zero]
  rw [Tape.pr, Pi.add_apply, Pi.add_apply, this, add_zero]
  rfl
theorem _root_.MoulinBlock.Engine.Witness.ownNeeded : OwnNeeded := fun G j blk => by
  refine ⟨⟨_, can_farTape j (can_far 6) (can_draw_zero _) (can_draw_zero _), fun D h => ?_⟩, ?_,
    _, can_farTape j (can_draw_zero _) (can_far 3) (can_draw_zero _), fun D c => ⟨fun r n _ => ?_, fun h => ?_⟩⟩
  · have e (r : Fin 256) : (farTape (G := G) ((weights 6 0).sum * 96) 0).pr D 2 r = 15456 * 96 := by
      have : D.proj ((farTape (G := G) ((weights 6 0).sum * 96) 0).v D) 2 r = 0 := by
        refine sum_eq_zero fun s hs => sum_eq_zero fun n _ => ?_
        have h1 := (mem_filter.1 hs).2
        have h0 : (farTape (G := G) ((weights 6 0).sum * 96) 0).v D s = 0 := by
          cases s
          case ph => exact absurd h1.1 (by norm_num)
          all_goals rfl
        rw [h0, co_zero, mul_zero]
      rw [Tape.pr, Pi.add_apply, Pi.add_apply, this, add_zero]
      rfl
    have : ∑ r, (farTape (G := G) ((weights 6 0).sum * 96) 0).pr D 2 r ^ 2 ≤ (1 : ℕ) ^ 2 * (3 * 2 ^ 42) := h 2
    simp only [e, sum_const, card_univ, Fintype.card_fin] at this
    exact absurd this (by decide)
  · cases blk <;> refine ⟨_, can_farTape j (can_draw_zero _) (can_draw_zero _) (can_far _ _), fun D => ?_⟩ <;>
      simp only [far_first, sum_const, card_univ, Fintype.card_fin] <;> decide +kernel
  · simp [farTape, Tape.os, Tape.on, co_zero, Moulin.Engine.Inner]
  · have h1 : size ((farTape (G := G) 0 ((weights 3 0).sum * 96)).z (challenge c) .ck) ≤ 4600 * 1 := h.1.2.2.2.1
    have e : (farTape (G := G) 0 ((weights 3 0).sum * 96)).z (challenge c) .ck = ((4608 : ℤ) : O) := by
      show (((weights 3 0).sum * 96 : ℤ) : O) + challenge c • (0 : O) = _
      rw [smul_zero, add_zero]; rfl
    have := natAbs_le_size ((4608 : ℤ) : O) 0
    rw [co_intCast, if_pos rfl] at this
    rw [e] at h1
    omega
end MoulinBlock.Engine.Witness.Small
