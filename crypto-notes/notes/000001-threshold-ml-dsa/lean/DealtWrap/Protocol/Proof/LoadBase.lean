import DealtWrap.Protocol.Proof.DealerBase
/-! # Loading: what a share sends, and the first step -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S}

theorem check_withKey (A t D) (σ : SetShare) (κ : Nine) : check A t D (σ.withKey κ) = κ + check A t D (σ.withKey 0) := by
  rw [check, check]
  exact congrArg (κ + ·) (zero_add _).symm
attribute [local irreducible] check
namespace Ring
variable (p : Ring S)
theorem bare_key (i) : (p.bare g i).withKey 0 = p.bare g i := rfl
theorem raw_check (D i) : check g.A g.t D (p.raw g i) =
    (p.vector i).elim (p.hs.2 i).1.2.2.2.1 (fun D => p.G.check i - check g.A g.t D (p.bare g i)) + check g.A g.t D (p.bare g i) := by
  rw [raw, check_withKey, bare_key]
theorem check_totalAt (D κ) : check g.A g.t D (p.totalAt g κ) = κ + check g.A g.t D (p.totalAt g 0) :=
  check_withKey g.A g.t D (p.totalAt g 0) κ
theorem check_star (D) : check g.A g.t D (p.share g p.G.star) =
    p.key g + check g.A g.t D (p.totalAt g 0) - check g.A g.t D (p.others g) := by
  rw [share, if_pos rfl, check_sub, total, check_totalAt]
/-- A member that holds a vector sends the message that the simulator keeps. -/
theorem check_held {i D} (h : p.vector i = some D) : check g.A g.t D (p.share g i) = p.G.check i := by
  by_cases e : i = p.G.star
  · subst e
    rw [check_star, key, h, Option.elim_some]; abel
  · rw [share, if_neg e, raw_check, h, Option.elim_some, sub_add_cancel]
/-- On the true vector all products vanish. -/
theorem check_total (good : g.Good) : check g.A g.t p.G.D (p.totalAt g 0) = 0 := by
  rw [totalAt, check_true]
  simp only [sub_sub_cancel, checked_key g.A good.short, zero_smul, sum_const_zero, add_zero]
theorem point_share (good : g.Good) {σ n} (v : SetInv g σ n p.G) {i} (hi : i ∈ honest p.G.members) :
    weight p.G.members i • g.points i + (p.share g i).1.2.2.1 = p.G.point i := by
  by_cases e : i = p.G.star
  · subst e
    have r : (p.share g p.G.star).1.2.2.1 = p.G.D - 4 - modq g.s.1 - (p.G.outside.1.2.2.1 +
        ∑ l ∈ (honest p.G.members).erase p.G.star, (p.G.point l - weight p.G.members l • g.points l)) := by
      rw [share, if_pos rfl, others]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum]
      rfl
    have J := good.joins p.G.members v.size
    rw [← sum_inter_add_sum_sdiff p.G.members S.corrupt, ← add_sum_erase (p.G.members \ S.corrupt) _ hi] at J
    rw [r, v.sum, ← add_sum_erase _ _ hi, sum_sub_distrib, ← J, honest]
    abel
  · rw [share, if_neg e]
    exact add_sub_cancel ..
end Ring

theorem answers_point (i : Party S) (n) : Answers (.point i n) := by
  intro g N good k j inv F F' _ H
  refine both_idle inv H _ (fun h => ?_) rfl
  refine congrArg (fun r => (pure (r, (j.real g h).1) : Prog _ _ _)) ?_
  rw [sets_real]
  rcases e : j.1.sets n with _ | G
  · rfl
  · simp only [Option.map_some, Option.filter_some, Ring.real]
    split_ifs with c
    · exact congrArg some (Ring.point_share ⟨G, j.1.log.vector n, h.1 n⟩ good (inv.sets n G e) (of_decide_eq_true c).1)
    · rfl
end DealtWrap.Protocol
