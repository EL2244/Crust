import RobustTables.Proof.Boards.Defs

/-! # The steps on boards, from their parts -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open scoped ENNReal

theorem twice (n : ℕ) {ε : ℝ} : ENNReal.ofReal (2 * n * ε) = n * .ofReal ε + n * .ofReal ε := by
  rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem stepPads'_of (a : Pads') : StepPads' := fun p X C C' ε D ok rings sub card => (a p X C C' ε D ⟨ok, rings, sub, card⟩).1.le

theorem stepLocks'_of (a : Swap') (b : Forms') (c : Moves') (d : Rare') : StepLocks' := fun p X C C' ε D n ok rings sub card hD => by
  have F : Fine (R := X.R) C C' ε := ⟨ok, rings, sub, card⟩
  have pos : 0 ≤ ε := le_trans (by positivity) rings.large.1
  obtain ⟨e₁, e₂, o, calls⟩ := b p X C C' always D
  have r := d p X C C' ε _ _ F (calls n hD)
  obtain ⟨w, l⟩ := c p X C C' ε (absorb' D) F
  have s₁ := (a p X C' _ (o (absorb' D)).1).1
  have s₂ := (a p X C' _ (o (absorb' D)).2).2
  rw [truthful, truthful, e₁, e₂]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) ?_
  rw [twice, ← add_assoc]
  exact s₁.trans (add_le_add (w.trans (s₂.trans (add_le_add le_rfl r))) (l.trans r))

theorem stepShut_of (z : Pads') (a : Swap') (b : Forms') (c : Moves') (d : Rare') (e : Shuts) : StepShut :=
  fun p X C C' ε D n ok rings sub card hD => by
  have F : Fine (R := X.R) C C' ε := ⟨ok, rings, sub, card⟩
  have pos : 0 ≤ ε := le_trans (by positivity) rings.large.1
  obtain ⟨e₁, -, o, calls⟩ := b p X C C' always D
  obtain ⟨e₂, -, o', -⟩ := b p X C C' (shut C) D
  have r := (c p X C C' ε (absorb' D) F).2.trans (d p X C C' ε _ _ F (calls n hD))
  have s₁ := (a p X C' _ (o (absorb' D)).1).1
  have s₂ := (a p X C' _ (o' (absorb' D)).1).2
  have w : win₂' C' false (around' (probingO always (padO C C')) (absorb' D)) = win₂' C' false (around' (probingO (shut C) (padO C C')) (absorb' D)) := by
    rw [win_cells, win_cells, e p X C C' ε _ F]
  have l : lose₂' C' false (around' (probingO (shut C) (padO C C')) (absorb' D)) = lose₂' C' false (around' (probingO always (padO C C')) (absorb' D)) := by
    rw [lose_cells, lose_cells, e p X C C' ε _ F]
  obtain ⟨z₁, z₂⟩ := z p X C C' ε D F
  rw [z₁, z₂, and_self, truthful, strict, e₁, e₂]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) ?_
  rw [twice, ← add_assoc]
  exact s₁.trans (add_le_add (w.le.trans (s₂.trans (add_le_add le_rfl (l.le.trans r)))) r)

end RobustTables.Boards
