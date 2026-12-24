import Ml87.Pingo.Statement.Base.Keys
-- A copy of `Pingo.Game.Ramp.Law`, cut to what is used here.
/-! The hidden sum of a deal, given what the proof hands out. -/
set_option exponentiation.threshold 500
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Common Common.Gauss Pingo.Ramp JointTest Coin
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ}

theorem card_between {N k : ℕ} {X Y : Finset (Fin N)} (h : X ⊆ Y) (hk : #X ≤ k) (P : Sets N k → Prop) (Q : {W // P W} → Prop)
    [Fintype {W // P W}] [DecidablePred Q] (e : ∀ W, (∃ h : P W, Q ⟨W, h⟩) ↔ X ⊆ W.1 ∧ W.1 ⊆ Y) :
    #{W | Q W} = (#Y - #X).choose (k - #X) := by
  rw [← card_filter_powersetCard_subset X Y k h hk]
  refine card_bij (fun W _ => W.1.1) (fun W hW => ?_) (fun _ _ _ _ e => Subtype.ext (Subtype.ext e)) fun W hW => ?_
  · have := (e W.1).1 ⟨W.2, (mem_filter.1 hW).2⟩
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨this.2, W.1.2⟩, this.1⟩
  · obtain ⟨hW, hX⟩ := mem_filter.1 hW
    obtain ⟨p, q⟩ := (e ⟨W, (mem_powersetCard.1 hW).2⟩).2 ⟨hX, (mem_powersetCard.1 hW).1⟩
    exact ⟨⟨_, p⟩, mem_filter.2 ⟨mem_univ _, q⟩, rfl⟩
theorem sum_glue {ι M : Type} [Fintype ι] [AddCommMonoid M] (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] (p : {i // P i} → M)
    (b : {i // ¬ P i} → M) : ∑ i with Q i, (if h : P i then p ⟨i, h⟩ else b ⟨i, h⟩) =
      ∑ i with Q i, (if h : P i then 0 else b ⟨i, h⟩) + ∑ j ∈ univ.filter fun j : {i // P i} => Q j, p j := by
  simp only [sum_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype P, ← Fintype.sum_subtype_add_sum_subtype P fun i => if Q i then _ else 0]
  simp [fun i : {i // P i} => i.2, fun i : {i // ¬ P i} => i.2, add_comm]

variable (U : Finset (Fin ρ.N))
/-- The draw with the hidden pieces struck out, their sum, and the centre of this sum. -/
def opened (d : K.Draw ρ) : K.Draw ρ := ⟨fun V => if U ⊆ V.1 then 0 else d.piece V, d.est⟩
def hidden (d : K.Draw ρ) : Pair := ∑ V with U ⊆ V.1, d.piece V
def centre (o : K.Draw ρ) : RealPair :=
  let y := real (∑ G with Disjoint G.1 U, (o.est G - ∑ V with Disjoint V.1 G.1, o.piece V))
  ((K.onRow ρ gain).1 • y.1, (K.onRow ρ gain).2 • y.2)
theorem total_eq (d : K.Draw ρ) : d.total = hidden U d + (opened U d).total := by
  simp only [Draw.total, hidden, opened, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun V _ => by split_ifs <;> simp
theorem delta_four_le : delta 4 ≤ 2⁻¹ ^ 400 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  refine (delta_le_rpow (k := 400) (by norm_num) (by nlinarith) (by nlinarith)).trans (le_of_eq ?_)
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; norm_num
theorem loss_lt {H : ℕ} (h : H ≤ 2 ^ 25) : 3840 * (3 * H * delta 4) < 2⁻¹ ^ 300 := by
  have h : (H : ℝ) ≤ 2 ^ 25 := by exact_mod_cast h
  have := mul_le_mul h delta_four_le (delta_nonneg 4) (by positivity)
  rw [mul_assoc]
  norm_num at this ⊢
  linarith
theorem loss_le {H : ℕ} (h : H ≤ 2 ^ 25) : ENNReal.ofReal (Real.exp (3 * H * delta 4)) ^ 3840 ≤ .ofReal (Real.exp (2⁻¹ ^ 300)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by exact_mod_cast (loss_lt h).le))

end Pingo.Game.Ramp
