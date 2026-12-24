import Pingo.Game.Ramp.Vector
import Pingo.Coin.Proof.Rows
/-! The hidden sum of a deal, given what the proof hands out. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Common Common.Gauss Common.Subgaussian Pingo.Ramp JointTest Coin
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
theorem rows_N : ∀ ρ ∈ rows, ρ.N ≤ 25 := by decide
theorem loss_le {H : ℕ} (h : H ≤ 2 ^ 25) : ENNReal.ofReal (Real.exp (3 * H * delta 3)) ^ 2816 ≤ .ofReal (Real.exp (2⁻¹ ^ 210)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have d : delta 3 ≤ 2⁻¹ ^ 255 := delta_three_le.trans <| by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have h : (H : ℝ) ≤ 2 ^ 25 := by exact_mod_cast h
  have := mul_le_mul h d (delta_nonneg 3) (by positivity)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [mul_assoc]
  norm_num at this ⊢
  linarith

variable {U} in
theorem law (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hU : #U = ρ.f) (Ψ : K.Draw ρ → Pair → ℝ≥0∞) :
    let dealt := mean (K.draw ρ) fun d => Ψ (opened U d) (hidden U d)
    let fresh := mean (K.draw ρ) fun d =>
      mean (around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U (opened U d))) (Ψ (opened U d))
    dealt ≤ .ofReal (Real.exp (2⁻¹ ^ 210)) * fresh ∧ fresh ≤ .ofReal (Real.exp (2⁻¹ ^ 210)) * dealt := by
  have size := Coin.Proof.rowSizes.2 ρ row
  obtain ⟨-, -, tn, -⟩ := size.corrupt; obtain ⟨ft, at', -⟩ := size.active
  let P (V : Sets ρ.N (ρ.active - 1)) : Prop := U ⊆ V.1
  let Q (G : Sets ρ.N K.s) : Prop := Disjoint G.1 U
  let holds (G : {G // Q G}) (V : {V // P V}) : Prop := Disjoint V.1.1 G.1.1
  have cH : Fintype.card {V // P V} = (ρ.N - ρ.f).choose (holders ρ) := by
    have := card_between (subset_univ U) (k := ρ.active - 1) (by omega) P (fun _ => True) fun W => by simp [P]
    rw [filter_true, card_univ, card_univ, Fintype.card_fin, hU] at this
    rw [this, holders]; exact Nat.choose_symm_of_eq_add (by omega)
  have cM : Fintype.card {G // Q G} = (ρ.N - ρ.f).choose K.s := by
    have := card_between (empty_subset Uᶜ) (k := K.s) (by simp) Q (fun _ => True) fun W => by
      simp [Q, subset_compl_iff_disjoint_right]
    simpa [card_compl, hU] using this
  have hc (V) : #{G | holds G V} = (holders ρ).choose K.s := by
    have := card_between (empty_subset V.1.1ᶜ) (k := K.s) (by simp) Q (holds · V) fun W => by
      simp only [Q, holds, exists_prop, empty_subset, true_and, subset_compl_iff_disjoint_left]
      exact and_iff_right_of_imp fun h => (h.mono_left V.2).symm
    rw [this, card_compl, V.1.2, Fintype.card_fin, card_empty, holders]
    congr 1; omega
  have hr (G) : #{V | holds G V} = (ρ.N - K.s - ρ.f).choose (ρ.active - 1 - ρ.f) := by
    have := card_between (Y := G.1.1ᶜ) (subset_compl_iff_disjoint_left.2 G.2) (k := ρ.active - 1) (by omega) P (holds G) fun W => by
      simp [P, holds, subset_compl_iff_disjoint_right]
    rw [this, card_compl, G.1.2, Fintype.card_fin, hU]
  have : Nonempty {V // P V} := Fintype.card_pos_iff.1 (cH ▸ Nat.choose_pos (by unfold holders; omega))
  obtain ⟨-, -, v1, v2, w1, w2⟩ := keep.pos
  let join (b : {V // ¬ P V} → Pair) (m : {G // ¬ Q G} → Pair) (y : {G // Q G} → Pair) : K.Draw ρ :=
    ⟨fun V => if h : P V then 0 else b ⟨V, h⟩, fun G => ∑ V with Disjoint V.1 G.1, (if h : P V then 0 else b ⟨V, h⟩) +
      if h : Q G then y ⟨G, h⟩ else m ⟨G, h⟩⟩
  have split (F : K.Draw ρ → Pair → ℝ≥0∞) : mean (K.draw ρ) (fun d => F (opened U d) (hidden U d)) =
      mean (indep fun _ => wide K.piece) fun b => mean (indep fun _ => wide K.noise) fun m =>
        mean (indep fun _ => wide K.piece) fun p => mean (indep fun _ => wide K.noise) fun n =>
          F (join b m fun G => ∑ V with holds G V, p V + n G) (∑ V, p V) := by
    have (P : Sets ρ.N K.s → PMF Pair) (f : _ → Pair → Pair) :
        (indep fun G => f G <$> P G) = (indep P).map fun n G => f G (n G) := by simp only [indep_eq]; exact pi_map ..
    simp only [Pingo.Ramp.draw, this, mean_bind', mean_map, mean_pure']
    rw [mean_indep_split _ P]
    refine congrArg _ (funext fun b => ?_)
    rw [mean_congr _ fun p _ => mean_indep_split (fun _ : Sets ρ.N K.s => wide K.noise) Q _, mean_comm]
    refine congrArg _ (funext fun m => congrArg _ (funext fun p => congrArg _ (funext fun n => congrArg₂ _ ?_ ?_)))
    · refine congrArg₂ _ (funext fun V => ?_) (funext fun G => ?_)
      · by_cases h : P V <;> simp [h, show (U ⊆ V.1) = P V from rfl]
      · dsimp only
        rw [sum_glue P, add_assoc]
        refine congrArg _ ?_
        split_ifs with h
        · rfl
        · rw [filter_false_of_mem fun V _ (e : Disjoint V.1.1 G.1) => h (e.mono_left V.2).symm, sum_empty, zero_add]
    · simp only [hidden]
      rw [sum_glue P, sum_eq_zero fun V hV => dif_pos (mem_filter.1 hV).2, zero_add, filter_true_of_mem fun V _ => V.2]
  have mid (b m y) : centre U (join b m y) =
      ((K.onRow ρ gain).1 • (real (∑ G, y G)).1, (K.onRow ρ gain).2 • (real (∑ G, y G)).2) := by
    have : ∑ G with Disjoint G.1 U, ((join b m y).est G - ∑ V with Disjoint V.1 G.1, (join b m y).piece V) = ∑ G, y G := by
      simp only [join, add_sub_cancel_left]
      rw [sum_glue Q, sum_eq_zero fun V hV => dif_pos (mem_filter.1 hV).2, zero_add, filter_true_of_mem fun V _ => V.2]
    simp only [centre, this]
  have key (b m) := vector (v := (K.piece.1, K.piece.2)) (w := (K.noise.1, K.noise.2)) hc hr (Nat.cast_pos.2 v1) (Nat.cast_pos.2 v2)
    (Nat.cast_pos.2 w1) (Nat.cast_pos.2 w2) keep.least.1 keep.least.2 fun y => Ψ (join b m y)
  have k := loss_le (H := (ρ.N - ρ.f).choose (holders ρ)) ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right two_pos (by have := rows_N ρ row; omega)))
  simp only [cH, cM] at key
  intro dealt fresh
  have e := split fun o _ => mean (around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U o)) (Ψ o)
  simp only [mid] at e
  simp only [dealt, fresh, split Ψ, e, ← mean_mul (indep fun _ : {V // ¬ P V} => wide K.piece),
    ← mean_mul (indep fun _ : {G // ¬ Q G} => wide K.noise)]
  exact ⟨mean_mono _ fun b _ => mean_mono _ fun m _ => (key b m).1.trans (mul_le_mul_left k _),
    mean_mono _ fun b _ => mean_mono _ fun m _ => (key b m).2.trans (mul_le_mul_left k _)⟩
end Pingo.Game.Ramp
