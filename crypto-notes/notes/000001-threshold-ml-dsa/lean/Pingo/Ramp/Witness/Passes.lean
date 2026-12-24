import Pingo.Ramp.Main
import Pingo.Squares.Witness.Shape
import Pingo.Witness.Ramp

/-! # Pingo: a deal can pass the key check in integers, and the coverings are needed

On each row Shape passes on the rest zero. So the premises on the dealer hold on the twelve rows, at a factor `R` that is only finite. The
controls drop a listed set, take one permutation for all coefficients, and let the corrupt parties lie in no listed set. -/
noncomputable section
namespace Pingo.Ramp.Witness
open Classical Finset Common Coin JointTest Relation Squares Squares.Witness
variable {ρ : Row}

theorem zero_spreads (row : ρ ∈ rows) (D : ℤ) : Spread ρ (program ρ D 0) := by
  have hδ := Scores.Proof.delta_mem
  have ϖ : varpi ≤ 6051200 := by rw [varpi, div_le_iff₀ Scores.Proof.delta_pos]; linarith [hδ.1]
  have ϖ0 := Squares.varpi_pos
  have sizes : ∀ ρ ∈ rows, 2 * 1200 ^ 2 ≤ variance ρ true ∧ 64 * 1183 ^ 2 ≤ variance ρ false ∧ 60000 ≤ ρ.Bt := by decide +kernel
  obtain ⟨v1, v2, B⟩ := sizes ρ row
  have ω : reserve ρ ≤ 1 / 2 := by
    have v1 := (Int.cast_le (R := ℝ)).2 v1; have v2 := (Int.cast_le (R := ℝ)).2 v2
    push_cast at v1 v2
    exact max_le (by rw [div_le_iff₀ (by linarith)]; linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have b1 : ⌈varpi ^ 2 / (1 - reserve ρ)⌉ ≤ 2 ^ 47 := Int.ceil_le.2 (by rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith)
  have b0 : 0 ≤ ⌈varpi ^ 2 / (1 - reserve ρ)⌉ := Int.ceil_nonneg (div_nonneg (sq_nonneg _) (by linarith))
  have b2 : ⌈2 ^ 22 * varpi⌉ ≤ 2 ^ 45 := Int.ceil_le.2 (by push_cast; linarith)
  have l : load ρ 0 D = 0 := funext fun t => by simp [load, energy, spin]
  have e (k) : goal ρ 0 D k = max (isqrt (512 * ⌈varpi ^ 2 / (1 - reserve ρ)⌉ / 2 ^ 56) + 1) ⌈2 ^ 22 * varpi⌉ := by
    simp [goal, l, atRoots]
  generalize ⌈varpi ^ 2 / (1 - reserve ρ)⌉ = X at *
  have a2 : isqrt (512 * X / 2 ^ 56) < 2 := isqrt_lt (by omega) (by norm_num) (by omega)
  have a3 := isqrt_nonneg (512 * X / 2 ^ 56)
  obtain ⟨k1, k2, k3⟩ := shaped_flat e (by omega) (by omega)
  rw [show program ρ D 0 = shaped ρ 0 D by simp [program, Pi.zero_def]]
  have w : ∀ t, t ≠ 0 → Relation.whole (shaped ρ 0 D) t = 0 := fun t ht => by
    have : t.val ≠ 0 := fun e => ht (Fin.ext e)
    unfold Relation.whole
    split_ifs
    · exact k1 _ fun e => this (congrArg Fin.val e)
    · rw [k1 _ fun e => by have := congrArg Fin.val e; simp at this; omega, neg_zero]
    · rfl
  have w0 : Relation.whole (shaped ρ 0 D) 0 = shaped ρ 0 D 0 := rfl
  have k4 := mul_le_mul (show shaped ρ 0 D 0 ≤ 8193 by omega) (show shaped ρ 0 D 0 ≤ 8193 by omega) k2 (by norm_num)
  simp only [Spread, spin_flat w w, w0, if_true, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq',
    mem_univ, sub_self, mul_zero]
  exact ⟨by nlinarith [show (60000 : ℤ) ≤ ρ.Bt by exact_mod_cast B], sq_nonneg _⟩
theorem rate {α : Type} {p : PMF α} {E : α → Prop} (h : ∃ d ∈ p.support, E d) : ∃ R, (p.toOuterMeasure {d | E d}).toReal * R = 1 :=
  ⟨_, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 (h.imp fun _ h => h.symm), mean_ind _ _ ▸ mean_ind_ne_top _ _⟩)⟩

/-- On each row on a ramp and for each set of at most `f` parties, the premises on the key in `CheckedSized` and `CheckedLooped` hold. -/
theorem ramp_checked (row : ρ ∈ rows) (ramp : ρ.key = .ramp) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) :
    let deal := (rampOf ρ).deal ρ (program ρ (1024 * scale ρ))
    ∃ (U : Finset (Fin ρ.N)) (R : ℝ), C ⊆ U ∧ #U = ρ.f ∧ (rampOf ρ).Roomy ρ premise ∧ (∃ d ∈ deal.support, Spreads ρ d) ∧
      (deal.toOuterMeasure {d | Spreads ρ d}).toReal * R = 1 := by
  intro deal
  have room := embeds.2 ρ row ramp premise (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num))
    (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num))
  obtain ⟨-, -, v1, v2, w1, w2⟩ := room.1.pos
  have zero {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) : wide x 0 ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  have some : ∃ d ∈ deal.support, Spreads ρ d := by
    refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨⟨0, 0⟩, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, rfl⟩, fun A _ i hi => ?_⟩
    · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => zero v1 v2
    · rw [PMF.mem_support_iff, indep_apply]
      exact prod_ne_zero_iff.2 fun _ _ => by simpa [Game.Ramp.map_add_apply] using zero w1 w2
    · let d : (rampOf ρ).Draw ρ := ⟨0, 0⟩
      have r : (d.part (program ρ (1024 * scale ρ)) i A).rest = 0 := funext₂ fun p k => by simp [Draw.part, d, Game.Ramp.coeff_zero]
      exact (congrArg (Spread ρ) ((congrArg Part.kappa (if_pos hi)).trans (congrArg (program ρ _) r))).mpr (zero_spreads row _)
  obtain ⟨U, hC, hU⟩ := exists_superset_card_eq few (by
    have := (Coin.Proof.rowSizes.2 ρ row).corrupt; rw [Fintype.card_fin]; omega)
  exact (rate some).elim fun R h => ⟨U, R, hC, hU, room, some, h⟩
/-- The same on the two rows on a covering, for all permutations. -/
theorem cover_checked (row : ρ ∈ rows) (cover : ρ.key = .covering) (turn) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) :
    let K := listedCover ρ turn (program ρ (scale ρ))
    ∃ (x : _ → K.ι) (R : ℝ), (∀ c, C ⊆ K.lack (x c) c) ∧ (K.deal.toOuterMeasure {d | Spreads ρ d}).toReal * R = 1 := by
  intro K
  have some : ∃ d ∈ K.deal.support, Spreads ρ d := by
    refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨0, ?_, rfl⟩, fun A _ i hi => ?_⟩
    · rw [PMF.mem_support_iff, Cover.draw, indep_apply]
      refine prod_ne_zero_iff.2 fun _ _ => ?_
      rw [each_apply]
      exact prod_ne_zero_iff.2 fun _ _ => (PMF.mem_support_map_iff _ _ _).2 ⟨4, PMF.mem_support_uniformOfFintype _, rfl⟩
    · refine (congrArg (Spread ρ) ?_).mpr (zero_spreads row (scale ρ))
      simp [Cover.store, hi, K, listedCover, Pi.zero_def]
  obtain ⟨x, hx⟩ := (coverKey ρ (Pingo.Witness.few_signers row) Pingo.Witness.still K C row few (listed ρ row cover turn).2.2.1).1
  exact (rate some).elim fun R h => ⟨x, R, hx, h⟩

/-- Control: without its first set, each list misses a set of `f` parties. -/
theorem first_needed : (∀ u, u.val ≠ 0 → ¬ {1, 2, 7} ⊆ Proof.listedAt 10 u) ∧ ∀ u, u.val ≠ 0 → ¬ {2, 3, 4, 6} ⊆ Proof.listedAt 13 u := by
  decide +kernel
/-- Control: if the parties of `C` lie in the image of no listed set at the coefficient `c`, their stores fix this coefficient of the key. -/
theorem uncovered_gives {N : ℕ} (K : Cover N) {C : Finset (Fin N)} {c} (h : ∀ u, ¬ C ⊆ K.lack u c) {s s' : K.Values}
    (same : ∀ i ∈ C, K.store s i = K.store s' i) : (∑ u, s u) c = (∑ u, s' u) c := by
  have back (y : Common.Vec 11 ℤ) : (Part.holding (parts y)).rest c.divNat c.modNat = y c := by
    unfold Part.holding Pieces.coeff parts
    simp only
    split_ifs with h <;> exact congrArg _ (congrArg _ (Fin.ext (by
      have := h; simp only [Fin.coe_divNat, Fin.coe_modNat] at this ⊢; omega)))
  simp only [Finset.sum_apply]
  rw [← sum_fiberwise_of_maps_to (g := (K.lack · c)) fun u hu => mem_image_of_mem (K.lack · c) hu,
    ← sum_fiberwise_of_maps_to (f := (s' · c)) (g := (K.lack · c)) fun u hu => mem_image_of_mem (K.lack · c) hu]
  refine sum_congr rfl fun W hW => ?_
  obtain ⟨u, -, rfl⟩ := mem_image.1 hW
  obtain ⟨i, hi, out⟩ := not_subset.1 (h u)
  have := congrArg (fun x => (x (K.lack u c)).rest c.divNat c.modNat) (same i hi)
  simp only [Cover.store, if_neg out, back] at this
  exact_mod_cast this
/-- Control: with the identity at all coefficients, a rest puts the weight `1/|A \ U|` on the value of each listed set `U` without its holder.
The values are independent with one variance, and the squared weights of some rests sum to 4/3 and 235/144. -/
theorem one_turn : (∀ ρ shape s (i : Fin ρ.N) A, i ∈ A → ∀ p k, ((listedCover ρ (fun _ => 1) shape).store s i A).rest p k =
      ∑ u with i ∉ Proof.listedAt ρ.N u, 1 / (#(A \ Proof.listedAt ρ.N u) : ℝ) * s u (finProdFinEquiv (p, k))) ∧
    ∑ u with 9 ∉ Proof.listedAt 10 u, (1 / #({1, 2, 4, 5, 6, 7, 9} \ Proof.listedAt 10 u) : ℚ) ^ 2 = 4 / 3 ∧
    ∑ u with 0 ∉ Proof.listedAt 13 u, (1 / #({0, 2, 3, 6, 7, 8, 9, 10, 12} \ Proof.listedAt 13 u) : ℚ) ^ 2 = 235 / 144 := by
  refine ⟨fun ρ shape s i A hi p k => ?_, by decide +kernel⟩
  have e (u c) : (listedCover ρ (fun _ => 1) shape).lack u c = Proof.listedAt ρ.N u := map_refl
  simp only [Cover.store, if_pos hi, e, one_div_mul_eq_div]
  exact sum_congr (congrArg (@filter _ _ · _) (Subsingleton.elim _ _)) fun _ _ => rfl
/-- The shuffle on the first bytes of SHAKE256 at the place 0 of the first row and the place 3 of the second gives the permutations of the
function `permutation` in `code/calc/variants/_shared_keys.py`. Bytes and permutations are typed values from that function, which Lean does not run. Both streams skip a byte. -/
theorem shuffle_vectors :
    List.ofFn (shuffle 9 [250, 174, 92, 68, 232, 124, 58, 199, 158, 27, 127] (1 : Equiv.Perm (Fin 10))) = [0, 6, 8, 5, 3, 7, 1, 9, 2, 4] ∧
    List.ofFn (shuffle 12 [45, 133, 30, 244, 168, 132, 74, 252, 23, 98, 89, 63, 195, 235] (1 : Equiv.Perm (Fin 13))) =
      [2, 10, 0, 11, 3, 5, 7, 9, 12, 4, 8, 1, 6] := by decide +kernel
end Pingo.Ramp.Witness
