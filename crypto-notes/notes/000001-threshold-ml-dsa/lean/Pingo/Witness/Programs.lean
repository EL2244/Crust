import Pingo.Programs.Main
import Pingo.Witness.Written
import Pingo.Squares.Witness.Shape

/-! # Pingo: the premises of the claims under the integer programs can be met -/
noncomputable section
namespace Pingo.Witness
open Classical Finset Common Common.Threshold Coin Relation Ramp Game.Ramp Squares Squares.Witness Looped
variable {ρ : Row}

/-- The rest zero passes with the `κ` that Shape gives. -/
theorem zero_passes (row : ρ ∈ rows) {D : ℤ} (D0 : 0 < D) : Part.Passes ρ ⟨0, 0, shapeRule ρ D 0⟩ := by
  have z : shapeRule ρ D 0 = shaped ρ 0 D := by
    rw [shapeRule]; congr 1; funext j t; simp
  have key := (shaped' ρ 0 D 0 (Scores.Proof.tuned_of row).deviation (rowsWide ρ row).1 D0).1.1
  simp only [Pi.zero_apply, Int.cast_zero, zero_div] at key
  rw [z]
  refine key ?_
  have hδ := Scores.Proof.delta_mem
  have ϖ : varpi ≤ 6051200 := by rw [varpi, div_le_iff₀ Scores.Proof.delta_pos]; linarith [hδ.1]
  have ϖ0 : 0 < varpi := div_pos (by positivity) Scores.Proof.delta_pos
  have v : ∀ ρ ∈ rows, 2 * 1200 ^ 2 ≤ variance ρ true ∧ 64 * 1183 ^ 2 ≤ variance ρ false ∧ 42000 ≤ ρ.Bt := by decide +kernel
  obtain ⟨v1, v2, v3⟩ := v ρ row
  have ω : reserve ρ ≤ 1 / 2 := by
    have a : (2 * 1200 ^ 2 : ℝ) ≤ variance ρ true := by exact_mod_cast v1
    have b : (64 * 1183 ^ 2 : ℝ) ≤ variance ρ false := by exact_mod_cast v2
    exact max_le (by rw [div_le_iff₀ (by linarith)]; linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have b1 : ⌈varpi ^ 2 / (1 - reserve ρ)⌉ ≤ 10 ^ 14 := Int.ceil_le.2 (by
    rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith)
  have b0 : 0 ≤ ⌈varpi ^ 2 / (1 - reserve ρ)⌉ := Int.ceil_nonneg (div_nonneg (sq_nonneg _) (by linarith))
  have b2 : ⌈2 ^ 22 * varpi⌉ ≤ 5910 * 2 ^ 32 := Int.ceil_le.2 (by push_cast; linarith)
  have l : load ρ 0 D = 0 := funext fun t => by simp [load, energy, spin]
  have a (k) : atRoots 0 k = 0 := by simp [atRoots]
  have g : 0 ≤ goal ρ 0 D 0 ∧ goal ρ 0 D 0 ≤ 5910 * 2 ^ 32 := by
    rw [goal, l, a, show max ((0 : ℤ) / 2 ^ 120 + 512) 0 * ⌈varpi ^ 2 / (1 - reserve ρ)⌉ / 2 ^ 56 = 0 by
      rw [show max ((0 : ℤ) / 2 ^ 120 + 512) 0 = 512 by norm_num]; omega,
      show isqrt 0 = 0 by decide]
    omega
  obtain ⟨k1, k2, k3⟩ := shaped_flat (r := ρ) (x := 0) (D := D) (fun k => by simp only [goal, l, a]) g.1 (by omega)
  have w : ∀ t, t ≠ 0 → Relation.whole (shaped ρ 0 D) t = 0 := fun t ht => by
    have : t.val ≠ 0 := fun e => ht (Fin.ext e)
    unfold Relation.whole
    split_ifs
    · exact k1 _ fun e => this (congrArg Fin.val e)
    · rw [k1 _ fun e => by have := congrArg Fin.val e; simp at this; omega, neg_zero]
    · rfl
  have w0 : Relation.whole (shaped ρ 0 D) 0 = shaped ρ 0 D 0 := rfl
  have k4 := mul_le_mul (show shaped ρ 0 D 0 ≤ 5911 by omega) (show shaped ρ 0 D 0 ≤ 5911 by omega) k2 (by norm_num)
  have v4 : (42000 : ℤ) ≤ ρ.Bt := by exact_mod_cast v3
  simp only [Spread, spin_flat w w, w0, if_true, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq',
    mem_univ, sub_self, mul_zero]
  exact ⟨by nlinarith, sq_nonneg _⟩

/-- The premises of `FixedStock` hold together at both sets of caps. -/
theorem fixed_stock_met (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (h p : ℕ) :
    ∃ _ : Nonempty Scores.KeptWords, let D : ℤ := ((Icc 1 ρ.active).lcm id : ℕ); let K := allSets ρ.N ρ.f (shapeRule ρ D)
    let Γ := coded ρ (few_signers row) D Unit ((given K.deal (AllPass ρ)).map Prod.swap)
    ∃ (x : K.ι) (R : ℝ) (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), 0 < ρ.active ∧ Ample ρ 14 1048640 ∧
      (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) ∧ Disjoint (K.holders x) C ∧
      (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧ κ.Fit ∧ (full h p).Covers A ∧ (full h p).relayed.Capped h p := by
  have := Scores.printedHolds.1
  refine ⟨this, ?_⟩
  intro D K Γ
  obtain ⟨x, -, -, -, some, -, -, meet, apart, -⟩ := premises_met row few
  obtain ⟨R, rate⟩ := rate_of (deal := K.deal) (pass := AllPass ρ) ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨0, by
    rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => zero_mem_key, rfl⟩, fun A _ i _ => by
      have a : (K.part 0 i A).share = 0 := funext fun c => by simp [Pieces.part]
      have b : (K.part 0 i A).rest = 0 := funext₂ fun p k => by simp [Pieces.part, Pieces.coeff]
      have e : K.part 0 i A = ⟨0, 0, shapeRule ρ D 0⟩ := (congr (congr (congrArg Part.mk a) b) (congrArg (shapeRule ρ D) b) :)
      exact (congrArg (Part.Passes ρ) e).mpr (zero_passes row (Int.natCast_pos.2 (Game.Programs.lcm_pos _)))⟩
  obtain ⟨κ, fit⟩ := arith_met (Γ := Γ) row
  exact ⟨x, R, κ, idle κ, some, (ample_met.1 ρ row).1, meet, apart, rate, fit, idle_covers κ _, full_capped h p⟩

/-- The premises of `FixedRamp` hold together at both sets of caps. -/
theorem fixed_ramp_met (row : ρ ∈ rows) (ramp : ρ.key = .ramp) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (h p : ℕ) :
    ∃ _ : Nonempty Scores.KeptWords, let K := rampOf ρ; let D : ℤ := 1024 * Ramp.scale ρ; let shape := shapeRule ρ D
    let Γ := coded ρ (few_signers row) D Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
    ∃ (U : Finset (Fin ρ.N)) (R : ℝ) (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), 0 < ρ.active ∧
      Ample ρ 14 1048640 ∧ C ⊆ U ∧ #U = ρ.f ∧ ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧ κ.Fit ∧
      (full h p).Covers A ∧ (full h p).relayed.Capped h p := by
  have := Scores.printedHolds.1
  refine ⟨this, ?_⟩
  intro K D shape Γ
  obtain ⟨U, -, -, -, some, hC, hU, -, keep, -⟩ := ramp_met row ramp few
  obtain ⟨-, -, v1, v2, w1, w2⟩ := keep.pos
  have zero {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) : wide x 0 ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  have s0 : 0 < Ramp.scale ρ := Game.Programs.lcm_pos _
  obtain ⟨R, rate⟩ := rate_of (deal := K.deal ρ shape) (pass := AllPass ρ) (by
    refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨⟨0, 0⟩, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, rfl⟩, fun A _ i hi => ?_⟩
    · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => zero v1 v2
    · rw [PMF.mem_support_iff, indep_apply]
      have z : wide K.noise 0 ≠ 0 := zero w1 w2
      generalize K = K' at z ⊢
      exact prod_ne_zero_iff.2 fun _ _ => by simpa [map_add_apply] using z
    · let d : K.Draw ρ := ⟨0, 0⟩
      have s : (d.part shape i A).share = 0 := funext fun c => by simp [Draw.part, d]
      have r : (d.part shape i A).rest = 0 := funext₂ fun p k => by simp [Draw.part, d, coeff_zero]
      have e : d.store shape i A = ⟨0, 0, shapeRule ρ D 0⟩ :=
        (if_pos hi).trans (congr (congr (congrArg Part.mk s) r) (congrArg shape r) :)
      exact (congrArg (Part.Passes ρ) e).mpr (zero_passes row (by positivity)))
  obtain ⟨κ, fit⟩ := arith_met (Γ := Γ) row
  exact ⟨U, R, κ, idle κ, some, (ample_met.1 ρ row).1, hC, hU, rate, fit, idle_covers κ _, full_capped h p⟩
/-- Control: without the key check the second fact of `Family.Drawn` fails, since entries fail for all draws once `‖κ c‖` passes `B̃`. -/
theorem fails_of_long (r : Row) (P : Relation.Public) (known : Fin 13 → ℤ) (x : Squares.Secrets)
    (h : (r.Bt : ℤ) ^ 2 < ∑ k, x.kc P k ^ 2) : Fails r P known x := by
  rintro ⟨val, hv, hh, -⟩
  unfold Squares.Secrets.entries at hv
  split_ifs at hv
  · obtain rfl : _ = val := Option.some.inj hv
    have e := hh .r5
    have e' : 4 * ((r.Bt : ℤ) ^ 2 - ∑ i, (x.filled r P).key P i ^ 2) + 1 = ∑ j, (x.filled r P).later (.root5 j) ^ 2 := e
    have a : 0 ≤ ∑ j, (x.filled r P).later (.root5 j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b := sq_nonneg ((x.filled r P).later .pad)
    have c : ∑ i, (x.filled r P).key P i ^ 2 = ∑ k, x.kc P k ^ 2 + (x.filled r P).later .pad ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) ?_
      · rw [Shared.key, Fin.snoc_castSucc]; rfl
      · rw [Shared.key, Fin.snoc_last]
    linarith
  · cases hv
end Pingo.Witness
