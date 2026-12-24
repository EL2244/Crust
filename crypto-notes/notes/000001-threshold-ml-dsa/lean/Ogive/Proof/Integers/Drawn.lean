import Ogive.Proof.Integers.Nonce
import Ogive.Proof.Integers.Lane
import Ogive.Proof.Integers.First
import Ogive.Proof.Integers.Conditioned
import Ogive.Proof.Integers.Kept
import Rime.Proof.Figures.Stock
/-! # Pieces and nonces lie near their exact laws, and nonces are short -/
noncomputable section
namespace Ogive.Ints
open Function Common Real
open Rime (Strings gaussianSample PieceDist)
open Rime.Constants (void vector InRange Fits FitsDist Good samp_none samp_moment)
open Rime.Lemmas.Sampler (blk bound value sampleVec WAll.exact_all)
open RimeCapped (sure every every_eq_some isSome_every)
namespace Nonce
variable {ρ : Row} {A : Mat}

/-! ## The rows -/
/-- The bound on the second part of a nonce. -/
def second (ρ : Row) : ℤ := if ρ.L = 0 then bound ρ.V 1 else ρ.reach * ρ.step + 1
def Checked (ρ : Row) : Prop := 1183 ^ 2 < ρ.V ∧ FitsDist ρ.dist ∧ InRange (32 * ρ.V, 1) ∧ (ρ.L = 0 → Fits (32 * ρ.V, 1) (ρ.V, 1)) ∧
  (bound (32 * ρ.V) 1 < 2 ^ 22 ∧ bound (32 * ρ.V) 1 ^ 2 ≤ 32 ^ 2 * (32 * ρ.V)) ∧ second ρ < 2 ^ 20 ∧ second ρ ^ 2 ≤ 32 ^ 2 * ρ.V
instance : DecidablePred Checked := fun _ => by unfold Checked; infer_instance
theorem checked : ∀ ρ ∈ rows, Checked ρ := by decide +kernel

/-! ## Sample -/
theorem sure_sample (v₁ v₂ : ℕ × ℕ) : sure (gaussianSample v₁ v₂ <$> unif Strings) = Rime.sampLaw v₁ v₂ := rfl
theorem vector_nonneg : 0 ≤ vector := by unfold vector; positivity
theorem sample_near {v₁ v₂ : ℕ × ℕ} (h : Fits v₁ v₂) : (∃ x, some x ∈ (gaussianSample v₁ v₂ <$> unif Strings).support) ∧
    Close vector (sure (gaussianSample v₁ v₂ <$> unif Strings)) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) := by
  refine ⟨exists_some (samp_none h.1), vector_nonneg, ?_⟩
  rw [sure_sample, renyi_eq_sum, show (2 : ℝ) ^ 14 = 16384 by norm_num, show (16384 : ℝ) - 1 = 16383 by norm_num]
  exact samp_moment h.1 h.2.1 h.2.2
theorem piece_near : ∀ d : PieceDist, FitsDist d →
    (∃ x, some x ∈ (d.draw <$> unif Strings).support) ∧ Close vector (sure (d.draw <$> unif Strings)) d.exact
  | .gauss a b, h => by simpa only [Nat.cast_ofNat, PieceDist.draw, PieceDist.exact] using sample_near (v₁ := (a, 256)) (v₂ := (b, 256)) h
  | .uniform, _ => by
    obtain ⟨X, hX⟩ := Rime.Constants.Stock.bounded_some
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hX
    refine ⟨⟨x, (PMF.mem_support_map_iff _ _ _).2 ⟨X, PMF.mem_support_uniformOfFintype _, hx⟩⟩, vector_nonneg, ?_⟩
    rw [show sure (PieceDist.uniform.draw <$> unif Strings) = PieceDist.uniform.given from rfl, Rime.Constants.stock_given,
      renyi_self (by norm_num)]
    exact ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg (by norm_num) vector_nonneg))
theorem sample_le {v₁ v₂ : ℕ × ℕ} (h : Fits v₁ v₂) {X y} (e : gaussianSample v₁ v₂ X = some y) :
    (∀ i, |y.1 i| ≤ bound v₁.1 v₁.2) ∧ ∀ i, |y.2 i| ≤ bound v₂.1 v₂.2 := by
  have g (Y b1 b2) {k : ℕ} (hk : k < 2816) :
      (sampleVec Y b1 b2).1.getD k 0 = (value (Y (k % 256 % 64)) b1 b2 (4 * (k / 256) + k % 256 / 64)).1 := by
    rw [sampleVec, List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
  unfold gaussianSample at e
  dsimp only at e
  split_ifs at e
  obtain rfl := Option.some_injective _ e
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := i.2 <;> dsimp only <;> rw [g _ _ _ (by omega)]
  · exact (WAll.exact_all _ _ h.2.1.1 h.2.1.2.1 h.2.1.2.2).2 _ _ _ _ (if_pos (by omega))
  · exact (WAll.exact_all _ _ h.2.2.1 h.2.2.2.1 h.2.2.2.2).2 _ _ _ _ (if_neg (by omega))
theorem exact_cells (h : ρ.L = 0) : ρ.exactNonce A = gauss₂ √(32 * ρ.V) √ρ.V := by
  rw [Row.exactNonce, Rime.Constants.wide_one]
  generalize gauss₂ √(32 * ρ.V) √ρ.V = p
  have e : p.toOuterMeasure {y | ρ.OnGrid (image A y)} = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ => .inl h
  ext y
  rw [given_apply (e.trans_ne one_ne_zero), if_pos (.inl h), e, inv_one, mul_one]

/-! ## Nonce on a grid -/
attribute [local irreducible] Lanes.draw every Lanes.value Grid.round
theorem grid_le (fit : InRange (32 * ρ.V, 1)) (L : ρ.Lands) {b y} (e : ρ.gridNonce A b = some y) :
    (∀ i, |y.1 i| ≤ bound (32 * ρ.V) 1) ∧ (∀ i, |y.2 i| ≤ ρ.reach * ρ.step + 1) ∧ ρ.OnGrid (image A y) := by
  obtain ⟨r, -, e⟩ := List.exists_of_findSome?_eq_some e
  rw [draw_eq] at e
  obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  have at' (p) : ∃ k, ρ.grid.round (A.app (modq z) p).val (Rime.le ((b r).2 p)) = some k ∧ ρ.grid.point k - (A.app (modq z) p).val = x p :=
    Option.map_eq_some_iff.1 (congrFun (every_eq_some.1 hx) p)
  refine ⟨fun i => ?_, fun p => ?_, .inr fun p => ?_⟩
  · unfold Lanes.draw at hz
    split_ifs at hz
    obtain rfl := Option.some_injective _ hz
    exact laneSize _ _ fit.1 fit.2.1 fit.2.2 _ _ _
  · obtain ⟨k, hk, e⟩ := at' p
    exact (congrArg abs e).ge.trans (L _ _ _ hk).1
  · obtain ⟨k, hk, e⟩ := at' p
    have : image A (z, x) p = (ρ.grid.point k : ℤ) := by
      show A.app (modq z) p + ((x p : ℤ) : Fq) = _
      rw [← e, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    exact this ▸ (L _ _ _ hk).2.1
theorem grid_some (first : FirstLe) (H : ∀ u, ∃ coin, (ρ.roundAt u coin).isSome) : ∃ b, (ρ.gridNonce A b).isSome := by
  obtain ⟨z, hz⟩ := exists_some (first ρ.firstTable).1
  obtain ⟨w, -, hw⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  choose c hc using H
  refine ⟨fun _ => (w, fun p => c (A.app (modq z) p)), List.findSome?_isSome_iff.2 ⟨0, List.mem_finRange _, ?_⟩⟩
  rw [draw_eq, hw, Option.bind_some, Option.isSome_map]
  exact isSome_every.2 fun _ => hc _

/-! ## The join -/
/-- A nonce is small and lies on the grid. -/
def Small (ρ : Row) (A : Mat) (y : Pair) : Prop := (∀ i, |y.1 i| ≤ bound (32 * ρ.V) 1) ∧ (∀ i, |y.2 i| ≤ second ρ) ∧ ρ.OnGrid (image A y)
theorem small_cells (h : ρ ∈ rows) (c : ρ.L = 0) {X y} (e : gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some y) : Small ρ A y := by
  have l := sample_le ((checked ρ h).2.2.2.1 c) e
  exact ⟨l.1, by rw [second, if_pos c]; exact l.2, .inl c⟩
theorem small_grid (G : Grids) (h : ρ ∈ rows) (c : ρ.L ≠ 0) {b y} (e : ρ.gridNonce A b = some y) : Small ρ A y := by
  rw [Small, second, if_neg c]; exact grid_le (checked ρ h).2.2.1 ((G ρ h).2 c).2.2.2 e
theorem size_lt {n B : ℕ} {v : Fin n → ℤ} {b : ℤ} (h : ∀ i, |v i| ≤ b) (l : b < 2 ^ B) : size v < 2 ^ B :=
  (size_lt_iff (by positivity)).2 fun i => by have := (h i).trans_lt l; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem sq_le {x b c : ℤ} (h : |x| ≤ b) (l : b ^ 2 ≤ c) : x ^ 2 ≤ c := (sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) h 2).trans l
/-- Both claims on the samplers D of a row. -/
def Both (ρ : Row) (D : Draws) : Prop := D.Near ρ vector ρ.nonceError ∧
  ∀ A x y, D.nonce A x = some y → (∀ i, y.1 i ^ 2 ≤ 32 ^ 2 * (32 * ρ.V)) ∧ ∀ i, y.2 i ^ 2 ≤ 32 ^ 2 * ρ.V
theorem both_on (h : ρ ∈ rows) {C : Type} [Fintype C] [Nonempty C] {ν : Mat → C → Option Pair}
    (near : ∀ A, Good A → Close ρ.nonceError (sure (ν A <$> unif C)) (ρ.exactNonce A)) (hit : ∀ A, ∃ x, (ν A x).isSome)
    (small : ∀ A x y, ν A x = some y → Small ρ A y) : Both ρ (ρ.drawsOn C ν) := by
  obtain ⟨-, piece, -, -, one, two⟩ := checked ρ h
  refine ⟨⟨piece_near _ piece, near, fun A => ⟨?_, fun x y e => ?_⟩⟩, fun A x y e => ?_⟩
  · exact (hit A).imp fun x hx => ⟨PMF.mem_support_uniformOfFintype (α := C) x, hx⟩
  · obtain ⟨a, b, c⟩ := small A x y e
    exact ⟨size_lt a one.1, size_lt b two.1, c⟩
  · obtain ⟨a, b, -⟩ := small A x y e
    exact ⟨fun i => sq_le (a i) one.2, fun i => sq_le (b i) two.2⟩
theorem both (first : FirstLe) (cond : Conditioned) (kept : Kept) (G : Grids) (H : Hits) (O : Often) (h : ρ ∈ rows) : Both ρ ρ.draws := by
  obtain ⟨V0, -, fit, cells, -⟩ := checked ρ h
  unfold Row.draws
  split_ifs with c
  · obtain ⟨⟨y, hy⟩, n⟩ := sample_near (cells c)
    obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine both_on h (fun A _ => ?_) (fun _ => ⟨x, by rw [e]; rfl⟩) fun _ _ _ => small_cells h c
    rw [exact_cells c, Row.nonceError, if_pos c]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] using n
  · refine both_on h (fun A g => ?_) (fun _ => grid_some first (H ρ h c)) fun _ _ _ => small_grid G h c
    obtain ⟨k, e⟩ := kept ρ A V0 c (G ρ h).1 g
    rw [← e, Row.nonceError, if_neg c]
    exact near first fit ((G ρ h).2 c).2.2.1 cond (by split_ifs <;> norm_num) ((ENNReal.ofReal_le_ofReal (O ρ h c)).trans k)
      (by split_ifs <;> norm_num)
end Nonce

theorem toDrawn : ToDrawn := fun G H O =>
  ⟨fun _ h => (Nonce.both firstLe conditioned kept G H O h).1, fun _ h => (Nonce.both firstLe conditioned kept G H O h).2⟩
end Ogive.Ints
