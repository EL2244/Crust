import Pingo.Sizes.Proof.Family
/-! The counts on a ramp, and the noise of the centre. -/
noncomputable section
namespace Pingo.Sizes.Proof
open Classical Finset Common Common.Gauss
open scoped ENNReal
variable {K : Key}

theorem listed_lt (ok : K.Ok) {s : ℕ} (hs : s ∈ K.listed) : s < K.g := by
  unfold Key.listed at hs
  split_ifs at hs
  · rcases mem_insert.1 hs with rfl | hs
    · exact ok.holders.1
    · exact (ok.sizes s hs).2.1
  · exact (ok.sizes s hs).2.1

theorem zero_listed (ok : K.Ok) (hs : 0 ∈ K.listed) : ∃ w₀, K.centre = some w₀ := by
  unfold Key.listed at hs
  split_ifs at hs with h
  · exact Option.isSome_iff_exists.1 h
  · exact absurd (ok.sizes 0 hs).1 (by norm_num)

theorem var_pos (ok : K.Ok) {s : ℕ} (hs : s ∈ K.listed) : 0 < K.var s := by
  unfold Key.var
  split_ifs with z
  · obtain ⟨w₀, e⟩ := zero_listed ok (z ▸ hs)
    have : (0 : ℝ) < K.X := Nat.cast_pos.2 (ok.holders.1.trans ok.holders.2)
    rw [e]; exact mul_pos this (ok.centre w₀ e).1
  · unfold Key.listed at hs
    split_ifs at hs
    · exact (ok.sizes s ((mem_insert.1 hs).resolve_left z)).2.2
    · exact (ok.sizes s hs).2.2

/-- A sum over the groups that hold a piece. -/
theorem sum_inside (ok : K.Ok) (V : K.Piece) (f : ℕ → ℝ) :
    ∑ G : K.Group with G.1 ⊆ V.1, f #G.1 = ∑ s ∈ K.listed, K.g.choose s * f s := by
  have a : ∑ G : K.Group with G.1 ⊆ V.1, f #G.1 = ∑ G ∈ V.1.powerset, if #G ∈ K.listed then f #G else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun G _ => G.1) (fun G hG => ?_) (fun _ _ _ _ e => Subtype.ext e) (fun G hG => ?_) fun _ _ => rfl
    · exact mem_filter.2 ⟨mem_powerset.2 (mem_filter.1 hG).2, G.2⟩
    · exact ⟨⟨G, (mem_filter.1 hG).2⟩, mem_filter.2 ⟨mem_univ _, mem_powerset.1 (mem_filter.1 hG).1⟩, rfl⟩
  rw [a, sum_powerset_apply_card (fun s => if s ∈ K.listed then f s else 0), V.2]
  simp only [nsmul_eq_mul, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext s
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun hs => (listed_lt ok hs).le.trans_lt (Nat.lt_succ_self _)

theorem card_pieces : Fintype.card K.Piece = K.pieces := by
  rw [Fintype.card_finset_len, Fintype.card_fin, Key.pieces]

/-- The number of pieces that a group holds. -/
theorem card_held (ok : K.Ok) (G : K.Group) :
    (#{V : K.Piece | G.1 ⊆ V.1} : ℝ) = K.pieces * K.g.choose #G.1 / K.X.choose #G.1 := by
  have lt := listed_lt ok G.2
  have a : #{V : K.Piece | G.1 ⊆ V.1} = (K.X - #G.1).choose (K.g - #G.1) := by
    have := card_filter_powersetCard_subset G.1 univ K.g (subset_univ _) lt.le
    rw [card_univ, Fintype.card_fin] at this
    rw [← this]
    refine card_bij (fun V _ => V.1) (fun V hV => ?_) (fun _ _ _ _ e => Subtype.ext e) fun V hV => ?_
    · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, V.2⟩, (mem_filter.1 hV).2⟩
    · exact ⟨⟨V, (mem_powersetCard.1 (mem_filter.1 hV).1).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hV).2⟩, rfl⟩
  have pos : (0 : ℝ) < K.X.choose #G.1 := Nat.cast_pos.2 (Nat.choose_pos (lt.le.trans ok.holders.2))
  rw [a, eq_div_iff pos.ne', Key.pieces, mul_comm]
  exact_mod_cast (Nat.choose_mul lt.le).symm

theorem pieces_pos (ok : K.Ok) : 0 < K.pieces := Nat.choose_pos ok.holders.2

/-- The claim for a Gaussian noise of the empty group. -/
theorem plain (ok : K.Ok) : Within (3 * K.pieces * theta (K.least / 2))
    (jointOf (fun (G : K.Group) (V : K.Piece) => G.1 ⊆ V.1) K.v fun G => gauss √(K.var #G.1))
    (afresh (jointOf (fun (G : K.Group) (V : K.Piece) => G.1 ⊆ V.1) K.v fun G => gauss √(K.var #G.1))
      fun y => gauss √K.spread (K.mid y)) := by
  have : Nonempty K.Piece := Fintype.card_pos_iff.1 (card_pieces (K := K) ▸ pieces_pos ok)
  have H0 : (0 : ℝ) < K.pieces := Nat.cast_pos.2 (pieces_pos ok)
  let c : ℕ → ℝ := fun s => K.pieces * K.g.choose s / K.X.choose s
  have least : 1 / K.v + ∑ s ∈ K.listed, K.g.choose s * (K.var s)⁻¹ = K.least⁻¹ := by
    rw [Key.least, inv_inv]; rfl
  have h := family (holds := fun (G : K.Group) (V : K.Piece) => G.1 ⊆ V.1) (w := fun G => K.var #G.1) (r := fun G => c #G.1)
    ok.piece (fun G => var_pos ok G.2) (fun G => by convert card_held ok G)
    (fun V => by convert sum_inside ok V fun s => (K.var s)⁻¹ * c s) (fun V => by convert sum_inside ok V fun s => (K.var s)⁻¹)
    (by rw [least, inv_inv]; exact ok.smooth)
  rw [least, inv_inv, card_pieces] at h
  set e := ∑ s ∈ K.listed, K.g.choose s * ((K.var s)⁻¹ * c s)
  have sp : K.spread = K.pieces / (K.v⁻¹ + e) := by
    rw [Key.spread, ← inv_div _ (K.pieces : ℝ), add_div, sum_div]
    congr 2
    · field_simp
    · exact sum_congr rfl fun s _ => by simp only [c]; field_simp
  have md : ∀ y : K.Group → ℤ, K.mid y = (∑ G : K.Group, (K.var #G.1)⁻¹ * c #G.1 * y G) / (K.v⁻¹ + e) := fun y => by
    rw [Key.mid, sp, ← sum_fiberwise_of_maps_to (s := univ) (t := K.listed) (g := fun G : K.Group => #G.1) fun G _ => G.2,
      div_mul_eq_mul_div, mul_sum]
    refine congrArg (· / _) (sum_congr rfl fun s _ => ?_)
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun G hG => ?_
    rw [(mem_filter.1 hG).2]
    simp only [c]; ring
  simp only [sp, md]
  convert h

/-- The true noises against Gaussian ones. -/
theorem noises (ok : K.Ok) : Within ((K.centre.map fun w₀ => 3 * K.X * theta (w₀ / 2)).getD 0) (indep K.noise)
    (indep fun G : K.Group => gauss √(K.var #G.1)) := by
  have X1 := ok.holders.1.trans ok.holders.2
  refine (within_indep (x := fun G : K.Group =>
    if G.1 = ∅ then (K.centre.map fun w₀ => 3 * K.X * theta (w₀ / 2)).getD 0 else 0) fun G => ?_).mono ?_
  · unfold Key.noise Key.var
    by_cases z : G.1 = ∅
    · obtain ⟨w₀, e⟩ := zero_listed ok (by simpa [z] using G.2)
      simp only [z, if_true, card_empty, e, Option.map_some, Option.getD_some]
      exact draws _ _ X1 (ok.centre w₀ e).1 (ok.centre w₀ e).2
    · simp only [z, if_false, card_eq_zero]
      exact within_refl _
  · have : 0 ≤ (K.centre.map fun w₀ => 3 * K.X * theta (w₀ / 2)).getD 0 := by
      cases K.centre with
      | none => rfl
      | some w₀ => exact mul_nonneg (by positivity) (delta_nonneg _)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left this ?_
    have : #{G : K.Group | G.1 = ∅} ≤ 1 :=
      card_le_one.2 fun G hG G' hG' => Subtype.ext ((mem_filter.1 hG).2.trans (mem_filter.1 hG').2.symm)
    exact_mod_cast this

theorem jointOf_eq {ι κ : Type} [Fintype ι] [Fintype κ] (holds : κ → ι → Prop) (v : ℝ) (ν : κ → PMF ℤ) :
    jointOf holds v ν = (indep fun _ : ι => gauss √v).bind fun p => (indep ν).bind fun n =>
      .pure (fun G => ∑ V with holds G V, p V + n G, ∑ V, p V) := ext_mean fun g => by
  simp only [jointOf, mean_bind', mean_bind, mean_pure', mean_pure]
  exact mean_congr _ fun p _ => Pingo.Game.Ramp.mean_indep_map ..

theorem hiddenSum : HiddenSum := fun K ok => by
  have e : K.joint = jointOf (fun (G : K.Group) (V : K.Piece) => G.1 ⊆ V.1) K.v K.noise := by
    unfold Key.joint jointOf; congr!
  have b : K.beside K.spread K.mid = afresh K.joint fun y => gauss √K.spread (K.mid y) := rfl
  have near : Within ((K.centre.map fun w₀ => 3 * K.X * theta (w₀ / 2)).getD 0) K.joint
      (jointOf (fun (G : K.Group) (V : K.Piece) => G.1 ⊆ V.1) K.v fun G => gauss √(K.var #G.1)) := by
    rw [e, jointOf_eq, jointOf_eq]
    exact Within.bind_right _ fun p => (noises ok).bind _
  rw [b]
  refine ((near.trans (plain ok)).trans (near.symm.bind _)).mono (le_of_eq ?_)
  unfold Key.loss
  cases K.centre <;> simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] <;> ring

end Pingo.Sizes.Proof
