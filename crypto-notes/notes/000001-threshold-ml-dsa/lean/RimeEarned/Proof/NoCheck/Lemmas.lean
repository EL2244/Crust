import RimeEarned.Proof.NoCheck.Vector
import RimeCapped.Proof.Any.Check.RestCheck
/-! # Lemma 2 for a piece and for rests -/
noncomputable section
namespace RimeEarned
open Classical Finset Real Common Common.Spectrum RimeCapped Row RimeCapped.Any.Check
open scoped ENNReal
namespace Bare

theorem tilt_pair {p1 p2 : PMF ℤ} {f : ℤ → ℝ} {v1 v2 : ℝ} (h1 : TiltAt p1 f v1 0 1) (h2 : TiltAt p2 f v2 0 1) :
    Tilt (indep₂ (fun _ => p1) fun _ => p2) (fun x => Sum.elim (fun i => f (x.1 i)) fun i => f (x.2 i)) (both v1 v2) (fun _ => 0) 1 := by
  have := tilt_indep₂ (v := both v1 v2) (μ := fun _ => 0) (fun _ => h1) fun _ => h2
  rwa [one_pow] at this
/-- A multiple of a stock key, and of a pair of grid Gaussians. -/
theorem tilt_stock (w : ℝ) : Tilt (((1024 : ℤ) • ·) <$> Stock.key) (fun x => coords (w • real x)) (both (w ^ 2 * (20 / 3)) (w ^ 2 * (20 / 3))) (fun _ => 0) 1 := by
  have := tilt_pair (tiltAt_stock w) (tiltAt_stock w)
  rw [Ladder.key_eq]
  refine Tilt.map.2 ?_
  convert this using 2 with x
  funext c
  rcases c with c | c <;> simp [coords, real]
theorem tilt_grids {s1 s2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (w : ℝ) :
    Tilt (gauss₂ (1024 * s1) (1024 * s2)) (fun x => coords (w • real x)) (both (w ^ 2 * s1 ^ 2) (w ^ 2 * s2 ^ 2)) (fun _ => 0) 1 := by
  have := tilt_pair (tiltAt_grid h1 w) (tiltAt_grid h2 w)
  show Tilt (indep₂ (fun _ => gauss (1024 * s1)) fun _ => gauss (1024 * s2)) _ _ _ _
  convert this using 2 with x
  funext c
  rcases c with c | c <;> simp [coords, real]

theorem sub_piece {ρ : Row} (U : Unchecked ρ) (hs : ρ.stock → ρ.σ1 ^ 2 = 20 / 3 ∧ ρ.σ2 ^ 2 = 20 / 3) : Sub ρ ρ.piece real := by
  obtain ⟨-, -, -, σ1, σ2, -⟩ := U.positive
  unfold Sub piece
  split_ifs with h
  · simpa only [one_smul, one_pow, one_mul, (hs h).1, (hs h).2] using tilt_stock 1
  · simpa only [one_smul, one_pow, one_mul] using tilt_grids σ1.ne' σ2.ne' 1

variable {G : Sharing} {ℓ : ℕ}
theorem scaleOf_pos (S : Shared G ℓ) : ∀ j : Entry G, 0 < scaleOf j
  | .inl _ => S.positive.2.2.1
  | .inr X => S.positive.2.2.2 _ X.2
theorem tilt_entry (S : Shared G ℓ) (w : ℝ) (j : Entry G) :
    Tilt (exact j) (fun x => coords (w • real x)) (fun c => w ^ 2 * scaleOf j * both (G.σ1 ^ 2) (G.σ2 ^ 2) c) (fun _ => 0) 1 := by
  obtain ⟨σ1, σ2, -⟩ := S.positive
  have g := scaleOf_pos S j
  by_cases hs : G.stock
  · obtain ⟨v1, v2, γ, none⟩ := S.stock hs
    rcases j with U | X
    swap
    · exact (eq_empty_iff_forall_notMem.1 none _ X.2).elim
    rw [exact, Any.exactPiece, if_pos hs]
    refine tilt_widen (tilt_stock w) ?_
    rintro (c | c) <;> simp [both, scaleOf, γ, v1, v2]
  · have e : exact j = gauss₂ (1024 * (√(scaleOf j) * G.σ1)) (1024 * (√(scaleOf j) * G.σ2)) := by
      rcases j with U | X
      · rw [exact, Any.exactPiece, if_neg hs, mul_assoc, mul_assoc]; rfl
      · rw [exact, Any.exactNoise, mul_assoc, mul_assoc]; rfl
    have r := sqrt_pos.2 g
    rw [e]
    refine tilt_widen (tilt_grids (by positivity) (by positivity) w) ?_
    rintro (c | c) <;> simp only [both, Sum.elim_inl, Sum.elim_inr, mul_pow, sq_sqrt g.le, mul_assoc, le_refl]
theorem sub_rest (S : Shared G ℓ) {i : Any.Party G} {T : Any.Signers G} (hi : i ∈ T.1) :
    Sub G.ρ (Subgaussian.pi exact) fun z => (keyOf z).rest i T := by
  have r := S.widths i T hi
  have := Tilt.sum (μ := fun _ => 0) (v := fun j c => Any.Check.weight i T j ^ 2 * scaleOf j * both (G.σ1 ^ 2) (G.σ2 ^ 2) c)
    (fun j (c : Coord) => mul_nonneg (mul_nonneg (sq_nonneg _) (scaleOf_pos S j).le) (by rcases c with c | c <;> exact sq_nonneg _)) (fun j μ hμ => by
      rw [show μ = fun _ => 0 from funext fun c => le_antisymm (hμ c).2 (hμ c).1]
      exact tilt_entry S (weight i T j) j) univ _ fun c => ⟨le_rfl, le_rfl⟩
  rw [prod_const, one_pow] at this
  refine tilt_widen (v := ∑ j, fun c => weight i T j ^ 2 * scaleOf j * both (G.σ1 ^ 2) (G.σ2 ^ 2) c) ?_ fun c => ?_
  · convert this using 2 with z
    funext c
    beta_reduce
    rw [rest_eq, Finset.sum_apply]
    rcases c with c | c <;> simp only [coords, Sum.elim_inl, Sum.elim_inr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  · rw [Finset.sum_apply, ← sum_mul, ← restVar_eq]
    rcases c with c | c; exacts [r.1, r.2]
theorem card_pairs (S : Shared G ℓ) : #(pairs G) ≤ 2 ^ ℓ := by
  obtain ⟨T, N, c⟩ := S.sizes
  refine le_trans ?_ c
  have h : #(G.C.1ᶜ) = Any.holders G := by rw [card_compl, G.C.2, Fintype.card_fin, Any.holders]; omega
  rw [← h, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun x hx => mem_compl.2 (mem_filter.1 hx).2.1) _ fun i _ => ?_
  rw [show G.N - 1 = #(univ.erase i) by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin], ← card_powersetCard]
  refine card_le_card_of_injOn (fun x => x.2.1.erase i) (fun x hx => ?_) fun x hx y hy e => ?_
  · obtain ⟨a, ex⟩ := mem_filter.1 hx
    exact mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), (card_erase_of_mem (ex ▸ (mem_filter.1 a).2.2)).trans (by rw [x.2.2])⟩
  · obtain ⟨a, ex⟩ := mem_filter.1 hx
    obtain ⟨b, ey⟩ := mem_filter.1 hy
    refine Prod.ext (ex.trans ey.symm) (Subtype.ext ?_)
    rw [← insert_erase (ex ▸ (mem_filter.1 a).2.2 : i ∈ x.2.1), ← insert_erase (ey ▸ (mem_filter.1 b).2.2 : i ∈ y.2.1)]
    exact congrArg _ e

/-- An event on one rest, over all pairs of a holder and a set, under the samplers. -/
theorem all_rests (S : Shared G ℓ) {l y : ℝ} (hy : 0 < y) {E : Centre → Prop} {D : Any.Draws G}
    (hp : Close l (sure D.piece) (Any.exactPiece G)) (hn : ∀ k ∈ G.sizes, Close l (sure (D.noise k)) (Any.exactNoise G k))
    (one : ∀ i (T : Any.Signers G), i ∈ T.1 → mean (Subgaussian.pi exact) (fun z => ind (E ((keyOf z).rest i T))) ≤ .ofReal (y / 2 ^ ℓ)) :
    mean D.key (fun k => ind (∃ i ∉ G.C.1, ∃ T : Any.Signers G, i ∈ T.1 ∧ E (k.rest i T))) ≤ .ofReal (drawn G l y) := by
  have ex : mean (Subgaussian.pi exact) (fun z => ind (∃ i ∉ G.C.1, ∃ T : Any.Signers G, i ∈ T.1 ∧ E ((keyOf z).rest i T))) ≤ .ofReal y := by
    have a := mean_ind_exists_le (pairs G) (Subgaussian.pi exact) fun (x : Any.Party G × Any.Signers G) (z : Entry G → Pair) =>
      E ((keyOf z).rest x.1 x.2)
    have b := sum_le_card_nsmul (pairs G) _ _ fun x hx => one x.1 x.2 (mem_filter.1 hx).2.2
    refine le_trans (mean_ind_mono _ fun z _ ⟨i, hi, T, hT, e⟩ => ⟨(i, T), mem_filter.2 ⟨mem_univ _, hi, hT⟩, e⟩) ((a.trans b).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (show (#(pairs G) : ℝ) ≤ 2 ^ ℓ by exact_mod_cast card_pairs S) (by positivity)).trans_eq ?_)
    field_simp
  let drawn' : Entry G → PMF Pair := Sum.elim (fun _ => sure D.piece) fun X => sure (D.noise #X.1)
  have k0 := hp.1
  have close := renyi_pi (a := 2 ^ 14) (by norm_num) (p := drawn') (p' := exact) (by rintro (U | X); exacts [hp.2, (hn _ X.2).2])
  rw [show D.key = (Subgaussian.pi drawn').map keyOf from keys_eq drawn', mean_map]
  refine (mean_le_renyi (by norm_num) (ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) close) fun _ => ind_le_one _).trans ?_
  rw [drawn, ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_rpow_of_pos hy, one_div]
  refine mul_le_mul' ((ENNReal.rpow_le_rpow close (by positivity)).trans ?_) (ENNReal.rpow_le_rpow ex (by norm_num))
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, Fintype.card_sum]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  push_cast
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card (Any.PieceSet G) + Fintype.card (Any.Group G) by positivity) k0]
/-- Some rest of a holder lies out of range. -/
theorem out_of_range (S : Shared G ℓ) (σ1 : 0 < G.ρ.σ1) (σ2 : 0 < G.ρ.σ2) {l : ℝ} {D : Any.Draws G}
    (hp : Close l (sure D.piece) (Any.exactPiece G)) (hn : ∀ k ∈ G.sizes, Close l (sure (D.noise k)) (Any.exactNoise G k)) :
    mean D.key (fun k => ind (∃ i ∉ G.C.1, ∃ T : Any.Signers G, i ∈ T.1 ∧ ¬ InRange G.ρ (k.rest i T))) ≤ .ofReal (drawn G l (2 ^ ℓ / 2 ^ 275)) :=
  all_rests S (by positivity) hp hn (E := fun x => ¬ InRange G.ρ x) fun i T hi => (range σ1 σ2 (sub_rest S hi)).trans_eq (by congr 1; field_simp)
end Bare
open Bare

theorem pieceLemma : PieceLemma := fun _ κ₀ U hs => mild U (sub_piece U hs) κ₀
theorem restLemma : RestLemma := fun G κ₀ ℓ l U S D hp hn => by
  refine all_rests S (by positivity) hp hn (E := fun x => ¬ (Mild G.ρ (κ₀ + ℓ) x ∧ InRange G.ρ x)) fun i T hi => ?_
  have s := sub_rest S hi
  refine (mean_ind_mono _ fun z _ h => not_and_or.1 h).trans ((mean_ind_or_le _ _ _).trans
    ((add_le_add (mild U s (κ₀ + ℓ)) (range U.positive.2.2.2.1 U.positive.2.2.2.2.1 s)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), pow_add]
  congr 1
  generalize hy : (2 : ℝ) ^ 275 = y
  have : 0 < y := hy ▸ by positivity
  field_simp
end RimeEarned
