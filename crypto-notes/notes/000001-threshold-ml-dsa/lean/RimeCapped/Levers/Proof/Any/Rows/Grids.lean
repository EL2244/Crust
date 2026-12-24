import RimeCapped.Levers.Proof.Any.Rows.Plan
/-! # The normalisers, good matrices and J p_ok at the nine rows -/
namespace RimeCapped.Levers.Any.Rows
open Real Finset Common RimeCapped.Num RimeCapped.Rows
open Levers.Rows (GridOk finerVar baseVar check check_sound offers_eq smooth_of)

/-- The share η of a row. -/
def eta (r : Ints) : ℚ := if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4
theorem eta_eq {r : Ints} (t : Programs r) : (r.row t).η = eta r := by
  show (if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4 : ℝ) = _
  unfold eta; split_ifs <;> simp
def lowered (r : Ints) (b : ℕ) : ℚ := 2 ^ 40 / b - eta r * (2 ^ 40 / r.bB)
theorem coarse_ok : ∀ r ∈ rows, GridOk r.L r.cA (2 ^ 40 / r.bA) (lowered r r.bA) 1.0017 0.9983 ∧
    GridOk r.L0 r.cW (2 ^ 40 / r.bW) (lowered r r.bW) 1.0015 0.9985 := by decide +kernel
theorem kept_often {x y : ℝ} (h : ((0.9983 : ℚ) : ℝ) ≤ x) (h' : ((0.9985 : ℚ) : ℝ) ≤ y) : 0.06 ≤ x ^ 1280 * y ^ 256 := by
  have a : (6 / 100 : ℚ) ≤ 0.9983 ^ 1280 * 0.9985 ^ 256 := by decide +kernel
  have b := (Rat.cast_le (K := ℝ)).2 a
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow] at b
  have x0 : (0 : ℝ) ≤ ((0.9983 : ℚ) : ℝ) := by norm_num
  have y0 : (0 : ℝ) ≤ ((0.9985 : ℚ) : ℝ) := by norm_num
  exact le_trans (by norm_num) (b.trans (by gcongr))
/-- The simulator's bound holds at all larger variances. -/
theorem wider {L c : ℕ} {v v' s x : ℚ} (h : GridOk L c v v' s x) {u : ℝ} (l : v' ≤ u) (a : ℝ) : normaliser (523776 / L) u a ≤ s / (523776 / L : ℕ) := by
  obtain ⟨-, d0, dv, -, -, -, v0', w', -, -, h3, -⟩ := h
  exact (RimeCapped.Any.Rows.normaliser_le_of_le d0 dv v0' w' l a).trans (div_le_div_of_nonneg_right (by exact_mod_cast h3) (Nat.cast_nonneg _))
theorem prod_byRow {ρ : Row} (h : ρ.centred = true) (a b : ℝ) : ∏ p, ρ.byRow a b p = a ^ 1280 * b ^ 256 := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [Row.byRow, h, Negacyclic.divNat_pair, Scored, prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_six]
  simp; ring
theorem coarse : Coarse := by
  intro r hr t ρ
  obtain ⟨-, -, L1, L0, -⟩ := counts_pos r hr
  obtain ⟨gA, gW⟩ := coarse_ok r hr
  obtain ⟨A, -, A'⟩ := gA.sound
  obtain ⟨W, -, W'⟩ := gW.sound
  have eL (p) : (ρ.Ls p : ℕ) = ρ.byRow r.L r.L0 p := by
    unfold Row.Ls Row.byRow; split_ifs; exacts [PNat.toPNat'_coe L1, PNat.toPNat'_coe L0]
  have often {NA NW : ℝ} (hA : ((0.9983 : ℚ) : ℝ) ≤ 16 * r.L / (q * NA)) (hW : ((0.9985 : ℚ) : ℝ) ≤ 16 * r.L0 / (q * NW)) :
      0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * ρ.byRow NA NW p) := by
    refine (kept_often hA hW).trans_eq ((prod_byRow (ρ := ρ) rfl _ _).symm.trans (prod_congr rfl fun p _ => ?_))
    rw [eL]; unfold Row.byRow; split_ifs <;> rfl
  have e (b : ℕ) : (2 ^ 40 / b : ℝ) = ((2 ^ 40 / b : ℚ) : ℝ) := by push_cast; rfl
  have low (b : ℕ) : (2 ^ 40 / b : ℝ) - ρ.η * ρ.VB = lowered r b := by rw [eta_eq, lowered]; push_cast; rfl
  have eA : ((1.0017 : ℚ) : ℝ) = 1.0017 := by norm_num
  have eW : ((1.0015 : ℚ) : ℝ) = 1.0015 := by norm_num
  rw [← e] at A W; rw [eA] at A'; rw [eW] at W'
  refine ⟨⟨fun p a => ?_, often A.2 W.2⟩, fun p v l a => ?_, often A' W'⟩
  · rw [Row.dA, eL, Row.Ns]; unfold Row.byRow; split_ifs
    exacts [A.1 a, W.1 a]
  · rw [Row.dA, eL, Row.Ns']; unfold Row.byRow at l ⊢; split_ifs at l ⊢
    exacts [(wider gA ((low _).ge.trans l) a).trans_eq (by rw [eA]), (wider gW ((low _).ge.trans l) a).trans_eq (by rw [eW])]

def FineOk (r : Ints) : Prop := let d := 523776 / r.L / r.L'
  0 < r.cB ∧ 0 < d ∧ d ∣ 8380416 ∧ 0 < baseVar r.toInts ∧ ∀ e ∈ [0, eta r], 0 < finerVar r.toInts e ∧ wave d (finerVar r.toInts e) < 1 ∧
    (1 + 1 / 2 ^ 20) * up (lattice d (finerVar r.toInts e) / d * invUp r.cB (baseVar r.toInts)) ^ (5 * r.m) ≤ 1
instance (r : Ints) : Decidable (FineOk r) := by unfold FineOk; infer_instance
theorem fine_ok : ∀ r ∈ rows, FineOk r := by decide +kernel
theorem fine : Fine := by
  intro r hr t ρ
  obtain ⟨-, -, L0, -, L1⟩ := counts_pos r hr
  obtain ⟨c0, d0, dv, b0, hv⟩ := fine_ok r hr
  have ed : ρ.dB = 523776 / r.L / r.L' := by
    rw [Row.dB, show (ρ.L : ℕ) = r.L from PNat.toPNat'_coe L0, show (ρ.L' : ℕ) = r.L' from PNat.toPNat'_coe L1]
  have ev : ∀ e : ℚ, ρ.fineVar e = finerVar r.toInts e := fun e => by unfold Levers.Rows.finerVar Row.fineVar; push_cast; rfl
  have eN : ρ.NB = (r.cB * √(2 * π * baseVar r.toInts) / 2 ^ 64)⁻¹ := by rw [inv_div]; unfold Levers.Rows.baseVar; push_cast; rfl
  have v0 : (0 : ℝ) < baseVar r.toInts := by exact_mod_cast b0
  have c0' : (0 : ℝ) < r.cB := by exact_mod_cast c0
  have p : 0 < r.cB * √(2 * π * baseVar r.toInts) / 2 ^ 64 := by positivity
  rw [ed, eN, eta_eq, show ρ.nR = 5 * r.m from rfl]
  generalize 523776 / r.L / r.L' = d at *
  have key : ∀ e ∈ [0, eta r], ∀ a, (1 + 1 / 2 ^ 20) * normaliser d (ρ.fineVar (e : ℚ)) a ^ (5 * r.m) ≤
      (r.cB * √(2 * π * baseVar r.toInts) / 2 ^ 64)⁻¹ ^ (5 * r.m) := fun e he a => by
    obtain ⟨h1, h2, h3⟩ := hv e he
    have n := (RimeCapped.Any.Rows.normaliser_mul_le (c := r.cB) d0 dv h1 h2 b0 a).trans ((Rat.cast_le (K := ℝ)).2 (le_up _))
    have n0 := normaliser_nonneg d (finerVar r.toInts e) a
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3'
    rw [ev, inv_pow, ← one_div (_ ^ (5 * r.m)), le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n _) (by positivity)) h3'
  refine ⟨inv_pos.2 p, fun e he a => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simpa using key 0 (by simp) a
  · exact key (eta r) (by simp) a

theorem slopes : ∀ r ∈ rows, (0 < r.b1 ∧ r.b1 ≤ 1216) ∧ (0 < r.bA ∧ r.bA ≤ 64677) ∧ (0 < r.bB ∧ r.bB ≤ 64677) ∧ 0 < r.bW ∧ r.bW ≤ 64677 := by decide
theorem smooth : Smooth := fun r hr t n f => by
  obtain ⟨h1, hA, hB, hW⟩ := slopes r hr
  exact smooth_of _ _ (le_share h1 (by norm_num) (by norm_num)) (le_share h1 (by norm_num) (by norm_num)) (le_share hA (by norm_num) (by norm_num))
    (le_share hB (by norm_num) (by norm_num)) (le_share hW (by norm_num) (by norm_num)) le_rfl
/-- The two kinds of score (L, d0, cap, S0), each with its tilt, normaliser and number of doublings. -/
def scores : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) := [((16, 3, 80, 18834), 16705721, 64161659427, 15), ((22, 4, 200, 51549), 16750487, 88101116053, 16)]
theorem scores_ok : ∀ x ∈ scores, check x.1.1 (fun b => min ((min b (x.1.1 - b) - x.1.2.1) ^ 3) x.1.2.2.1) x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel
theorem rows_scores : ∀ r ∈ rows, ∃ x ∈ scores, x.1 = (r.L, r.d0, r.cap, r.S0) := by decide +kernel
theorem offers_le : Offers := fun r hr t => by
  obtain ⟨⟨_, x⟩, hx, rfl⟩ := rows_scores r hr
  have h : check r.L (fun b => min ((r.edge b - r.d0) ^ 3) r.cap) r.S0 x.1 x.2.1 x.2.2 = true :=
    scores_ok ((r.L, r.d0, r.cap, r.S0), x) hx
  have e : (r.L.toPNat' : ℕ) = r.L := PNat.toPNat'_coe (counts_pos r hr).2.2.1
  rw [offers_eq (ρ := r.row t) rfl]
  exact share_le (L := r.L.toPNat') (fun b => ∑ p, min ((r.edge (b p).val - r.d0) ^ 3) r.cap ≤ r.S0)
    (check_sound (sc := fun b => min ((r.edge b - r.d0) ^ 3) r.cap) (e ▸ h))
end RimeCapped.Levers.Any.Rows
