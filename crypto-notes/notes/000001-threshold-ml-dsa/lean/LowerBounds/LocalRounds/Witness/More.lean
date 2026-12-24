import LowerBounds.LocalRounds.Witness.Bytes
import LowerBounds.LocalRounds.Witness.Blocks
/-! # Two more controls for the bound on bytes, and blocks with no eager answer -/
noncomputable section
namespace LowerBounds.LocalRounds.Witness
open Common Finset
open scoped Classical ENNReal NNReal

/-- Uniform pieces whose first part is 0. -/
abbrev flat (n H : ℕ) : Design n where
  Pub := Unit
  Piece := Fin H → Bool
  Coins := Unit
  Rest := Fin n → Fin 10000
  Z := ℤ
  pub := pure ()
  pieces _ := strings n H
  coins _ _ := pure ()
  rest _ := tosses n
  first _ := 0
  others _ _ _ := 0
  known _ _ := 0
  msg _ _ _ := []
  names _ _ _ := univ.image fun j => (j, 0)
  B _ _ _ r j := (r j : ℕ) < 163

theorem flat_at (n H : ℕ) (hn : n ≤ 2 ^ 256) : (flat n H).Apart ∧ (flat n H).Light H 0 ∧ (flat n H).PrefixFree ∧ (flat n H).Few ∧
    (flat n H).Rare 0.0163 ∧ (flat n H).bits = 0 ∧ chance (flat n H).run (flat n H).Signs = 1 - (1 - 0.0163) ^ n := by
  refine ⟨fun _ => congrArg (each n) (funext fun j => (each_map _ j).symm), fun j => ?_, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ => card_image_le.trans (by simpa using hn), fun _ _ _ => ⟨fun j => (toss_one j).le, toss_apart⟩, ?_, ?_⟩
  · rw [chance_eq, (mean_ind_eq_zero _ _).2 fun w _ => ?_]
    · simp
    · have : (flat n H).piece w.σ j = unif (Fin H → Bool) := each_map _ j
      rw [this, unif_apply, Real.rpow_neg zero_le_two, Real.rpow_natCast]; simp
  · simp [Design.bits]
  · have := toss_some (n := n) univ
    rw [card_univ, Fintype.card_fin] at this
    rw [← this, chance_eq, chance_eq]
    have hs : ∀ w : (flat n H).Run, (flat n H).Signs w ↔ ∃ j ∈ (univ : Finset (Fin n)), (w.r j : ℕ) < 163 := fun w => by
      simp [Design.Signs]
    simp only [hs, Design.run, mean_bind', mean_pure', mean_const]

/-- Control: if first parts do not fix pieces, the bound fails on an empty string. -/
theorem no_fixes : ∃ D : Design 4096, D.Apart ∧ D.Light 13944 0 ∧ D.PrefixFree ∧ D.Few ∧ D.Rare 0.0163 ∧ D.bits = 0 ∧
    bound 4096 13944 0 0.0163 D.bits.toReal < chance D.run D.Signs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := flat_at 4096 13944 (by norm_num)
  refine ⟨flat 4096 13944, h1, by exact_mod_cast h2, h3, h4, h5, h6, ?_⟩
  rw [h6, h7]; exact (small (by simp) (by simp)).trans_le (many (by norm_num))

/-- The signer sends its first `k` pieces, and exactly one of the first `k` events holds. -/
def oneOf (n H k : ℕ) [NeZero k] (hk : k ≤ n) : Design n :=
  design (H := H) (pure ()) (strings n H) (unif (Fin k)) (fun _ x => List.ofFn fun i : Fin (k * H) => x (i.divNat.castLE hk) i.modNat)
    (fun _ m => univ.image fun j : Fin k => (j.castLE hk, fun i => m.getD (finProdFinEquiv (j, i)) false))
    fun _ r j => (r : ℕ) = j

theorem oneOf_at (n H k : ℕ) [NeZero k] (hk : k ≤ n) (hn : n ≤ 2 ^ 256) : ∃ D : Design n, D.Apart ∧ D.Light H 0 ∧ D.Fixes ∧ D.PrefixFree ∧
    D.Few ∧ (∀ σ x c j, chance (D.rest σ) (D.B σ x c · j) ≤ 1 / k) ∧ D.bits = (k * H : ℕ) ∧ chance D.run D.Signs = 1 := by
  refine ⟨oneOf n H k hk, apart, light le_rfl (each_map _), fixes, prefixFree (l := k * H) (by simp),
    few fun _ _ => card_image_le.trans (by simpa using hk.trans hn), fun σ x c j => ?_, bits_eq (by simp), ?_⟩
  · show chance (unif (Fin k)) (fun r => (r : ℕ) = j) ≤ 1 / k
    rw [chance_eq]
    by_cases h : (j : ℕ) < k
    · have : ∀ r : Fin k, ((r : ℕ) = j) ↔ r = ⟨j, h⟩ := fun r => by rw [Fin.ext_iff]
      simp only [this, mean_ind_eq, unif_apply]; simp
    · rw [(mean_ind_eq_zero (unif (Fin k)) fun r => (r : ℕ) = j).2 fun r _ (e : (r : ℕ) = j) => h (e ▸ r.2)]; simp
  · rw [← chance_true (oneOf n H k hk).run]
    refine chance_congr _ fun w => iff_true_intro ((signs_iff w).2 ⟨(show Fin k from w.r).castLE hk, ?_, rfl⟩)
    refine mem_image.2 ⟨w.r, mem_univ _, Prod.ext rfl (funext fun i => ?_)⟩
    have e := finProdFinEquiv.symm_apply_apply ((show Fin k from w.r), i)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    show (List.ofFn _).getD _ false = _
    rw [List.getD_eq_getElem _ _ (by simpa using (finProdFinEquiv ((show Fin k from w.r), i)).2), List.getElem_ofFn]
    simp only [Fin.eta, e.1, e.2]

/-- Control: with events of chance at most 0.0163 given all that the signer holds, which are not independent, the bound fails. -/
theorem no_independence : ∃ D : Design 4096, D.Apart ∧ D.Light 13944 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧
    (∀ σ x c j, chance (D.rest σ) (D.B σ x c · j) ≤ 0.0163) ∧ D.bits = 64 * 13944 ∧ chance D.run D.Signs = 1 ∧
    bound 4096 13944 0 0.0163 D.bits.toReal < 0.7 := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7, h8⟩ := oneOf_at 4096 13944 64 (by norm_num) (by norm_num)
  refine ⟨D, h1, by exact_mod_cast h2, h3, h4, h5, fun σ x c j => (h6 σ x c j).trans (by norm_num), by exact_mod_cast h7, h8, ?_⟩
  have e : net 13944 4096 = 13612 := by
    rw [net, show ((4096 : ℕ) : ℝ) = 2 ^ 12 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have := Real.rpow_le_rpow_of_exponent_ge' (x := 1 - 0.0163) (y := (66 : ℕ)) (z := ((64 * 13944 : ℝ) + 64) / 13612) (by norm_num) (by norm_num)
    (by positivity) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
  rw [Real.rpow_natCast] at this
  have h66 : (0.33 : ℝ) ≤ (1 - 0.0163) ^ 66 := by norm_num
  have hb : D.bits.toReal = 64 * 13944 := by rw [h7]; norm_num
  rw [bound, e, hb]
  have : ((4096 : ℕ) + 1 : ℝ) / 2 ^ 64 < 0.01 := by norm_num
  linarith

/-- Witness: a block with no eager answer meets its point. -/
theorem met_no_eager {O : Type} (X : Prices O) (hX : X.Fit) {n : ℕ} (hn : 1 ≤ n) : ∃ S : Schedule O, Blind S ∧ (∀ r s, (S r s).eager = ∅) ∧
    X.rounds (pure ()) (fun _ => S) ≤ .ofReal (X.point n 0).1 ∧ X.cost (pure ()) (fun _ => S) ≤ .ofReal (X.point n 0).2 := by
  have l : 0 ≤ n := Nat.zero_le n
  have hle := X.h_mono l
  have hh := X.h_pos hX.1 hn
  obtain ⟨R, eR⟩ := CanLift.prf (β := ℝ≥0) (X.point n 0).1 (div_nonneg (by linarith) hh.le)
  obtain ⟨C, eC⟩ := CanLift.prf (β := ℝ≥0) (X.point n 0).2
    (div_nonneg (add_nonneg (by positivity) (mul_nonneg X.call.coe_nonneg (by linarith))) hh.le)
  refine ⟨block X n 0, fun r s s' e => by simp only [block, e], fun r s => ?_, ?_, ?_⟩
  · unfold block; split_ifs <;> simp
  · simpa [Prices.rounds, ← eR] using block_le X hX hn l 0 1 R (by simp [eR])
  · simpa [Prices.cost, ← eC] using block_le X hX hn l 1 0 C (by simp [eC])

end LowerBounds.LocalRounds.Witness
