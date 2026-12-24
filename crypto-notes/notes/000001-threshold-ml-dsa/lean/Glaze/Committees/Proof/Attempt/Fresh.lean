import Glaze.Committees.Proof.Attempt.Local
/-! # Game 8: given high bits are rarely among the candidates -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real Ogive
open Finset hiding image
open scoped ENNReal
open Rime (phase cells)
open Rime.Constants (Good ec)
open AllLive.Proof (added div_cast count_bucket10 chance_boxes)
set_option exponentiation.threshold 7000
variable {ρ : Row}

theorem phase_opened (h : ρ.L = 0) (x : ρ.Wrap) (p) :
    (phase (ρ.opened x) p).val = 32 * (2 * (join x (m := 6 * 256) (by decide) p).val + 2) % 65536 := by
  rw [phase, ZMod.val_natCast, Row.opened, if_pos h, ZMod.val_natCast]
  simp only [q]
  generalize 2 * (join x (m := 6 * 256) (by decide) p).val + 2 = Y
  have hr := Nat.mod_lt Y (show 0 < 2048 by norm_num)
  rw [← Nat.div_add_mod Y 2048]
  generalize Y % 2048 = s at *
  rw [show (2048 * (Y / 2048) + s) * 8380417 / 2 ^ 11 = s * 8380417 / 2048 + 8380417 * (Y / 2048) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show s * 8380417 / 2048 < 8380417 by omega),
    Nat.div_eq_of_lt_le (k := 32 * s) (by omega) (by omega)]
  omega
theorem join_injective {α : Type} {m n : ℕ} (h : n + n = m) : Injective fun x : (Fin n → α) × (Fin n → α) => join x h := fun x y e => by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa only [Ogive.join, i.2, dif_pos] using congrFun e ⟨i, by omega⟩
  · simpa only [Ogive.join, show ¬ i.val + n < n by omega, dif_neg, not_false_eq_true, Nat.add_sub_cancel] using congrFun e ⟨i + n, by omega⟩
theorem unif_join : (unif ρ.Wrap).map (fun x => join x (m := 6 * 256) (by decide)) = unif _ := by
  refine unif_map_equiv (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨join_injective (by decide), ?_⟩))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add]
theorem wrap_rare (h : ρ.L = 0) (A : Mat) (w1) :
    mean (unif ρ.Wrap) (fun x => ind (∃ j, (cells A ρ.hid (ρ.opened x)).w1 j = w1)) ≤ ((2 ^ 6096 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hm : ρ.m = 1024 := if_pos h
  let T (a : Fin 4096 × AllLive.Proof.Moves) (p : Fin (6 * 256)) : Finset (ZMod ρ.m) :=
    {y | (64 * ((0 + y.val) % 1024) + (64 + (added A a.1 p).val)) % 65536 / 4096 = (w1 p - ((a.2.at p : ℤ) : ZMod 16)).val}
  refine le_trans (mean_ind_mono _ (E' := fun x => ∃ a, ∀ p, join x (m := 6 * 256) (by decide) p ∈ T a p) fun x _ e => ?_) ?_
  · obtain ⟨a, ha⟩ := bucket_of e
    refine ⟨a, fun p => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have := (div_cast (ZMod.val_lt _) _).1 (ha p)
    rw [ZMod.val_add, phase_opened h] at this
    have l := (ZMod.val_lt (join x (m := 6 * 256) (by decide) p)).trans_eq hm
    rw [← this]
    omega
  rw [← mean_map _ (fun x => join x (m := 6 * 256) (by decide)) fun y => ind (∃ a, ∀ p, y p ∈ T a p), unif_join, mean_ind]
  refine chance_boxes _ T 64 _ (Nat.two_pow_pos _) (fun a p => le_trans (card_le_card_of_injOn ZMod.val (fun y hy => ?_)
    fun _ _ _ _ e => ZMod.val_injective _ e) (count_bucket10 0 (64 + (added A a.1 p).val) (w1 p - ((a.2.at p : ℤ) : ZMod 16)).val)) (fun _ e => e) ?_
  · exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 ((ZMod.val_lt y).trans_eq hm), (mem_filter.1 (mem_coe.1 hy)).2⟩)
  · have h1 : Fintype.card (Fin 4096 × AllLive.Proof.Moves) = 4096 * 3073 ^ 3 := by
      simp only [AllLive.Proof.Moves, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    rw [h1, ZMod.card, hm, Fintype.card_fin]
    decide +kernel
theorem rare_numbers : ENNReal.ofReal (ec ^ 3) * (.ofReal 1.207 * ((2 ^ 6096 : ℕ) : ℝ≥0∞)⁻¹) ≤ .ofReal (ec / 2 ^ 6000) := by
  have e1 := one_le_ec; have e2 := ec_tight
  have p : (0 : ℝ) < 2 ^ 6000 := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 6096 = 2 ^ 6000 * 2 ^ 96 by rw [← pow_add]]
  refine ENNReal.ofReal_le_ofReal ?_
  generalize (2 : ℝ) ^ 6000 = P at *
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) p]
  have : ec ^ 3 * 1.207 ≤ ec * 2 ^ 96 := by nlinarith [mul_le_mul e2 e2 (by linarith) (by norm_num)]
  nlinarith
theorem rare {Γ : Setting} (τ : Test) {A : Mat} (L : Γ.ρ.L = 0) (V : 1183 ^ 2 < Γ.ρ.V) (hA : Good A) (k : Three.Kind Γ) (x off w1) :
    mean (nonces (exact Γ) A k) (fun y => ind (∃ j, (cells A Γ.ρ.hid ((model Γ τ).sum A k x off (Core.valuesOf (M := model Γ τ) A k y))).w1 j = w1)) ≤
      .ofReal (ec / 2 ^ 6000) := by
  have a := (Ogive.Local.values_le k gridDraws V (.inl L) hA).mean_le fun v => ind (∃ j, (cells A Γ.ρ.hid ((model Γ τ).sum A k x off v)).w1 j = w1)
  have b := (Three.cells Γ A k x off).mean_le fun W => ind (∃ j, (cells A Γ.ρ.hid (Γ.ρ.opened W)).w1 j = w1)
  rw [mean_map'] at a b
  exact a.trans ((mul_le_mul_right (b.trans (mul_le_mul_right (wrap_rare L A w1) _)) _).trans rare_numbers)
theorem freshInputs : FreshInputs := fun Γ τ A L V hA k x off w1 => by
  have := one_le_ec
  rw [chance, ← mean_ind]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (rare τ L V hA k x off w1)
end Glaze.Committees
