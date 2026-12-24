import Common.Threshold.Proof.Mldsa
import Common.Threshold.Proof.AverageFrom
/-! # A matrix of the model under which the signer seldom signs

The model draws the matrix uniformly, so each matrix can occur. With `-γ₂` on the diagonal and the zero secret, the test on
the low bits refuses each nonce that has a coefficient in a set of 6,288 values, whatever the hash gives. So a bound on the
signer under every key of the model cannot be small. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common ENNReal
namespace Diagonal
variable {Q : Type} {R : Q → Type}

theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]; exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
/-- An event of a sequence has at most the chance of `G` in the first part, plus a bound that holds outside `G`. -/
theorem bind_le {α β : Type} (u : PMF β) (f : β → PMF α) (E : Set α) (G : Set β) (c : ℝ≥0∞)
    (h : ∀ b ∈ u.support, b ∉ G → (f b).toOuterMeasure E ≤ c) : (u.bind f).toOuterMeasure E ≤ u.toOuterMeasure G + c := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply u]
  calc _ ≤ ∑' b, (G.indicator u b + u b * c) := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ G
        · rw [Set.indicator_of_mem hb]
          exact le_trans (mul_le_of_le_one_right' (outer_le_one _ _)) le_self_add
        · by_cases hs : b ∈ u.support
          · rw [Set.indicator_of_notMem hb, zero_add]; exact mul_le_mul_right (h b hs hb) _
          · rw [PMF.mem_support_iff, not_not] at hs; simp [hs]
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- A loop of `n` passes gives a value at most `n` times as often as one pass. -/
theorem loop_le {α : Type} (g : (x : Q) → R x) (p : Prog Q R (Option α)) (a : ℝ≥0∞)
    (h : (fixed g p).toOuterMeasure {x | x ≠ none} ≤ a) :
    ∀ n : ℕ, (fixed g (firstSome p n)).toOuterMeasure {x | x ≠ none} ≤ n * a
  | 0 => by simp [firstSome, PMF.toOuterMeasure_pure_apply]
  | n + 1 => by
    rw [firstSome, fixed_bind]
    refine le_trans (bind_le _ _ _ {x | x ≠ none} (n * a) fun b _ hb => ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_not] at hb; subst hb; exact loop_le g p a h n
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]; gcongr

/-- The matrix with `-γ₂` on its diagonal. -/
def diag : Mat := fun r j k => if r.val = j.val ∧ k = 0 then -261888 else 0
theorem diag_app (v : Vec 5 Fq) (i : Fin (5 * 256)) : diag.app v ⟨i.val, by omega⟩ = -261888 * v i := by
  unfold Mat.app
  rw [Finset.sum_eq_single i.divNat]
  · unfold ringMul
    rw [Finset.sum_eq_single i.modNat]
    · have e : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i
      rw [e]
      have e2 : (Fin.modNat (m := 6) (n := 256) ⟨i.val, by omega⟩) = i.modNat := rfl
      rw [e2, if_pos le_rfl, sub_self]
      simp [diag, Fin.divNat]
    · intro b _ hb
      have e2 : (Fin.modNat (m := 6) (n := 256) ⟨i.val, by omega⟩) = i.modNat := rfl
      rw [e2]
      have : i.modNat - b ≠ 0 := sub_ne_zero.2 hb.symm
      simp [diag, this]
    · simp
  · intro b _ hb
    have : ¬ ((Fin.divNat (m := 6) (n := 256) ⟨i.val, by omega⟩).val = b.val) := fun h => hb (Fin.ext h.symm)
    unfold ringMul
    simp only [diag, this, false_and, if_false, neg_zero, ite_self, zero_mul, Finset.sum_const_zero]
  · simp

/-- Values of a coefficient of the nonce at which the low bits of `-γ₂ y` fail the signer's test. -/
def Bad (y : ℤ) : Prop := -6303 ≤ y ∧ y ≤ 6271 ∧ y % 2 = 1
theorem bad_low (y : ℤ) (h : Bad y) : 261888 - 196 ≤ (decompose (-261888 * (y : Fq))).2.natAbs := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : ((-261888 * (y : Fq)).val : ℤ) = 261888 * (32 - y % 32) + 1 + y / 32 := by
    have : (-261888 * (y : Fq)) = ((261888 * (32 - y % 32) + 1 + y / 32 : ℤ) : Fq) := by
      have hy : y = 32 * (y / 32) + y % 32 := by omega
      have : (261888 * (32 - y % 32) + 1 + y / 32 : ℤ) = -261888 * y + 8380417 * (1 + y / 32) := by omega
      rw [this]; push_cast
      have : (8380417 : Fq) = 0 := by decide
      rw [this]; simp
    rw [this, ZMod.val_intCast]
    refine Int.emod_eq_of_lt (by omega) ?_
    show _ < ((8380417 : ℕ) : ℤ)
    omega
  have m : (261888 * (32 - y % 32) + 1 + y / 32 : ℤ) % 523776 = 261889 + y / 32 := by
    have : (261888 * (32 - y % 32) + 1 + y / 32 : ℤ) = (261889 + y / 32) + 523776 * (15 - y % 32 / 2) := by omega
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have b1 : -197 ≤ y / 32 := by omega
  have b2 : y / 32 ≤ 195 := by omega
  (rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [e, m]
  have b3 : 1 ≤ y % 32 := by omega
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  clear m e h1 h2 h3
  generalize y / 32 = a at *
  generalize y % 32 = t at *
  split_ifs <;> simp only [] <;> omega

/-- The other values. -/
def good (n : ℕ) : Finset (Fin n) := univ.filter fun v => ¬ Bad (-524287 + (v.val : ℤ))
theorem good_card (n m : ℕ) (hm : m ≤ 6288) (hn : 530560 ≤ n) : #(good n) + m ≤ n := by
  have h1 : #(univ.filter fun v : Fin n => Bad (-524287 + (v.val : ℤ))) + #(good n) = n := by
    unfold good; rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have h2 : m ≤ #(univ.filter fun v : Fin n => Bad (-524287 + (v.val : ℤ))) := by
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin m)))
      (t := univ.filter fun v : Fin n => Bad (-524287 + (v.val : ℤ)))
      (fun j => ⟨517984 + 2 * j.val, by omega⟩)
      (fun j _ => by
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, ?_⟩)
        have := j.2
        show Bad (-524287 + ((517984 + 2 * j.val : ℕ) : ℤ))
        unfold Bad; push_cast; omega)
      (fun a _ b _ h => by simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega))
    rwa [card_univ, Fintype.card_fin] at this
  omega
theorem box_gen (d w : ℕ) : (boxInt d (-524287) w).toOuterMeasure {y | ∀ i, ¬ Bad (y i)} =
    (#(good (w + 1)) : ℝ≥0∞) ^ (d * 256) * (((w + 1 : ℕ) : ℝ≥0∞) ^ (d * 256))⁻¹ := by
  show (PMF.map _ _).toOuterMeasure _ = _
  rw [PMF.toOuterMeasure_map_apply]
  have : ((fun (v : Vec d (Fin (w + 1))) i => (-524287 : ℤ) + ((v i).val : ℤ)) ⁻¹' {y | ∀ i, ¬ Bad (y i)}) =
      ↑(Fintype.piFinset fun _ : Fin (d * 256) => good (w + 1)) := by
    ext v; simp [good]
  rw [this, PMF.toOuterMeasure_apply_finset]
  simp only [unif, PMF.uniformOfFintype_apply, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
def rateOf (a b : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := a ^ n * (b ^ n)⁻¹
theorem box_gen' (d w : ℕ) (hw : w = 1048575) : (boxInt d (-524287) w).toOuterMeasure {y | ∀ i, ¬ Bad (y i)} ≤
    rateOf 1042288 1048576 (d * 256) := by
  rw [box_gen]
  have h1 := good_card (w + 1) 6288 le_rfl (by omega)
  have h2 : #(good (w + 1)) ≤ 1042288 := by omega
  have h3 : ((#(good (w + 1)) : ℕ) : ℝ≥0∞) ≤ 1042288 := by exact_mod_cast h2
  have h4 : ((w + 1 : ℕ) : ℝ≥0∞) = 1048576 := by rw [show w + 1 = 1048576 by omega]; rfl
  rw [h4]
  exact mul_le_mul' (pow_le_pow_left' h3 _) le_rfl
/-- The chance that no coefficient of the nonce is bad. -/
@[irreducible] def rate : ℝ≥0∞ := rateOf 1042288 1048576 (5 * 256)
theorem box_good : (boxInt 5 (-524287) 1048575).toOuterMeasure {y | ∀ i, ¬ Bad (y i)} ≤ rate := by
  unfold rate; exact box_gen' 5 _ rfl
theorem rateOf_real (a b : ℝ≥0∞) (n : ℕ) : (rateOf a b n).toReal = (a.toReal / b.toReal) ^ n := by
  unfold rateOf
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_pow, div_pow, div_eq_mul_inv]
theorem rateOf_ne (a b : ℝ≥0∞) (n : ℕ) (ha : a ≠ ⊤) (hb : b ≠ 0) : rateOf a b n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ha) (ENNReal.inv_ne_top.2 (pow_ne_zero _ hb))
theorem scale_zero6 (c : Fin 256 → ℤ) : scale c (modq (0 : Vec 6 ℤ)) = 0 := by
  funext i; simp [scale, ringMul, modq]
/-- Under the diagonal matrix with `s₂ = 0`, one pass is accepted only if no coefficient of the nonce is bad. -/
theorem attempt_rate (g : (x : Q) → R x) (hash : Bytes → Prog Q R Out) (ω : ℕ) (s1 : Vec 5 ℤ) (mu : Bytes) :
    (fixed g (Stock.attempt hash ω diag (s1, 0) mu)).toOuterMeasure {x | x ≠ none} ≤ rate := by
  unfold Stock.attempt
  rw [sample_bind, fixed_draw]
  refine le_trans (bind_le _ _ _ {y | ∀ i, ¬ Bad (y i)} 0 fun y _ hy => ?_) (by rw [add_zero]; exact box_good)
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hy
  obtain ⟨i, hi⟩ := hy
  rw [fixed_bind]
  refine le_trans (bind_le _ _ _ ∅ 0 fun c _ _ => ?_) (by simp)
  obtain ⟨ct, c⟩ := c
  have hr : ¬ size (lowBits (diag.app (modq y) - scale c (modq (0 : Vec 6 ℤ)))) < 261888 - 196 := by
    rw [scale_zero6, sub_zero, not_lt]
    refine le_trans ?_ (Finset.le_sup (f := fun j => ((lowBits (diag.app (modq y))) j).natAbs) (mem_univ ⟨i.val, by omega⟩))
    simp only [lowBits_form, diag_app, modq]
    exact bad_low _ hi
  simp only [Pg.pure_eq, fixed_ret]
  rw [if_neg fun h => hr h.2.1]
  simp [PMF.toOuterMeasure_pure_apply]
theorem zero_key : ((0 : Vec 5 ℤ), (0 : Vec 6 ℤ)) ∈ Stock.key.support := by
  unfold Stock.key
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
  refine ⟨0, ?_, 0, ?_, rfl⟩
  all_goals
    show _ ∈ (PMF.map _ _).support
    rw [PMF.support_map]
    refine ⟨fun _ => ⟨4, by norm_num⟩, by simp, ?_⟩
    funext i; norm_num
set_option exponentiation.threshold 2000 in
theorem rate_real : rate.toReal ≤ 0.000454 := by
  unfold rate
  rw [rateOf_real]
  simp only [ENNReal.toReal_ofNat]
  norm_num
/-- The pair of keys with the diagonal matrix and the zero secret. -/
def key (full : Bool) (L ω : ℕ) : (World.rom.mldsa full Stock.key L ω).PK × (World.rom.mldsa full Stock.key L ω).SK :=
  (((fun _ => 0, diag), shown full (image diag (0, 0))), (fun _ => 0, diag), (0, 0))
theorem key_mem (g : (x : World.rom.Q) → World.rom.R x) (full : Bool) (L ω : ℕ) :
    key full L ω ∈ (fixed (Z := World.rom.Q) (V := World.rom.R) g (World.rom.mldsa full Stock.key L ω).keygen).support := by
  refine (mem_support_fixed_bind (Q := World.rom.Q) (R := World.rom.R) g (p := World.rom.matrix)).2
    ⟨(fun _ => 0, diag), ?_, ?_⟩
  · simp [World.rom, sample, fixed]
  refine (mem_support_fixed_bind (Q := World.rom.Q) (R := World.rom.R) g (p := sample Stock.key)).2
    ⟨(0, 0), by simpa [sample, fixed] using zero_key, ?_⟩
  exact (PMF.mem_support_pure_iff _ _).2 rfl
/-- Under that pair, at each fixed hash function, the signer gives a signature with chance at most `L` times the rate. -/
theorem key_signs (g : (x : World.rom.Q) → World.rom.R x) (full : Bool) (L ω : ℕ) :
    fixed (Z := World.rom.Q) (V := World.rom.R) g ((World.rom.mldsa full Stock.key L ω).sign (key full L ω).2 [] >>=
      verifyOpt (World.rom.mldsa full Stock.key L ω) (key full L ω) []) True ≤ L * rate := by
  rw [← PMF.toOuterMeasure_apply_singleton, fixed_bind]
  refine le_trans (bind_le _ _ _ {x | x ≠ none} 0 fun b _ hb => ?_) ?_
  · simp only [Set.mem_ofPred_eq, not_not] at hb; subst hb
    simp [verifyOpt]
  rw [add_zero]
  show (fixed (Z := World.rom.Q) (V := World.rom.R) g (digest World.rom.hash (.of (fun _ => 0, diag) (image diag (0, 0))) [] >>=
    fun mu => firstSome (Stock.attempt World.rom.hash ω diag (0, 0) mu) L)).toOuterMeasure _ ≤ _
  rw [fixed_bind]
  exact le_trans (bind_le _ _ _ ∅ (L * rate) fun mu _ _ => loop_le _ _ _ (attempt_rate _ _ _ _ _) L) (by simp)
theorem real_le {x : ℝ≥0∞} {L : ℕ} {δ : ℝ} (h : x ≤ L * rate) (h1 : 1 - δ ≤ x.toReal) : 1 - 0.000454 * L ≤ δ := by
  have hr : rate ≠ ⊤ := by unfold rate; exact rateOf_ne _ _ _ (by simp) (by simp)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) hr) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  have h4 : (L : ℝ) * rate.toReal ≤ L * 0.000454 := mul_le_mul_of_nonneg_left rate_real (Nat.cast_nonneg L)
  linarith
/-- An event of chance 0 holds at no possible result. -/
theorem good_of_zero {α : Type} (μ : PMF α) (G : α → Prop) (h : ((μ.map fun k => ¬ G k) True).toReal ≤ 0) {k : α}
    (hk : k ∈ μ.support) : G k := by
  by_contra hn
  have : True ∈ (μ.map fun k => ¬ G k).support := (PMF.mem_support_map_iff _ _ _).2 ⟨k, hk, eq_true hn⟩
  have z := le_antisymm h ENNReal.toReal_nonneg
  rw [ENNReal.toReal_eq_zero_iff] at z
  exact z.elim ((PMF.mem_support_iff _ _).1 this) (PMF.apply_ne_top _ _)
/-- Key generation calls no oracle, so its distribution is the same under random oracles and at each fixed function. -/
theorem keygen_law (g : (x : World.rom.Q) → World.rom.R x) (full : Bool) (L ω : ℕ) :
    World.rom.env.law (World.rom.mldsa full Stock.key L ω).keygen =
      fixed (Z := World.rom.Q) (V := World.rom.R) g (World.rom.mldsa full Stock.key L ω).keygen :=
  Env.law_random _ _
end Diagonal

theorem mldsa_not_every_key : MldsaNotEveryKey := by
  intro full L ω G δ Γ
  refine ⟨fun g h0 hδ => ?_, fun n h0 hδ => ?_⟩
  · unfold RareOutside at h0
    rw [Env.Pr_fixed, fixed_map] at h0
    exact Diagonal.real_le (Diagonal.key_signs g full L ω)
      (hδ _ (Diagonal.good_of_zero _ G h0 (Diagonal.key_mem g full L ω)) [])
  · unfold RareOutside Env.Pr at h0
    rw [Env.law_map, Diagonal.keygen_law (fun _ => (default : Out))] at h0
    refine Diagonal.real_le ?_ (hδ _ (Diagonal.good_of_zero _ G h0 (Diagonal.key_mem _ full L ω)) [] (fun _ => none) (by simp))
    exact lazy_le_const (Z := Bytes) (V := fun _ => Out) _ _ _ _ fun g => Diagonal.key_signs g full L ω
end Common.Threshold.Witness
