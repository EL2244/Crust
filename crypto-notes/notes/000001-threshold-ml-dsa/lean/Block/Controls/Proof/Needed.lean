import Block.Controls.Proof.Learns
import Common.Tools.Challenge
import Block.Witness.Vanish
/-! # The cover and the check at loading are needed -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open scoped ENNReal

variable {cov chk : Bool} {g : Table} {msg : Bytes} {s : Pair} {γ : Fp} {x x' : Keying} {b : Batch}
/-- What the two kits on lines share: the range of the window, the thresholds, and a coin that allows the nonce 0. -/
structure Lined : Prop where
  (lo : 1348691429588 ≤ kit.lo ∧ kit.lo ≤ 1616696263796) (hi : 10192341052131 ≤ kit.hi ∧ kit.hi ≤ 10692616742653)
  (th : kit.threshold = lines18.threshold) (zero : ∃ k, Witness.Vanishes k)
/-! ## The shift of `v` -/
theorem lie_values : KeyVec.values (lie γ).1 = Pi.single 2816 γ := ungroup_group (by norm_num) _
theorem vOf_lie (K : Auth) (c : Poly) : vOf K γ b c = vOf K 0 b c + (-12 * row.g₁ ^ 2 * (c.mul c.conj 0 : ℤ) : Fp) * γ := by
  have e : (loadOf K γ b).1 = (loadOf K 0 b).1 + (lie γ).1 := by simp [loadOf, lie_zero]
  have s1 : (lie γ).1.s1 = 0 := funext fun k => by
    rw [KeyVec.s1, lie_values]; exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _
  have s2 : (lie γ).1.s2 = 0 := funext fun k => by
    rw [KeyVec.s2, lie_values]; exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _
  have ga : (lie γ).1.gamma = Pi.single 0 γ := funext fun k => by
    rw [KeyVec.gamma, lie_values, Pi.single_apply, Pi.single_apply]; exact if_congr ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega), fun h => Fin.ext (by rw [h]; rfl)⟩ rfl rfl
  have co : vCoef row c (loadOf K γ b).1 = vCoef row c (loadOf K 0 b).1 := funext fun j => by
    rcases j with (j | j) | j | j | j <;> simp only [vCoef, e, KeyVec.s1_add, KeyVec.s2_add, s1, s2, add_zero]
  simp only [vOf, vConst, co]
  rw [e, KeyVec.gamma_add, ga]
  simp only [Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  have : vCoef row c (loadOf K 0 b).1 (.inr (.inr (.inl 0))) = -12 * row.g₁ ^ 2 * (c.mul c.conj 0 : ℤ) := by
    simp [vCoef]
  rw [this]; ring
theorem square_ne {c : Poly} (h : ∀ k, |c k| ≤ 1) (h0 : c ≠ 0) : (-12 * row.g₁ ^ 2 * (c.mul c.conj 0 : ℤ) : Fp) ≠ 0 := by
  have e : c.mul c.conj 0 = ∑ e, c (-e) ^ 2 := sum_congr rfl fun e _ => by
    by_cases he : e = 0
    · simp [he, Poly.conj, sq]
    · simp [he, Poly.conj, sq]
  have up : ∑ e, c (-e) ^ 2 ≤ 256 := (sum_le_card_nsmul _ _ 1 fun e _ => by have := h (-e); rw [← sq_abs]; nlinarith [abs_nonneg (c (-e))]).trans (by simp)
  obtain ⟨k, hk⟩ := ne_iff.1 h0
  have lo : 0 < ∑ e, c (-e) ^ 2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨-k, mem_univ _, by rw [neg_neg]; exact pow_pos (abs_pos.2 hk) 2 |>.trans_eq (sq_abs _)⟩
  have g : row.g₁ = 5 ∨ row.g₁ = 6 := by
    show kit.size.row.g₁ = 5 ∨ kit.size.row.g₁ = 6
    cases kit.size; exacts [.inl rfl, .inr rfl]
  rcases g with g | g
  · rw [e, g, show (-12 * ((5 : ℕ) : Fp) ^ 2 : Fp) = ((-300 : ℤ) : Fp) by norm_num, ← Int.cast_mul, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun d => by have := Int.le_of_dvd (by omega) (dvd_neg.2 d); simp only [Moulin.P] at this; omega
  · rw [e, g, show (-12 * ((6 : ℕ) : Fp) ^ 2 : Fp) = ((-432 : ℤ) : Fp) by norm_num, ← Int.cast_mul, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun d => by have := Int.le_of_dvd (by omega) (dvd_neg.2 d); simp only [Moulin.P] at this; omega
theorem accepts_half (L : Lined) (r : Fp) : 1 ≤ 2 * mean (unif Fp) fun v => ind (Accepts row v r) := by
  have hr : r.val / 2 ^ 37 < 120 := by have := ZMod.val_lt r; unfold Moulin.P at this; omega
  set first := 2 ^ 37 * (r.val / 2 ^ 37); set last := min (first + 2 ^ 37) Moulin.P - 1 with hl
  have fl : first ≤ last ∧ last < first + 2 ^ 37 := by have := ZMod.val_lt r; unfold Moulin.P at *; omega
  have : 8300000000000 ≤ #{v : Fp | Accepts row v r} := by
    rw [← card_range 8300000000000]
    refine card_le_card_of_injOn (fun u => ((last + (1616696263796 + u) : ℕ) : Fp)) (fun u hu => ?_) fun u hu u' hu' e => ?_
    · have hu := mem_range.1 hu
      have e₁ : (((last + (1616696263796 + u) : ℕ) : Fp) - last).val = 1616696263796 + u := by
        rw [Nat.cast_add, add_sub_cancel_left, ZMod.val_cast_of_lt (by unfold Moulin.P; omega)]
      have e₂ : (((last + (1616696263796 + u) : ℕ) : Fp) - first).val = last - first + (1616696263796 + u) := by
        rw [show last + (1616696263796 + u) = first + (last - first + (1616696263796 + u)) by omega, Nat.cast_add, add_sub_cancel_left,
          ZMod.val_cast_of_lt (by unfold Moulin.P; omega)]
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      show kit.lo ≤ (_ - (last : Fp)).val ∧ (_ - (last : Fp)).val ≤ (_ - (first : Fp)).val ∧ (_ - (first : Fp)).val < kit.hi
      have := L.lo; have := L.hi
      rw [e₁, e₂]; omega
    · have hu := mem_range.1 hu; have hu' := mem_range.1 hu'
      simp only [Nat.cast_add, add_right_inj] at e
      have := congrArg ZMod.val e
      rwa [ZMod.val_cast_of_lt (by unfold Moulin.P; omega), ZMod.val_cast_of_lt (by unfold Moulin.P; omega)] at this
  rw [mean_unif, ZMod.card, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul]
  simp only [ind, sum_boole]
  exact_mod_cast (show Moulin.P ≤ 2 * 8300000000000 by decide).trans (Nat.mul_le_mul_left 2 (by convert this))
theorem mean_affine {a : Fp} (h : a ≠ 0) (v : Fp) (φ : Fp → ℝ≥0∞) : mean (unif Fp) (fun γ => φ (v + a * γ)) = mean (unif Fp) φ :=
  mean_unif_equiv ((Equiv.mulLeft₀ a h).trans (Equiv.addLeft v)) φ
theorem mean_addLeft {G : Type} [Fintype G] [AddGroup G] (a : G) (φ : G → ℝ≥0∞) : mean (unif G) (fun u => φ (a + u)) = mean (unif G) φ :=
  mean_unif_equiv (Equiv.addLeft a) φ

/-! ## Lower bounds -/
theorem errors_cell {K c} (r) (h : r ≠ .cell) : (b.tries 0).errors row b.M.1 (loadOf K γ b).1 c (b.tries 0).mw (vOf K γ b c) r = 0 := by
  cases r
  · simp only [Try.errors, attemptClaims, bare, Claim.error, Try.carried]
    rw [group_eq_sum _ _ (by omega)]; simp only [mul_el]; exact sub_self _
  · exact (Cover.openedValue ..).2 rfl
  · exact absurd rfl h
theorem cover_zero {K c} (h : Accepts row (vOf K γ b c) (b.tries 0).r) : coverOf cov K γ b c = 0 := by
  have : (b.tries 0).errors row b.M.1 (loadOf K γ b).1 c (b.tries 0).mw (vOf K γ b c) = 0 := (Try.errors_eq_zero ..).2 ⟨rfl, rfl, h⟩
  simp only [coverOf, tryCheck, this, Pi.zero_apply, mul_zero, sum_const_zero, cover_hides.1, ite_self]
theorem win_of (hs : s ∈ Stock.key.support) (hx : x ∈ (law₀ s).support) (h : (tr g msg s x x' b).Keeps) {p} (hp : pickOf g (key g s x) b msg = some p)
    (h₁ : (b.tries 0).Δ.1 .cell ≠ 0) (h₂ : ¬ (tr g msg s x x' b).Accepts p.c) (lc : loadCheck chk x.M γ b = 0) (cv : coverOf cov x.M γ b p.c = 0) :
    Win cov chk g msg s γ x b := by
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  exact ⟨stores hs hx h, lc, p, hp, (meaning s b 0 p.c).2 ⟨h₁, h₂⟩,
    reduce_sum cv (Stock.key_short hs).1 (by rw [hM]; exact add_zero _) h.2⟩
attribute [local irreducible] pickOf in
theorem lower (n : ℕ) (μ : PMF Fp) (h : ∀ g s x x' b, s ∈ Stock.key.support → x ∈ (law₀ s).support → (tr g msg s x x' b).Rejected →
    1 ≤ n * mean μ fun γ => ind (Win cov chk g msg s γ x b)) :
    chance msg Trial.Rejected ≤ n * learned (edited caps (edit cov chk)) μ msg := random_le n fun g => by
  rw [trial_eq, learned_eq, ← mean_mul]
  refine mean_mono _ fun s hs => ?_
  rw [← mean_mul]
  refine mean_mono _ fun x hx => mean_le _ fun x' _ => ?_
  rw [← mean_mul, block, mean_bind]
  refine mean_mono _ fun κ _ => mean_mono _ fun b _ => ?_
  by_cases r : (tr g msg s x x' b).Rejected; exacts [(ind_pos r).trans_le (h g s x x' b hs hx r), (ind_neg r).trans_le zero_le]
attribute [local irreducible] pickOf in
theorem cover_lower : chance msg Trial.Rejected ≤ learned (edited caps noCover) (.pure 0) msg :=
  (lower (cov := false) (chk := true) 1 _ fun g s x x' b hs hx ⟨K, p, hp, _, h₁, h₂⟩ => by
    obtain ⟨χ, hM⟩ := mem_law₀ hx
    rw [mean_pure, ind_pos (win_of hs hx K hp h₁ h₂ (hM ▸ loadCheck_true b) rfl)]; simp).trans_eq (by rw [Nat.cast_one, one_mul]; rfl)
attribute [local irreducible] pickOf Accepts vOf in
theorem load_lower (L : Lined) : chance msg Trial.Rejected / 2 ≤ learned (edited caps noLoadCheck) (unif Fp) msg := by
  rw [div_le_iff₀' two_pos]
  refine lower (cov := true) (chk := false) 2 _ fun g s x x' b hs hx ⟨K, p, hp, h₀, h₁, h₂⟩ => ?_
  have ab : ∀ k, |p.c k| ≤ 1 := by
    obtain ⟨j, -, -, hc⟩ := pick_spec (g := g) (A := A0 g x) (p := p) (by
      rw [← show pickOf g (key g s x) b msg = some p from hp]; unfold pickOf
      simp only [pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]; rfl)
    rw [hc]; exact sampleInBall_abs _
  refine (accepts_half L (b.tries 0).r).trans (mul_le_mul_right ?_ _)
  rw [← mean_affine (square_ne ab h₀) (vOf x.M 0 b p.c)]
  exact mean_mono _ fun γ _ => ind_mono fun acc => win_of hs hx K hp h₁ h₂ rfl (cover_zero (by rw [vOf_lie]; exact acc))

/-! ## Upper bounds -/
theorem mean_unif_shift {G H : Type} [Fintype G] [AddGroup G] [Fintype H] [Nonempty H] (ι : H → G) (φ : G → ℝ≥0∞) :
    mean (unif G) φ = mean (unif G) fun w => mean (unif H) fun u => φ (w + ι u) := by
  rw [mean_comm]; exact ((mean_congr _ fun u _ => mean_unif_equiv (Equiv.addRight (ι u)) φ).trans (mean_const ..)).symm
/-- The batch with other keys of the key rows and of the cover rows of attempt 0. -/
def rekey (b : Batch) (u : (Fin 982 → F) × (Fin 429 → F)) : Batch :=
  ⟨b.M, b.Δ + u.1, fun a => { b.tries a with Δ := (b.tries a).Δ + (Pi.single 0 (0, 0, u.2) : Slot → Keys AttemptRow) a }⟩
theorem mean_rekey {H : Type} [Fintype H] [Nonempty H] (ι : H → (Fin 982 → F) × (Fin 429 → F)) (φ : Batch → ℝ≥0∞) :
    mean block φ = mean block fun b => mean (unif H) fun u => φ (rekey b (ι u)) := by
  simp only [block, mean_bind, Batch.law, mean_bind', mean_pure']
  refine mean_congr _ fun κ _ => mean_congr _ fun β _ => mean_congr _ fun d _ => (mean_unif_shift (fun u => ((0 : Auth), (ι u).1, fun a =>
    ((0 : Fin 768 → Fp), (Pi.single 0 (0, 0, (ι u).2) : Slot → Keys AttemptRow) a))) _).trans (mean_congr _ fun w _ => mean_congr _ fun u _ => ?_)
  simp only [rekey, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zero]
theorem pow_ratio {a p n m : ℕ} (h : a * 2 ≤ p) (hp : p ≠ 0) (hm : m ≤ n) : ((a ^ n : ℕ) : ℝ≥0∞) / (p ^ n : ℕ) ≤ 1 / 2 ^ m := by
  rw [ENNReal.div_le_iff (by simp [hp]) (by simp), one_div, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hm)).trans ((mul_pow ..).ge.trans (Nat.pow_le_pow_left h _))
theorem mean_box {α : Type} [Fintype α] [Nonempty α] {n a m : ℕ} (S : Fin n → Finset α) (h : ∀ k, #(S k) ≤ a) (ha : a * 2 ≤ Fintype.card α)
    (hm : m ≤ n) : mean (unif (Fin n → α)) (fun Z => ind (∀ k, Z k ∈ S k)) ≤ 1 / 2 ^ m := by
  refine le_trans (mean_mono _ fun Z _ => ind_mono fun e => mem_coe.2 (Fintype.mem_piFinset.2 e))
    ((mean_unif_set (α := Fin n → α) (Fintype.piFinset S : Finset (Fin n → α)) (a ^ n) ?_).trans ?_)
  · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Nat.cast_le]
    exact (prod_le_pow_card _ _ _ fun k _ => h k).trans_eq (by rw [card_univ, Fintype.card_fin])
  · rw [Fintype.card_fun, Fintype.card_fin]; exact pow_ratio ha Fintype.card_ne_zero hm
theorem reduce_rare (a : Vec 5 Fp) (t : Vec 5 Fq) : mean (unif (Vec 5 Fp)) (fun Z => ind (reduce (a + Z) = t)) ≤ 1 / 2 ^ 1000 := by
  rw [mean_addLeft a fun Z => ind (reduce Z = t)]
  have one (y : Fq) : #{v : Fp | (v.val : Fq) = y} ≤ 1966081 := by
    rw [← card_range 1966081]
    refine card_le_card_of_injOn (fun v => v.val / q) (fun v _ => mem_range.2 ?_) fun v hv v' hv' e => ZMod.val_injective _ ?_
    · have := ZMod.val_lt v; unfold Moulin.P at this; unfold q; beta_reduce; omega
    · have := (ZMod.natCast_eq_natCast_iff' ..).1 ((mem_filter.1 hv).2.trans (mem_filter.1 hv').2.symm)
      rw [← Nat.div_add_mod v.val q, ← Nat.div_add_mod v'.val q, this, show v.val / q = v'.val / q from e]
  refine le_trans (mean_mono _ fun Z _ => ind_mono (p' := ∀ k, Z k ∈ ({v : Fp | (v.val : Fq) = t k} : Finset Fp))
    fun e k => mem_filter.2 ⟨mem_univ _, congrFun e k⟩) (mean_box (fun k => {v : Fp | (v.val : Fq) = t k}) (fun k => one _) (by rw [ZMod.card]; decide) (by decide))
theorem mean_cover {δ : F} (h : δ ≠ 0) (d) (φ : Vec 5 Fp → ℝ≥0∞) :
    mean (unif (Fin 429 → F)) (fun u => φ (Moulin.cover δ (d + u))) = mean (unif _) φ := by
  rw [mean_addLeft d fun u => φ (Moulin.cover δ u), ← cover_hides.2 δ h, mean_map]
theorem covered_rare {δ : F} (h : δ ≠ 0) (a d t) : mean (unif (Fin 429 → F)) (fun u => ind (reduce (a + Moulin.cover δ (d + u)) = t)) ≤ 1 / 2 ^ 1000 :=
  (mean_cover h d fun Z => ind (reduce (a + Z) = t)).trans_le (reduce_rare a t)
attribute [local irreducible] pickOf in
theorem honest_rare (hx : x ∈ (law₀ s).support) : mean block (fun b => ind (Win true true g msg s 0 x b)) ≤ 1 / 2 ^ 1000 := by
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  rw [mean_rekey (fun u : Fin 429 → F => (0, u))]
  refine mean_le _ fun b _ => ?_
  have pk (u) : pickOf g (key g s x) (rekey b (0, u)) msg = pickOf g (key g s x) b msg := by unfold pickOf; rfl
  cases hp : pickOf g (key g s x) b msg with
  | none => exact mean_le _ fun u _ => (ind_neg fun ⟨_, _, _, e, _⟩ => nomatch hp.symm.trans ((pk u).symm.trans e)).trans_le zero_le
  | some p =>
    have tc (u) : tryCheck x.M 0 (rekey b (0, u)) p.c = tryCheck x.M 0 b p.c := by
      simp only [tryCheck, rekey, Pi.single_eq_same, Prod.fst_add, add_zero]; rfl
    by_cases z : tryCheck x.M 0 b p.c = 0
    · refine mean_le _ fun u _ => (ind_neg fun ⟨_, _, p', e, r, _⟩ => ?_).trans_le zero_le
      cases hp.symm.trans ((pk u).symm.trans e)
      rw [← tc u, tryCheck, sum_eq_single .cell (fun r _ h => by rw [errors_cell r h, mul_zero]) (by simp)] at z
      rw [Rejects, cell_check] at r
      refine r ((congrArg (_ * ·) ?_).trans z)
      simp only [vOf, loadOf, lie_zero, add_zero, hM]; rfl
    · refine le_trans (mean_mono _ fun u _ => ind_mono (p' := reduce (sumOf false x.M 0 b x 0 p.c + Moulin.cover (tryCheck x.M 0 b p.c)
        ((b.tries 0).Δ.2.2 + u)) = (nonce (b.tries 0)).1 + scale p.c (modq s.1)) fun ⟨_, _, p', e, _, r⟩ => ?_) ?_
      · cases hp.symm.trans ((pk u).symm.trans e)
        refine (congrArg reduce ?_).trans r
        simp only [sumOf, coverOf, tc, if_true, Bool.false_eq_true, if_false, add_zero]
        rw [add_right_comm]; simp only [rekey, Pi.single_eq_same]; rfl
      · exact covered_rare z ..
theorem card_F : (Fintype.card F : ℝ≥0∞) = Moulin.P ^ 3 := by rw [cover_fieldSize]; norm_cast
theorem load_caught (hγ : γ ≠ 0) {χ} (h : loadCheck true (authOf s χ) γ b = 0) : χ = 0 ∨ b.Δ 938 = 0 := by
  have e (j) : keyError b.M (loadOf (authOf s χ) γ b) j = χ * (lie γ).1 j := by
    simp only [keyError, loadOf, authOf, lie, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  have z (j : Fin 982) (hj : j ≠ 938) : (lie γ).1 j = 0 := coords.injective (funext fun a => by
    rw [lie, coords_group, map_zero, Pi.zero_apply]; split_ifs
    · exact Pi.single_eq_of_ne (fun h => hj (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) _
    · rfl)
  have nz : (lie γ).1 938 ≠ 0 := fun h => hγ (by have := congrFun (congrArg coords h) 2; rwa [lie, coords_group, map_zero, dif_pos (by decide)] at this)
  rw [loadCheck, if_pos rfl, sum_eq_single 938 (fun j _ hj => by rw [e, z j hj, mul_zero, mul_zero]) (by simp), e] at h
  simpa [nz, or_comm] using h
theorem upper (μ : PMF Fp) : fixed g ((capped (upon caps (edited caps (edit true true))) caps).game {1, 3} learns (reader μ msg)) True ≤
    1 / 2 ^ 1000 + mean μ (fun γ => ind (γ ≠ 0)) * (2 / Moulin.P ^ 3) := by
  rw [learned_eq]
  refine mean_le _ fun s _ => ?_
  have a : mean (law₀ s) (fun x => ind (x.M.2.1 = 0)) = 1 / Moulin.P ^ 3 := by
    simp only [Keying.law, mean_bind', mean_pure', mean_map', mean_const, authOf, mean_ind_eq, unif_apply, card_F, one_div]
  have b : mean block (fun b => ind (b.Δ 938 = 0)) ≤ 1 / Moulin.P ^ 3 := by
    rw [mean_rekey (fun u : F => (Pi.single 938 u, 0))]
    refine mean_le _ fun b _ => (mean_congr _ fun u _ => ind_congr (p' := u = -b.Δ 938) ?_).trans_le ?_
    · simp [rekey, add_eq_zero_iff_eq_neg']
    · rw [mean_ind_eq, unif_apply, card_F, one_div]
  calc _ ≤ mean (law₀ s) fun x => mean block fun b => ind (Win true true g msg s 0 x b) +
          mean μ (fun γ => ind (γ ≠ 0)) * (ind (x.M.2.1 = 0) + ind (b.Δ 938 = 0)) := by
        refine mean_mono _ fun x hx => mean_mono _ fun b _ => ?_
        rw [← mean_mul_const, add_comm, ← mean_add_const]
        refine mean_mono _ fun γ _ => ?_
        by_cases h : γ = 0
        · subst h; exact le_add_self
        · obtain ⟨χ, hM⟩ := mem_law₀ hx
          rw [ind_pos h, one_mul]
          exact ((ind_mono fun w => by have := load_caught h (hM ▸ w.2.1); rwa [hM]).trans (ind_or_le ..)).trans le_self_add
    _ ≤ mean (law₀ s) fun x => 1 / 2 ^ 1000 + mean μ (fun γ => ind (γ ≠ 0)) * (ind (x.M.2.1 = 0) + 1 / Moulin.P ^ 3) := by
        refine mean_mono _ fun x hx => ?_
        rw [mean_add, mean_mul, mean_add, mean_const]
        gcongr; exact honest_rare hx
    _ = _ := by rw [mean_add, mean_const, mean_mul, mean_add_const, a, ← two_mul, mul_one_div]
theorem coverNeeded : CoverNeeded := fun msg => ⟨cover_lower, by
  rw [ideal_eq]
  refine (random_le_const (ε := 1 / 2 ^ 1000) (by simp) fun g => (upper _).trans_eq ?_).trans_eq (by simp)
  rw [mean_pure, ind_neg (not_not.2 rfl), zero_mul, add_zero]⟩
theorem loadCheckNeeded (L : Lined) : LoadCheckNeeded := fun msg => ⟨load_lower L, by
  rw [ideal_eq]
  refine (random_le_const (ε := 2 / Moulin.P ^ 3 + 1 / 2 ^ 1000) (by simp [ENNReal.div_eq_top]) fun g => (upper _).trans ?_).trans_eq ?_
  · rw [add_comm]; gcongr; exact mul_le_of_le_one_left' (mean_ind_le_one ..)
  · rw [ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp)]; simp⟩
end Block.Controls
