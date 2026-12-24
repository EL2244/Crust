import LowerBounds.Nonce.Pieces.Proof.Core
import LowerBounds.Nonce.Pieces.Statement
import LowerBounds.Reductions.Proof.Shown
import Common.Tools.Norm
/-! # Heavy points, light points and the rows -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Nonce.Pieces
open Common LowerBounds.Reductions Finset Classical
open scoped ENNReal NNReal

theorem twoParts : TwoParts := fun N n w _ f g h o hw hf hg f1 g1 => by
  have := ((hyper_window hw).pi (by positivity) (fun x y => by split_ifs <;> norm_num) n).pair (by positivity)
    (fun x y => prod_nonneg fun i _ => by split_ifs <;> norm_num) (f := fun x => f (o - x)) (fun x => (hf _).1)
    (fun x => (hg x).1) ((hf 0).1.trans (hf 0).2) (fun x => (hf _).2) (fun x => (hg x).2)
    ((Equiv.sum_comp (Equiv.subLeft o) f).trans_le f1) g1
  refine le_trans (le_of_eq (congrArg (· ^ 4) ?_)) (this.trans_eq ?_)
  · rw [← Equiv.sum_comp (Equiv.subLeft o)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [prod_boole]
    have : Within (2 * w) (Equiv.subLeft o x + y - o) ↔ ∀ i ∈ univ, (y i - x i).val < 2 * w := by
      rw [Equiv.subLeft_apply, show o - x + y - o = y - x by abel]
      simp only [Within, mem_univ, true_imp_iff, Pi.sub_apply]
    simp only [this]; split_ifs <;> simp
  · rw [mul_pow ((2 * w : ℝ) ^ n), ← pow_mul, mul_comm n 2, pow_mul, ← mul_assoc, ← mul_pow]; congr 2; ring

theorem light_le {N n w : ℕ} [NeZero N] (hw : 15 * w ≤ N) (ν ν' : PMF (Fin n → ZMod N)) (L L' : (Fin n → ZMod N) → Prop)
    {h r : ℝ≥0} (hL : ∀ x, L x → ν x ≤ h) (hL' : ∀ x, L' x → ν' x ≤ h) (o)
    (hr : (13 / 20) ^ n * ((2 * w) ^ n * h) ^ 2 ≤ r ^ 4) :
    mean ν (fun x => mean ν' fun y => ind (L x ∧ L' y ∧ Within (2 * w) (x + y - o))) ≤ r := by
  have part : ∀ (ν : PMF (Fin n → ZMod N)) (L : (Fin n → ZMod N) → Prop), (∀ x, L x → ν x ≤ h) →
      (∀ x, 0 ≤ (ν x * ind (L x)).toReal ∧ (ν x * ind (L x)).toReal ≤ h) ∧ ∑ x, (ν x * ind (L x)).toReal ≤ 1 := fun ν L hL => by
    refine ⟨fun x => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_coe_of_le_coe ?_⟩, ?_⟩
    · by_cases e : L x
      · rw [ind_pos e, mul_one]; exact hL x e
      · rw [ind_neg e, mul_zero]; exact zero_le
    · rw [← ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (ν.apply_ne_top x) (ind_ne_top _), ← tsum_fintype (L := .unconditional _)]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((mean_ind_le_one ν L).trans_eq ENNReal.ofReal_one.symm)
  have := (twoParts N n w _ _ h o hw (part ν L hL).1 (part ν' L' hL').1 (part ν L hL).2 (part ν' L' hL').2).trans
    (show _ ≤ (r : ℝ) ^ 4 by exact_mod_cast hr)
  replace this := le_of_pow_le_pow_left₀ four_ne_zero r.2 this
  refine (ENNReal.toReal_le_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _) ENNReal.coe_ne_top).1 (le_trans (le_of_eq ?_) this)
  simp only [mean, tsum_fintype, mul_sum]
  have ne : ∀ x y, ν x * (ν' y * ind (L x ∧ L' y ∧ Within (2 * w) (x + y - o))) ≠ ⊤ := fun x y =>
    ENNReal.mul_ne_top (ν.apply_ne_top x) (ENNReal.mul_ne_top (ν'.apply_ne_top y) (ind_ne_top _))
  rw [ENNReal.toReal_sum fun x _ => ENNReal.sum_ne_top.2 fun y _ => ne x y]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_sum fun y _ => ne x y]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : L x <;> by_cases b : L' y <;> by_cases c : Within (2 * w) (x + y - o) <;> simp [ind, a, b, c]

theorem val_add_small (a : Fq) (e : ℤ) (h0 : 0 ≤ a.val + e) (h1 : a.val + e < 8380417) : ((a + e).val : ℤ) = a.val + e := by
  have := ZMod.val_intCast (n := q) (a.val + e)
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
  rw [this]; exact Int.emod_eq_of_lt h0 h1

/-- A shift of size at most 196, with 196 added, widens a box by 392. -/
theorem Within.widen {s : ℕ} {x e : Vec 5 Fq} (hs : s + 392 ≤ 8380417) (h : Within s x) (he : size (centred e) ≤ 196) :
    Within (s + 392) (x + e + fun _ => 196) := fun i => by
  have a := h i
  have b := size_le_iff.1 he i
  have := val_add_small (x i) ((e i).valMinAbs + 196) (by simp only [centred] at b; omega) (by simp only [centred] at b; omega)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ← add_assoc] at this
  simp only [centred] at b
  have c : ((x + e + fun _ => 196 : Vec 5 Fq) i).val = (x i + e i + ((196 : ℤ) : Fq)).val := by simp
  omega

theorem mass_widen (μ) {s : ℕ} {x e : Vec 5 Fq} (hs : s + 392 ≤ 8380417) (he : size (centred e) ≤ 196) :
    mass μ s x ≤ mass μ (s + 392) (x + e + fun _ => 196) := by
  rw [mass, mass, chance_eq, chance_eq]
  refine mean_ind_mono _ fun y _ h => ?_
  rw [show (x + e + fun _ => 196) - y = x - y + e + fun _ => 196 by abel]
  exact h.widen hs he

theorem Within.at {N n s : ℕ} {x : Fin n → ZMod N} (h : Within s x) {i} : (x i).val < s := h i
theorem frac_pow (a b n : ℕ) : ((a ^ n : ℕ) : ℝ≥0∞) / (b ^ n : ℕ) = ((a : ℝ≥0∞) / b) ^ n := by
  rw [Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

theorem box_within {k : ℕ} (s : ℕ) (t : Vec k Fq) : mean (boxInt k (-524287) 1048575) (fun y => ind (Within s (modq y + t))) ≤
    ((s : ℝ≥0∞) / (1048576 : ℕ)) ^ (k * 256) := by
  have := mean_unif_set {v : Fin (k * 256) → Fin (1048575 + 1) |
      Within s ((modq fun i => -524287 + ((v i).val : ℤ)) + t)} (s ^ (k * 256)) (by
    refine (Set.encard_le_encard_of_injOn (t := (Fintype.piFinset fun _ : Fin (k * 256) => range s : Finset _))
      (f := fun (v : Fin (k * 256) → Fin (1048575 + 1)) i => (((modq fun i => -524287 + ((v i).val : ℤ)) + t) i).val)
      (fun v hv => Fintype.mem_piFinset.2 fun i => mem_range.2 (Within.at hv)) fun a _ b _ e => funext fun i => Fin.ext ?_).trans ?_
    · have e : ((-524287 + ((a i).val : ℤ) : ℤ) : Fq) = ((-524287 + ((b i).val : ℤ) : ℤ) : Fq) :=
        add_right_cancel (ZMod.val_injective q (congrFun e i))
      have := (ZMod.intCast_eq_intCast_iff' _ _ q).1 e
      have := (a i).2; have := (b i).2
      simp only [q] at *; omega
    · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin])
  rw [boxInt, mean_map']
  refine this.trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, frac_pow]

theorem stock_le {Data : Type} {μ : Data → PMF (Vec 5 Fq)} {big} {u : ℕ} {m : ℝ≥0} (hu : u ≤ 34000) (hm : 0 < m)
    (h : Estimates μ big u m) (d t) :
    stockMass (fun z => big d (modq z + t)) ≤ 4 / m * (((u + 784 : ℕ) : ℝ≥0∞) / (1048576 : ℕ)) ^ (5 * 256) := by
  let x : Vec 5 ℤ → Vec 5 Fq := fun y => modq y + ((t + fun _ => 196) + fun _ => 196)
  have a : stockMass (fun z => big d (modq z + t)) ≤
      mean (boxInt 5 (-524287) 1048575) fun y => ind ((m : ℝ≥0∞) ≤ 4 * mass (μ d) (u + 784) (x y)) := by
    rw [stockMass, chance_eq]
    refine mean_ind_mono _ fun y _ ⟨z, hz, near⟩ => ((h d _).2 hz).trans (mul_le_mul_right ?_ _)
    refine (mass_widen _ (e := modq (y - z)) (by omega) ((size_centred_modq _).trans near)).trans_eq ?_
    congr 1
    funext i; simp [x, modq]; ring
  have b := markov (boxInt 5 (-524287) 1048575) (fun y => 4 * mass (μ d) (u + 784) (x y)) m
  rw [mean_mul] at b
  simp only [mass, chance_eq] at a b
  rw [mean_comm] at b
  have c : mean (μ d) (fun p => mean (boxInt 5 (-524287) 1048575) fun y => ind (Within (u + 784) (x y - p))) ≤ _ :=
    mean_le _ fun p _ => by simp only [x, add_sub_assoc]; exact box_within _ _
  have m0 : (m : ℝ≥0∞) ≠ 0 := by simpa using hm.ne'
  refine a.trans ?_
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl m0) (.inl ENNReal.coe_ne_top),
    mul_comm]
  exact b.trans (mul_le_mul_right c _)

/-- The piece with a blur added. -/
def blurred (μ : PMF (Vec 5 Fq)) (u : ℕ) [NeZero u] : PMF (Vec 5 Fq) := μ.bind fun y => (blur u).map (y + ·)

theorem blurred_le (μ) {u : ℕ} [NeZero u] (hu : u ≤ 34000) (x) : blurred μ u x ≤ mass μ u x / (u ^ (5 * 256) : ℕ) := by
  rw [← mean_ind_eq, blurred, mean_bind, mass, chance_eq, div_eq_mul_inv, ← mean_mul_const]
  refine mean_mono _ fun y _ => ?_
  rw [mean_map, blur, mean_map]
  have val : ∀ v : Fin u, ((v.val : Fq)).val = v.val := fun v => ZMod.val_cast_of_lt (v.2.trans_le (hu.trans (by norm_num [q])))
  by_cases c : Within u (x - y)
  · have := mean_unif_set {v : Fin (5 * 256) → Fin u | (y + fun i => ((v i).val : Fq)) = x} 1
      (Set.encard_le_one_iff.2 fun a b ha hb => funext fun i => Fin.ext (by
        rw [← val, ← val (b i)]; exact congrArg _ (congrFun (add_left_cancel (ha.trans hb.symm)) i)))
    rw [ind_pos c, one_mul]
    refine this.trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_one, one_div]
  · refine (mean_le _ fun v _ => (ind_neg fun e => c fun i => ?_).le).trans zero_le
    rw [← e, add_sub_cancel_left, val]; exact (v i).2

theorem blur_range {u : ℕ} [NeZero u] {v} (h : v ∈ (blur u).support) (i) : ∃ a : ℕ, a < u ∧ v i = a := by
  obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨c i, (c i).2, rfl⟩

theorem in_window {u : ℕ} [NeZero u] (hu : u ≤ 34000) {y y' o v v' : Vec 5 Fq} {z : Vec 5 ℤ} (hv : v ∈ (blur u).support)
    (hv' : v' ∈ (blur u).support) (h1 : size z < 524288 - 196) (h2 : size (centred (modq z - (y + y' + o))) ≤ 196) :
    Within (2 * (524288 + u)) (y + v + (y' + v') - (-o - fun _ => 524288)) := fun i => by
  obtain ⟨a, ha, ea⟩ := blur_range hv i
  obtain ⟨b, hb, eb⟩ := blur_range hv' i
  have c1 := (natAbs_le_size z i).trans_lt h1
  have c2 := size_le_iff.1 h2 i
  have := val_add_small 0 (z i - centred (modq z - (y + y' + o)) i + a + b + 524288) (by simp only [ZMod.val_zero]; omega)
    (by simp only [ZMod.val_zero]; omega)
  have e : (y + v + (y' + v') - (-o - fun _ => 524288) : Vec 5 Fq) i =
      0 + ((z i - centred (modq z - (y + y' + o)) i + a + b + 524288 : ℤ) : Fq) := by
    simp [centred, modq, ea, eb]; ring
  rw [e]
  simp only [ZMod.val_zero] at this
  omega

theorem split {α β : Type} (ρ : PMF α) (τ : PMF β) {p : β → ℝ≥0∞} {a b : α → β → ℝ≥0∞} {c : α → α → ℝ≥0∞}
    (h : ∀ v ∈ ρ.support, ∀ v' ∈ ρ.support, ∀ o ∈ τ.support, p o ≤ a v o + b v' o + c v v') :
    mean τ p ≤ mean ρ (fun v => mean τ (a v)) + mean ρ (fun v => mean τ (b v)) + mean ρ fun v => mean ρ (c v) := by
  have : mean τ p ≤ mean ρ fun v => mean ρ fun v' => mean τ fun o => a v o + b v' o + c v v' :=
    le_mean _ fun v hv => le_mean _ fun v' hv' => mean_mono _ (h v hv v' hv')
  simpa only [mean_add, mean_const] using this

theorem twoPieces : TwoPieces := fun Data A u _ m r B ε hu hm ⟨big, big', e1, e2, d1, d2⟩ hr => by
  have s1 := d1 _ (stock_le hu hm e1)
  have s2 := d2 _ (stock_le hu hm e2)
  have u0 : (u : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne u)
  have height : ∀ (μ : PMF (Vec 5 Fq)) x, mass μ u x < m → blurred μ u x ≤ (m / u ^ 1280 : ℝ≥0) := fun μ x h => by
    refine (blurred_le μ hu x).trans ((ENNReal.div_le_div_right h.le _).trans_eq ?_)
    rw [ENNReal.coe_div (pow_ne_zero _ u0), show 5 * 256 = 1280 from rfl, Nat.cast_pow, ENNReal.coe_pow, ENNReal.coe_natCast]
  have s3 : (A.avg fun d y y' => mean (blur u) fun v => mean (blur u) fun v' => ind (mass (A.first d) u (y + v) < m ∧
      mass (A.second d) u (y' + v') < m ∧ Within (2 * (524288 + u)) (y + v + (y' + v') - (-A.rest d - fun _ => 524288)))) ≤ r := by
    refine mean_le _ fun d _ => le_trans (le_of_eq ?_) (light_le (w := 524288 + u) (by simp only [q]; omega)
      (blurred (A.first d) u) (blurred (A.second d) u) _ _ (height _) (height _) (-A.rest d - fun _ => 524288) ?_)
    · simp only [blurred, mean_bind, mean_map]
      exact mean_congr _ fun y _ => mean_comm ..
    · refine le_trans (le_of_eq ?_) hr
      rw [show 5 * 256 = 1280 from rfl, show (2 * (524288 + u : ℕ) : ℝ≥0) = 1048576 + 2 * u by push_cast; ring]
  refine le_trans ?_ ((add_le_add (add_le_add s1 s2) s3).trans_eq ?_)
  · simp only [Attempt.rate, Attempt.avg, chance_eq]
    rw [← mean_add, ← mean_add]
    refine mean_mono _ fun d _ => ?_
    rw [← mean_add, ← mean_add]
    refine mean_mono _ fun y _ => ?_
    rw [← mean_add, ← mean_add]
    refine mean_mono _ fun y' _ => split _ _ fun v hv v' hv' o ho => ?_
    by_cases p : ∃ z, o = some z
    swap
    · rw [ind_neg p]; exact zero_le
    obtain ⟨z, rfl⟩ := p
    obtain ⟨f1, f2⟩ := A.fits d y y' z ho
    refine (ind_le_one _).trans ?_
    rcases lt_or_ge (mass (A.first d) u (y + v)) m with a | a
    · rcases lt_or_ge (mass (A.second d) u (y' + v')) m with b | b
      · exact le_add_left (ind_pos ⟨a, b, in_window hu hv hv' f1 f2⟩).ge
      · refine le_add_right (le_add_left (ind_pos ⟨z, rfl, (e2 d _).1 (b.trans ((mass_widen _ (by omega) f2).trans_eq ?_))⟩).ge)
        congr 2; abel
    · refine le_add_right (le_add_right (ind_pos ⟨z, rfl, (e1 d _).1 (a.trans ((mass_widen _ (by omega) f2).trans_eq ?_))⟩).ge)
      congr 2; abel
  · rw [show 5 * 256 = 1280 from rfl, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]
    generalize (((u : ℝ≥0∞) + 784) / 1048576) ^ 1280 = P
    simp only [div_eq_mul_inv]; ring

theorem row {Data : Type} (A : Attempt Data) (B ε : ℝ≥0∞) (b k e n : ℕ) (hn : n = 1280) (hB : B ≤ 2 ^ b)
    (h : A.Covered 20000 (1 / 2 ^ k) B ε)
    (n1 : 8 * 2 ^ b * 2 ^ k * 20784 ^ n * (8 * 2 ^ e) ≤ 3 * 1048576 ^ n)
    (n2 : 13 ^ n * (1088576 ^ n) ^ 2 * (8 * 2 ^ e) ^ 4 ≤ 5 ^ 4 * (20 ^ n * (2 ^ k * 20000 ^ n) ^ 2)) :
    A.rate ≤ 2 * ε + 1 / 2 ^ e := by
  have c : ((1 / 2 ^ k : ℝ≥0) : ℝ≥0∞) = 1 / 2 ^ k := by rw [ENNReal.coe_div (by positivity)]; simp
  have := twoPieces Data A 20000 (1 / 2 ^ k) (5 / (8 * 2 ^ e)) B ε (by norm_num) (by positivity) (c ▸ h) (by
    rw [← hn, show ((1048576 : ℝ≥0) + 2 * (20000 : ℕ)) = 1088576 by norm_num, div_div, mul_one_div, div_pow, div_pow, div_pow,
      div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast n2)
  refine this.trans ?_
  rw [add_assoc, ← hn]
  refine add_le_add_right ?_ _
  have t : 8 * B / ((1 / 2 ^ k : ℝ≥0) : ℝ≥0∞) * (((20000 : ℕ) + 784) / 1048576) ^ n ≤ ((3 / (8 * 2 ^ e) : ℝ≥0) : ℝ≥0∞) := by
    refine (mul_le_mul_left (ENNReal.div_le_div_right (mul_le_mul_right hB _) _) _).trans ?_
    have : (8 * 2 ^ b / (1 / 2 ^ k) * (20784 / 1048576) ^ n : ℝ≥0) ≤ 3 / (8 * 2 ^ e) := by
      rw [div_div_eq_mul_div, div_one, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast n1
    refine le_trans (le_of_eq ?_) (ENNReal.coe_le_coe.2 this)
    rw [ENNReal.coe_mul, ENNReal.coe_div (p := 8 * 2 ^ b) (by positivity), ENNReal.coe_pow (20784 / 1048576),
      ENNReal.coe_div (by norm_num : (1048576 : ℝ≥0) ≠ 0),
      show ((20000 : ℕ) : ℝ≥0∞) + 784 = 20784 by norm_num]
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  refine (add_le_add_left t _).trans_eq ?_
  rw [← ENNReal.coe_add, show (3 / (8 * 2 ^ e) + 5 / (8 * 2 ^ e) : ℝ≥0) = 1 / 2 ^ e by field_simp; norm_num,
    ENNReal.coe_div (by positivity)]
  simp

theorem rows : Rows := fun Data A B ε r hr hB h => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact row A B ε _ _ _ 1280 rfl hB h (by decide +kernel) (by decide +kernel)

end LowerBounds.Nonce.Pieces
