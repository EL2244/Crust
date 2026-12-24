import LargeFew.Statement.Guesses
import Common.Tools.Mean

/-! # Multiples of powers of 2 in the wide ring, and the keys that a sum leaves open -/
noncomputable section
namespace LargeFew.Guess
open Common Finset Function Classical
open scoped ENNReal

theorem mean_onto {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f) (g : β → ℝ≥0∞) :
    mean (unif α) (fun a => g (f a)) = mean (unif β) g := by
  have shift (b : β) : mean (unif α) (fun a => g (f a)) = mean (unif α) fun a => g (f a + b) := by
    obtain ⟨a₀, rfl⟩ := hf b
    rw [← mean_unif_equiv (Equiv.addRight a₀)]; simp
  rw [← mean_const (unif β) (mean (unif α) fun a => g (f a)), funext shift, mean_comm, ← mean_const (unif α) (mean (unif β) g)]
  exact congrArg _ (funext fun a => mean_unif_equiv (Equiv.addLeft (f a)) g)
theorem mean_shift {α : Type} [Fintype α] [AddCommGroup α] (c : α) (g : α → ℝ≥0∞) : mean (unif α) (fun a => g (a + c)) = mean (unif α) g :=
  mean_unif_equiv (Equiv.addRight c) g

/-! ## Digits -/
section Digits
variable {n m v w : ℕ}
/-- The low m digits. -/
def low (h : m ≤ n) : ZMod (2 ^ n) →+* ZMod (2 ^ m) := ZMod.castHom (pow_dvd_pow 2 h) _
theorem low_eq (h : m ≤ n) (x : ZMod (2 ^ n)) : low h x = x.val := by rw [low, ZMod.castHom_apply, ZMod.natCast_val]
theorem two_pow_self : (2 : ZMod (2 ^ m)) ^ m = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ m)
theorem dvd_of_val {x : ZMod (2 ^ n)} (h : 2 ^ m ∣ x.val) : (2 : ZMod (2 ^ n)) ^ m ∣ x := by
  obtain ⟨c, e⟩ := h
  exact ⟨c, by rw [← ZMod.natCast_zmod_val x, e]; push_cast; rfl⟩
theorem low_eq_zero (h : m ≤ n) (x : ZMod (2 ^ n)) : low h x = 0 ↔ (2 : ZMod (2 ^ n)) ^ m ∣ x := by
  refine ⟨fun e => dvd_of_val ((ZMod.natCast_eq_zero_iff _ _).1 (low_eq h x ▸ e)), ?_⟩
  rintro ⟨c, rfl⟩
  rw [map_mul, map_pow, map_ofNat, two_pow_self, zero_mul]
theorem cancel_digit (hv : v ≤ m) (h : m ≤ n) {x : ZMod (2 ^ n)} (d : (2 : ZMod (2 ^ n)) ^ m ∣ 2 ^ v * x) : (2 : ZMod (2 ^ n)) ^ (m - v) ∣ x := by
  have e := (low_eq_zero h _).2 d
  rw [map_mul, map_pow, map_ofNat, low_eq] at e
  have : 2 ^ m ∣ 2 ^ v * x.val := (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast e)
  rw [← Nat.add_sub_cancel' hv, pow_add] at this
  exact dvd_of_val (Nat.dvd_of_mul_dvd_mul_left (by positivity) this)
/-- All digits are multiples of 2^m with chance 2^(-w m). -/
theorem mean_digits (h : m ≤ n) (c : Fin w → ZMod (2 ^ n)) :
    mean (unif (Fin w → ZMod (2 ^ n))) (fun x => ind (∀ b, (2 : ZMod (2 ^ n)) ^ m ∣ x b + c b)) = 1 / 2 ^ (w * m) := by
  let f : (Fin w → ZMod (2 ^ n)) →+ Fin w → ZMod (2 ^ m) := (low h).toAddMonoidHom.compLeft _
  have onto : Surjective f := fun y => ⟨fun b => (y b).val, funext fun b => by
    show low h _ = _
    rw [map_natCast, ZMod.natCast_zmod_val]⟩
  refine (mean_shift c fun x => ind (∀ b, (2 : ZMod (2 ^ n)) ^ m ∣ x b)).trans ?_
  have e (x : Fin w → ZMod (2 ^ n)) : ind (∀ b, (2 : ZMod (2 ^ n)) ^ m ∣ x b) = ind (f x = 0) :=
    ind_congr (by rw [funext_iff]; exact forall_congr' fun b => (low_eq_zero h _).symm)
  simp only [e]
  rw [mean_onto f onto fun y => ind (y = 0), mean_ind_eq, unif_apply]
  simp [← pow_mul, mul_comm]
/-- A uniform multiple of 2^j meets a value with chance at most 2^(-w(n - j)). -/
theorem mean_multiple {j : ℕ} (h : j ≤ n) (a b : Fin w → ZMod (2 ^ n)) :
    mean (unif (Fin w → ZMod (2 ^ n))) (fun x => ind (a + 2 ^ j • x = b)) ≤ 1 / 2 ^ (w * (n - j)) := by
  by_cases e : ∃ y : Fin w → ZMod (2 ^ n), a + 2 ^ j • y = b
  · obtain ⟨y, e⟩ := e
    rw [← mean_digits (Nat.sub_le n j) (-y)]
    refine mean_ind_mono _ fun x _ d i => cancel_digit h le_rfl ?_
    have := congrFun (add_left_cancel (d.trans e.symm)) i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [Pi.neg_apply, mul_add, this, mul_neg, add_neg_cancel]
    exact dvd_zero _
  · exact (mean_le _ fun x _ => (ind_neg fun d => e ⟨x, d⟩).le).trans zero_le
end Digits

/-! ## The wide ring -/
variable {w s : ℕ} (R : Wide w s)
theorem repr_two_pow (m : ℕ) (y : R.P) (b : Fin w) : R.digits.repr (2 ^ m * y) b = 2 ^ m * R.digits.repr y b := by
  have : (2 : R.P) ^ m * y = ((2 : ZMod (2 ^ (64 + s))) ^ m) • y := by rw [Algebra.smul_def, map_pow, map_ofNat]
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
theorem dvd_iff (m : ℕ) (y : R.P) : (2 : R.P) ^ m ∣ y ↔ ∀ b, (2 : ZMod (2 ^ (64 + s))) ^ m ∣ R.digits.repr y b := by
  refine ⟨fun ⟨z, e⟩ b => ⟨_, by rw [e, repr_two_pow]⟩, fun h => ?_⟩
  choose c hc using h
  refine ⟨R.digits.equivFun.symm c, R.digits.ext_elem fun b => ?_⟩
  rw [repr_two_pow, hc, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
theorem two_pow_top : (2 : R.P) ^ (64 + s) = 0 := R.digits.ext_elem fun b => by
  rw [← mul_one ((2 : R.P) ^ (64 + s)), repr_two_pow, two_pow_self, zero_mul, map_zero, Finsupp.zero_apply]
variable {R}
theorem cancel {m v : ℕ} (hv : v ≤ m) (h : m ≤ 64 + s) {x : R.P} (d : (2 : R.P) ^ m ∣ 2 ^ v * x) : (2 : R.P) ^ (m - v) ∣ x :=
  (dvd_iff R _ _).2 fun b => cancel_digit hv h (repr_two_pow R v x b ▸ (dvd_iff R _ _).1 d b)
/-- The valuation: an element that 2^m does not divide is a lower power of 2 times a unit. -/
theorem exists_unit {m : ℕ} {y : R.P} (h : ¬ (2 : R.P) ^ m ∣ y) : ∃ v < m, ∃ u, IsUnit u ∧ y = 2 ^ v * u := by
  induction m with
  | zero => exact (h (by simp)).elim
  | succ m ih =>
    by_cases d : (2 : R.P) ^ m ∣ y
    · obtain ⟨u, rfl⟩ := d
      exact ⟨m, m.lt_succ_self, u, R.unit u fun e => h (by rw [pow_succ]; exact mul_dvd_mul_left _ e), rfl⟩
    · obtain ⟨v, hv, r⟩ := ih d
      exact ⟨v, hv.trans m.lt_succ_self, r⟩
theorem mean_dvd {m : ℕ} (h : m ≤ 64 + s) (c : R.P) : mean (unif R.P) (fun x => ind ((2 : R.P) ^ m ∣ x + c)) = 1 / 2 ^ (w * m) := by
  rw [← mean_digits h (R.digits.equivFun c), ← mean_unif_congr R.digits.equivFun.toEquiv]
  exact congrArg _ (funext fun x => ind_congr (by simp [dvd_iff]))
/-- A uniform factor times a power of 2 times a unit is a uniform multiple of this power. -/
theorem mean_factor (v : ℕ) {u : R.P} (hu : IsUnit u) (g : R.P → ℝ≥0∞) :
    mean (unif R.P) (fun x => g (x * (2 ^ v * u))) = mean (unif R.P) fun x => g (2 ^ v * x) := by
  rw [← mean_unif_equiv hu.unit.mulRight fun x => g (2 ^ v * x)]
  exact congrArg _ (funext fun x => congrArg g (by simp; ring))
theorem not_dvd_of_number {δ : R.P} (h : R.number δ ≠ 0) : ¬ (2 : R.P) ^ 64 ∣ δ := by
  rintro ⟨y, rfl⟩
  have : (2 : R.P) ^ 64 * y = ((2 : ZMod (2 ^ (64 + s))) ^ 64) • y := by rw [Algebra.smul_def, map_pow, map_ofNat]
  refine h ?_
  rw [Wide.number, this, map_smul, smul_eq_mul, ← low_eq (Nat.le_add_right 64 s), low_eq_zero]
  exact dvd_mul_right _ _
/-- The tail of the valuation of λ δ + ε. -/
theorem mean_tail {δ : R.P} (h : ¬ (2 : R.P) ^ 64 ∣ δ) (ε : R.P) {m : ℕ} (lo : 63 ≤ m) (hi : m ≤ 64 + s) :
    mean (unif R.P) (fun key => ind ((2 : R.P) ^ m ∣ key * δ + ε)) ≤ 1 / 2 ^ (w * (m - 63)) := by
  obtain ⟨v, hv, u, hu, rfl⟩ := exists_unit h
  rw [mean_factor v hu fun y => ind ((2 : R.P) ^ m ∣ y + ε)]
  by_cases e : ∃ y, (2 : R.P) ^ m ∣ 2 ^ v * y + ε
  · obtain ⟨y, e⟩ := e
    rw [← mean_dvd (R := R) (m := m - 63) (by omega) (-y)]
    refine mean_ind_mono _ fun x _ d => (pow_dvd_pow _ (by omega : m - 63 ≤ m - v)).trans (cancel (by omega) hi ?_)
    convert dvd_sub d e using 1; ring
  · exact (mean_le _ fun x _ => (ind_neg fun d => e ⟨x, d⟩).le).trans zero_le

/-! ## Keys -/
variable (R)
theorem repr_top (ξ : Xi w s) (b : Fin w) : R.digits.repr (R.top ξ) b = (2 ^ 63 * (ξ b).val : ℕ) := by
  simp only [Wide.top, map_sum, map_nsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true]
  rw [nsmul_eq_mul, mul_one]
theorem cast_top (a b : ℕ) : ((2 ^ 63 * a : ℕ) : ZMod (2 ^ (64 + s))) = (2 ^ 63 * b : ℕ) ↔ (a : ZMod (2 ^ (s + 1))) = b := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, show 2 ^ (64 + s) = 2 ^ 63 * 2 ^ (s + 1) by ring]
  exact Nat.ModEq.mul_left_cancel_iff' (by positivity)
/-- The map ξ ↦ 2^63 ξ is additive. -/
def topHom : Xi w s →+ R.P := AddMonoidHom.mk' R.top fun a b => R.digits.ext_elem fun i => by
  rw [map_add, Finsupp.add_apply, repr_top, repr_top, repr_top, ← Nat.cast_add, ← mul_add, cast_top]
  simp
theorem topHom_apply (ξ : Xi w s) : topHom R ξ = R.top ξ := rfl
theorem top_injective : Injective R.top := fun a b e => funext fun i => by
  have := congrArg (R.digits.repr · i) e
  simpa only [repr_top, cast_top, ZMod.natCast_zmod_val] using this
theorem dvd_top (ξ : Xi w s) : (2 : R.P) ^ 63 ∣ R.top ξ := (dvd_iff R _ _).2 fun b => by
  rw [repr_top, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact dvd_mul_right _ _
theorem exists_top {y : R.P} (h : (2 : R.P) ^ 63 ∣ y) : ∃ ξ, R.top ξ = y := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨fun b => (R.digits.repr z b).val, R.digits.ext_elem fun b => ?_⟩
  rw [repr_top, repr_two_pow, (cast_top _ (R.digits.repr z b).val).2 (ZMod.natCast_zmod_val _), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_zmod_val]
theorem dvd_top_nsmul (j : ℕ) (ξ : Xi w s) : (2 : R.P) ^ (63 + j) ∣ R.top (2 ^ j • ξ) := by
  rw [← topHom_apply, map_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, add_comm, pow_add]
  exact mul_dvd_mul_left _ (dvd_top R ξ)

/-- The ideal of the values ω. -/
def span (ω : List R.P) : Ideal R.P := Ideal.span {y | y ∈ ω}
theorem exists_depth (ω : List R.P) : ∃ j, (2 : R.P) ^ (63 + j) ∈ span R ω :=
  ⟨s + 1, by rw [show 63 + (s + 1) = 64 + s by ring, two_pow_top]; exact zero_mem _⟩
/-- The number of low digits of a key that sums on ω show. -/
def depth (ω : List R.P) : ℕ := Nat.find (exists_depth R ω)
theorem depth_le (ω : List R.P) : depth R ω ≤ s + 1 :=
  Nat.find_min' _ (by rw [show 63 + (s + 1) = 64 + s by ring, two_pow_top]; exact zero_mem _)
theorem top_mem (ω : List R.P) (ξ : Xi w s) : R.top (2 ^ depth R ω • ξ) ∈ span R ω :=
  Ideal.mem_of_dvd _ (dvd_top_nsmul R _ ξ) (Nat.find_spec (exists_depth R ω))
theorem dvd_of_depth {ω : List R.P} {y : R.P} (h : y ∈ ω) {j : ℕ} (hj : 1 ≤ j) (e : j ≤ depth R ω) : (2 : R.P) ^ (63 + j) ∣ y := by
  by_contra d
  obtain ⟨v, hv, u, hu, rfl⟩ := exists_unit d
  refine Nat.find_min (exists_depth R ω) (m := j - 1) (by unfold depth at e; omega) (Ideal.mem_of_dvd _ ?_ (Ideal.subset_span h))
  exact (hu.mul_right_dvd).2 (pow_dvd_pow _ (by omega))
/-- The keys whose top lies in the ideal are the multiples of 2^depth. -/
theorem top_mem_iff (ω : List R.P) (ξ : Xi w s) : R.top ξ ∈ span R ω ↔ ∃ η, ξ = 2 ^ depth R ω • η := by
  refine ⟨fun h => ?_, fun ⟨η, e⟩ => e ▸ top_mem R ω η⟩
  have d : (2 : R.P) ^ (63 + depth R ω) ∣ R.top ξ := by
    rcases Nat.eq_zero_or_pos (depth R ω) with z | z
    · rw [z]; exact dvd_top R ξ
    · exact Ideal.mem_span_singleton.1 (Ideal.span_le.2 (fun y hy => Ideal.mem_span_singleton.2 (dvd_of_depth R hy z le_rfl)) h)
  obtain ⟨y, e⟩ := d
  obtain ⟨η, e'⟩ := exists_top R (dvd_mul_right (2 ^ 63) y)
  refine ⟨η, top_injective R ?_⟩
  rw [e, ← topHom_apply R (_ • _), map_nsmul, topHom_apply, e', nsmul_eq_mul]; push_cast; ring
/-- One over the number of keys that sums on ω leave open. -/
def weight (ω : List R.P) : ℝ≥0∞ := 1 / 2 ^ (w * (s + 1 - depth R ω))
theorem mean_open (ω : List R.P) (a b : Xi w s) : mean (unif (Xi w s)) (fun η => ind (a + 2 ^ depth R ω • η = b)) ≤ weight R ω :=
  mean_multiple (depth_le R ω) a b
theorem weight_le {ω : List R.P} {y : R.P} (h : y ∈ ω) :
    weight R ω ≤ ∑ j ∈ range (s + 2), ind (j = 0 ∨ (2 : R.P) ^ (63 + j) ∣ y) * (1 / 2 ^ (w * (s + 1 - j))) := by
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_range.2 (Nat.lt_succ_of_le (depth_le R ω))))
  rw [ind_pos ((Nat.eq_zero_or_pos _).imp_right fun z => dvd_of_depth R h z le_rfl), one_mul, weight]
variable {R}
/-- The mean weight over a fresh key at a false number. -/
theorem mean_weight {δ : R.P} (h : ¬ (2 : R.P) ^ 64 ∣ δ) (ε : R.P) (ω : R.P → List R.P) (mem : ∀ key, key * δ + ε ∈ ω key) :
    mean (unif R.P) (fun key => weight R (ω key)) ≤ (s + 2) / 2 ^ (w * (s + 1)) := by
  refine (mean_mono _ fun key _ => weight_le R (mem key)).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ (1 / 2 ^ (w * (s + 1))) fun j hj => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, mul_one_div]; push_cast; rfl)
  have hj := mem_range.1 hj
  have a : mean (unif R.P) (fun key => ind (j = 0 ∨ (2 : R.P) ^ (63 + j) ∣ key * δ + ε)) ≤ 1 / 2 ^ (w * j) := by
    by_cases z : j = 0
    · simpa [z] using mean_ind_le_one ..
    · simpa only [z, false_or, Nat.add_sub_cancel_left] using mean_tail h ε (m := 63 + j) (by omega) (by omega)
  rw [mean_mul_const]
  refine (mul_le_mul_left a _).trans_eq ?_
  rw [one_div, one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp), ← pow_add, ← mul_add, Nat.add_sub_cancel' (by omega)]

/-! ## Sums under fresh factors -/
variable {O : Type} [Fintype O]
/-- The sums ∑ β_l ω, under fresh factors for each owner. -/
def sums : List R.P → PMF (O → R.P)
  | [] => .pure 0
  | y :: ω => (unif (O → R.P)).bind fun β => (sums ω).map fun B => (fun l => β l * y) + B
/-- The sums do not change in law under a shift inside the ideal. -/
theorem sums_shift (ω : List R.P) (d : O → R.P) (hd : ∀ l, d l ∈ span R ω) (g : (O → R.P) → ℝ≥0∞) :
    mean (sums ω) (fun B => g (B + d)) = mean (sums ω) g := by
  induction ω generalizing d g with
  | nil =>
    obtain rfl : d = 0 := funext fun l => by simpa [span] using hd l
    simp
  | cons y ω ih =>
    have : ∀ l, ∃ c, ∃ z ∈ span R ω, d l = c * y + z := fun l => by
      have := hd l
      rwa [span, show {x | x ∈ y :: ω} = insert y {x | x ∈ ω} by ext; simp, Ideal.mem_span_insert] at this
    choose c z hz e using this
    simp only [sums, mean_bind, mean_map]
    rw [← mean_shift c fun β => mean (sums ω) fun B => g ((fun l => β l * y) + B)]
    refine congrArg _ (funext fun β => ?_)
    rw [← ih z hz fun B => g ((fun l => (β + c) l * y) + B)]
    refine congrArg _ (funext fun B => congrArg g (funext fun l => ?_))
    simp only [Pi.add_apply, e]; ring
/-- **A uniform multiple of 2^depth may be added to the keys** without a change of the joint law of sums and keys. -/
theorem keys_shift (ω : List R.P) (g : (O → R.P) → (O → Xi w s) → ℝ≥0∞) :
    mean (sums ω) (fun B => mean (unif (O → Xi w s)) fun ξ => g (fun l => R.top (ξ l) + B l) ξ) =
      mean (sums ω) fun B => mean (unif (O → Xi w s)) fun ξ => mean (unif (O → Xi w s)) fun η =>
        g (fun l => R.top (ξ l) + B l) (ξ + 2 ^ depth R ω • η) := by
  have e (η : O → Xi w s) : mean (sums ω) (fun B => mean (unif (O → Xi w s)) fun ξ => g (fun l => R.top (ξ l) + B l) ξ) =
      mean (sums ω) fun B => mean (unif (O → Xi w s)) fun ξ => g (fun l => R.top (ξ l) + B l) (ξ + 2 ^ depth R ω • η) := by
    rw [← sums_shift ω (fun l => -R.top (2 ^ depth R ω • η l)) (fun l => neg_mem (top_mem R ω _)) fun B => mean (unif (O → Xi w s)) fun ξ =>
      g (fun l => R.top (ξ l) + B l) ξ]
    refine congrArg _ (funext fun B => ?_)
    rw [← mean_shift (2 ^ depth R ω • η)]
    refine congrArg _ (funext fun ξ => congrArg (g · _) (funext fun l => ?_))
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, ← topHom_apply, map_add, topHom_apply, topHom_apply]; ring
  rw [← mean_const (unif (O → Xi w s)) (mean (sums ω) _), funext e, mean_comm]
  exact congrArg _ (funext fun B => mean_comm _ _ _)

end LargeFew.Guess
