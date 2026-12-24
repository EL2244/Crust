import SigningProofs.ClassAsSignature
import RerandomisableKeys.SecondMomentRetry
/-! At q = 8380417: the mean square point mass over matrices. Commitments and shifted keys of the one-message class, and the shape (6, 10). -/
set_option linter.constructorNameAsVariable false
namespace EitherOrderSigning.OneMessageSigner
open RoundingExtraction Finset DecisionTreeGames Classical Function Polynomial
instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
def ζ (e : N) : Fq := 1753 ^ (2 * e.val + 1)
def ntt (a : N → Fq) (e : N) : Fq := ∑ j, a j * ζ e ^ j.val
theorem ψ256 : (1753 : Fq) ^ 256 = -1 := by decide +kernel
theorem ζ_pow (e) : ζ e ^ 256 = -1 := by rw [ζ, ← pow_mul, mul_comm, pow_mul, ψ256]; simp [pow_succ, pow_mul]
theorem ζ_inj : Injective ζ := fun a b h => by
  have o : orderOf (1753 : Fq) = 2 ^ (8 + 1) := orderOf_eq_prime_pow (by decide +kernel) (by decide +kernel)
  have := a.val_lt; have := b.val_lt
  have := pow_injOn_Iio_orderOf (by rw [o, Set.mem_Iio]; omega) (by rw [o, Set.mem_Iio]; omega) h
  exact ZMod.val_injective _ (by omega)
/-- a vector that vanishes on the slots S and has no coefficient from |S| on is zero -/
theorem vanish (a : N → Fq) (S : Finset N) (h : ∀ e ∈ S, ntt a e = 0) (t : ∀ j, S.card ≤ j.val → a j = 0) : a = 0 := by
  have c : ∀ j : N, (∑ i, monomial i.val (a i)).coeff j.val = a j := fun j => by
    simp [coeff_monomial, (ZMod.val_injective _).eq_iff]
  have z : ∑ i, monomial i.val (a i) = 0 := eq_zero_of_degree_lt_of_eval_index_eq_zero S ζ_inj.injOn
    ((degree_lt_iff_coeff_zero _ _).2 fun m l => by
      rw [finset_sum_coeff]; exact sum_eq_zero fun i _ => by rw [coeff_monomial]; split; exact t i (by omega); rfl)
    fun e m => by rw [eval_finset_sum]; simpa [ntt] using h e m
  funext j; rw [← c, z]; rfl
theorem ntt_sub (a b e) : ntt (a - b) e = ntt a e - ntt b e := by simp [ntt, sub_mul]
theorem agree {a b : N → Fq} (S : Finset N) (h : ∀ e ∈ S, ntt a e = ntt b e) (t : ∀ j, S.card ≤ j.val → a j = b j) : a = b :=
  sub_eq_zero.1 (vanish _ S (fun e m => by rw [ntt_sub, h e m, sub_self]) fun j l => sub_eq_zero.2 (t j l))
theorem ntt_inj : Injective ntt := fun a b h => agree univ (fun e _ => congrFun h e) fun j l => by
  have := j.val_lt; simp at l; omega
theorem card_low (s : ℕ) (h : s ≤ 256) : #{j : N | j.val < s} = s := by
  have := Fin.card_filter_val_lt (n := 256) (m := s); rwa [min_eq_right h] at this
theorem avg_bij {Ω Λ : Type} [Fintype Ω] [Fintype Λ] {e : Ω → Λ} (h : Bijective e) (f : Λ → ℝ) : avg (fun a => f (e a)) = avg f := by
  rw [avg, avg, h.sum_comp f, Fintype.card_of_bijective h]
variable {k l : ℕ}
def Aq (A : Fin k → Fin l → N → Fq) (x : Vec l Fq) : Vec k Fq := fun p => ∑ j, nm (A p.1 j) (fun i => x (j, i)) p.2
def hat (x : Vec k Fq) (j : Fin k) : N → Fq := ntt fun i => x (j, i)
theorem zs_hat {d : Vec l Fq} {x} (h : x ∈ ManyMessageSet.zs (hat d)) (j) : ntt (fun i => d (j, i)) x = 0 := by
  simp only [ManyMessageSet.zs, mem_filter] at h; exact h.2 j
/-- for a fixed difference d, A d has all coefficients in Sm with chance (|Sm| / q)^(k (256 - s)) -/
theorem rows (d : Vec l Fq) (Sm : Finset Fq) :
    Pr (fun A : Fin k → Fin l → N → Fq => ∀ p, Aq A d p ∈ Sm) ≤ ((Sm.card / 8380417) ^ k) ^ (256 - (ManyMessageSet.zs (hat d)).card) := by
  set S := ManyMessageSet.zs (hat d)
  have s : S.card ≤ 256 := (card_le_univ S).trans_eq (ZMod.card 256)
  have bij : Bijective fun (A : Fin k → Fin l → N → Fq) (p : Fin k × N) j => ntt (A p.1 j) p.2 :=
    ⟨fun A B h => funext₂ fun i j => ntt_inj (funext fun e => by simpa only using congrFun (congrFun h (i, e)) j), fun B => by
      choose A h using fun i j => Finite.injective_iff_surjective.1 ntt_inj fun e => B (i, e) j
      exact ⟨A, funext₂ fun p j => congrFun (h p.1 j) p.2⟩⟩
  obtain ⟨Q, eQ, Q0⟩ : ∃ Q : ℝ, (Fintype.card Fq : ℝ) = Q ∧ 0 < Q := ⟨_, rfl, Nat.cast_pos.2 Fintype.card_pos⟩
  rw [show (8380417 : ℝ) = Q by rw [← eQ, ZMod.card]; norm_num]
  have one : ∀ y : Vec k Fq, Pr (fun A => y = Aq A d ∧ ∀ p, y p ∈ Sm) ≤
      ind ((∀ p, y p ∈ Sm) ∧ ∀ p : Fin k × N, p.2 ∈ S → hat y p.1 p.2 = 0) * ((Q ^ S.card) ^ k / (Q ^ 256) ^ k) := fun y => by
    have hk := ManyMessageSet.slot (hat d) fun p : Fin k × N => hat y p.1 p.2
    rw [Fintype.card_fun, Nat.cast_pow, eQ, Fintype.card_prod, Fintype.card_fin k, show Fintype.card N = 256 from ZMod.card 256, mul_comm k, pow_mul, Pr, ← avg_bij bij] at hk
    rw [ind_and, mul_assoc, mul_div_assoc', mul_comm (ind (∀ p : Fin k × N, _ → _)), ← hk, mul_div_cancel_left₀ _ (by positivity), Pr, mul_avg]
    refine avg_mono fun A => (ind_mono fun w => ⟨w.2, funext fun p => ?_⟩).trans_eq (ind_and ..)
    simp only [w.1, ManyMessageSet.mv, hat, ntt, Aq, sum_mul]
    rw [sum_comm (f := fun i j => nm _ _ i * _)]
    exact sum_congr rfl fun j _ => by rw [nm_ev _ (ζ_pow _), sum_mul]
  have cnt : #{y : Vec k Fq | (∀ p, y p ∈ Sm) ∧ ∀ p : Fin k × N, p.2 ∈ S → hat y p.1 p.2 = 0} ≤ (Sm.card ^ (256 - S.card)) ^ k := by
    refine (card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin k × N => if p.2.val < S.card then {0} else Sm)
      (fun y p => if p.2.val < S.card then 0 else y p) (fun y m => Fintype.mem_piFinset.2 fun p => ?_) fun y m y' m' e => ?_).trans_eq ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m
      by_cases c : p.2.val < S.card
      · simp only [c, if_true, mem_singleton]
      · simp only [c, if_false]; exact m.1 p
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m m'
      exact funext fun p : Fin k × N => congrFun (agree (a := fun i => y (p.1, i)) (b := fun i => y' (p.1, i)) S
        (fun x h => (m.2 (p.1, x) h).trans (m'.2 (p.1, x) h).symm)
        fun j h => by simpa [Nat.not_lt.2 h] using congrFun e (p.1, j)) p.2
    · have := card_filter_add_card_filter_not (s := (univ : Finset N)) fun j => j.val < S.card
      rw [card_low _ s, card_univ, ZMod.card] at this
      rw [Fintype.card_piFinset, Fintype.prod_prod_type]
      simp only [apply_ite card, card_singleton, prod_ite, prod_const_one, one_mul,
        prod_const, card_univ, Fintype.card_fin, ← this, Nat.add_sub_cancel_left]
  refine (Pr_mono fun A h => ⟨_, rfl, h⟩).trans ((Pr_exists _).trans ((sum_le_sum fun y _ => one y).trans ?_))
  rw [← sum_mul, sum_ind]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((Sm.card : ℝ) ^ (256 - S.card)) ^ k by convert Nat.cast_le (α := ℝ).2 cnt; simp)
    (by positivity)).trans_eq ?_
  rw [← div_pow, ← mul_pow, pow_right_comm, div_pow]
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel s, pow_add, Nat.add_sub_cancel]
  field_simp
variable {B : Type} [Fintype B] [Nonempty B] (β : B → Fq) {m : ℝ} (hm : ∀ v, Pr (fun b => β b = v) ≤ m)
include hm
/-- the difference vanishes on S with chance m^(l |S|) -/
theorem cols (S : Finset N) (y' : Vec l Fq) : Pr (fun y : Vec l B => S ⊆ ManyMessageSet.zs (hat ((fun p => β (y p)) - y'))) ≤ (m ^ l) ^ S.card := by
  have m0 : 0 ≤ m := (avg_nonneg fun _ => ind_nonneg _).trans (hm 0)
  let sw : Vec l B × Vec l B → _ := fun y => (fun p => if p.2.val < S.card then y.2 p else y.1 p, fun p => if p.2.val < S.card then y.1 p else y.2 p)
  have inv : Involutive sw := fun y => by ext p <;> by_cases c : p.2.val < S.card <;> simp [sw, c]
  rw [Pr, ← avg_marginal (Ω := Vec l B × Vec l B) (·.1) (fun y a => (a, y.2)) (by simp) (by simp), ← avg_equiv inv.toPerm, avg_prod]
  refine avg_le fun y => ?_
  by_cases e : ∃ a0, S ⊆ ManyMessageSet.zs (hat ((fun p => β ((sw (y, a0)).1 p)) - y'))
  swap; · exact avg_le fun a => (ind_neg fun w => e ⟨a, w⟩).trans_le (by positivity)
  obtain ⟨a0, e⟩ := e
  refine (avg_mono fun a => (ind_mono (q := ∀ p : Fin l × N, p.2.val < S.card → β (a p) = β (a0 p)) fun w p h => ?_).trans_eq (ManyMessageSet.ind_all _)).trans ?_
  · have := congrFun (agree (a := fun i => β ((sw (y, a)).1 (p.1, i)) - y' (p.1, i)) (b := fun i => β ((sw (y, a0)).1 (p.1, i)) - y' (p.1, i)) S
      (fun x h => (zs_hat (w h) p.1).trans (zs_hat (e h) p.1).symm) fun j h => by simp [sw, Nat.not_lt.2 h]) p.2
    simpa [sw, h] using this
  · refine (ManyMessageSet.avg_pi fun (p : Fin l × N) b => ind (p.2.val < S.card → β b = β (a0 p))).trans_le ((prod_le_prod₀
      (g := fun p : Fin l × N => if p.2.val < S.card then m else 1) (fun _ _ => avg_nonneg fun _ => ind_nonneg _) fun p _ => ?_).trans_eq ?_)
    · split
      · next h => exact (avg_mono fun b => ind_mono fun w => w h).trans (hm _)
      · exact avg_le fun _ => ind_le _
    · rw [Fintype.prod_prod_type]
      simp only [prod_ite, prod_const_one, mul_one, prod_const, card_univ, Fintype.card_fin,
        card_low _ ((card_le_univ S).trans_eq (ZMod.card 256)), pow_right_comm m]
/-- if equal readings force A (y - y') into Sm, the largest point mass has mean square at most (m^l + (|Sm| / q)^k)^256 -/
theorem point_mass_sq (Sm : Finset Fq) {J : Type} [Fintype J] [Nonempty J] (E : (Fin k → Fin l → N → Fq) → J → Vec l B → Prop)
    (h : ∀ A j y y', E A j y → E A j y' → ∀ p, Aq A ((fun p => β (y p)) - fun p => β (y' p)) p ∈ Sm) :
    avg (fun A => univ.sup' univ_nonempty (fun j => Pr (E A j)) ^ 2) ≤ (m ^ l + (Sm.card / 8380417) ^ k) ^ 256 := by
  refine (avg_mono (g := fun A => avg fun y' : Vec l B => avg fun y : Vec l B =>
    ind (∀ p, Aq A ((fun p => β (y p)) - fun p => β (y' p)) p ∈ Sm)) fun A => ?_).trans ?_
  · obtain ⟨j, _, e⟩ := exists_mem_eq_sup' univ_nonempty fun j => Pr (E A j)
    rw [e, sq, Pr, mul_avg]
    exact avg_mono fun y' => (avg_mul _ _).symm.trans_le (avg_mono fun y => (ind_and ..).symm.trans_le (ind_mono fun w => h A j _ _ w.1 w.2))
  · rw [avg_comm]
    refine avg_le fun y' => (avg_comm _).trans_le ((avg_mono fun y => (rows _ Sm).trans ?_).trans ((avg_sum fun (S : Finset N) (y : Vec l B) =>
      ind (S ⊆ ManyMessageSet.zs (hat ((fun p => β (y p)) - fun p => β (y' p)))) * ((Sm.card / 8380417) ^ k) ^ (256 - S.card)).trans_le ?_))
    · exact le_trans (by rw [ind_pos (Subset.refl _), one_mul]) (single_le_sum (fun S _ => mul_nonneg (ind_nonneg _) (by positivity)) (mem_univ _))
    · have := Fintype.sum_pow_mul_eq_add_pow N (m ^ l) ((Sm.card / 8380417 : ℝ) ^ k)
      rw [ZMod.card] at this; rw [← this]
      exact sum_le_sum fun S _ => (avg_mul _ _).trans_le (mul_le_mul_of_nonneg_right (cols β hm S _)
        (pow_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _) _))
omit hm
def small (b : ℕ) : Finset Fq := (Icc (-b : ℤ) b).image (↑)
theorem small_card (b) : ((small b).card : ℝ) ≤ 2 * b + 1 := by
  exact_mod_cast card_image_le.trans_eq (by rw [Int.card_Icc]; omega)
theorem Aq_sub (A) (y y' : Vec 7 ℤ) : Aq A (mq y - mq y') = Av A y - Av A y' := by
  rw [eq_sub_iff_add_eq, show Aq A (mq y - mq y') = Av A (y - y') from funext fun p => by simp [Aq, Av, mq], ← Av_add, sub_add_cancel]
theorem digit {x : ℝ} (x0 : 0 ≤ x) (k : ℕ) (h : x ≤ 10025 / 10000 / 2 ^ k) : x ^ 256 < 2 / (2 ^ k) ^ 256 := by
  refine (pow_le_pow_left₀ x0 h _).trans_lt ?_
  rw [div_pow]; gcongr; norm_num
/-- E p(A)^2 < 2^-6143 -/
theorem g2 : avg (fun A => mass A ^ 2) < 2 / (2 ^ 24) ^ 256 := by
  refine (point_mass_sq (fun b : ZMod 1048576 => (((2 ^ 19 - b.val + 1) / 2 : ℤ) : Fq)) (m := 1 / 2 ^ 19) (fun v => ?_) (small 523776)
    (fun A w b => Hi (Av A (yOf b)) = w) fun A w y y' a b p => ?_).trans_lt (digit (by positivity) _ ?_)
  · rw [Pr_eq, ZMod.card, div_le_div_iff₀ (by norm_num) (by norm_num)]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card_of_injOn (t := range 2) (fun b => b.val % 2)
      (fun b _ => by simp; omega) fun a x b y e => ?_)) (by norm_num)).trans (by norm_num)
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at x y e
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 (x.trans y.symm)
    have := a.val_lt; have := b.val_lt
    exact ZMod.val_injective _ (by push_cast at *; omega)
  · refine mem_image.2 ⟨(Lo (Av A (yOf y)) - Lo (Av A (yOf y'))) p, mem_Icc.2 ?_, ?_⟩
    · have := decomp (Av A (yOf y) p).val; have := decomp (Av A (yOf y') p).val
      simp only [Lo, Pi.sub_apply]; omega
    · have c := congrFun (decomp' (Av A (yOf y))) p; have d := congrFun (decomp' (Av A (yOf y'))) p
      rw [a] at c; rw [b] at d
      refine Eq.trans ?_ (congrFun (Aq_sub A (yOf y) (yOf y')) p).symm
      simp only [Pi.sub_apply, Pi.add_apply, mq, Int.cast_sub] at *; linear_combination c - d
  · refine (add_le_add_right (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (small_card _) (by norm_num)) 8) _).trans (by norm_num)
/-- r from 13-bit fields -/
def rOf (b : Vec 7 (Fin 8192)) : Vec 7 ℤ := fun p => (b p).val - 4096
/-- p_r(A), the largest point mass of t1 over r, for any t -/
noncomputable def massR (A : Mat) : ℝ :=
  univ.sup' univ_nonempty fun j : Vec 8 Fq × Vec 8 (Fin 1024) => Pr fun b => rnd (j.1 + Av A (rOf b)) = j.2
/-- E p_r(A)^2 < 2^-18,400 -/
theorem massR_sq : avg (fun A => massR A ^ 2) < (1 / 2 ^ 575) ^ 32 := by
  refine (point_mass_sq (fun b : Fin 8192 => ((b.val - 4096 : ℤ) : Fq)) (m := 1 / 2 ^ 13) (fun v => ?_) (small 8191)
    (fun A (j : Vec 8 Fq × Vec 8 (Fin 1024)) b => rnd (j.1 + Av A (rOf b)) = j.2) fun A j y y' a b p => ?_).trans_lt ?_
  · rw [Pr_eq, Fintype.card_fin, div_le_div_iff₀ (by norm_num) (by norm_num)]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_one.2 fun a x b y => ?_)) (by norm_num)).trans (by norm_num)
    simp only [mem_filter, mem_univ, true_and] at x y
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 (x.trans y.symm)
    ext; push_cast at *; omega
  · obtain ⟨c, c'⟩ := round (j.1 + Av A (rOf y)); obtain ⟨d, d'⟩ := round (j.1 + Av A (rOf y'))
    refine mem_image.2 ⟨(err (j.1 + Av A (rOf y)) - err (j.1 + Av A (rOf y'))) p, mem_Icc.2 ?_, ?_⟩
    · have := c' p; have := d' p; simp only [Pi.sub_apply]; omega
    · have c := congrFun c p; have d := congrFun d p
      rw [a] at c; rw [b] at d
      refine Eq.trans ?_ (congrFun (Aq_sub A (rOf y) (rOf y')) p).symm
      simp only [Pi.sub_apply, Pi.add_apply, mq, Int.cast_sub] at *; linear_combination c - d
  · rw [show 256 = 8 * 32 from rfl, pow_mul]
    refine pow_lt_pow_left₀ ((pow_le_pow_left₀ (by positivity) (add_le_add_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (small_card _) (by norm_num)) 8) _) 8).trans_lt ?_) (by positivity) (by norm_num)
    set_option exponentiation.threshold 600 in norm_num
/-- chi for (k, l) = (6, 10): any Hi whose classes have differences within 2 (gam / 2 + W), the largest mass over all shifts t;
    m = point mass of the table pi -/
theorem chi {W : Type} [Fintype W] [Nonempty W] (hm : ∀ v, Pr (fun b => β b = v) ≤ m) (m1 : m ≤ 1 / 2 ^ 14) (hi : Fq → W)
    (h : ∀ u u', hi u = hi u' → u - u' ∈ small 33248) : avg (fun A => univ.sup' univ_nonempty (fun j : Vec 6 Fq × Vec 6 W =>
      Pr fun y : Vec 10 B => ∀ p, hi (j.1 p + Aq A (fun p => β (y p)) p) = j.2 p) ^ 2) ≤ (1 / 2 ^ 334) ^ 32 := by
  have m0 : 0 ≤ m := (avg_nonneg fun _ => ind_nonneg _).trans (hm 0)
  refine (point_mass_sq β hm (small 33248) (fun A (j : Vec 6 Fq × Vec 6 W) y => ∀ p, hi (j.1 p + Aq A (fun p => β (y p)) p) = j.2 p)
    fun A j y y' a b p => ?_).trans ?_
  · convert h _ _ ((a p).trans (b p).symm) using 1
    simp only [Aq, nm, Pi.sub_apply, mul_sub, sum_sub_distrib, add_sub_add_left_eq_sub]
  · rw [show 256 = 8 * 32 from rfl, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) (add_le_add (pow_le_pow_left₀ m0 m1 _) (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (small_card _) (by norm_num)) 6)) 8).trans ?_) _
    set_option exponentiation.threshold 600 in norm_num
end EitherOrderSigning.OneMessageSigner
#print axioms EitherOrderSigning.OneMessageSigner.chi
#print axioms EitherOrderSigning.OneMessageSigner.point_mass_sq
#print axioms EitherOrderSigning.OneMessageSigner.g2
#print axioms EitherOrderSigning.OneMessageSigner.massR_sq
