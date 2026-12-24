import MoulinMajority.Model.Field
open Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Polynomial
open Common (q Fq)
variable {ι V : Type} [AddCommGroup V] [Module Twin V] {x : ι → ℕ} {s : Finset ι}

def Deg (F : ℕ) (g : ℕ → V) : Prop := ∃ c, ∀ e, g e = curve F c e

section One
variable {K : Type} [Field K] {v : ι → K}
theorem weightK_eq (s : Finset ι) (v : ι → K) (a : ι) (e : K) :
    ∏ b ∈ s.erase a, (e - v b) * (v a - v b)⁻¹ = (Lagrange.basis s v a).eval e := by
  rw [Lagrange.basis, eval_prod]
  refine prod_congr rfl fun b _ => ?_
  simp [Lagrange.basisDivisor, mul_comm]
theorem pow_interp (hv : Set.InjOn v s) {m : ℕ} (hm : m < #s) :
    (X ^ m : K[X]) = ∑ a ∈ s, C (v a ^ m) * Lagrange.basis s v a := by
  conv_lhs => rw [Lagrange.eq_interpolate hv (f := X ^ m) (by rw [degree_X_pow]; exact_mod_cast hm)]
  rw [Lagrange.interpolate_apply]; simp
theorem sum_eval_basis_pow (hv : Set.InjOn v s) {m : ℕ} (hm : m < #s) (e : K) :
    ∑ a ∈ s, (Lagrange.basis s v a).eval e * v a ^ m = e ^ m := by
  have h := congr_arg (eval e) (pow_interp hv hm)
  rw [eval_pow, eval_X, eval_finsetSum] at h
  rw [h]; exact sum_congr rfl fun a _ => by rw [eval_mul, eval_C, mul_comm]
theorem sum_coeff_basis_pow (hv : Set.InjOn v s) {m : ℕ} (hm : m < #s) (k : ℕ) :
    ∑ a ∈ s, (Lagrange.basis s v a).coeff k * v a ^ m = if m = k then 1 else 0 := by
  have h := congr_arg (coeff · k) (pow_interp hv hm)
  simp only [coeff_X_pow, finsetSum_coeff, coeff_C_mul] at h
  calc _ = ∑ a ∈ s, v a ^ m * (Lagrange.basis s v a).coeff k := sum_congr rfl fun a _ => mul_comm _ _
    _ = _ := by rw [← h]; exact if_congr eq_comm rfl rfl
theorem cast_injOn {p : ℕ} (hp : 128 < p) (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) :
    Set.InjOn (fun j => (x j : ZMod p)) s := fun a ha b hb e => hx ha hb (by
  have h := (ZMod.natCast_eq_natCast_iff' (x a) (x b) p).1 e
  rwa [Nat.mod_eq_of_lt (by linarith [h128 a ha]), Nat.mod_eq_of_lt (by linarith [h128 b hb])] at h)
end One

theorem injOn_P (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) : Set.InjOn (fun j => (x j : Fp)) s :=
  cast_injOn (p := P) (by norm_num [P]) hx h128
theorem injOn_q (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) : Set.InjOn (fun j => (x j : Fq)) s :=
  cast_injOn (p := q) (by norm_num [q]) hx h128
theorem weight_fst (a : ι) (e : ℕ) : (weight x s a e).1 = (Lagrange.basis s (fun j => (x j : Fp)) a).eval (e : Fp) := by
  rw [← weightK_eq]; simp [weight, Prod.fst_prod]
theorem weight_snd (a : ι) (e : ℕ) : (weight x s a e).2 = (Lagrange.basis s (fun j => (x j : Fq)) a).eval (e : Fq) := by
  rw [← weightK_eq]; simp [weight, Prod.snd_prod]
theorem sum_weight_pow (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {m : ℕ} (hm : m < #s) (e : ℕ) :
    ∑ a ∈ s, weight x s a e * (x a : Twin) ^ m = (e : Twin) ^ m := by
  ext
  · simp only [Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, weight_fst]
    exact sum_eval_basis_pow (injOn_P hx h128) hm _
  · simp only [Prod.snd_sum, Prod.snd_mul, Prod.pow_snd, Prod.snd_natCast, weight_snd]
    exact sum_eval_basis_pow (injOn_q hx h128) hm _
def coefW (x : ι → ℕ) (s : Finset ι) (k : ℕ) (a : ι) : Twin :=
  ((Lagrange.basis s (fun j => (x j : Fp)) a).coeff k, (Lagrange.basis s (fun j => (x j : Fq)) a).coeff k)
theorem sum_coefW_pow (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {m : ℕ} (hm : m < #s) (k : ℕ) :
    ∑ a ∈ s, coefW x s k a * (x a : Twin) ^ m = if m = k then 1 else 0 := by
  ext
  · simp only [Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, coefW]
    rw [sum_coeff_basis_pow (injOn_P hx h128) hm]; split_ifs <;> rfl
  · simp only [Prod.snd_sum, Prod.snd_mul, Prod.pow_snd, Prod.snd_natCast, coefW]
    rw [sum_coeff_basis_pow (injOn_q hx h128) hm]; split_ifs <;> rfl

theorem weight_self (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {a : ι} (ha : a ∈ s) : weight x s a (x a) = 1 := by
  ext
  · rw [weight_fst]; exact Lagrange.eval_basis_self (injOn_P hx h128) ha
  · rw [weight_snd]; exact Lagrange.eval_basis_self (injOn_q hx h128) ha
theorem weight_other {a b : ι} (hab : a ≠ b) (hb : b ∈ s) : weight x s a (x b) = 0 :=
  prod_eq_zero (mem_erase.2 ⟨hab.symm, hb⟩) (by simp)
theorem through_at (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (v : ι → V) {a : ι} (ha : a ∈ s) :
    through x s v (x a) = v a := by
  rw [through, sum_eq_single a (fun b _ h => by rw [weight_other h ha, zero_smul]) (fun h => absurd ha h),
    weight_self hx h128 ha, one_smul]
theorem weights_sum (hs : s.Nonempty) (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (e : ℕ) :
    ∑ a ∈ s, weight x s a e = 1 := by
  simpa using sum_weight_pow hx h128 (m := 0) (card_pos.2 hs) e
theorem curve_comb {f : ℕ} (w : ι → Twin) (c : ℕ → V) :
    ∑ a ∈ s, w a • curve f c (x a) = ∑ k ∈ range (f + 1), (∑ a ∈ s, w a * (x a : Twin) ^ k) • c k := by
  simp only [curve, smul_sum, ← mul_smul, sum_smul]; exact sum_comm
theorem through_curve (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) (c : ℕ → V) (e : ℕ) :
    through x s (fun a => curve f c (x a)) e = curve f c e := by
  rw [through, curve_comb, curve]
  exact sum_congr rfl fun k hk => by rw [sum_weight_pow hx h128 (by simp at hk; omega)]
theorem through_deg (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {F : ℕ} (hF : F + 1 ≤ #s) {g : ℕ → V}
    (hg : Deg F g) (e : ℕ) : through x s (fun a => g (x a)) e = g e := by
  obtain ⟨c, hc⟩ := hg
  simp only [hc]; exact through_curve hx h128 hF c e
theorem coef_of_curve (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) (c : ℕ → V) {k : ℕ}
    (hk : k ≤ f) : ∑ a ∈ s, coefW x s k a • curve f c (x a) = c k := by
  rw [curve_comb, sum_eq_single k]
  · rw [sum_coefW_pow hx h128 (by omega), if_pos rfl, one_smul]
  · intro m hm hmk; rw [sum_coefW_pow hx h128 (by simp at hm; omega), if_neg hmk, zero_smul]
  · intro h; exact absurd (mem_range.2 (by omega)) h
theorem curve_unique (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) {c c' : ℕ → V}
    (h : ∀ j ∈ s, curve f c (x j) = curve f c' (x j)) : ∀ k ≤ f, c k = c' k := fun k hk => by
  rw [← coef_of_curve hx h128 hf c hk, ← coef_of_curve hx h128 hf c' hk]
  exact sum_congr rfl fun j hj => by rw [h j hj]

theorem fit_spec {f : ℕ} {l : ι → V} {c : ℕ → V} (h : fit x s f l = some c) : ∀ j ∈ s, l j = curve f c (x j) := by
  unfold fit at h; split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact hc.choose_spec
theorem fit_isSome {f : ℕ} {l : ι → V} : (fit x s f l).isSome ↔ ∃ c, ∀ j ∈ s, l j = curve f c (x j) := by
  unfold fit; split_ifs with hc
  · simp [hc]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hc
theorem fit_of_curve {f : ℕ} {l : ι → V} {c : ℕ → V} (h : ∀ j ∈ s, l j = curve f c (x j)) : ∃ c', fit x s f l = some c' :=
  ⟨_, by unfold fit; exact dif_pos ⟨c, h⟩⟩
theorem fit_agree (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} {l : ι → V} {c c' : ℕ → V}
    (h : fit x s f l = some c) {s' : Finset ι} (hs' : s' ⊆ s) (hf : f + 1 ≤ #s') (h' : ∀ j ∈ s', l j = curve f c' (x j)) :
    ∀ k ≤ f, c k = c' k :=
  curve_unique (hx.mono (coe_subset.2 hs')) (fun a ha => h128 a (hs' ha)) hf fun j hj =>
    (fit_spec h j (hs' hj)).symm.trans (h' j hj)
theorem fit_unique (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) {l : ι → V} {c : ℕ → V}
    (h : fit x s f l = some c) {c' : ℕ → V} (h' : ∀ j ∈ s, l j = curve f c' (x j)) : ∀ k ≤ f, c k = c' k :=
  fit_agree hx h128 h subset_rfl hf h'

theorem Deg.of_curve (F : ℕ) (c : ℕ → V) : Deg F (curve F c) := ⟨c, fun _ => rfl⟩
theorem Deg.const (F : ℕ) (v : V) : Deg F fun _ => v := ⟨fun k => if k = 0 then v else 0, fun e => by
  rw [curve, sum_eq_single 0 (fun k _ hk => by rw [if_neg hk, smul_zero]) (fun h => absurd (mem_range.2 (by omega)) h)]
  simp⟩
theorem Deg.zero (F : ℕ) : Deg F (0 : ℕ → V) := ⟨0, fun e => by simp [curve]⟩
theorem Deg.mono {F F' : ℕ} (h : F ≤ F') {g : ℕ → V} (hg : Deg F g) : Deg F' g := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun k => if k ≤ F then c k else 0, fun e => ?_⟩
  rw [hc, curve, curve, ← sum_subset (range_mono (by omega : F + 1 ≤ F' + 1))]
  · exact sum_congr rfl fun k hk => by rw [if_pos (by simp at hk; omega)]
  · intro k _ hk; rw [if_neg (by simp at hk; omega), smul_zero]
theorem Deg.add {F : ℕ} {g g' : ℕ → V} (hg : Deg F g) (hg' : Deg F g') : Deg F (g + g') := by
  obtain ⟨c, hc⟩ := hg; obtain ⟨c', hc'⟩ := hg'
  exact ⟨c + c', fun e => by simp [hc, hc', curve, smul_add, sum_add_distrib]⟩
theorem Deg.smul {F : ℕ} (a : Twin) {g : ℕ → V} (hg : Deg F g) : Deg F (a • g) := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨a • c, fun e => by simp [hc, curve, smul_sum, smul_comm a]⟩
theorem Deg.neg {F : ℕ} {g : ℕ → V} (hg : Deg F g) : Deg F (-g) := by
  simpa using hg.smul (-1)
theorem Deg.sub {F : ℕ} {g g' : ℕ → V} (hg : Deg F g) (hg' : Deg F g') : Deg F (g - g') := by
  simpa [sub_eq_add_neg] using hg.add hg'.neg
theorem Deg.sum {κ : Type} (t : Finset κ) {F : ℕ} {g : κ → ℕ → V} (hg : ∀ k ∈ t, Deg F (g k)) : Deg F (∑ k ∈ t, g k) := by
  induction t using Finset.induction_on with
  | empty => simpa using Deg.zero F
  | insert k t hk ih =>
    rw [sum_insert hk]
    exact (hg k (mem_insert_self k t)).add (ih fun j hj => hg j (mem_insert_of_mem hj))
theorem Deg.map {W : Type} [AddCommGroup W] [Module Twin W] (L : V →ₗ[Twin] W) {F : ℕ} {g : ℕ → V} (hg : Deg F g) :
    Deg F fun e => L (g e) := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨fun k => L (c k), fun e => by simp [hc, curve, map_sum]⟩
theorem deg_iff_poly {F : ℕ} {g : ℕ → Twin} : Deg F g ↔ ∃ p : Twin[X], p.natDegree ≤ F ∧ ∀ e, g e = p.eval (e : Twin) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨∑ k ∈ range (F + 1), C (c k) * X ^ k, natDegree_sum_le_of_forall_le _ _ fun k hk => ?_, fun e => ?_⟩
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hk; omega)
    · rw [hc, curve, eval_finsetSum]
      exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]
  · rintro ⟨p, hp, hg⟩
    exact ⟨p.coeff, fun e => by
      rw [hg, eval_eq_sum_range' (by omega : p.natDegree < F + 1), curve]
      exact sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]⟩
theorem Deg.mul {f f' : ℕ} {g g' : ℕ → Twin} (hg : Deg f g) (hg' : Deg f' g') : Deg (f + f') (g * g') := by
  obtain ⟨p, hp, he⟩ := deg_iff_poly.1 hg; obtain ⟨p', hp', he'⟩ := deg_iff_poly.1 hg'
  exact deg_iff_poly.2 ⟨p * p', natDegree_mul_le.trans (by omega), fun e => by simp [he, he']⟩
theorem Deg.list {F : ℕ} (l : List ((ℕ → Twin) × (ℕ → Twin))) (h : ∀ p ∈ l, Deg F fun e => p.1 e * p.2 e) :
    Deg F fun e => (l.map fun p => p.1 e * p.2 e).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact Deg.const F 0
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h p (List.mem_cons_self ..)).add (ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
theorem sum_claim (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : 2 * f + 1 ≤ #s) (l : List ((ℕ → Twin) × (ℕ → Twin)))
    (hl : ∀ p ∈ l, Deg f p.1 ∧ Deg f p.2) {g : ℕ → Twin} (hg : Deg (2 * f) g) :
    ∑ a ∈ s, weight x s a 0 * ((l.map fun p => p.1 (x a) * p.2 (x a)).sum + g (x a)) =
      (l.map fun p => p.1 0 * p.2 0).sum + g 0 := by
  have hd : Deg (2 * f) fun e => (l.map fun p => p.1 e * p.2 e).sum + g e :=
    (Deg.list l fun p hp => by rw [two_mul]; exact (hl p hp).1.mul (hl p hp).2).add hg
  exact through_deg hx h128 hf hd 0
end MoulinMajority
