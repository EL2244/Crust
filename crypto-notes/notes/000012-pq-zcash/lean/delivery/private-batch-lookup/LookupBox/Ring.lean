import LookupBox.PackingNorm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! The ring K[x]/(x^n + 1), n = 2^(m+1): automorphisms, trace, Parseval, the bound at a root. -/
open Finset Polynomial
namespace LookupBox.BuildRelation
noncomputable section
abbrev N (m : ℕ) : ℕ := 2 ^ (m+1)
abbrev Rg (m : ℕ) (K : Type*) [CommRing K] := AdjoinRoot (X ^ N m + 1 : K[X])
variable {m : ℕ} {K S : Type*} [CommRing K] [CommRing S]
def x : Rg m K := AdjoinRoot.root _
def cst : K →+* Rg m K := AdjoinRoot.of _
theorem x_pow : (x : Rg m K) ^ N m = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ N m + 1 : K[X])
  simpa [x, add_eq_zero_iff_eq_neg] using this
def ev (i : K →+* S) (y : S) (h : y ^ N m = -1) : Rg m K →+* S := AdjoinRoot.lift i y (by simp [h])
@[simp] theorem ev_x (i : K →+* S) (y h) : ev (m := m) i y h x = y := AdjoinRoot.lift_root _
@[simp] theorem ev_cst (i : K →+* S) (y h c) : ev (m := m) i y h (cst c) = i c := AdjoinRoot.lift_of _
theorem odd_pow {y : S} (h : y ^ N m = -1) {g : ℕ} (hg : Odd g) : (y ^ g) ^ N m = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, h, hg.neg_one_pow]
theorem Npos : 0 < N m := by positivity
theorem odd_inv : Odd (2 * N m - 1) := ⟨N m - 1, by have := @Npos m; omega⟩
/-- sigma = (x -> x^5), tau = (x -> x^(2n-1) = 1/x), T = n/2 - 1. -/
def au (m : ℕ) (K : Type*) [CommRing K] : Aut (Rg m K) :=
  ⟨ev cst (x ^ 5) (odd_pow x_pow (by decide)), ev cst (x ^ (2 * N m - 1)) (odd_pow x_pow odd_inv), 2 ^ m - 1⟩
def ex (m : ℕ) (p : Bool × ℕ) : ℕ := (if p.1 then 2 * N m - 1 else 1) * 5 ^ p.2
theorem ex_odd (p) : Odd (ex m p) := Odd.mul (by split; exacts [odd_inv, odd_one]) (Odd.pow (by decide))
theorem at_gen (h l) : (∀ c, (au m K).at h l (cst c) = cst c) ∧ (au m K).at h l x = x ^ ex m (h, l) := by
  have : ∀ l, (∀ c, ((au m K).σ ^ l) (cst c) = cst c) ∧ ((au m K).σ ^ l) x = x ^ 5 ^ l := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [pow_succ, RingHom.mul_def, RingHom.comp_apply, au, ev_cst, ev_x, pow_mul] at ih ⊢
      exact ⟨ih.1, by simp only [map_mul, map_pow, ih.2]⟩
  cases h <;> simp only [Aut.at, RingHom.mul_def, RingHom.comp_apply, this, ex] <;> simp [au, pow_mul]

theorem monic : (X ^ N m + 1 : K[X]).Monic := monic_X_pow_add_C 1 Npos.ne'
def mk (v : Fin (N m) → K) : Rg m K := ∑ i, cst (v i) * x ^ (i : ℕ)
/-- coefficient vector -/
def co (z : Rg m K) (i : Fin (N m)) : K := (AdjoinRoot.modByMonicHom monic z).coeff i
theorem co_add (y z : Rg m K) (i) : co (y + z) i = co y i + co z i := by simp [co]
theorem co_cst_mul (c : K) (z : Rg m K) (i) : co (cst c * z) i = c * co z i := by
  have : cst c * z = c • z := (Algebra.smul_def c z).symm
  simp [co, this]
theorem co_sum {J : Type*} (s : Finset J) (z : J → Rg m K) (i) : co (∑ j ∈ s, z j) i = ∑ j ∈ s, co (z j) i := by simp [co]
theorem co_mk (v : Fin (N m) → K) : co (mk v) = v := by
  funext i
  nontriviality K
  have (j : Fin (N m)) : co ((x : Rg m K) ^ (j : ℕ)) i = if i = j then 1 else 0 := by
    have : (x : Rg m K) ^ (j : ℕ) = AdjoinRoot.mk _ (X ^ (j : ℕ)) := by simp [x]
    rw [co, this, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff monic).2, coeff_X_pow]
    · simp [Fin.val_inj]
    · rw [← C_1, degree_X_pow_add_C Npos, degree_X_pow]; exact_mod_cast j.2
  simp [mk, co_sum, co_cst_mul, this]
theorem mk_co (z : Rg m K) : mk (co z) = z := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact (Module.subsingleton K _).elim ..
  induction z using AdjoinRoot.induction_on with | ih f =>
  have d : (f %ₘ (X ^ N m + 1)).natDegree < N m := by
    have := natDegree_modByMonic_lt f (monic (m := m)) (fun h => by
      have := congrArg natDegree h; rw [← C_1, natDegree_X_pow_add_C, natDegree_C] at this; exact Npos.ne' this)
    rwa [← C_1, natDegree_X_pow_add_C] at this
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse monic (AdjoinRoot.mk _ f), AdjoinRoot.modByMonicHom_mk, as_sum_range' _ _ d]
  simp only [mk, co, AdjoinRoot.modByMonicHom_mk, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, sum_range]
  rfl
theorem hom_mk (f : Rg m K →+* S) (z : Rg m K) : f z = ∑ i, f (cst (co z i)) * f x ^ (i : ℕ) := by
  conv_lhs => rw [← mk_co z]
  simp only [mk, map_sum, map_mul, map_pow]
theorem per {y : S} (h : y ^ N m = -1) {a b : ℕ} (e : a ≡ b [MOD 2 * N m]) : y ^ a = y ^ b :=
  pow_eq_pow_of_modEq e (by rw [mul_comm, pow_mul, h]; simp)
theorem inv_sq : (2 * N m - 1) * (2 * N m - 1) ≡ 1 [MOD 2 * N m] := by
  obtain ⟨k, hk⟩ : ∃ k, N m = k + 1 := ⟨N m - 1, by have := @Npos m; omega⟩
  rw [hk, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show (2 * k + 1) * (2 * k + 1) = 1 + 2 * (k + 1) * (2 * k) by ring]
  exact Nat.add_mul_mod_self_left ..
theorem tau_tau (z : Rg m K) : (au m K).τ ((au m K).τ z) = z := by
  have := hom_mk ((au m K).τ.comp (au m K).τ) z
  simp only [RingHom.comp_apply, au, ev_cst, ev_x, map_pow, ← pow_mul (x : Rg m K) _ (_ - 1), per x_pow inv_sq, pow_one] at this
  exact this.trans (mk_co z)

/-- reduction of coefficients (mod q, or into the reals) -/
def red (i : K →+* S) : Rg m K →+* Rg m S := ev (cst.comp i) x x_pow
theorem co_red (i : K →+* S) (z : Rg m K) (j) : co (red i z) j = i (co z j) := by
  have : red i z = mk fun j => i (co z j) := by rw [hom_mk]; simp [red, mk]
  rw [this, co_mk]
theorem red_over (i : K →+* S) : Over (red i) (au m K) (au m S) :=
  ⟨fun z => (hom_mk ((red i).comp _) z).trans ((hom_mk ((au m S).σ.comp (red i)) z).trans (by simp [red, au])).symm,
   fun z => (hom_mk ((red i).comp _) z).trans ((hom_mk ((au m S).τ.comp (red i)) z).trans (by simp [red, au])).symm, rfl⟩

theorem geo0 {z : S} {i : ℕ} (h : z ^ 2 ^ i = -1) : ∀ M, i < M → ∑ j ∈ range (2 ^ M), z ^ j = 0
  | M+1, hM => by
    rw [pow_succ, mul_two, sum_range_add]
    simp only [pow_add, ← mul_sum]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hM with h' | rfl
    · simp [geo0 h M h']
    · simp [h]
theorem geo {y : S} (h : y ^ N m = -1) {a : ℕ} (ha : ¬ N m ∣ a) : ∑ j ∈ range (N m), y ^ ((2 * j + 1) * a) = 0 := by
  obtain ⟨v, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := a) (by rintro rfl; simp at ha)
  have hv : v ≤ m := by
    by_contra c; exact ha ((pow_dvd_pow 2 (by omega)).mul_right _)
  have : (y ^ (2 * (2 ^ v * b))) ^ 2 ^ (m - v) = -1 := by
    rw [← odd_pow h hb, ← pow_mul, ← pow_mul]; congr 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
    simp only [N, add_tsub_cancel_left]; ring
  have := geo0 this (m+1) (by omega)
  rw [← mul_zero (y ^ (2 ^ v * b)), ← this, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_add]; congr 1; ring
theorem orth {y : S} (h : y ^ N m = -1) (a b : Fin (N m)) {e : ℕ} (he : e + b ≡ a [MOD 2 * N m]) :
    ∑ j ∈ range (N m), y ^ ((2 * j + 1) * e) = if a = b then (N m : S) else 0 := by
  split
  · next c =>
    subst c
    have : e ≡ 0 [MOD 2 * N m] := Nat.ModEq.add_right_cancel' a (by simpa using he)
    rw [sum_congr rfl fun j _ => per h (this.mul_left (2 * j + 1))]; simp
  · next c =>
    refine geo h fun d => c (Fin.ext ?_)
    have : 0 + b ≡ a [MOD N m] := ((Nat.modEq_zero_iff_dvd.2 d).symm.add_right _).trans (he.of_mul_left 2)
    exact (Nat.ModEq.eq_of_lt_of_lt (by simpa using this) b.2 a.2).symm

/-- c times +-5^l, l < n/2, runs once through the odd residues mod 2n. -/
theorem reidx {G : Type*} [AddCommMonoid G] (f : ℕ → G) (hf : ∀ a b, a ≡ b [MOD 2 * N m] → f a = f b) {c : ℕ} (hc : Odd c) :
    ∑ p ∈ univ ×ˢ range ((au m K).T + 1), f (c * ex m p) = ∑ j ∈ range (N m), f (2 * j + 1) := by
  have T : (au m K).T + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
  have e2 : 2 * N m = 2 ^ (m + 2) := by simp only [N]; ring
  have od (p) : 2 * (c * ex m p % (2 * N m) / 2) + 1 = c * ex m p % (2 * N m) := by
    have := Nat.odd_iff.1 (hc.mul (ex_odd (m := m) p))
    have := Nat.mod_mod_of_dvd (c * ex m p) (Dvd.intro (N m) rfl : 2 ∣ 2 * N m)
    omega
  have cp {a} (h : Odd a) : (2 * N m).Coprime a := e2 ▸ (Nat.coprime_two_left.2 h).pow_left _
  have mem : ∀ p ∈ univ ×ˢ range (2 ^ m), c * ex m p % (2 * N m) / 2 ∈ range (N m) := fun p _ => by
    have := Nat.mod_lt (c * ex m p) (show 2 * N m > 0 by positivity)
    exact mem_range.2 (by omega)
  have inj : ∀ p ∈ univ ×ˢ range (2 ^ m), ∀ p' ∈ univ ×ˢ range (2 ^ m),
      c * ex m p % (2 * N m) / 2 = c * ex m p' % (2 * N m) / 2 → p = p' := by
    rintro ⟨h, l⟩ a ⟨h', l'⟩ a' e
    have e1 : ex m (h, l) ≡ ex m (h', l') [MOD 2 * N m] :=
      Nat.ModEq.cancel_left_of_coprime (cp hc) (by unfold Nat.ModEq; rw [← od, e, od])
    have f5 (l) : 5 ^ l % 4 = 1 := by rw [Nat.pow_mod]; simp
    have f3 : (2 * N m - 1) % 4 = 3 := by have := @Nat.one_le_two_pow m; simp only [N, pow_succ]; omega
    have hh : h = h' := by
      have := e1.of_dvd (show 4 ∣ 2 * N m from ⟨2 ^ m, by simp only [N]; ring⟩)
      cases h <;> cases h' <;> simp [ex, Nat.ModEq, Nat.mul_mod, f5, f3] at this ⊢
    subst hh
    have e5 : 5 ^ l ≡ 5 ^ l' [MOD 2 ^ (m + 2)] :=
      e2 ▸ Nat.ModEq.cancel_left_of_coprime (cp (by split; exacts [odd_inv, odd_one])) e1
    have := (ZMod.natCast_eq_natCast_iff ..).2 e5
    push_cast at this
    rw [pow_injOn_Iio_orderOf (by rw [ZMod.orderOf_five]; simpa using a) (by rw [ZMod.orderOf_five]; simpa using a') this]
  rw [T]
  refine sum_bij (fun p _ => c * ex m p % (2 * N m) / 2) mem inj (fun j hj => ?_) fun p _ => hf _ _ (by rw [od]; exact (Nat.mod_modEq ..).symm)
  obtain ⟨p, hp, e⟩ := surj_on_of_inj_on_of_card_le (fun p _ => c * ex m p % (2 * N m) / 2) mem (fun a b ha hb => inj a ha b hb)
    (by simp [N, pow_succ, mul_comm]) j hj
  exact ⟨p, hp, e.symm⟩

/-- The trace reads a coefficient: row (j, i) of a negacyclic A has ar = x^(-i) a_j / n. -/
theorem tr_coef (z : Rg m K) (i : Fin (N m)) : (au m K).tr (x ^ (2 * N m - i) * z) = cst (N m * co z i) := by
  have (p : Bool × ℕ) : (au m K).at p.1 p.2 (x ^ (2 * N m - i) * z) = ∑ a, cst (co z a) * x ^ (1 * ex m p * (2 * N m - i + a)) := by
    rw [map_mul, hom_mk _ z, map_pow, mul_sum]
    exact sum_congr rfl fun a _ => by rw [(at_gen ..).1, (at_gen ..).2]; ring
  rw [Aut.tr, sum_congr rfl fun p _ => this p, sum_comm]
  have (a : Fin (N m)) := (reidx (K := K) (fun g => (x : Rg m K) ^ (g * (2 * N m - i + a))) (fun _ _ h => per x_pow (h.mul_right _)) odd_one).trans
    (orth x_pow a i (by rw [show 2 * N m - i + a + i = a + 2 * N m by omega]; exact Nat.add_modEq_right))
  simp only [← mul_sum, this, map_mul, map_natCast]
  simp [mul_comm]

/-! Complex embeddings of the real ring. -/
def ζ (m : ℕ) : ℂ := Complex.exp ((Real.pi / N m : ℝ) * Complex.I)
theorem ζ_pow : ζ m ^ N m = -1 := by
  rw [ζ, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp
def emb (j : Fin (N m)) : Rg m ℝ →+* ℂ := ev Complex.ofRealHom (ζ m ^ (2 * (j : ℕ) + 1)) (odd_pow ζ_pow (odd_two_mul_add_one _))
def vl (z : Rg m ℝ) (a : ℕ) : ℂ := ∑ i : Fin (N m), ((co z i : ℝ) : ℂ) * (ζ m ^ a) ^ (i : ℕ)
theorem emb_at (j h l) (z : Rg m ℝ) : emb j ((au m ℝ).at h l z) = vl z ((2 * j + 1) * ex m (h, l)) :=
  (hom_mk ((emb j).comp _) z).trans (by simp [(at_gen ..).1, (at_gen ..).2, emb, vl, pow_mul])
theorem emb_val (j) (z : Rg m ℝ) : emb j z = vl z (2 * j + 1) := (hom_mk _ z).trans (by simp [emb, vl])
theorem val_per (z : Rg m ℝ) (a b) (h : a ≡ b [MOD 2 * N m]) : ‖vl z a‖ ^ 2 = ‖vl z b‖ ^ 2 := by rw [vl, vl, per ζ_pow h]
theorem nsq_val (z : Rg m ℝ) : nsq emb z = ∑ j ∈ range (N m), ‖vl z (2 * j + 1)‖ ^ 2 := by simp only [nsq, emb_val, sum_range]
theorem nsq_tau (z : Rg m ℝ) : nsq emb ((au m ℝ).τ z) = nsq emb z := by
  have a := reidx (K := ℝ) (fun a => ‖vl z (a * ex m (true, 0))‖ ^ 2) (fun _ _ h => val_per z _ _ (h.mul_right _)) odd_one
  have b := reidx (K := ℝ) (fun a => ‖vl z a‖ ^ 2) (val_per z) (ex_odd (m := m) (true, 0))
  simp only [one_mul, mul_comm (ex m (true, 0))] at a b
  rw [nsq_val z, ← b, a, sum_range]
  exact sum_congr rfl fun j _ => congrArg (‖·‖ ^ 2) (emb_at j true 0 z)

/-- Parseval. -/
theorem parseval (z : Rg m ℝ) : nsq emb z = N m * ∑ i, co z i ^ 2 := by
  have cj : (starRingEnd ℂ) (ζ m) = ζ m ^ (2 * N m - 1) := by
    have h0 : ζ m ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj', ← pow_succ', Nat.sub_add_cancel (by have := @Npos m; omega), mul_comm, pow_mul, ζ_pow, ζ,
      Complex.norm_exp_ofReal_mul_I]; simp
  apply Complex.ofReal_injective
  rw [nsq_val]; push_cast
  have (j : ℕ) : (‖vl z (2 * j + 1)‖ : ℂ) ^ 2 = ∑ a : Fin (N m), ∑ b : Fin (N m), ((co z a : ℝ) : ℂ) * ((co z b : ℝ) : ℂ) * ζ m ^ ((2 * j + 1) * (a + (2 * N m - 1) * b)) := by
    rw [← Complex.mul_conj', vl, map_sum, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [map_mul, map_pow, Complex.conj_ofReal, cj]; ring
  rw [sum_congr rfl fun j _ => this j, sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have (b : Fin (N m)) := orth (ζ_pow (m := m)) a b (e := a + (2 * N m - 1) * b) (by
    rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := @Npos m; omega)]; exact Nat.add_mul_mod_self_left ..)
  rw [sum_comm]
  simp only [← mul_sum, this]
  simp [N]; ring

theorem cos_window (n : ℕ) (hn : 0 < n) (a : ℕ) (ha : a.Coprime n) (θ : ℝ) :
    ∑ i ∈ range n, |Real.cos (θ + Real.pi / n * (a * i))| ≤ 2 * n / Real.pi + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set n := k + 1
  have n0 : (0 : ℝ) < n := by positivity
  have pi0 := Real.pi_pos
  set δ := Real.pi / n with hδ
  have d0 : 0 < δ := by positivity
  have dn : δ * n = Real.pi := by rw [hδ]; field_simp
  let G (r : ZMod n) := |Real.cos (θ + δ * r.val)|
  have g (t : ℤ) : |Real.cos (θ + δ * t)| = G t := by
    have e : (t : ℝ) = ((t : ZMod n).val : ℤ) + n * (t / n : ℤ) := by rw [ZMod.val_intCast]; exact_mod_cast (Int.emod_add_mul_ediv t n).symm
    rw [e, mul_add, ← add_assoc, ← mul_assoc, dn, mul_comm Real.pi, Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]; simp [G]
  have sz (f : ZMod n → ℝ) : ∑ i ∈ range n, f i = ∑ r, f r := by
    rw [sum_range]; exact sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val (n := n) i)
  set i0 := ⌈(-(Real.pi / 2) - θ) / δ⌉
  have e : ∑ i ∈ range n, |Real.cos (θ + δ * (a * i))| = ∑ i ∈ range n, |Real.cos (θ + δ * (i0 + i))| := by
    have e1 (i : ℕ) := g (a * i); have e2 (i : ℕ) := g (i0 + i)
    push_cast at e1 e2
    simp only [e1, e2]
    rw [sz fun r => G (a * r), sz fun r => G (i0 + r)]
    exact (Equiv.sum_comp (ZMod.unitOfCoprime a ha).mulLeft G).trans (Equiv.sum_comp (Equiv.addLeft (i0 : ZMod n)) G).symm
  have l1 : -(Real.pi / 2) - θ ≤ i0 * δ := (div_le_iff₀ d0).1 (Int.le_ceil _)
  have l2 : (i0 - 1) * δ < -(Real.pi / 2) - θ := (lt_div_iff₀ d0).1 (by linarith [Int.ceil_lt_add_one ((-(Real.pi / 2) - θ) / δ)])
  have t : 2 * Real.sin (δ / 2) * ∑ i ∈ range n, |Real.cos (θ + δ * (i0 + i))| ≤ 2 := by
    have := sum_range_sub (fun i : ℕ => Real.sin (θ + δ * (i0 + i) - δ / 2)) n
    rw [mul_sum, sum_congr rfl fun i hi => ?_, this]
    · linarith [Real.sin_le_one (θ + δ * (i0 + n) - δ / 2), Real.neg_one_le_sin (θ + δ * (i0 + (0 : ℕ)) - δ / 2)]
    · have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
      have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)),
        show θ + δ * (i0 + (i + 1 : ℕ)) - δ / 2 = θ + δ * (i0 + i) + δ / 2 by push_cast; ring, Real.sin_add _ (δ / 2), Real.sin_sub]
      ring
  rw [e]
  set y := δ / 2 with hy
  have y0 : 0 < y := by positivity
  have y2 : y ≤ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_le_four]
  have s := Real.sin_gt_sub_cube y0
  have : 2 * n / Real.pi = 1 / y := by rw [hy, hδ]; field_simp
  rw [this, div_add_one y0.ne', le_div_iff₀ y0]
  generalize (∑ i ∈ range n, |Real.cos (θ + δ * (i0 + i))|) = Z at t ⊢
  by_contra c
  have c' : 1 + y < Z * y := not_le.1 c
  have p : 0 < 1 - y ^ 2 / 6 := by nlinarith
  have Z0 : 0 < Z := by nlinarith
  have : (1 + y) * (1 - y ^ 2 / 6) < 1 := by nlinarith [mul_lt_mul_of_pos_right c' p, mul_lt_mul_of_pos_left s Z0]
  nlinarith [mul_pos y0 y0, mul_nonneg y0.le (sub_nonneg.2 y2)]

/-- At every root, |d(zeta)| <= max|d| (2n/pi + 1). -/
theorem sup_root (z : Rg m ℝ) {b : ℝ} (h : ∀ i, |co z i| ≤ b) (j) : ‖emb j z‖ ≤ b * (2 * N m / Real.pi + 1) := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans (h ⟨0, Npos⟩)
  set s := emb j z with hs
  have e : ‖s‖ = (s * Complex.exp ((-s.arg : ℝ) * Complex.I)).re := by
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I s]
    rw [mul_assoc, ← Complex.exp_add]; simp
  generalize -s.arg = θ at e
  rw [e, hs, emb_val, vl, sum_mul, Complex.re_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cos_window (N m) Npos (2 * j + 1)
    ((Nat.coprime_two_right.2 (odd_two_mul_add_one _)).pow_right _) θ) b0)
  rw [mul_sum, sum_range]
  refine sum_le_sum fun i _ => ?_
  have : (ζ m ^ (2 * (j : ℕ) + 1)) ^ (i : ℕ) * Complex.exp (θ * Complex.I) =
      Complex.exp ((θ + Real.pi / N m * ((2 * j + 1 : ℕ) * (i : ℕ)) : ℝ) * Complex.I) := by
    rw [← pow_mul, ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc, this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))
end
end LookupBox.BuildRelation
