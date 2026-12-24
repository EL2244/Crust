import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.OneLem
import Moulin.Proof.Renyi.Shell

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.Asm

lemma abs_pow_even (x : ℝ) (q : ℕ) : |x| ^ (2 * q) = x ^ (2 * q) := (even_two_mul q).pow_abs x

lemma one_le_div_pow {x t N : ℝ} {q : ℕ} (ht : 0 < t) (hx : t < |x|) (hN : x ^ (2 * q) ≤ N) :
    1 ≤ N / t ^ (2 * q) := by
  rw [le_div_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ ht.le hx.le _).trans ((abs_pow_even x q).le.trans hN)

lemma young {x t N : ℝ} {q : ℕ} (hq : 1 ≤ q) (ht : 0 < t) (hN : x ^ (2 * q) ≤ N) :
    |x| ≤ t + N / t ^ (2 * q - 1) := by
  have h0 : 0 ≤ N := le_trans (by rw [← abs_pow_even]; positivity) hN
  rcases le_or_gt |x| t with h | h
  · have : 0 ≤ N / t ^ (2 * q - 1) := by positivity
    linarith
  · have : |x| ≤ N / t ^ (2 * q - 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc |x| * t ^ (2 * q - 1) ≤ |x| * |x| ^ (2 * q - 1) := by gcongr
        _ = |x| ^ (2 * q) := by rw [← pow_succ']; congr 1; omega
        _ ≤ N := (abs_pow_even x q).le.trans hN
    linarith

lemma young_ell {x t N l W : ℝ} {q θ : ℕ} (hq : 1 ≤ q) (ht : 0 < t) (hN : x ^ (2 * q) ≤ N)
    (hl : 0 < l) (hW : 1 ≤ W) :
    |x| ≤ t + W / t ^ (2 * q - 1) * (l * N) + t / W ^ θ * l⁻¹ ^ (θ + 1) := by
  have h0 : 0 ≤ N := le_trans (by rw [← abs_pow_even]; positivity) hN
  have hW0 : 0 < W := by linarith
  rcases le_or_gt 1 (W * l) with h | h
  · have h1 := young hq ht hN
    have h2 : N / t ^ (2 * q - 1) ≤ W / t ^ (2 * q - 1) * (l * N) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h3 : 0 ≤ t / W ^ θ * l⁻¹ ^ (θ + 1) := by positivity
    linarith
  · have hl1 : l ≤ 1 := by nlinarith
    have h1 := young hq (t := t / l) (by positivity) hN
    have h2 : N / (t / l) ^ (2 * q - 1) ≤ W / t ^ (2 * q - 1) * (l * N) := by
      rw [div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : l ^ (2 * q - 1) ≤ l := pow_le_of_le_one hl.le hl1 (by omega)
      nlinarith [mul_le_mul_of_nonneg_left this h0, mul_nonneg hl.le h0]
    have h3 : t / l ≤ t / W ^ θ * l⁻¹ ^ (θ + 1) := by
      have h4 : 1 ≤ (l⁻¹ / W) ^ θ := by
        refine one_le_pow₀ ?_
        rw [le_div_iff₀ hW0, one_mul, le_inv_comm₀ hW0 hl, inv_eq_one_div, le_div_iff₀ hW0]
        linarith
      have e : t / W ^ θ * l⁻¹ ^ (θ + 1) = t / l * (l⁻¹ / W) ^ θ := by
        rw [div_pow, pow_succ]; field_simp
      rw [e]
      exact le_mul_of_one_le_right (by positivity) h4
    linarith

open Classical in
lemma shell_pt (a : ℕ) {Q R : ℝ} (hQ : 0 < Q) (hR : 0 ≤ R) (C : ℕ → Prop) (n : ℕ) (τ D : ℕ → ℝ)
    (hτ : ∀ i ≤ n, C i → Q ≤ 1 + τ i) (hD : ∀ i ≤ n, C i → |R / Q - 1| ≤ D i)
    (hD0 : ∀ i ≤ n, 0 ≤ D i) (hτ0 : ∀ i, 0 ≤ τ i) :
    (if C n then Q * (R / Q) ^ (a + 2) else 0) ≤
      ((a : ℝ) + 1) * (-Q) + (((a : ℝ) + 2) * (R + (if C n then 0 else Q)) +
        ((a : ℝ) + 2) * (a + 1) / 2 * ((1 + D 0) ^ a * (if C 0 then (R - Q) ^ 2 / Q else 0) +
          ∑ i ∈ range n, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a *
            (if C i then 0 else 1))) := by
  have t0 : 0 ≤ (1 + D 0) ^ a * (if C 0 then (R - Q) ^ 2 / Q else 0) := by
    have := hD0 0 (Nat.zero_le _)
    refine mul_nonneg (by positivity) ?_
    split <;> positivity
  have ti : ∀ i ∈ range n, 0 ≤ (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a *
      (if C i then (0 : ℝ) else 1) := fun i hi => by
    have := hD0 (i + 1) (mem_range.1 hi)
    have := hτ0 (i + 1)
    refine mul_nonneg (by positivity) ?_
    split <;> norm_num
  have ts := sum_nonneg ti
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hc : (0 : ℝ) ≤ ((a : ℝ) + 2) * (a + 1) / 2 := by positivity
  by_cases hn : C n
  · simp only [hn, if_true, add_zero]
    have hex : ∃ i, C i := ⟨n, hn⟩
    have hi0 : Nat.find hex ≤ n := Nat.find_min' hex hn
    have hd := hD _ hi0 (Nat.find_spec hex)
    have h1 : -1 ≤ R / Q - 1 := by have := div_nonneg hR hQ.le; linarith
    have tay := pow_taylor a h1 hd
    rw [add_sub_cancel] at tay
    have tq := mul_le_mul_of_nonneg_left tay hQ.le
    have e1 : Q * (R / Q - 1) = R - Q := by field_simp
    have key : Q * ((R / Q - 1) ^ 2 * (1 + D (Nat.find hex)) ^ a) ≤
        (1 + D 0) ^ a * (if C 0 then (R - Q) ^ 2 / Q else 0) +
          ∑ i ∈ range n, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a *
            (if C i then 0 else 1) := by
      rcases h : Nat.find hex with _ | i
      · have c0 : C 0 := h ▸ Nat.find_spec hex
        have e2 : Q * ((R / Q - 1) ^ 2 * (1 + D 0) ^ a) = (1 + D 0) ^ a * ((R - Q) ^ 2 / Q) := by
          field_simp
        rw [e2, if_pos c0]; linarith
      · have ci : ¬ C i := Nat.find_min hex (by omega)
        have ci1 : C (i + 1) := h ▸ Nat.find_spec hex
        have hin : i < n := by omega
        have s1 := single_le_sum ti (mem_range.2 hin)
        simp only [ci, if_false, mul_one] at s1
        have d1 := hD (i + 1) hin ci1
        have d2 : (R / Q - 1) ^ 2 ≤ D (i + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d1 2
        have d3 := hτ (i + 1) hin ci1
        have d4 : 0 ≤ (1 + D (i + 1)) ^ a := by have := hD0 (i + 1) hin; positivity
        have d5 : Q * ((R / Q - 1) ^ 2 * (1 + D (i + 1)) ^ a) ≤
            (1 + τ (i + 1)) * (D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a) :=
          mul_le_mul d3 (mul_le_mul_of_nonneg_right d2 d4) (mul_nonneg (sq_nonneg _) d4)
            (by linarith)
        rw [← mul_assoc] at d5
        rw [← mul_assoc]
        linarith
    have k2 := mul_le_mul_of_nonneg_left key hc
    have e3 : Q * (1 + ((a : ℝ) + 2) * (R / Q - 1) + ((a : ℝ) + 2) * (a + 1) / 2 * (R / Q - 1) ^ 2 *
        (1 + D (Nat.find hex)) ^ a) = Q + ((a : ℝ) + 2) * (Q * (R / Q - 1)) +
        ((a : ℝ) + 2) * (a + 1) / 2 * (Q * ((R / Q - 1) ^ 2 * (1 + D (Nat.find hex)) ^ a)) := by ring
    rw [e3, e1] at tq
    linarith
  · simp only [hn, if_false]
    have := mul_nonneg hc (add_nonneg t0 ts)
    nlinarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J} {A : Acts Y V}

structure Calc (A : Acts Y V) : Prop where
  add : ∀ σ f f', SupG A σ f → SupG A σ f' → SupG A σ fun s => f s + f' s
  smul : ∀ σ f (c : ℝ), 0 ≤ c → SupG A σ f → SupG A σ fun s => c * f s
  free : ∀ σ f, 0 < σ → SupG A σ f → (∀ s, 0 ≤ f s) → Sup A fun s => σ ^ nfree s.1 * f s
  used : ∀ σ f, 0 ≤ σ → Sup A f → SupG A σ fun s => σ ^ nused s.1 * f s
  pconst : ∀ c : ℝ, 0 ≤ c → Pot A (fun _ => c) c
  padd : ∀ f f' c c', Pot A f c → Pot A f' c' → Pot A (fun s => f s + f' s) (c + c')
  psmul : ∀ f c (k : ℝ), 0 ≤ k → Pot A f c → Pot A (fun s => k * f s) (k * c)
  pmono : ∀ f f' c c', (∀ s, f s ≤ f' s) → c' ≤ c → Pot A f' c' → Pot A f c
  psum : ∀ {P : Type} (T : Finset P) (f : P → St ι J V → ℝ) (c : P → ℝ), (∀ π ∈ T, Pot A (f π) (c π)) →
    Pot A (fun s => ∑ π ∈ T, f π s) (∑ π ∈ T, c π)
  ninit : nfree (init ι J V).1 = Fintype.card J
  uinit : nused (init ι J V).1 = 0
  total : ∀ d : Dst J V, nfree d + nused d = Fintype.card J

lemma calc_of (hP : SpecPot ι J V) (h0 : ∀ j b, 0 ≤ A.g j b) (h1 : ∀ j b, A.g j b ≤ 1) : Calc A := by
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a10, a11, a12⟩ := hP Y A h0 h1
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

lemma Calc.pot_of (K : Calc A) {σ c : ℝ} {f : St ι J V → ℝ} (hσ : 1 ≤ σ) (hf : SupG A σ f)
    (h0 : ∀ s, 0 ≤ f s) (hc : σ ^ Fintype.card J * f (init ι J V) ≤ c) : Pot A f c :=
  ⟨fun s => σ ^ nfree s.1 * f s, K.free σ f (by linarith) hf h0,
    fun s => mul_nonneg (by positivity) (h0 s),
    fun s => le_mul_of_one_le_left (h0 s) (one_le_pow₀ hσ), by simpa only [K.ninit] using hc⟩

lemma Calc.sq_add (K : Calc A) {f g : St ι J V → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : Pot A (fun s => f s ^ 2) (a ^ 2)) (hg : Pot A (fun s => g s ^ 2) (b ^ 2)) :
    Pot A (fun s => (f s + g s) ^ 2) ((a + b) ^ 2) := by
  refine K.pmono _ _ _ _ (fun s => add_sq_le ha hb) (le_of_eq ?_)
    (K.padd _ _ _ _ (K.psmul _ _ ((a + b) / a) (by positivity) hf)
      (K.psmul _ _ ((a + b) / b) (by positivity) hg))
  field_simp

lemma Calc.sq_sum (K : Calc A) {f0 : St ι J V → ℝ} {a0 : ℝ} (h0 : 0 < a0)
    (hf0 : Pot A (fun s => f0 s ^ 2) (a0 ^ 2)) (T : Finset ℕ) (f : ℕ → St ι J V → ℝ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ T, 0 < a k) (hf : ∀ k ∈ T, Pot A (fun s => f k s ^ 2) (a k ^ 2)) :
    Pot A (fun s => (f0 s + ∑ k ∈ T, f k s) ^ 2) ((a0 + ∑ k ∈ T, a k) ^ 2) := by
  induction T using Finset.induction_on with
  | empty => simpa using hf0
  | insert k T hk ih =>
    have i1 := ih (fun k' h => ha k' (mem_insert_of_mem h)) fun k' h => hf k' (mem_insert_of_mem h)
    have hs : 0 ≤ ∑ k ∈ T, a k := sum_nonneg fun k' h => (ha k' (mem_insert_of_mem h)).le
    have i2 := K.sq_add (by linarith) (ha k (mem_insert_self _ _)) i1 (hf k (mem_insert_self _ _))
    simp only [sum_insert hk]
    exact K.pmono _ _ _ _ (fun s => le_of_eq (by ring)) (le_of_eq (by ring)) i2

lemma supG_mono {σ σ' : ℝ} {f : St ι J V → ℝ} (h : SupG A σ f) (h0 : ∀ s, 0 ≤ f s) (hσ : σ ≤ σ') :
    SupG A σ' f :=
  ⟨h.meas, h.int, fun s j a hs => (h.le s j a hs).trans (mul_le_mul_of_nonneg_right hσ (h0 s))⟩

end Moulin.Proof.Renyi.Ad.Asm
