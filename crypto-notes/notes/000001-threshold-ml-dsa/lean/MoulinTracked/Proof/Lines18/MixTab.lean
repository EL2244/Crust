import MoulinTracked.Proof.Lines18.MixSer

open Finset
open scoped Nat

namespace MoulinTracked.Proof.Lines18.Mix

def dy (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / 2 ^ p.2
def at1 (l : List (ℕ × ℕ)) (i : ℕ) : ℚ := dy (l.getD i (0, 0))
def ex (l : List (ℕ × ℕ)) : List ℕ := l.map fun p => p.1 <<< p.2

def okK (i t : ℕ) : Bool := (i + t) % 2 == 0 && Nat.ble 2 (i + t) && Nat.ble (2 * t + i) 52

structure Tab where
  Lm : ℕ
  psi : List (ℕ × ℕ)
  e : List (List (List (ℕ × ℕ)))
  d : List (ℕ × ℕ)
  v : List (List (ℕ × ℕ))

namespace Tab
variable (T : Tab)

def en (i t : ℕ) : List ℕ := ex ((T.e.getD i []).getD t [])
def vn (L : ℕ) : List ℕ := ex (T.v.getD L [])

def step (L : ℕ) : Bool := (T.vn L).length == 53 && (List.range 5).all fun i => (List.range 27).all fun t =>
  !(okK i t && Nat.ble ((i + t) / 2) L) || go 200 (T.en i t) [] (T.vn (L - (i + t) / 2)) (T.vn L)

def Base : Prop := T.psi.getD 0 (0, 0) = (1, 0) ∧ (ex T.d).getD 0 0 = 0 ∧ 2 ^ 200 ≤ (T.vn 0).getD 0 0 ∧ ∀ n < 52,
  670400 * ∑ k ∈ range (n + 1), (ex T.d).getD (k + 1) 0 * (k + 1) * (T.vn 0).getD (n - k) 0 ≤
    (T.vn 0).getD (n + 1) 0 * (n + 1) * 2 ^ 200

instance : Decidable T.Base := by unfold Base; infer_instance

noncomputable def eR (x : ℕ × ℕ) (k : ℕ) : ℝ := if x.1 < 5 ∧ x.2 < 27 ∧ okK x.1 x.2 then (T.en x.1 x.2).getD k 0 / 2 ^ 200 else 0
noncomputable def dR (k : ℕ) : ℝ := (ex T.d).getD k 0 / 2 ^ 200
noncomputable def vR (L n : ℕ) : ℝ := (T.vn L).getD n 0 / 2 ^ 200
def vQ (L n : ℕ) : ℚ := (T.vn L).getD n 0 / 2 ^ 200

variable {T}

lemma step_real (h : ∀ L ≤ T.Lm, T.step L = true) : ∀ L ≤ T.Lm, ∀ x : ℕ × ℕ, 1 ≤ (x.1 + x.2) / 2 → (x.1 + x.2) / 2 ≤ L →
    ∀ n ≤ 52, ∑ k ∈ range (n + 1), T.eR x k * T.vR (L - (x.1 + x.2) / 2) (n - k) ≤ T.vR L n := by
  intro L hL x _ hx n hn
  have len : ∀ L' ≤ T.Lm, (T.vn L').length = 53 := fun L' hL' => by
    have := h L' hL'
    rw [step, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  unfold eR
  split_ifs with hk
  · have := h L hL
    simp only [step, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at this
    have h2 := (this.2 x.1 hk.1 x.2 hk.2.1).resolve_left (by simp [hk.2.2, hx])
    have h3 : ∑ k ∈ range (n + 1), ((T.en x.1 x.2).getD k 0 : ℝ) * (T.vn (L - (x.1 + x.2) / 2)).getD (n - k) 0 ≤
        (T.vn L).getD n 0 * 2 ^ 200 := by
      exact_mod_cast conv_le h2 (by rw [len _ (by omega)]; omega) (by rw [len _ hL]; omega)
    simp only [vR, div_mul_div_comm, ← sum_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · simp only [zero_mul, sum_const_zero, vR]; positivity

lemma base_real (h : T.Base) {M : ℕ} (hM : M ≤ 670400) :
    ∀ n ≤ 52, PowerSeries.coeff n ((1 + PowerSeries.mk T.dR) ^ M) ≤ T.vR 0 n := by
  obtain ⟨-, h0, h1, h2⟩ := h
  refine pow_le_rec (Hr := 670400) (fun k => by unfold dR; positivity) (by rw [dR, h0]; simp) (by exact_mod_cast hM)
    (by rw [vR, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h1) fun n hn => ?_
  have h3 : (670400 : ℝ) * ∑ k ∈ range (n + 1), ((ex T.d).getD (k + 1) 0 : ℝ) * (k + 1) * (T.vn 0).getD (n - k) 0 ≤
      (T.vn 0).getD (n + 1) 0 * (n + 1) * 2 ^ 200 := by exact_mod_cast h2 n hn
  have e : ∑ k ∈ range (n + 1), T.dR (k + 1) * (k + 1) * T.vR 0 (n - k) =
      (∑ k ∈ range (n + 1), ((ex T.d).getD (k + 1) 0 : ℝ) * (k + 1) * (T.vn 0).getD (n - k) 0) / (2 ^ 200 * 2 ^ 200) := by
    rw [sum_div]; exact sum_congr rfl fun k _ => by simp only [dR, vR]; ring
  rw [e, vR, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

end Tab

def ty4 (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96)

def rq (x : ℚ) : ℚ := ∑ n ∈ range 10, (((2 * ((n + 3) / 2) - 1 : ℕ) : ℚ) * (70711 / 100000)) ^ (n + 2) / (n + 2)! * x ^ n +
  4 * (2 * x) ^ 10 / (1 - 2 * x)

def Lam1Q (p J : ℕ) (r : List (ℕ × ℕ)) : Prop := ((p * J)! : ℚ) ≤ (J ! * at1 r 0) ^ p ∧ 0 < at1 r 1 ∧ 2 * at1 r 1 < 1 ∧
  670400 * (at1 r 1 ^ 2 * rq (at1 r 1)) ≤ 32 * p * at1 r 2 ∧ at1 r 2 ≤ 1 ∧
  (2 * J)! / 670400 ^ J * (at1 r 0 * ty4 (at1 r 2) ^ 32 / at1 r 1 ^ J) ≤ at1 r 3

instance (p J : ℕ) (r : List (ℕ × ℕ)) : Decidable (Lam1Q p J r) := by unfold Lam1Q; infer_instance

def BinQ (p J : ℕ) (z mu Lam : ℚ) (b : ℕ) (u x : ℚ) : Prop := 0 < u ∧ 2 * (u * (4 * b + 3 : ℕ) / 670400) < 1 ∧
  u ^ 2 * (3 + 1643 / 670400 * (4 * b + 3 : ℕ) ^ 2) / 670400 * rq (u * (4 * b + 3 : ℕ) / 670400) ≤ 32 * p * x ∧
  x ≤ 1 ∧ mu * ty4 x ^ 32 * ((J * (36788 / 100000)) ^ J / u ^ J) ≤ Lam * z ^ (4 * b)

instance (p J : ℕ) (z mu Lam : ℚ) (b : ℕ) (u x : ℚ) : Decidable (BinQ p J z mu Lam b u x) := by unfold BinQ; infer_instance

def Lam2Q (z : ℚ) (p J : ℕ) (r : List (ℕ × ℕ)) : Prop := ((p * J)! : ℚ) ≤ (J ! * at1 r 0) ^ p ∧
  ∀ b < 2 * J / 4 + 1, BinQ p J z (at1 r 0) (at1 r 1) b (at1 r (2 * b + 2)) (at1 r (2 * b + 3))

instance (z : ℚ) (p J : ℕ) (r : List (ℕ × ℕ)) : Decidable (Lam2Q z p J r) := by unfold Lam2Q; infer_instance

def PsiQ (z t E psi : ℚ) (k : ℕ) : Prop := 0 < t ∧ t ^ 2 ≤ 1 ∧ ty4 (t ^ 2) ≤ E ∧
  ∑ j ∈ range (k + 1), k.choose j * (E ^ ((k - 2 * j + (2 * j - k)) ^ 2) * if k = 2 * j then 1 else z) ≤ 2 ^ k * (psi * t ^ k)

instance (z t E psi : ℚ) (k : ℕ) : Decidable (PsiQ z t E psi k) := by unfold PsiQ; infer_instance

end MoulinTracked.Proof.Lines18.Mix
