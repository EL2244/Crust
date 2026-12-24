import Rime.Proof.Lemmas.Gaussian.RsdEnDefs
import Rime.Proof.Lemmas.Hybrids.CE

open Finset

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 10000

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)

def U (m : Fin 256) (x : Fin 256 → ℤ) : Fin 256 → ℤ := fun k => eps m k * x (m + k)

lemma eps_sq (m k : Fin 256) : eps m k * eps m k = 1 := by unfold eps; split_ifs <;> norm_num

lemma acZ_eq (c : Fin 256 → ℤ) (m : Fin 256) : acZ c m = ∑ k, U m c k * c k := by
  unfold acZ U; exact Finset.sum_congr rfl fun k _ => by ring

lemma sumsq_U (m : Fin 256) (x : Fin 256 → ℤ) : ∑ k, U m x k ^ 2 = ∑ k, x k ^ 2 := by
  have : ∀ k, U m x k ^ 2 = x (m + k) ^ 2 := fun k => by
    unfold U; rw [mul_pow, sq (eps m k), eps_sq, one_mul]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ fun _ => rfl

lemma eps_cocycle (m m' k : Fin 256) : eps m k * eps m' (m + k) = eps m m' * eps (m + m') k := by
  unfold eps
  have hv : ∀ a b : Fin 256, (a + b).val = (a.val + b.val) % 256 := fun a b => Fin.val_add a b
  rw [hv m k, hv m m']
  have := m.isLt; have := m'.isLt; have := k.isLt
  split_ifs <;> first | rfl | (exfalso; omega)

lemma eps_symm (m m' : Fin 256) : eps m m' = eps m' m := by unfold eps; rw [Nat.add_comm]

lemma U_U (m m' : Fin 256) (x : Fin 256 → ℤ) : U m' (U m x) = fun k => eps m m' * U (m + m') x k := by
  funext k
  unfold U
  have e : m + (m' + k) = m + m' + k := by abel
  rw [e]
  have h := eps_cocycle m' m k
  rw [eps_symm m' m, add_comm m' m] at h
  calc eps m' k * (eps m (m' + k) * x (m + m' + k)) = (eps m' k * eps m (m' + k)) * x (m + m' + k) := by ring
    _ = (eps m m' * eps (m + m') k) * x (m + m' + k) := by rw [h]
    _ = _ := by ring

lemma acZ_neg (c : Fin 256 → ℤ) {m : Fin 256} (hm : m ≠ 0) : acZ c (-m) = -acZ c m := by
  unfold acZ
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.addLeft (-m)) _ _ fun k => ?_
  simp only [Equiv.coe_addLeft]
  have e : m + (-m + k) = k := by abel
  rw [e]
  have hs : eps (-m) k = -eps m (-m + k) := by
    unfold eps
    have hm' : m.val ≠ 0 := fun h => hm (Fin.ext h)
    rw [Fin.val_add, Fin.val_neg' m]
    have := m.isLt; have := k.isLt
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [hs]; ring

lemma acZ_128 (c : Fin 256 → ℤ) : acZ c 128 = 0 := by
  have h := acZ_neg c (m := 128) (by decide)
  rw [show (-(128 : Fin 256)) = 128 from by decide] at h
  linarith

lemma sumsq_ball {τ : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball τ) : ∑ k, c k ^ 2 = τ := by
  rw [mem_ball] at hc
  have : ∀ k, c k ^ 2 = if c k ≠ 0 then 1 else 0 := by
    intro k; rcases hc.1 k with h | h | h <;> simp [h]
  simp only [this, Finset.sum_boole]
  exact_mod_cast hc.2

lemma abs_inner_le {x y : Fin 256 → ℤ} {τ : ℤ} (hx : ∑ k, x k ^ 2 = τ) (hy : ∑ k, y k ^ 2 = τ) :
    |∑ k, y k * x k| ≤ τ := by
  have h1 : 0 ≤ ∑ k, (y k - x k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k, (y k + x k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : ∑ k, (y k - x k) ^ 2 = ∑ k, y k ^ 2 + ∑ k, x k ^ 2 - 2 * ∑ k, y k * x k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ k, (y k + x k) ^ 2 = ∑ k, y k ^ 2 + ∑ k, x k ^ 2 + 2 * ∑ k, y k * x k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [abs_le]; constructor <;> linarith

lemma eq_of_inner {x y : Fin 256 → ℤ} {τ s : ℤ} (hs : s * s = 1) (hx : ∑ k, x k ^ 2 = τ)
    (hy : ∑ k, y k ^ 2 = τ) (h : ∑ k, y k * x k = s * τ) : y = fun k => s * x k := by
  have e : ∑ k, (y k - s * x k) ^ 2 = 0 := by
    have : ∀ k, (y k - s * x k) ^ 2 = y k ^ 2 + (s * s) * x k ^ 2 - 2 * s * (y k * x k) := fun k => by ring
    simp only [this, hs, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, h]
    linear_combination (-2 * τ) * hs
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i - s * x i))).1 e k (mem_univ k)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

lemma U_nsmul {m : Fin 256} {x : Fin 256 → ℤ} {s : ℤ} (hs : s * s = 1) (h : U m x = fun k => s * x k) :
    ∀ n : ℕ, ∃ s' : ℤ, s' * s' = 1 ∧ U (n • m) x = fun k => s' * x k := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    funext k; simp [U, eps]
  | succ n ih =>
    obtain ⟨s', hs', h'⟩ := ih
    refine ⟨eps (n • m) m * s * s', ?_, ?_⟩
    · have := eps_sq (n • m) m
      calc eps (n • m) m * s * s' * (eps (n • m) m * s * s') = (eps (n • m) m * eps (n • m) m) * (s * s) * (s' * s') := by ring
        _ = 1 := by rw [this, hs, hs']; norm_num
    · have hU := U_U (n • m) m x
      rw [h'] at hU
      have lin : U m (fun k => s' * x k) = fun k => s' * U m x k := by funext k; unfold U; ring
      rw [lin, h] at hU
      rw [succ_nsmul]
      funext k
      have hk := congrFun hU k
      simp only at hk
      have e2 := eps_sq (n • m) m
      have : U (n • m + m) x k = eps (n • m) m * (s' * (s * x k)) := by
        rw [hk, ← mul_assoc, e2, one_mul]
      rw [this]; ring

lemma exists_nsmul_128 : ∀ m : Fin 256, m ≠ 0 → ∃ n : Fin 256, n * m = 128 := Hybrids.C.exists_mul_eq_128

lemma nsmul_eq_mul' (n : Fin 256) (m : Fin 256) : n.val • m = n * m := by
  apply Fin.ext
  have hval : ∀ t : ℕ, (t • m).val = (t * m.val) % 256 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul]
  rw [hval, Fin.val_mul]

theorem acBound : AcBound := by
  intro τ hτ c hc m hm
  have hx := sumsq_ball hc
  have hy : ∑ k, U m c k ^ 2 = τ := by rw [sumsq_U]; exact hx
  have hle := abs_inner_le hx hy
  rw [← acZ_eq] at hle
  suffices hne : |acZ c m| ≠ τ by omega
  intro heq
  obtain ⟨s, hs, hst⟩ : ∃ s : ℤ, s * s = 1 ∧ acZ c m = s * τ := by
    rcases abs_eq (by positivity : (0 : ℤ) ≤ τ) |>.1 heq with h | h
    · exact ⟨1, by norm_num, by rw [h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  have hU : U m c = fun k => s * c k := eq_of_inner hs hx hy (by rw [← acZ_eq]; exact hst)
  obtain ⟨n, hn⟩ := exists_nsmul_128 m hm
  obtain ⟨s', hs', h'⟩ := U_nsmul hs hU n.val
  rw [nsmul_eq_mul', hn] at h'
  have h0 := acZ_128 c
  rw [acZ_eq, h'] at h0
  have : ∑ k, s' * c k * c k = s' * τ := by
    rw [← hx, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this] at h0
  have : (s' : ℤ) ≠ 0 := by intro h; rw [h] at hs'; norm_num at hs'
  have : (τ : ℤ) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h this
    · exact h
  omega

end Rime.Lemmas.Energy
