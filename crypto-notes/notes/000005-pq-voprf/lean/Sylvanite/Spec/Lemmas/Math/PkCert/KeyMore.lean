import Sylvanite.Spec.Math.PkCert.Key
/-!
Key-certificate constraints `Rel` and norm and embedding bounds `K1star`; under `Fits`, a witness passing KeyGen's
test meets `K1star`, and `Rel` if it encrypts the key.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset Matrix

variable {P : Params}

namespace KeyCert
variable (C : KeyCert)

/-- Constraints 2-6 of SPEC.md 8.2. -/
structure Rel {ψ : ZMod P.q} (hψ : IsPrimitiveRoot ψ (2 * P.N)) (K : P.FullKey) (w : WitQ P) :
    Prop where
  sub : ∀ b (j : Fin P.N), ¬ P.s ∣ j → coeff (w.kt b) j = 0
  encU : ∀ i j, ∀ c < P.N, ∑ a, hat hψ C.logN c (K.A a i) * hat hψ C.logN c (w.Pr a j)
    + hat hψ C.logN c (w.Pu i j) = hat hψ C.logN c (K.U i j)
  encV : ∀ i j, ∀ c < P.N, ∑ a, hat hψ C.logN c (K.B a i) * hat hψ C.logN c (w.Pr a j)
    + hat hψ C.logN c (w.Pv i j)
    + (if j.2 = i then hat hψ C.logN c P.tinv * hat hψ C.logN c (w.kt j.1) else 0)
    = hat hψ C.logN c (K.V i j)
  g₀ : C.g₀.Rel hψ C.logN (P.N / 2) C.κ C.T (grp₀ w.Pr w.Pu)
  g₁ : C.g₁.Rel hψ C.logN (P.N / 2) C.κ C.T (grp₁ w.Pv)
  g₂ : C.g₂.Rel hψ C.logN (P.N / 2) C.κ C.T w.kt

/-- (K1*) of the paper, and the bound on `t k~`. -/
structure K1star (w : P.PkWit) : Prop where
  normP : nsqV (grp₀ w.Pr w.Pu) ≤ C.g₀.F2
  normV : nsqV (grp₁ w.Pv) ≤ C.g₁.F2
  normK : nsqV w.kt ≤ C.g₂.F2
  embP : ∀ ω hω, ‖emb ω hω P.tz‖ ^ 2 *
    (∑ i, ∑ c, ‖emb ω hω (w.Pr i c)‖ ^ 2 + ∑ i, ∑ c, ‖emb ω hω (w.Pu i c)‖ ^ 2) ≤ C.σ₁sq
  embV : ∀ ω hω, ‖emb ω hω P.tz‖ ^ 2 * √(∑ i, ∑ c, ‖emb ω hω (w.Pv i c)‖ ^ 2) ≤ C.σv
  embK : ∀ ω hω, ‖emb ω hω P.tz‖ * √(∑ b, ‖emb ω hω (P.incl (w.kt b))‖ ^ 2) ≤ C.σk

variable {C}

theorem k1star_of_le (hC : C.Fits P) {w : P.PkWit}
    (h₀ : C.g₀.Le (P.N / 2) C.κ C.T (grp₀ w.Pr w.Pu)) (h₁ : C.g₁.Le (P.N / 2) C.κ C.T (grp₁ w.Pv))
    (h₂ : nsqV w.kt ≤ C.g₂.F2) : C.K1star w := by
  obtain ⟨tl, hl, ht, hcos, htt, hok⟩ := hC
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hN⟩, hN5⟩, hd5⟩, hd2⟩, ok₀⟩, ok₁⟩, -⟩, hσv⟩, hσk⟩, hk⟩ := hok
  have hT := cosTable_of_cosOk hN5 hcos
  have hκ : (0 : ℝ) < 2 ^ C.κ := by positivity
  -- every embedding is, up to conjugation, one of the first `N / 2`
  have red : ∀ ω (hω : ω ^ P.N = -1), ∃ k < P.N / 2,
      2 ^ 20 * ‖emb ω hω P.tz‖ ^ 2 ≤ C.tt (k % P.d) ∧
      2 ^ C.κ * frobSq (grp₀ w.Pr w.Pu) ω hω ≤ C.g₀.up (P.N / 2) C.κ k ∧
      2 ^ C.κ * frobSq (grp₁ w.Pv) ω hω ≤ C.g₁.up (P.N / 2) C.κ k := fun ω hω => by
    obtain ⟨k, hk, e, -⟩ := frobSq_le_of_half hN (grp₁ w.Pv) hω
    have a := norm_emb_le_of_ttOk hd5 hl htt P.t ht (Nat.mod_lt k (NeZero.pos P.d))
    rw [← norm_tz] at a
    have b := h₀.frobSq_le hN hT ok₀ k hk
    have c := h₁.frobSq_le hN hT ok₁ k hk
    rcases e with rfl | rfl
    · exact ⟨k, hk, a, b, c⟩
    · refine ⟨k, hk, ?_, ?_, ?_⟩
      · rwa [emb_conj_root (root_pow k), Complex.norm_conj]
      · rwa [frobSq_conj _ (root_pow k)]
      · rwa [frobSq_conj _ (root_pow k)]
  refine ⟨h₀.1, h₁.1, h₂, fun ω hω => ?_, fun ω hω => ?_, fun ω hω => ?_⟩
  · obtain ⟨k, hk', a, b, -⟩ := red ω hω
    have c : (C.tt (k % P.d) : ℝ) * C.g₀.up (P.N / 2) C.κ k ≤ 2 ^ 20 * 2 ^ C.κ * C.σ₁sq := by
      rw [← pow_add]; exact_mod_cast (hk k hk').1.1
    have e : ∑ i, ∑ c, ‖emb ω hω (w.Pr i c)‖ ^ 2 + ∑ i, ∑ c, ‖emb ω hω (w.Pu i c)‖ ^ 2
        = frobSq (grp₀ w.Pr w.Pu) ω hω := by
      simp [frobSq, grp₀, Fintype.sum_prod_type]
    have := mul_le_mul a b (mul_nonneg hκ.le (frobSq_nonneg _ _ _)) (le_trans (by positivity) a)
    rw [e]
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 ^ 20 * 2 ^ C.κ)
  · obtain ⟨k, hk', a, -, b⟩ := red ω hω
    have c : (C.tt (k % P.d) : ℝ) ^ 2 * C.g₁.up (P.N / 2) C.κ k
        ≤ 2 ^ 40 * 2 ^ C.κ * (C.σv : ℝ) ^ 2 := by
      rw [← pow_add]; exact_mod_cast (hk k hk').1.2
    have e : ∑ i, ∑ c, ‖emb ω hω (w.Pv i c)‖ ^ 2 = frobSq (grp₁ w.Pv) ω hω := by
      simp [frobSq, grp₁, Fintype.sum_prod_type]
    have := mul_le_mul (pow_le_pow_left₀ (by positivity) a 2) b
      (mul_nonneg hκ.le (frobSq_nonneg _ _ _)) (sq_nonneg _)
    rw [e]
    refine le_of_sq_le ?_ (by exact_mod_cast hσv)
    rw [mul_pow, Real.sq_sqrt (frobSq_nonneg _ _ _)]
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 ^ 40 * 2 ^ C.κ)
  · obtain ⟨k, hk', a, -, -⟩ := red ω hω
    have c : (C.tt (k % P.d) : ℝ) * ((P.d / 2 : ℕ) * C.g₂.F2) ≤ 2 ^ 20 * (C.σk : ℝ) ^ 2 := by
      have := (hk k hk').2
      generalize P.d / 2 = u at this ⊢
      exact_mod_cast this
    have hω' : (ω ^ P.s) ^ P.d = -1 := by rw [← pow_mul, ← P.hN, hω]
    have e : ∑ b, ‖emb ω hω (P.incl (w.kt b))‖ ^ 2 = frobSq w.kt _ hω' := by
      simp only [frobSq, Params.incl, Privacy.emb_incl]
    have b : frobSq w.kt _ hω' ≤ (P.d / 2 : ℕ) * (C.g₂.F2 : ℝ) :=
      (frobSq_le_half (by omega) _ hω').trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) (Nat.cast_nonneg _))
    have := mul_le_mul a b (frobSq_nonneg _ _ _) (le_trans (by positivity) a)
    rw [e]
    refine le_of_sq_le ?_ (by exact_mod_cast hσk)
    rw [mul_pow, Real.sq_sqrt (frobSq_nonneg _ _ _)]
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 ^ 20)

/-- Keys that pass KeyGen's test satisfy (K1*). -/
theorem Test.k1star (hC : C.Fits P) {w : P.PkWit} (H : C.Test w) : C.K1star w :=
  k1star_of_le hC H.1.le H.2.1.le (nsqV_incl w.kt ▸ H.2.2.le.1)

/-- **Completeness.** A witness that encrypts the key and passes KeyGen's test satisfies the constraints. -/
theorem Test.rel (hC : C.Fits P) {ψ : ZMod P.q} (hψ : IsPrimitiveRoot ψ (2 * P.N))
    {K : P.FullKey} {w : P.PkWit} (hE : w.Encrypts K) (H : C.Test w) :
    C.Rel hψ K (WitQ.ofWit w) := by
  obtain ⟨tl, hl, ht, hcos, htt, hok⟩ := hC
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hN⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  refine ⟨fun b j hj => ?_, fun i j c _ => ?_, fun i j c _ => ?_, ?_, H.2.1.rel hψ hn hN,
    H.2.2.rel hψ hn hN⟩
  · rw [WitQ.ofWit, coeff_map, Params.incl, coeff_incl P.hN (s_pos P) _ j hj, map_zero]
  · rw [hE.1]; simp [WitQ.ofWit, mul_apply]
  · rw [hE.2]
    simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, Params.PkWit.diag, of_apply,
      mul_apply, transpose_apply, map_add, map_sum, map_mul, smul_eq_mul, eq_comm (a := i),
      WitQ.ofWit]
    split_ifs <;> simp
  · convert H.1.rel hψ hn hN using 1
    funext a; cases a <;> rfl

end KeyCert
end Sylvanite.Math.PkCert
