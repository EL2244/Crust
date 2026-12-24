import Sylvanite.Proof.Math.Live.KeyRing
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Nizk.Prob
/-! The chance that each test of a KeyGen attempt fails. -/
set_option linter.unusedSectionVars false
open ENNReal Matrix Finset
namespace Sylvanite.Live
open Privacy Sylvanite.Neg Math.PkCert Params
variable {α ι : Type} [Fintype ι] {N : ℕ} [NeZero N]

/-- A spectral group passes if its norm and all its embeddings are small enough. -/
theorem test_of_frob {G : Grp} {h q κ : ℕ} {T : ℕ → ℤ} {B2 : ℤ} (hN : N = 2 * h)
    (hT : CosTable N κ T) (hok : G.ok h q κ B2 = true) (hfb : G.F2 < 2 ^ G.fb)
    (hnb : G.spectral → ∀ k < h, G.bd k + G.e < 2 ^ G.nb) {E : ι → Neg ℤ N} (hF : nsqV E ≤ G.F2)
    (hE : G.spectral → ∀ k < h, 2 ^ κ * frobSq E _ (Math.PkCert.root_pow k) ≤ G.bd k - G.e) :
    G.Test h κ T E := by
  have h0 := Math.PkCert.nsqV_nonneg E
  refine ⟨by rw [cf_gram_zero]; omega, fun hs k hk => ?_⟩
  simp only [Grp.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hok.2.resolve_left (by simp [hs])
  have hκ : (0 : ℝ) < 2 ^ κ := by positivity
  have a' : (0 : ℝ) ≤ G.e := by exact_mod_cast a
  have hM : ∀ k, frobSq E _ (Math.PkCert.root_pow (N := N) k) ≤ G.M := fun k => by
    obtain ⟨j, hj, -, e'⟩ := frobSq_le_of_half hN E (Math.PkCert.root_pow (N := N) k)
    have h1 := hE hs j hj
    have h2 : (G.bd j : ℝ) + G.e ≤ 2 ^ κ * G.M := by exact_mod_cast (e j hj).1
    rw [e']
    exact le_of_mul_le_mul_left (by linarith) hκ
  have h1 := tabSum_err hN E hT hM (F2 := G.F2) (by exact_mod_cast hF) k
  have b' : ((h : ℝ) - 1) * G.M * G.F2 ≤ 8 * (G.e : ℝ) ^ 2 := by exact_mod_cast b
  have h3 := abs_le_of_sq_le_sq' (by linarith :
    (((tabSum N h κ T (cf (gram E)) k : ℤ) : ℝ) - 2 ^ κ * frobSq E _ (Math.PkCert.root_pow k)) ^ 2
      ≤ (G.e : ℝ) ^ 2) a'
  have h4 := hE hs k hk
  have h5 := mul_nonneg hκ.le (frobSq_nonneg E _ (Math.PkCert.root_pow (N := N) k))
  have h6 := hnb hs k hk
  have l1 : tabSum N h κ T (cf (gram E)) k ≤ G.bd k := by
    have : ((tabSum N h κ T (cf (gram E)) k : ℤ) : ℝ) ≤ G.bd k := by linarith [h3.2]
    exact_mod_cast this
  have l2 : -G.e ≤ tabSum N h κ T (cf (gram E)) k := by
    have : -(G.e : ℝ) ≤ ((tabSum N h κ T (cf (gram E)) k : ℤ) : ℝ) := by linarith [h3.1]
    exact_mod_cast this
  omega

/-- Bound on the chance that `n` CBD(2) values have squared norm above `F`. -/
noncomputable def normTail (n : ℕ) (F : ℤ) (y : ℝ) : ℝ :=
  ((3 + 4 * y + y ^ 4) / 8) ^ n / y ^ (F.toNat + 1)

/-- The bound of `QuadTailV` at variance 1. -/
noncomputable def quadBound (s F V C u T : ℝ) : ℝ :=
  Real.exp (u / (2 * s) * (F + C / (1 - u) - T) + (u / (2 * s)) ^ 2 * V / (1 - u))

theorem Cbd.normTail {p : PMF α} {x : α → ι → Neg ℤ N} (hx : Cbd p x) {y : ℝ} (hy : 1 ≤ y)
    {F : ℤ} (hF : 0 ≤ F) : Pr p (fun a => F < nsqV (x a)) ≤
      ENNReal.ofReal (normTail (Fintype.card ι * N) F y) := by
  have := hx.norm_tail hy F.toNat
  rwa [Int.toNat_of_nonneg hF] at this

/-- A group of CBD(2) elements fails its test. -/
theorem group_tail {G : Grp} {h q κ : ℕ} {T : ℕ → ℤ} {B2 : ℤ} (hN : N = 2 * h)
    (hT : CosTable N κ T) (hok : G.ok h q κ B2 = true) (hF : 0 ≤ G.F2) (hfb : G.F2 < 2 ^ G.fb)
    (hnb : G.spectral → ∀ k < h, G.bd k + G.e < 2 ^ G.nb) {p : PMF α} {x : α → ι → Neg ℤ N}
    (hx : Cbd p x) {y : ℝ} (hy : 1 ≤ y) {u : ℕ → ℚ} (hu : ∀ k < h, 0 ≤ u k ∧ u k < 1) :
    Pr p (fun a => ¬ G.Test h κ T (x a)) ≤ ENNReal.ofReal (normTail (Fintype.card ι * N) G.F2 y) +
      if G.spectral then ∑ k ∈ range h, ENNReal.ofReal
        (gammaUp (Fintype.card ι) (u k) (u k * ((G.bd k - G.e) / 2 ^ κ) / N)) else 0 := by
  refine (Nizk.Pr_mono' p (F := fun a => G.F2 < nsqV (x a) ∨ (G.spectral ∧ ∃ k ∈ range h,
    ((G.bd k - G.e) / 2 ^ κ : ℝ) < frobSq (x a) _ (Math.PkCert.root_pow k))) fun a ha => ?_).trans
    ((Pr_or _ _ _).trans (add_le_add (hx.normTail hy hF) ?_))
  · by_contra hc
    simp only [not_or, not_and, not_exists, not_lt, mem_range] at hc
    refine ha (test_of_frob hN hT hok hfb hnb hc.1 fun hs k hk => ?_)
    have := hc.2 hs k hk
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  · split_ifs with hs
    · simp only [hs, true_and]
      exact (Nizk.Pr_exists_mem_le _ _ _).trans (sum_le_sum fun k hk =>
        have hu := hu k (mem_range.1 hk)
        le_gammaUp hu.1 hu.2 (Pr_le_one _ _) (emb_tail ⟨h, by omega⟩ hx _ (u := u k) _
          (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)) (le_of_eq (by push_cast; rfl)))
    · simp [hs, Pr_false]

theorem scalar_mulVec' [DecidableEq ι] (t : Neg ℤ N) (a : ι → Neg ℤ N) :
    scalar ι t *ᵥ a = t • a := by
  funext i; simp [mulVec_diagonal]

theorem sum_nsq_scalar [DecidableEq ι] (t : Neg ℤ N) :
    ∑ i, ∑ j, (nsq (scalar ι t i j) : ℝ) = Fintype.card ι * nsq t := by
  simp [diagonal_apply, apply_ite nsq]

/-- Bounds on `t`: operator norm squared, squared norm, and sum of fourth powers. -/
structure TBound (t : Neg ℤ N) (τ t2 t4 : ℝ) : Prop where
  op : ∀ w hw, ‖emb w hw t‖ ^ 2 ≤ τ
  l2 : (nsq t : ℝ) ≤ t2
  l4 : ∑ k ∈ range N, ‖emb _ (Math.PkCert.root_pow k) t‖ ^ 4 ≤ t4

/-- `‖t x‖²` is large. -/
theorem smul_tail {p : PMF α} {x : α → ι → Neg ℤ N} (hx : Cbd p x) {t : Neg ℤ N}
    {τ t2 t4 u : ℝ} (ht : TBound t τ t2 t4) (X : ℝ) (hτ : 0 < τ) (h0 : 0 ≤ u) (h1 : u < 1) :
    Pr p (fun a => X < nsqV (t • x a)) ≤ ENNReal.ofReal
      (quadBound τ (N * (Fintype.card ι * t2)) (Fintype.card ι * t4) 0 u X) := by
  classical
  have := ring_tail hx (scalar ι t) 0 (C := 0) (F := N * (Fintype.card ι * t2))
    (V := Fintype.card ι * t4) X hτ h0 h1
    (fun a => by rw [scalar_mulVec']; exact nsqV_smul_le ht.op a)
    (by rw [sum_nsq_scalar]; gcongr; exact ht.l2)
    (by rw [realMat_scalar_gram]; gcongr; exact ht.l4) (by simp [nsqV])
  simpa only [scalar_mulVec', add_zero, quadBound] using this

theorem nsqV_add_le (a b : ι → Neg ℤ N) : nsqV (a + b) ≤ 2 * (nsqV a + nsqV b) := by
  simp only [nsqV, nsq, Pi.add_apply, map_add, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (coeff (a i) j - coeff (b i) j)]

variable {P : Params}

/-- Row `i` of (K2) fails, for a fixed witness and random `(S, E)`. -/
theorem k2_tail {C : KeyCert} {w : P.PkWit} (hw : C.K1star w)
    {τ t2 t4 X a b u : ℝ} (ht : TBound P.tz τ t2 t4) (hX : (nsqV (P.tz • grp₀ w.Pr w.Pu) : ℝ) ≤ X)
    (hτ : 0 < τ) (hσ : (0 : ℝ) < C.σ₁sq) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : 2 * P.n * (P.L ^ 4 * t4) ≤ a ^ 2) (hb : C.σ₁sq * (P.N * X) ≤ b ^ 2) (h0 : 0 ≤ u)
    (h1 : u < 1) {p : PMF α} {S E : α → Fin P.n → P.Rz}
    (hx : Cbd p fun o => Sum.elim (S o) (E o)) (i : Fin P.m) :
    Pr p (fun o => (P.CL : ℤ) ^ 2 < (P.L : ℤ) ^ 2 *
        (nsqV (fun a => P.tz * E o a) + nsqV fun a => P.tz * S o a) +
        nsqV fun c => P.tz * (∑ a, E o a * w.Pr a c - ∑ a, S o a * w.Pu a c) + w.K i c)
      ≤ ENNReal.ofReal (quadBound (P.L ^ 2 * τ + C.σ₁sq) (P.N * (2 * P.n * (P.L ^ 2 * t2) + X))
        ((a + b) ^ 2) (2 * (C.g₂.F2 + τ * C.g₁.F2)) u (P.CL ^ 2)) := by
  classical
  let M₁ := scalar (Fin P.n ⊕ Fin P.n) ((P.L : P.Rz) * P.tz)
  let M₂ : Matrix P.Col (Fin P.n ⊕ Fin P.n) P.Rz := Matrix.of fun c =>
    Sum.elim (fun a => -(P.tz * w.Pu a c)) fun a => P.tz * w.Pr a c
  have tL : TBound ((P.L : P.Rz) * P.tz) (P.L ^ 2 * τ) (P.L ^ 2 * t2) (P.L ^ 4 * t4) :=
    ⟨fun ω hω => by simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_pow]
                    gcongr; exact ht.op ω hω,
      by rw [nsq_natCast_mul]; push_cast; gcongr; exact ht.l2,
      by simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_pow, ← mul_sum]
         gcongr; exact ht.l4⟩
  have op₂ (z) : (nsqV (M₂ *ᵥ z) : ℝ) ≤ C.σ₁sq * nsqV z := op_of_frob M₂ (fun ω hω => by
    refine le_trans (le_of_eq ?_) (hw.embP ω hω)
    simp only [M₂, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_neg, norm_neg,
      map_mul, norm_mul, mul_pow, sum_add_distrib, mul_add, mul_sum]
    rw [add_comm]; congr 1 <;> exact sum_comm) z
  have fr₂ : ∑ i, ∑ j, (nsq (M₂ i j) : ℝ) ≤ X := by
    refine le_trans (le_of_eq ?_) hX
    simp only [M₂, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Privacy.nsq_neg,
      sum_add_distrib, nsqV, grp₀, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type (α₁ := Fin P.n) (α₂ := P.Col)]
    push_cast
    rw [add_comm]; congr 1 <;> exact sum_comm
  have hN : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
  have := ring_tail hx (fromRows M₁ M₂) (Sum.elim 0 (w.K i)) (s := P.L ^ 2 * τ + C.σ₁sq)
    (F := P.N * (2 * P.n * (P.L ^ 2 * t2) + X)) (V := (a + b) ^ 2)
    (C := 2 * (C.g₂.F2 + τ * C.g₁.F2)) (P.CL ^ 2) (by positivity) h0 h1
    (fun z => by
      rw [fromRows_mulVec, nsqV_sum_elim, scalar_mulVec']
      push_cast
      linarith [nsqV_smul_le tL.op z, op₂ z])
    (by
      simp only [Fintype.sum_sum_type (fun i => ∑ j, (nsq (fromRows M₁ M₂ i j) : ℝ)),
        fromRows_apply_inl, fromRows_apply_inr, M₁, sum_nsq_scalar]
      rw [show (Fintype.card (Fin P.n ⊕ Fin P.n) : ℝ) = 2 * P.n by simp [two_mul]]
      gcongr
      exact tL.l2)
    (by
      rw [realMat_rows_gram]
      refine frob_add_le _ _ ha0 hb0 ?_ ?_
      · rw [realMat_scalar_gram]
        refine le_trans ?_ ha
        gcongr
        · simp [two_mul]
        · exact tL.l4
      · refine (gram_le_op _ hσ.le (realMat_op M₂ op₂)).trans (le_trans ?_ hb)
        rw [realMat_frob]; gcongr)
    (by
      have e : w.K i = w.diag i + P.tz • w.Pv i := rfl
      have h1 : nsqV (w.diag i) = nsqV w.kt := by
        rw [← KeyCert.nsqV_incl]
        simp [nsqV, PkWit.diag, Fintype.sum_prod_type, apply_ite nsq]
      have h2 : nsqV (w.Pv i) ≤ nsqV (grp₁ w.Pv) := by
        simp only [nsqV, grp₁, Fintype.sum_prod_type (f := fun p : Fin P.m × P.Col => nsq (w.Pv p.1 p.2))]
        exact single_le_sum (f := fun i => ∑ c, nsq (w.Pv i c))
          (fun _ _ => sum_nonneg fun _ _ => Privacy.nsq_nonneg _) (mem_univ i)
      have h3 := nsqV_smul_le ht.op (w.Pv i)
      have h4 : (nsqV (w.Pv i) : ℝ) ≤ C.g₁.F2 := by exact_mod_cast h2.trans hw.normV
      have h5 : (nsqV (w.diag i) : ℝ) ≤ C.g₂.F2 := by exact_mod_cast h1.trans_le hw.normK
      have h6 : (nsqV (w.K i) : ℝ) ≤ 2 * (nsqV (w.diag i) + nsqV (P.tz • w.Pv i)) := by
        exact_mod_cast e ▸ nsqV_add_le _ _
      rw [nsqV_sum_elim]
      have h7 : nsqV (0 : Fin P.n ⊕ Fin P.n → P.Rz) = 0 := by simp [nsqV]
      rw [h7, zero_add]
      nlinarith [mul_le_mul_of_nonneg_left h4 hτ.le])
  refine le_trans (Nizk.Pr_mono' _ fun o ho => ?_) this
  have e : fromRows M₁ M₂ *ᵥ Sum.elim (S o) (E o)
      + Sum.elim (0 : Fin P.n ⊕ Fin P.n → P.Rz) (w.K i) = Sum.elim
      (Sum.elim (fun a => (P.L : P.Rz) * (P.tz * S o a)) fun a => (P.L : P.Rz) * (P.tz * E o a))
      fun c => P.tz * (∑ a, E o a * w.Pr a c - ∑ a, S o a * w.Pu a c) + w.K i c := by
    rw [fromRows_mulVec, scalar_mulVec']
    funext r
    rcases r with (r | r) | c
    · simp [mul_assoc]
    · simp [mul_assoc]
    · simp only [Pi.add_apply, Sum.elim_inr, M₂, mulVec, dotProduct, Fintype.sum_sum_type, of_apply,
        Sum.elim_inl, mul_sub, mul_sum, neg_mul, sum_neg_distrib]
      simp only [mul_assoc, mul_comm (S o _), mul_comm (E o _)]
      ring
  rw [e, nsqV_sum_elim, nsqV_sum_elim]
  simp only [nsqV, nsq_natCast_mul, ← mul_sum] at ho ⊢
  have : (P.CL : ℤ) ^ 2 < _ := ho.trans_eq (by rw [mul_add, add_comm ((P.L : ℤ) ^ 2 * _)])
  exact_mod_cast this

end Sylvanite.Live
