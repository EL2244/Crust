import MoulinTracked.Proof.Game.Close
import MoulinTracked.Proof.Game.Thm

open MeasureTheory Finset

namespace MoulinTracked.Proof.Closing

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Renyi.Ad.XiG Moulin.Proof.Renyi.Ad.XiP MoulinTracked.Proof.Chaos.Ph2Hol Moulin.Proof.Outcomes

variable {Ξ ι 𝔄 : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype 𝔄] [MeasurableSpace 𝔄] (W : PSrc 𝔄 Ξ ι)

noncomputable def moment (p : ℕ) (G : 𝔄 → (ι → ℝ) → ℝ) : ℝ := ∑ A, W.u A * ∫ y, G A y ^ p ∂(γ ι)

variable {W}
omit [DecidableEq ι] [MeasurableSpace 𝔄] in
lemma split_moment {G : 𝔄 → (ι → ℝ) → ℝ} {p : ℕ} (hp : Even p) {B : ℝ} (h : moment W p G < B) :
    ∃ n : 𝔄 → ℝ, (∀ A, 0 < n A) ∧ (∀ A, ∫ y, G A y ^ p ∂(γ ι) ≤ n A) ∧ ∑ A, W.u A * n A ≤ B := by
  refine ⟨fun A => ∫ y, G A y ^ p ∂(γ ι) + (B - moment W p G), fun A => ?_, fun A => by linarith, ?_⟩
  · have : 0 ≤ ∫ y, G A y ^ p ∂(γ ι) := integral_nonneg fun y => hp.pow_nonneg _
    linarith
  · simp only [mul_add, sum_add_distrib, ← sum_mul, W.sum_u, one_mul]
    unfold moment
    linarith

omit [DecidableEq ι] [MeasurableSpace 𝔄] in
lemma split_norm {G : 𝔄 → (ι → ℝ) → ℝ} {q : ℕ} (hq : 1 ≤ q) {N : ℚ} (h : moment W (2 * q) G < (N : ℝ) ^ (2 * q)) :
    ∃ n : 𝔄 → ℝ, (∀ A, 0 < n A) ∧ (∀ A, ∫ y, G A y ^ (2 * q) ∂(γ ι) ≤ n A ^ (2 * q)) ∧
      ∑ A, W.u A * n A ^ (2 * q) ≤ (N : ℝ) ^ (2 * q) := by
  obtain ⟨n, h0, h1, h2⟩ := split_moment (even_two_mul q) h
  have e : ∀ A, (n A ^ (((2 * q : ℕ) : ℝ)⁻¹)) ^ (2 * q) = n A := fun A =>
    Real.rpow_inv_natCast_pow (h0 A).le (by omega)
  exact ⟨fun A => n A ^ (((2 * q : ℕ) : ℝ)⁻¹), fun A => Real.rpow_pos_of_pos (h0 A) _, fun A => by rw [e]; exact h1 A,
    by simp only [e]; exact h2⟩

lemma K1_sub : ∀ k ∈ K1, k ∈ T2 := by decide

namespace Data
variable {m : ℕ} {D : Data m} {K : Consts}

omit [DecidableEq ι] [MeasurableSpace 𝔄] in
lemma table_lt {G : Fin m → 𝔄 → (ι → ℝ) → ℝ}
    (h : ∀ π : Fin m, ∀ e ∈ D.tab.getD π [], moment W (2 * e.1) (G π) < (dy e.2 : ℝ) ^ (2 * e.1)) {π : Fin m} {q : ℕ}
    (h0 : 0 < D.N π q) : moment W (2 * q) (G π) < (D.N π q : ℝ) ^ (2 * q) := by
  unfold Data.N at h0 ⊢
  cases hf : (D.tab.getD π []).find? fun e => e.1 == q with
  | none => rw [hf] at h0; simp at h0
  | some e =>
    have h1 : e.1 = q := by simpa using List.find?_some hf
    have := h π e (List.mem_of_find?_eq_some hf)
    rw [h1] at this
    exact this

lemma OK.grow' (h : D.OK K) {k : ℕ} (hk : k ∈ T2) :
    Real.cosh √(K.step.β * k) ≤ D.ch k ∧ (1 : ℝ) < D.tw k ∧ (0 : ℝ) < D.la k ∧ K.step.ω1 ^ 2 ≤ (D.l2 k : ℝ) ∧
      (K.gb : ℝ) * Real.exp (K.step.β / ((D.tw k : ℝ) - 1)) + (1 - K.gb) * K.step.ω1 ^ 2 ≤ (D.l2 k : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.grow k hk
  have hb := h.consts.2.2.2.2.2.2.2.1
  have h1' := rc h1; have h2' := rc h2; have h6' := rc h6; have h7' := rc h7
  have he := exp_tay4 (x := K.beta / (D.tw k - 1)) (div_nonneg hb (by linarith)) h4
  push_cast at h1' h2' h6' h7' he
  have hg : (0 : ℝ) ≤ K.gb := by exact_mod_cast h.consts.1
  refine ⟨?_, by exact_mod_cast h3, by exact_mod_cast h5, h6', le_trans ?_ h7'⟩
  · show Real.cosh √((K.beta : ℝ) * k) ≤ _
    have hx0 : (0 : ℝ) ≤ (K.beta : ℝ) * k := mul_nonneg (by exact_mod_cast hb) (Nat.cast_nonneg _)
    have hs : |√((K.beta : ℝ) * k)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr h1'
    refine (H2.Cl.cosh_le hs).trans (le_trans (le_of_eq ?_) h2')
    rw [show √((K.beta : ℝ) * k) ^ 4 = (√((K.beta : ℝ) * k) ^ 2) ^ 2 by ring, Real.sq_sqrt hx0]
  · exact add_le_add_left (mul_le_mul_of_nonneg_left he hg) _

lemma X1_eq (k : ℕ) : xiSqT K.n K.H k K.step.β K.gb K.step.gam K.step.ψ1 (D.ch k) (D.la k) (D.l2 k)
    (K.nk k) (D.tw k) = (D.X1 K k : ℝ) := by
  simp only [xiSqT, X1, cg, Consts.step]; push_cast; rfl

lemma X2_eq (k : ℕ) : xiSqGT K.n k K.step.β K.vb2 K.gb K.step.gam K.step.ψ1 (D.ch k) (D.la k) (D.l2 k) (k : ℝ) 1
    (D.tw k) = (D.X2 K k : ℝ) := by
  simp only [xiSqGT, X2, cg, Consts.step]; push_cast; rfl

theorem OK.block (h : D.OK K) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hH : Fintype.card ι = K.H)
    {G : Fin m → 𝔄 → (ι → ℝ) → ℝ} (hT : ∀ π A, Tame (G π A)) (hF : ∀ A y, (W.S A).F ρ y = 1 + ∑ π, G π A y)
    (hN : ∀ π : Fin m, ∀ e ∈ D.tab.getD π [], moment W (2 * e.1) (G π) < (dy e.2 : ℝ) ^ (2 * e.1))
    {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hU : Flat U) (hn1 : ∀ k ∈ K1, ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ (K.nk k : ℝ) ^ 2)
    {p : 𝔄 → ℕ → MP ι} (hph : ∀ A k, (p A k).IsHomogeneous k) (hpe : ∀ A k, AllEv univ (p A k))
    (h2 : ∀ k ∈ T2, moment W 2 (fun A => wick (p A k)) < D.nb k)
    (hr : moment W 2 (fun A y => (W.S A).F ρ y - 1 - ∑ k ∈ K1, FrK d U 1 k y - ∑ k ∈ T2, wick (p A k) y) <
      (D.NA : ℝ) ^ 2)
    {J V E : Type} [Fintype J] [DecidableEq J] [Countable V] [Fintype E] [Nonempty E] {Y : Layout ι J}
    {A : ActsD Y V E} {bb Smax cap : ℝ} (hJ : Fintype.card J = K.n) (hJ0 : 0 < K.n)
    (hG : GateD ρ bb Smax cap K.gb K.cb K.r0 A) (hS : StepOK ρ Smax cap K.gb K.r0 A.one K.step)
    (hvb : ∀ j b i, A.one.vt ρ j b i ^ 2 ≤ K.vb2) :
    BlockAvg W ρ Smax cap A (D.a2 + 2) (1 + D.s0m) (1 + D.sigm) D.eps := by
  choose Nx n0 n1 n2 using fun (i : ℕ) (π : Fin m) => split_norm (h.pos' i π).2.1 (table_lt hN (h.pos' i π).2.2)
  choose Nc c0 c1 c2 using fun π : Fin m => split_norm (h.clip π).2.2.1 (table_lt hN (h.clip π).2.2.2.2.1)
  choose Nt t0 t1 t2 using fun π : Fin m => split_norm (h.clip π).2.2.2.1 (table_lt hN (h.clip π).2.2.2.2.2)
  choose! nk k0 k1 k2 using fun (k : ℕ) (hk : k ∈ T2) => split_moment even_two (h2 k hk)
  obtain ⟨NA, a0, a1, a2⟩ := split_norm (q := 1) le_rfl hr
  obtain ⟨-, -, -, r0, rb, v0, p0, -⟩ := h.consts
  refine blockAvg_cert (P := Fin m) (a2 := D.a2) W h0 h1 (by exact_mod_cast r0) hJ (hJ ▸ hJ0) (by exact_mod_cast rb)
    hG hS (by show (0 : ℝ) < K.psi1; exact_mod_cast p0) (by exact_mod_cast v0) hvb
    { C := h.close, G := fun A π => G π A, hGt := fun A π => hT π A, hF := hF
      Nx := fun A i π => Nx i π A, Ncx := fun A π => Nc π A, Ntx := fun A π => Nt π A
      hNx := fun A i π => n0 i π A, hNcx := fun A π => c0 π A, hNtx := fun A π => t0 π A
      hGN := fun A i π => n1 i π A, hGc := fun A π => c1 π A, hGtt := fun A π => t1 π A
      d := d, U := U, hU := hU, K1 := K1, nk := fun k => K.nk k, hn1 := hn1
      ch1 := fun k => D.ch k, la1 := fun k => D.la k, lam21 := fun k => D.l2 k, ξ1 := fun k => D.xi k
      t1 := fun k => D.tw k
      ht1 := fun k hk => (h.grow' (K1_sub k hk)).2.1, hch1 := fun k hk => (h.grow' (K1_sub k hk)).1
      hla1 := fun k hk => (h.grow' (K1_sub k hk)).2.2.1, hl11 := fun k hk => (h.grow' (K1_sub k hk)).2.2.2.1
      hl21 := fun k hk => (h.grow' (K1_sub k hk)).2.2.2.2
      hξ1 := fun k hk => ⟨by exact_mod_cast (h.first k hk).1, by rw [hH, X1_eq]; exact_mod_cast (h.first k hk).2⟩
      T2 := T2, deg := fun k => k, p := p, hph := fun A k _ => hph A k, hpe := fun A k _ => hpe A k
      nk2 := fun A k => nk k A, hnk0 := fun A k hk => k0 k hk A, hnk := fun A k hk => k1 k hk A
      ch := fun k => D.ch k, la := fun k => D.la k, lam2 := fun k => D.l2 k, t2 := fun k => D.tw k
      ht2 := fun k hk => (h.grow' hk).2.1, hch := fun k hk => (h.grow' hk).1, hla := fun k hk => (h.grow' hk).2.2.1
      hl1 := fun k hk => (h.grow' hk).2.2.2.1, hl2 := fun k hk => (h.grow' hk).2.2.2.2
      nbar := fun k => D.nb k, hnbar := fun k hk => by exact_mod_cast (h.second k hk).1
      hEnk := k2, hxs := ?_, NAx := NA, hNAx := a0, hNA := a1, hEN := n2, hENc := c2, hENt := t2, hENA := a2 }
  have e := rc h.xs
  push_cast at e
  refine le_trans (add_le_add_right (sum_le_sum fun k hk => ?_) _) e
  obtain ⟨-, w0, w1⟩ := h.second k hk
  rw [X2_eq]
  exact Real.sqrt_le_iff.2 ⟨by exact_mod_cast w0, by exact_mod_cast w1⟩

end Data
end MoulinTracked.Proof.Closing
