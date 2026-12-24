import QuantumRewinding.ClockRealisation
/-! The read bound with the clock in the oracle model; weights, parameters and the final arithmetic. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- A single frame. -/
def Frames.one {U : E →ₗ[ℂ] E} (u : Uni U) : Frames Unit E := ⟨fun _ => U, fun _ => 1, fun _ => u, fun _ => one_pos, by simp⟩

namespace Clock
variable {T W : Type} [Fintype T] (c : Clock T) (g : ℝ) (s : Finset W) (Q : W → T → F →ₗ[ℂ] F) (ι : E →ₗ[ℂ] F)
  (η μ : ℝ) (n m k : ℕ)
/-- The effect ι_λ†V_(λ,w)ι_λ of the read whose marks are the Q_w, w ∈ s. -/
def eff (w : W) : E →ₗ[ℂ] E := (c.rd g (fun t => ∑ w ∈ s, Q w t) ι η μ n m k)† ∘ₗ c.V (Q w) μ n k
  ∘ₗ c.rd g (fun t => ∑ w ∈ s, Q w t) ι η μ n m k
theorem eff_sum (χ : E) : ev (∑ w ∈ s, c.eff g s Q ι η μ n m k w) χ
    = ev (c.V (fun t => ∑ w ∈ s, Q w t) μ n k) (c.rd g (fun t => ∑ w ∈ s, Q w t) ι η μ n m k χ) := by
  rw [← c.V_sum, ev_sum, ev_sum]; simp only [eff, ev_conj]
variable {g s Q ι η μ n m k} in
theorem eff_bound {τβ : ℝ} (hι : PIso ι) (o : ∀ t, Orth fun w => Q w t) (hg : 0 < g) (l : ∀ j, g * c.load j ≤ 1 / 2)
    (p : ReadPar τβ (g * τβ / (c.n + 1)) η μ n m k) (χ : E) :
    (1 - 6 * η) * ‖ι χ‖ ^ 2 - ev (c.filt ι (fun t => ∑ w ∈ s, Q w t) g (g * τβ / (c.n + 1))) χ
      ≤ ev (∑ w ∈ s, c.eff g s Q ι η μ n m k w) χ := by
  rw [c.eff_sum, (c.V_proj p.μ0 p.n0 fun t => (o t).sum s).ev_eq]
  exact c.rd_bound hι (fun t => (o t).sum s) hg l p χ
/-- The V_w are orthogonal projectors, and the read is an isometry on the image of P. -/
structure IsSupply (P : E →ₗ[ℂ] E) : Prop where
  orth : Orth fun w => c.V (Q w) μ n k
  iso : ∀ χ, ‖c.rd g (fun t => ∑ w ∈ s, Q w t) ι η μ n m k χ‖ ^ 2 = ‖P χ‖ ^ 2
variable {g Q ι η μ n m k} in
theorem isSupply {τβ : ℝ} (hι : PIso ι) (o : ∀ t, Orth fun w => Q w t) (hg : 0 < g) (l : ∀ j, g * c.load j ≤ 1 / 2)
    (p : ReadPar τβ (g * τβ / (c.n + 1)) η μ n m k) {P : E →ₗ[ℂ] E} (h : ∀ χ, ‖ι χ‖ ^ 2 = ‖P χ‖ ^ 2) :
    c.IsSupply g s Q ι η μ n m k P :=
  ⟨c.V_orth p.μ0 p.n0 o, fun χ => (c.rd_norm hι (fun t => (o t).sum s) hg l p χ).trans (h χ)⟩
variable {Q ι}
theorem eff_comm {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (i : D' ∘ₗ ι = ι ∘ₗ D)
    (cm : ∀ w t, D' * Q w t = Q w t * D') (w : W) : D * c.eff g s Q ι η μ n m k w = c.eff g s Q ι η μ n m k w * D :=
  pull_comm hD (c.a3_sym hD') (c.rd_inter hD hD' i fun t => Commute.sum_right _ _ _ fun w _ => cm w t)
    (c.V_comm hD' (cm w))
end Clock

section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ}
  (f : Frames T (Sp A Pt (Vl K k Rs))) (ψ : AddChar K ℂ)
/-- ι_λ without |w⟩. -/
def iota0 (y : Bas A Pt (Vl K k Rs) → K) (p : Bas A Pt (Vl K k Rs) → Prop) :
    Sp A Pt (Vl K k Rs) →ₗ[ℂ] Reg (Nz K × Unit) (Sp A Pt (Vl K k Rs)) := iota (Frames.one Uni.one) ψ y p
/-- The part of Q_Ω at time t. -/
def Qt (z : Pt) (Ω : Fin k → K) (t : T) :
    Reg (Nz K × Unit) (Sp A Pt (Vl K k Rs)) →ₗ[ℂ] Reg (Nz K × Unit) (Sp A Pt (Vl K k Rs)) :=
  Qop (Frames.one (f.uni t)) ψ z Ω
variable {f ψ}
theorem Qt_orth (hf : f.Diag) (hψ : ψ ≠ 1) (z : Pt) (t : T) : Orth fun Ω => Qt f ψ z Ω t :=
  Qop_orth (f := Frames.one (f.uni t)) (fun g _ => hf g t) hψ z
theorem Qt_comm (hf : f.Diag) {z z' : Pt} (ne : z' ≠ z) (v : Vl K k Rs) (Ω : Fin k → K) (t : T) :
    blk (fun _ => cv z' v) * Qt f ψ z Ω t = Qt f ψ z Ω t * blk (fun _ => cv z' v) :=
  Qop_comm (f := Frames.one (f.uni t)) (fun g _ => hf g t) ne v Ω
theorem iota0_pair (hψ : ψ ≠ 1) (y y' : Bas A Pt (Vl K k Rs) → K) (p : Bas A Pt (Vl K k Rs) → Prop) :
    (iota0 ψ y' fun _ => True)† ∘ₗ iota0 ψ y p = pj p * (pj (fun b => y b = y' b)
      - ((((Fintype.card K : ℝ) - 1)⁻¹ : ℝ) : ℂ) • (1 - pj fun b => y b = y' b)) := by
  have k0 := kappa_pos (K := K)
  have e : ∀ x : Nz K × Unit, (((√(1 / (Fintype.card K - 1)) : ℝ) : ℂ) • (ph ψ (fun b => x.1 * y' b) * pj fun _ => True))†
      ∘ₗ (((√(1 / (Fintype.card K - 1)) : ℝ) : ℂ) • (ph ψ (fun b => x.1 * y b) * pj p))
      = ((((Fintype.card K : ℝ) - 1)⁻¹ : ℝ) : ℂ) • (pj p * ph ψ fun b => x.1 * (y b + y' b)) := fun x => by
    rw [pj_true fun _ => trivial, mul_one, sym_adj (sym_rsmul (ph_sym _) _), ← Module.End.mul_eq_comp, smul_mul_smul_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), one_div, ← mul_assoc, ph_mul, ph, ph, pj_dg_comm]
    simp only [mul_add, add_comm]
  rw [iota0, iota0, iota, iota, adj_col, row_col]
  refine (Finset.sum_congr rfl fun x _ => e x).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← Finset.smul_sum, ← Finset.mul_sum, ph_sum hψ, ← mul_smul_comm, smul_sub, smul_sub, smul_smul, ← Complex.ofReal_mul,
    mul_add, inv_mul_cancel₀ k0.ne', mul_one, Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]
  congr 1; abel
theorem Qt_inter (z : Pt) (Ω : Fin k → K) (t : T) : Qt f ψ z Ω t ∘ₗ iota0 ψ (fun b => (b.2 z).1 ⬝ᵥ Ω) (fun _ => True)
    = iota0 ψ (fun b => (b.2 z).1 ⬝ᵥ Ω) (fun _ => True) ∘ₗ fr (f.A t) (cell z avgA) := by
  rw [Qt, Qop, iota0, iota, col_comp, blk_col]; congr; funext x
  have u := (ph_uni (ψ := ψ) fun b : Bas A Pt (Vl K k Rs) => x.1 * ((b.2 z).1 ⬝ᵥ Ω)).left
  rw [sym_adj (ph_sym _)] at u
  rw [pj_true fun _ => trivial, mul_one, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, mul_smul_comm, smul_mul_assoc,
    mul_assoc, u, mul_one]
  rfl
/-- The read bound with the clock. -/
theorem clock_read (hf : f.Diag) (hψ : ψ ≠ 1) (hK : 4 ≤ Fintype.card K) (c : Clock T) (y : Bas A Pt (Vl K k Rs) → K)
    {p q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b) (z : Pt) {S : Finset (Vl K k Rs)} (hS : S.Nonempty)
    (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) {valid : Finset (Fin k → K)} {Ω : Fin k → K} (hΩ : Ω ∈ valid)
    {g τβ η μ : ℝ} {n m k' : ℕ} (hg : 0 < g) (l : ∀ j, g * c.load j ≤ 1 / 2)
    (r : ReadPar τβ (g * τβ / (c.n + 1)) η μ n m k') (hn : 4 * (c.n + 1) * √(g * τβ / (c.n + 1)) ≤ 1) :
    pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω) * pj p ≼
      ∑ Ω ∈ valid, c.eff g valid (Qt f ψ z) (iota0 ψ y p) η μ n m k' Ω
      + pj p * c.filt (pj q) (fun t => fr (f.A t) (cell z (avg S))) g (g * τβ / (c.n + 1)) * pj p
      + ((6 * η + 5 / (Fintype.card K - 1) + 5 * (c.n + 1) * √(g * τβ / (c.n + 1)) : ℝ) : ℂ) • pj p := by
  classical
  intro φ
  have o := Qt_orth hf hψ z
  have hM := pj_proj fun b : Bas A Pt (Vl K k Rs) => y b = (b.2 z).1 ⬝ᵥ Ω
  have k4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have hι : PIso (iota0 ψ y p) := iota_piso y p
  have hω : ∀ x, ‖iota0 ψ (fun b : Bas A Pt (Vl K k Rs) => (b.2 z).1 ⬝ᵥ Ω) (fun _ => True) x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [iota0, iota_norm, pj_true fun _ => trivial]; rfl
  have a := c.read_filt (Mk := fun t => fr (f.A t) (cell z (avg S))) (Mk' := fun t => ∑ Ω ∈ valid, Qt f ψ z Ω t)
    (by linarith) hg r.τ0 hn hι hω hM (pj_proj p) (pj_proj q) (pj_comm _ _) (pj_mul_of' hpq) (iota0_pair hψ _ _ p)
    (fun t u => by
      have pa := fr_proj (f.uni t) (avgA_proj (A := A) (W := Fin k → K) (Rs := Rs) z)
      refine ((fr_proj (f.uni t) (avg_proj z hS)).le_of pa (by rw [fr_mul (f.uni t), cell_mul, avgA_avg S hSa]) _).trans ?_
      rw [← adj_inter pa.sym ((o t).proj Ω).sym (Qt_inter z Ω t), (o t).norm_sum]
      refine (adj_bound one_pos.le (fun x => by rw [hω, one_mul]) _).trans ?_
      rw [one_mul]
      exact Finset.single_le_sum (f := fun Ω => ‖Qt f ψ z Ω t u‖ ^ 2) (fun _ _ => sq_nonneg _) hΩ) ((pj_proj p).ap φ)
  have b := c.eff_bound (s := valid) hι o hg l r φ
  have e : iota0 ψ y p (pj p φ) = iota0 ψ y p φ := LinearMap.congr_fun (iota_pj y p) φ
  rw [Clock.ev_filt, e, ← Clock.ev_filt] at a
  rw [show ‖iota0 ψ y p φ‖ ^ 2 = _ from iota_norm y p φ] at b
  rw [ev_add, ev_add, ev_smul, ev_sandwich (pj_proj p).sym, (pj_proj p).ev_eq, (hM.mul (pj_proj p) (pj_comm _ _)).ev_eq,
    Module.End.mul_apply]
  linarith [hM.pyth (pj p φ)]
end read

open Classical in
/-- Scaled by g0, the marks weigh at most 1/5 at a vertex below n and at most 1/10 at n. -/
theorem load_le {q : ℕ} (q1 : 1 ≤ q) {rb p ϖ q' bb : ℝ} (r1 : 1 ≤ rb) (c : Clock (Fin (q + 1)))
    (cw : ∀ t, c.w t = wt q rb t) (hn : 2 * √q + √rb ≤ c.n) (top : ∀ t, c.v t = Fin.last c.n ↔ t = Fin.last q)
    (seg : ∀ j, ((univ.filter fun t => c.v t = j).card : ℝ) ≤ 2 * q / c.n + 2) (p1 : p ≤ 1) (ϖ0 : 0 < ϖ) (ϖ1 : ϖ ≤ 1)
    (b1 : 1 ≤ bb) (hq : q + 8 * bb * rb ≤ q') (j : Fin (c.n + 1)) :
    g0 p ϖ (Lam q rb) c.n q' * c.load j ≤ if j = Fin.last c.n then 1 / 10 else 1 / 5 := by
  have r0 : 0 < rb := by linarith
  have hL := Lam_pos q r0
  have q1' : (1 : ℝ) ≤ q := by exact_mod_cast q1
  have s1 : 1 ≤ √rb := Real.one_le_sqrt.2 r1
  have s2 : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.2 q1'
  have s3 : √rb ≤ rb := by nlinarith [Real.mul_self_sqrt r0.le]
  have s4 : rb ≤ bb * rb := le_mul_of_one_le_left r0.le b1
  have L2 : Lam q rb ≤ 2 * q' := by rw [Lam]; linarith
  have q0 : 0 < q' := by linarith
  have n0 : (0 : ℝ) < c.n := by linarith
  have g : g0 p ϖ (Lam q rb) c.n q' ≤ Lam q rb / (10 * (c.n + 1)) := by
    rw [g0, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (mul_le_one₀ (Real.sqrt_le_one.2 p1) ϖ0.le ϖ1)
      (show 0 ≤ Lam q rb ^ 2 * (10 * (c.n + 1)) by positivity)
    have b := mul_le_mul_of_nonneg_right L2 (show 0 ≤ Lam q rb * (10 * (c.n + 1)) by positivity)
    linarith
  have l0 : 0 ≤ c.load j := Finset.sum_nonneg fun t _ => by split_ifs; exacts [(c.pos t).le, le_rfl]
  refine (mul_le_mul_of_nonneg_right g l0).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  split_ifs with e
  · have : c.load j = (1 + √rb) / Lam q rb := by
      rw [Clock.load, Finset.sum_eq_single (Fin.last q) (fun t _ ne => if_neg fun k => ne ((top t).1 (k.trans e))) (by simp),
        if_pos (((top _).2 rfl).trans e.symm), cw, wt]
      simp [show 0 < q from q1]
    rw [this, mul_div_cancel₀ _ hL.ne']; linarith
  · have a : c.load j ≤ (2 * q / c.n + 2) * (2 / Lam q rb) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (seg j) (by positivity))
      rw [Clock.load, ← Finset.sum_filter, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
      have : (t : ℕ) ≠ q := fun k => e ((mem_filter.1 ht).2.symm.trans ((top t).2 (Fin.ext k)))
      rw [cw, wt, if_neg this]
      refine div_le_div_of_nonneg_right ?_ hL.le
      split_ifs <;> norm_num
    have b : 2 * q / c.n ≤ (c.n : ℝ) / 2 := by
      rw [div_le_div_iff₀ n0 two_pos]; nlinarith [Real.mul_self_sqrt (zero_le_one.trans q1')]
    refine (mul_le_mul_of_nonneg_left a hL.le).trans ?_
    rw [mul_left_comm, mul_div_cancel₀ _ hL.ne']; linarith
theorem readPar_ex {τβ τ η : ℝ} (a : 0 < τβ) (b : 0 < τ) (c : τ ≤ η) (d : η ≤ 1 / 8) :
    ∃ μ n m k, ReadPar τβ τ η μ n m k := by
  obtain ⟨μ, -, m0, m1, e, -⟩ := test_param b
  have η0 := b.trans_le c
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.log (1 / (τβ * η)))
  have s := sig0_pos m
  have k0 : (0 : ℝ) < ⌈(1 + 3 * η) / (sig0 m * η)⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η / (7 * √(⌈(1 + 3 * η) / (sig0 m * η)⌉₊ * η)) by positivity) m1
  refine ⟨μ, n, m, _, a, b, c, d, m0, m1, e, hm.trans ?_, rfl, hn.le⟩
  have m' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have t : sig0 m ≤ (2 / (2 * m + 1)) ^ 2 := Real.sin_sq_le_sq.trans (pow_le_pow_left₀ (ang0 m).1.le (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_le_four]) 2)
  rw [div_pow, le_div_iff₀ (by positivity)] at t
  rw [le_div_iff₀ s]
  nlinarith [mul_nonneg s.le (sq_nonneg (m : ℝ))]
/-- The choice of parameters for the clock: the side conditions hold at every read site (ϖ = 1, τ_β = τ₀/ps). -/
theorem clock_side {δ d Λ p s bb q' : ℝ} {n : ℕ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (d1 : 1 ≤ d) (Λ0 : 0 < Λ) (p0 : 0 < p)
    (s1 : 1 ≤ s) (hb : 1 ≤ bb * √p) (hq : 1250 * d ^ 2 * bb / δ ≤ q') {τ : ℝ}
    (hτ : τ = g0 p 1 Λ n q' * (δ / (10 * Λ ^ 2) / (p * s)) / (n + 1)) :
    5 * d * ((n + 1) * √τ) ≤ δ / 100 ∧ 4 * (n + 1) * √τ ≤ 1 ∧ τ ≤ δ / (36 * d) ∧ δ / (36 * d) ≤ 1 / 8 := by
  have r0 := Real.sqrt_pos.2 p0
  have b0 : 0 < bb := by by_contra c; nlinarith
  have q0 : 0 < q' := lt_of_lt_of_le (by positivity) hq
  have e : τ * (n + 1) ^ 2 = δ / (200 * (q' * √p * s)) := by
    have r2 := Real.sq_sqrt p0.le
    rw [hτ, g0]; generalize √p = r at *; rw [← r2]; field_simp; ring
  have τ0 : 0 ≤ τ := by rw [hτ, g0]; positivity
  rw [div_le_iff₀ δ0] at hq
  have k : 1250 * d ^ 2 ≤ q' * √p * s * δ := by
    have a := mul_le_mul_of_nonneg_right hq r0.le
    have b := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1250 * d ^ 2 by positivity)
    have c := mul_le_mul_of_nonneg_left s1 (show 0 ≤ q' * √p * δ by positivity)
    linarith
  have h1 : 5 * d * ((n + 1) * √τ) ≤ δ / 100 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow _ √τ, Real.sq_sqrt τ0, mul_comm _ τ, e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left k δ0.le]
  have x0 : 0 ≤ (n + 1) * √τ := by positivity
  have x1 : √τ ≤ (n + 1) * √τ := le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have x2 := mul_le_mul_of_nonneg_right d1 x0
  refine ⟨h1, by linarith, ?_, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  rw [le_div_iff₀ (by positivity), ← Real.mul_self_sqrt τ0]
  have x3 := mul_le_mul_of_nonneg_left x1 (show 0 ≤ d by linarith)
  nlinarith [Real.sqrt_nonneg τ, mul_nonneg (show 0 ≤ d by linarith) (Real.sqrt_nonneg τ)]
/-- With ϖ = 1/32 at test sites and 1 at read sites the terms of the main theorem sum to the error of the clock form. -/
theorem clock_sum {δ d B ε κ x : ℝ} (δ0 : 0 < δ) (d0 : 0 < d) (B0 : 0 < B) (ε0 : 0 ≤ ε) (hx : 5 * d * x ≤ δ / 100) :
    (1 + ε / (δ / (10 * B))) * (1.03 * ((1 + 1 / 32) * (δ / (10 * B)) * B)) + 1.03 * ((1 + 1) * (δ / (10 * B)) * B)
      ≤ 1.07 * B * (ε + 3 * (δ / (10 * B))) ∧
    1.07 * B * (ε + 3 * (δ / (10 * B))) + δ / 4 + d * (6 * (δ / (36 * d)) + 5 / κ + 5 * x + δ / 4 / d)
      ≤ 1.07 * B * ε + 0.998 * δ + 5 * d / κ := by
  have e1 : δ / (10 * B) * B = δ / 10 := by field_simp
  have e2 : ε / (δ / (10 * B)) * δ = 10 * (B * ε) := by field_simp
  have e3 : d * (δ / (36 * d)) = δ / 36 := by field_simp
  have e4 : d * (δ / 4 / d) = δ / 4 := by field_simp
  have e5 : d * (5 / κ) = 5 * d / κ := by ring
  have := mul_nonneg B0.le ε0
  constructor
  · rw [mul_assoc, mul_assoc, e1]; linarith
  · linarith
/-- The choice for the rounded form: τ₀ = δ/7Λ², ζ = δ/3, ζ' = δ/3d, (3/4)^C ≤ δ/30d (any ζ', C if d = 0). -/
theorem rounded_term {δ B ε κ ζ' e : ℝ} {d : ℕ} (δ0 : 0 < δ) (B0 : 0 < B) (h : d ≠ 0 → ζ' = δ / (3 * d) ∧ e ≤ δ / (30 * d)) :
    1.03 * B * (ε + 2 * (δ / (7 * B))) + δ / 3 + d * (e + 2 / κ + ζ') ≤ 1.03 * B * ε + δ + 2 * d / κ := by
  have e1 : B * (δ / (7 * B)) = δ / 7 := by field_simp
  have e5 : d * (2 / κ) = 2 * d / κ := by ring
  by_cases d0 : d = 0
  · subst d0; simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div]; linarith
  obtain ⟨rfl, he⟩ := h d0
  have d1 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero d0
  have e3 : d * (δ / (3 * d)) = δ / 3 := by field_simp
  rw [le_div_iff₀ (by positivity)] at he
  linarith

end QuantumRewinding
