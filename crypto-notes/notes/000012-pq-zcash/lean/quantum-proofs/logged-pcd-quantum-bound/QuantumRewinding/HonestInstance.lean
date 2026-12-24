import QuantumRewinding.ProofPlaces
/-! The parameters of Test, Search and the Fills exist. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem Data.Hyp.rb_pos {M : Data} (h : M.Hyp) (z : M.Pt) : 0 < M.rb := by
  have : (0 : ℝ) < M.r := by exact_mod_cast (h.rd_pos z).trans_le (h.rd_le z)
  rw [Data.rb]; positivity
/-- Parameters of Test and Search exist, with the character (−1)^tr. -/
theorem par_ex {M : Data} (h : M.Hyp) {T : Type} [Fintype T] (f : M.Pt → Frames T M.Hs) (hf : ∀ z, (f z).Diag)
    {τ0 εh : ℝ} (hτ : 0 < τ0) (hε : 0 ≤ εh) {C : ℕ} (hC : 1 ≤ C) {sT sR : M.Pt → ℝ} (h1 : ∀ z, 0 < sT z)
    (h2 : ∀ z, 0 < sR z) (h3 : ∀ z, sT z * dens M.ok z * M.eps z ≤ εh) :
    ∃ ψ μT μR nT nR n, Par.Hyp ⟨T, f, ψ, τ0, εh, sT, sR, μT, μR, nT, nR, n, C⟩ := by
  letI := ZMod.algebra M.K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char M.K
  have p : ∀ {s : M.Pt → ℝ}, (∀ z, 0 < s z) → ∀ z, 0 < τ0 / (dens M.ok z * s z) := fun k z =>
    div_pos hτ (mul_pos (dens_pos (h.ok_ne z)) (k z))
  exact ⟨ψ, _, _, _, _, _, hf, hψ, hτ, h1, h2, hε, h3, fun z => tpar_spec (p h1 z), fun z => tpar_spec (p h2 z),
    fun z => search_n hC (p h2 z)⟩
/-- Parameters of the Fills exist, with J = ⌈log_(5/4)(4r(max|pos| + 1)/ζ')⌉. -/
theorem fp_ex {M : Data} (h : M.Hyp) {ν ζ ζ' : ℝ} (hν : 0 ≤ ν) (a : 0 < ζ') (b : ζ' ≤ ζ) (c : ζ ≤ 1) {np : ℕ}
    (h1 : ∀ ρ, (M.pos ρ).card ≤ np) (h2 : np ≤ Fintype.card M.Pos) :
    ∃ J n C, FP.Hyp (⟨ζ, ζ', np + 1, ⌈Real.logb (5 / 4) (4 * M.r * (np + 1) / ζ')⌉₊, J, n, C⟩ : FP M) ν := by
  classical
  let Φ : FP M := ⟨ζ, ζ', np + 1, 0, 0, 0, 0⟩
  have n0 : (0 : ℝ) ≤ np := Nat.cast_nonneg _
  have k : ∀ (u : M.Item) i, 0 < Φ.acc u i ∧ Φ.acc u i ≤ 1 ∧ 1 ≤ Φ.N' i ∧ Φ.N' i ≤ FP.N M i ∧
      2 * Φ.N' i / Φ.acc u i ≤ 4 * M.r * (np + 1) / ζ' := fun u i => by
    have r : (1 : ℝ) ≤ M.r := by exact_mod_cast (h.rd_pos u.1).trans_le (h.rd_le u.1)
    have h2 : (np : ℝ) ≤ Fintype.card M.Pos := by exact_mod_cast h2
    obtain ⟨z, e, z0, z1⟩ : ∃ z, Φ.acc u i = z / (if i = 0 then 2 else 2 * M.r : ℝ) ∧ ζ' ≤ z ∧ z ≤ 1 :=
      ⟨_, rfl, by split_ifs; exacts [le_rfl, b], by split_ifs; exacts [b.trans c, c]⟩
    have z2 : 0 < z := a.trans_le z0
    simp only [e, FP.N', FP.N, Φ]
    split_ifs
    · refine ⟨by positivity, by linarith, by linarith, by linarith, ?_⟩
      rw [div_div_eq_mul_div]; exact div_le_div₀ (by positivity) (by nlinarith) a z0
    · refine ⟨by positivity, by rw [div_le_one (by positivity)]; linarith, le_rfl, le_rfl, ?_⟩
      rw [div_div_eq_mul_div]; exact div_le_div₀ (by positivity) (by nlinarith) a z0
  choose n C p using fun u i => fillPar_ex hν (k u i).1 (k u i).2.1 (k u i).2.2.1 (k u i).2.2.2.1
  exact ⟨_, n, C, fun ρ => add_le_add (Nat.cast_le.2 (h1 ρ)) le_rfl, p, fun u i =>
    Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num)
      (div_pos (by linarith [(k u i).2.2.1]) (k u i).1) (k u i).2.2.2.2), a.le.trans b, a.le⟩
theorem Par.Hyp.ν_nonneg {M : Data} {P : Par M} (hP : P.Hyp) : 0 ≤ P.ν := by
  have := hP.α_pos; rw [Par.ν]; split_ifs <;> positivity

end QuantumRewinding
