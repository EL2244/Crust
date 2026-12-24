import QuantumEngine.OffsetRead
import QuantumRewinding.EffectRealisation
/-! The read as one Test: E is the effect with which Test rejects. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ}
/-- On the image of [p], Test for ι and Y = Σ_valid Q_Ω rejects. -/
def Erd (f : Frames T (Sp A Pt (Vl K k Rs))) (ψ : AddChar K ℂ) (y : Bas A Pt (Vl K k Rs) → K)
    (p : Bas A Pt (Vl K k Rs) → Prop) (z : Pt) (valid : Finset (Fin k → K)) (μ : ℝ) (n : ℕ) :
    Sp A Pt (Vl K k Rs) →ₗ[ℂ] Sp A Pt (Vl K k Rs) :=
  pj p - test (iota f ψ y p) (∑ Ω ∈ valid, Qop f ψ z Ω) μ n
variable {f : Frames T (Sp A Pt (Vl K k Rs))} {ψ : AddChar K ℂ} (hf : f.Diag) (hψ : ψ ≠ 1)
  (y : Bas A Pt (Vl K k Rs) → K) (p : Bas A Pt (Vl K k Rs) → Prop) (z : Pt) (valid : Finset (Fin k → K))
  {τ μ : ℝ} {n : ℕ}
theorem test_pj (Y) (x : Sp A Pt (Vl K k Rs)) : ev (test (iota f ψ y p) Y μ n) (pj p x) = ev (test (iota f ψ y p) Y μ n) x := by
  rw [ev_test, ev_test, ← comp_apply (iota f ψ y p), iota_pj]
theorem ev_Erd (x : Sp A Pt (Vl K k Rs)) : ev (Erd f ψ y p z valid μ n) x
    = ‖pj p x‖ ^ 2 - ev (test (iota f ψ y p) (∑ Ω ∈ valid, Qop f ψ z Ω) μ n) (pj p x) := by
  rw [Erd, ev_sub, (pj_proj p).ev_eq, test_pj]
theorem Erd_le (x : Sp A Pt (Vl K k Rs)) : ev (Erd f ψ y p z valid μ n) x ≤ ‖pj p x‖ ^ 2 := by
  rw [ev_Erd]; exact sub_le_self _ (test_pos.nonneg _)
theorem Erd_pj (x : Sp A Pt (Vl K k Rs)) : ev (Erd f ψ y p z valid μ n) (pj p x) = ev (Erd f ψ y p z valid μ n) x := by
  rw [ev_Erd, ev_Erd, (pj_proj p).ap]
theorem iota_fix (x : Sp A Pt (Vl K k Rs)) : (iota f ψ y p)† (iota f ψ y p (pj p x)) = pj p x := by
  rw [← comp_apply (iota f ψ y p)†, gram_eq (ι := iota f ψ y p) (pj_proj p) (iota_norm (f := f) (ψ := ψ) y p), (pj_proj p).ap]
include hf hψ
theorem Erd_pos (hμ : 0 ≤ μ) : Pos (Erd f ψ y p z valid μ n) :=
  ⟨(pj_proj p).sym.sub test_pos.sym, fun x => by
    rw [ev_Erd]; exact sub_nonneg.2 (test_le_one (iota_piso y p) ((Qop_orth hf hψ z).sum valid) hμ n _)⟩
theorem Erd_comm (hμ : 0 ≤ μ) : Commute (pj p) (Erd f ψ y p z valid μ n) := by
  have s : pj p * Erd f ψ y p z valid μ n * pj p = Erd f ψ y p z valid μ n :=
    eq_of_ev ((Erd_pos hf hψ y p z valid hμ).sandwich (pj_proj p).sym).sym (Erd_pos hf hψ y p z valid hμ).sym
      fun x => by rw [ev_sandwich (pj_proj p).sym, Erd_pj]
  show _ = _
  rw [← s, ← mul_assoc, ← mul_assoc, (pj_proj p).idem, mul_assoc _ (pj p) (pj p), (pj_proj p).idem]
/-- With no valid word the read never succeeds. -/
theorem Erd_empty (hτ : 0 < τ) (t : TestPar τ μ n) : Erd f ψ y p z ∅ μ n = 0 :=
  eq_of_ev (Erd_pos hf hψ y p z ∅ t.pos.le).sym IsSymmetric.zero fun x => by
    refine le_antisymm ?_ (by simpa using (Erd_pos hf hψ y p z ∅ t.pos.le).nonneg x)
    have a := (test_bounds (iota_piso (f := f) (ψ := ψ) y p) Proj.zero hτ t _ (iota_fix y p x)).1
    have b := ridge_dual (X_pos (ι := iota f ψ y p) Proj.zero) hτ (pj p x) (pj p x)
    rw [nsq, ev_conj, ev_zero, zero_div] at b
    rw [ev_Erd, Finset.sum_empty, ev_zero]; linarith
theorem Erd_cv {z' : Pt} (ne : z' ≠ z) (v : Vl K k Rs) : Commute (cv z' v) (Erd f ψ y p z valid μ n) :=
  Commute.sub_right (pj_comm _ _) (test_comm (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym)
    (iota_inter y p fun b => b.2 z' = v) (Commute.sum_right _ _ _ fun Ω _ => Qop_comm hf ne v Ω))
variable {p valid} in
/-- The read with an offset, by one Test. -/
theorem read_test (hK : 3 ≤ Fintype.card K) {q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b)
    (y0 : (Pt → Vl K k Rs) → K) (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c)
    {S : Finset (Vl K k Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S)
    {Ω : Fin k → K} (hΩ : Ω ∈ valid) (hτ : 0 < τ) (t : TestPar τ μ n) :
    pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) * pj p ≼ Erd f ψ y p z valid μ n
      + pj p * f.filt (pj q) (cell z (avg S)) τ * pj p + ((0.03 + 2 / (Fintype.card K - 2) : ℝ) : ℂ) • pj p := by
  intro φ
  have hY := (Qop_orth hf hψ z).sum valid
  have k3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have hχ : pj p (pj p φ) = pj p φ := (pj_proj p).ap φ
  have hq : pj q (pj p φ) = pj p φ := LinearMap.congr_fun (pj_mul_of' hpq) φ
  have hM := pj_proj fun b : Bas A Pt (Vl K k Rs) => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2
  have c := read_core (f.S (pj q) (cell z (avg S)))
    (fun γ : Nz K => ph ψ fun b => γ * (y b + ((b.2 z).1 ⬝ᵥ Ω + y0 b.2)))
    card_nz.symm (by linarith) hτ (X_pos hY) (pj_proj p) hM (fun _ => ph_sym _) (ph_sum hψ _ _)
    (off_dom hf hψ y hpq z y0 h0 hS hSa hΩ) _ hχ
  have s := (test_bounds (iota_piso (f := f) (ψ := ψ) y p) hY hτ t _ (iota_fix y p φ)).2
  have r := ridge_le_one (X_pos (ι := iota f ψ y p) hY) hτ (pj p φ)
  rw [ev_add, ev_add, ev_smul, ev_sandwich (pj_proj p).sym, f.ev_filt (pj_proj q) (avg_proj z hS) hτ, hq,
    (pj_proj p).ev_eq, (hM.mul (pj_proj p) (pj_comm _ _)).ev_eq, Module.End.mul_apply, ev_Erd]
  have py := hM.pyth (pj p φ)
  have le := hM.compl.le (pj p φ)
  have e2 : ((Fintype.card K : ℝ) - 1 + 1) / (Fintype.card K - 1 - 1) = 1 + 2 / (Fintype.card K - 2) := by
    have : (Fintype.card K : ℝ) - 2 ≠ 0 := by linarith
    rw [show (Fintype.card K : ℝ) - 1 - 1 = Fintype.card K - 2 by ring]; field_simp; ring
  have g : (0 : ℝ) ≤ 2 / (Fintype.card K - 2) := div_nonneg two_pos.le (by linarith)
  rw [e2] at c
  nlinarith [mul_le_mul_of_nonneg_left le g]
end read

end QueryEngine
