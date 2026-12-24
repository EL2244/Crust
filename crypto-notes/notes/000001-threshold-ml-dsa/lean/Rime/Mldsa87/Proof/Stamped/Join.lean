import Rime.Mldsa87.Proof.Stamped.Plan
noncomputable section
namespace Rime.Mldsa87.Share
open Shared.Games Common
theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A : I → Prog Q R α) : 0 ≤ Γ.chance A :=
  ENNReal.toReal_nonneg
theorem le_past {p p' x e y : ℝ} (p0 : 0 ≤ p) (h : Near p p' x e) (hy : p' ≤ y) : p ≤ past x e y := by
  have a : √p ≤ √(y + e) + x := h.trans (by gcongr)
  calc p = √p ^ 2 := (Real.sq_sqrt p0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
theorem join (h1 : Splits) (h2 : Clashes) (h3 : Draws) (h4 : Seals) (h5 : Moves) (h6 : Factors) (h7 : Stamps) (h8 : Stops)
    (h9 : Evens) (h10 : Flats) (h11 : Opens) (h12 : Names) (h13 : Boxes) : Sessions := by
  intro ρ W C' B c v w N hv hw hN a ha
  have s1 := h1 ρ W C' B c
  have s2 := h2 ρ W C' B c v N hv hN
  have s3 := h3 ρ W C' B c
  obtain ⟨p, p0, s4, near⟩ := h4 ρ W C' B c v N hv hN
  have s5 := h5 ρ W C' B c
  have s6 := h6 ρ W C' B c v N hv hN
  have s8 := h8 ρ W C' B c v N hv hN
  have s12 := le_past (chance_nonneg _ _) (h12 ρ W C' B c w N hw hN) (h13 ρ W C' B c)
  have s11 := (h10 ρ W C' B c).trans (le_past (chance_nonneg _ _) (h11 ρ W C' B c v N hv hN) s12)
  have e0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have m0 : 0 ≤ maskMoment a ^ (drawn ρ W / a) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have s9 := (h9 ρ W C' B c a ha).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (chance_nonneg _ _) s11 e0) m0)
  have s7 := le_past (chance_nonneg _ _) (h7 ρ W C' B c v N hv hN) (s8.trans ((add_comm _ _).le.trans (add_le_add_right s9 _)))
  have s := le_past p0 near (s5.trans (s6.trans ((add_comm _ _).le.trans (add_le_add_right s7 _))))
  simp only [terms]
  linarith
theorem past_mono {x e y y' : ℝ} (hx : 0 ≤ x) (h : y ≤ y') : past x e y ≤ past x e y' := by
  unfold past; gcongr
theorem terms_mono (ρ : Row) (W : World ρ.n) (v : Gains) (w : More) (N : ℕ) {a y y' : ℝ} (ha : 1 < a)
    (hx : 0 ≤ v.hideX 1 (mine ρ N) (W.qC / 2 ^ 384)) (hf : 0 ≤ v.freshX 2 (mine ρ N) W.qC (1 / 2 ^ 512))
    (hp : 0 ≤ w.partX 2 (mine ρ N) (2 ^ 440)) (h : y ≤ y') : terms ρ W v w N a y ≤ terms ρ W v w N a y' := by
  have e0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have m0 : 0 ≤ maskMoment a ^ (drawn ρ W / a) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _)
    (past_mono (e := v.freshE 2 (mine ρ N) W.qC (1 / 2 ^ 512)) hf (past_mono (e := w.partE 2 (mine ρ N) (2 ^ 440)) hp h)) e0) m0
  exact add_le_add_right (past_mono hx (add_le_add_right (past_mono hf (add_le_add_right this _)) _)) _
end Rime.Mldsa87.Share
