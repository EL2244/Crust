import Rime.Mldsa87.Proof.Commitments.RowA
import Rime.Mldsa87.Proof.Lemmas.Part3HintFreshTok
import Rime.Mldsa87.Proof.Lemmas.Sums
import Rime.Proof.Lemmas.Binding.Sm
open Common.Negacyclic Rime.Mldsa87 Rime.Mldsa87.Constants
set_option linter.unusedSectionVars false
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Rime.Mldsa87 Rime.Lemmas.OneRound.Lat
open scoped ENNReal NNReal ComplexOrder
open Common (Vec Fq scale)
open Rime.Lemmas.Binding (piPMF_map)
open Rime.Lemmas.Binding.Ring (SpecOk)
open Rime.Lemmas.GadgetBinding (piPMF)
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.GaussianHints (Within)
open Rime.Lemmas.Ring (Ix blk mulZ)

theorem within_map {α β : Type} {e : ℝ≥0∞} {p r : PMF α} (h : GaussianHints.Within e p r) (f : α → β) : GaussianHints.Within e (p.map f) (r.map f) := by
  have key {p r : PMF α} (h : ∀ a, p a ≤ e * r a) (b : β) : p.map f b ≤ e * r.map f b := by
    rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs
    exacts [h a, zero_le]
  exact fun b => ⟨key (fun a => (h a).1) b, key (fun a => (h a).2) b⟩
theorem specOk_mono {Kt Cl : Type} [Fintype Kt] [Fintype Cl] [DecidableEq Cl] {P : Kt → Cl → Fin 256 → ℤ} {a b : ℝ}
    (h : SpecOk P a) (hab : a ≤ b) : SpecOk P b := fun ζ hζ => by
  have h2 : (((b - a : ℝ) : ℂ) • (1 : Matrix Cl Cl ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hab)
  have := h2.add (h ζ hζ)
  rwa [← add_sub_assoc, ← add_smul, ← Complex.ofReal_add, sub_add_cancel] at this
theorem ix_scale (c : Fin 256 → ℤ) (x : Pair) : ix (scale c x.1, scale c x.2) = (mulZ 8 7 c).mulVec (ix x) := by
  funext i
  rcases i with ⟨r, i⟩ | ⟨r, i⟩
  · rw [Ring.mulZ_inl, ix_inl]
    simp only [scale, divNat_pair, modNat_pair, ix_inl]; rfl
  · rw [Ring.mulZ_inr, ix_inr]
    simp only [scale, divNat_pair, modNat_pair, ix_inr]; rfl
variable {ρ : Mldsa87.Row}
theorem ix_mix (u : Digits ρ) (R : Fin ρ.m → Pair) :
    ix (Mldsa87.mix u fun a => (R a).1, Mldsa87.mix u fun a => (R a).2) =
      ∑ a, (mulZ 8 7 (u.poly a)).mulVec (ix (R a)) := by
  have h : ((Mldsa87.mix u fun a => (R a).1, Mldsa87.mix u fun a => (R a).2) : Pair) =
      ∑ a, (scale (u.poly a) (R a).1, scale (u.poly a) (R a).2) := by
    simp only [Mldsa87.mix, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_self]
  rw [h, ix_sum]
  simp only [ix_scale]
abbrev bar (A : Mat) : (Ix 8 7 → ℤ) →+ Vec 8 Fq := vq.symm.toAddMonoidHom.comp (abar A)
theorem bar_ix (A : Mat) (x : Pair) : bar A (ix x) = image A x := by
  show vq.symm (abar A (ix x)) = _
  rw [← vq_image, AddEquiv.symm_apply_apply]
theorem pi_gauss {κ : Type} [Fintype κ] {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) :
    (piPMF fun _ : κ => DG (blk 8 7 s₁ s₂) 0) = (piPMF fun _ : κ => gauss₂ s₁ s₂).map fun r k => ix (r k) := by
  rw [← gauss_map h₁ h₂, ← piPMF_map]

variable (gad : Mat → Fin ρ.m → Vec 8 Fq) (w : Widths ρ) {n : ℕ}
theorem Widths.room : Lat.Room w.lib.a (blk 8 7 √w.one.Z √w.two.Z) := by
  rw [w.same.2.2.2.2.2]
  rintro (i | i)
  exacts [w.fits.1.room, w.fits.2.room]
theorem Widths.resid (hn : Narrows) (u : Fin ρ.K → Digits ρ) (hu : narrow u = true) :
    (Tokens.resid2 w.lib (fun (u : Digits ρ) a => mulZ 8 7 (u.poly a)) u).PosSemidef := by
  obtain ⟨⟨-, -, n1, -, -, -, f1, l1, -⟩, -, -, n2, -, -, -, f2, l2, -⟩ := w.fits
  have hs := hn ρ u w.row.2.1 hu
  let lam := min (((ρ.vx1 : ℝ) - 9) / w.one.N) (((ρ.vx2 : ℝ) - 9) / w.two.N)
  refine Ring.resid2_psd (fun (u : Digits ρ) a => u.poly a) w.lib w.same.2.2.2.1 w.same.2.2.2.2.1 (lam := lam)
    (lt_min (div_pos (by linarith) n1) (div_pos (by linarith) n2)) ?_ ?_ u
    (specOk_mono hs (le_min ((le_div_iff₀ n1).2 l1) ((le_div_iff₀ n2).2 l2)))
  · rw [Real.sq_sqrt n1.le, Real.sq_sqrt (by linarith)]
    exact (le_div_iff₀ n1).1 (min_le_left _ _)
  · rw [Real.sq_sqrt n2.le, Real.sq_sqrt (by linarith)]
    exact (le_div_iff₀ n2).1 (min_le_right _ _)
theorem card_ix : Fintype.card (Ix 8 7) ≤ 3840 := by rw [Ring.card_Ix]
theorem lift_blind (hc : Challenges) (A : Mat) (q : Fin n → (Fin ρ.m → Pair) × (Fin ρ.K → Digits ρ)) :
    ((unif _).bind fun y => lift (n := n) gad w true A y q) = (unif _).bind fun y => lift gad w false A y q := by
  have h := (hc (Ix 8 7) (Vec 8 Fq) (Fin ρ.K) (Digits ρ) ρ.m n (bar A) w.lib (blk 8 7 √w.one.Z √w.two.Z)
    (fun u a => mulZ 8 7 (u.poly a)) (fun u => narrow u = true) (gad A)
    (fun θ => (fun a => ix ((q θ).1 a), (q θ).2)) card_ix w.room).2
  have := congrArg (PMF.map fun p => (p.1, fun θ k => ix.symm (p.2 θ k))) h
  rwa [PMF.map_bind, PMF.map_bind] at this

variable {Y Cn M : Type} [Fintype Y] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype M] (p : Play ρ n Y Cn M)
theorem hop_hinted (hc : Challenges) (hn : Narrows) : (hop gad w p).Hinted (sampled gad w) (hintFactor ρ) := by
  intro b A q θ hq
  obtain ⟨-, s1, -, f1, -⟩ := w.fits.1.lib
  obtain ⟨-, s2, -, f2, -⟩ := w.fits.2.lib
  have z1 := w.fits.1.room.1
  have z2 := w.fits.2.room.1
  have h := within_map ((hc (Ix 8 7) (Vec 8 Fq) (Fin ρ.K) (Digits ρ) ρ.m n (bar A) w.lib (blk 8 7 √w.one.Z √w.two.Z)
    (fun u a => mulZ 8 7 (u.poly a)) (fun u => narrow u = true) (if b then gad A else 0)
    (fun θ => (fun a => ix ((q θ).1 a), (q θ).2)) card_ix w.room).1 θ hq (w.resid hn _ hq))
    fun x => (x.1, fun k => ix.symm (x.2 k))
  rw [Fintype.card_fin, ← piPMF_map, w.same.2.1, w.same.2.2.2.1, pi_gauss s1 s2, pi_gauss (by linarith) (by linarith),
    pi_gauss (s₁ := √ρ.vx1) (by linarith) (by linarith)] at h
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, bar_ix, ← ix_add, ← ix_mix,
    Equiv.symm_apply_apply] at h
  simp only [sampled, lift, PMF.map_bind, PMF.map_comp, Function.comp_def]
  cases b <;> exact h
end Rime.Lemmas.OneRound.Tok
