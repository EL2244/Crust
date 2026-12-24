import Wrapped.Statement
import Nunatak.Proof.Mask.Top
/-! # The two-of-three signer as a wrapped preprocessing

A nonce's public output is its rounding `g`. An attempt draws its hidden nonce piece among those with that rounding and its
hidden attempt piece uniformly, when its message comes. Its view is `(w₁, ψ', ψ)`, of which `w₁` and `ψ'` are shown with the
message and `ψ` at the opening, with the hidden piece's dither and attempt piece if the test passes. The four properties
follow from `OneLaw`, `UniformView` and the count of passing views. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- A hidden nonce piece drawn among those with the rounding `g`. -/
def drawnTo (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : PMF NoncePiece :=
  given (unif NoncePiece) fun x => gOf (update X J x) = g

/-- The two-of-three signer's preprocessing and attempt. -/
abbrev prep : Wrapped.Prep where
  Kn := Piece × (Piece → NoncePiece)
  Pub := Vec 5 (ZMod 8)
  Arg := Piece → AttemptPiece
  View := View
  Rel := Rel
  Early := Vec 6 (ZMod 16) × Vec 6 Fq
  Late := Vec 5 Fq
  pub k := (unif NoncePiece).map fun x => gOf (update k.2 k.1 x)
  zero := 0
  early v := (v.1, v.2.1)
  late v := v.2.2
  high v := v.1
  Passes _ _ := Passes
  masks := maskKey
  view H A s k g P mu b := (drawnTo k.1 k.2 g).bind fun x => (unif AttemptPiece).bind fun p =>
    (law (outcome (fixedHash H) A s (update k.2 k.1 x) (update (fun K => maskImage A (P K)) k.1 b)
      (update (fun K => dither'Of (P K)) k.1 (dither'Of p)) mu)).map Prod.fst
  real H A s k g P mu := law (attempt (fixedHash H) A s k.1 k.2 g P mu)
  fit H A t k g P σ := law (fit (fixedHash H) A t k.1 k.2 g P σ)

theorem chal_eq (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Wrapped.chal H mu w1 = cOf H mu w1 := rfl

theorem law_outcome_wrapped (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq)
    (u : Piece → Vec 6 (Fin 16)) (mu : Bytes) : law (outcome (fixedHash H) A s X b u mu) =
      PMF.pure ((w1Of (x's A X b u), psi'Of (x's A X b u) (cOf H mu (w1Of (x's A X b u))) s,
        psiOf X (cOf H mu (w1Of (x's A X b u))) s), ctOf H mu (w1Of (x's A X b u)), cOf H mu (w1Of (x's A X b u))) := by
  simp only [outcome, challengeOf_fixedG, pure_bind]
  exact Gyre.Online.law_pure _

/-- The masks and a fresh dither have the law of a uniform attempt piece's `A m - m'` and dither. -/
theorem mean_maskKey_dither (A : Mat) (h : Vec 6 Fq → Vec 6 (Fin 16) → ℝ≥0∞) :
    (mean maskKey fun e => mean (unif AttemptPiece) fun p => h (image A e) (dither'Of p)) =
      mean (unif AttemptPiece) fun p => h (maskImage A p) (dither'Of p) := by
  rw [maskKey, mean_map', mean_unif_prod, mean_unif_prod]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_unif_prod]
  refine congrArg _ (funext fun m' => ?_)
  exact mean_dither' fun u => h (maskImage A (m, m', u)) u

theorem prep_real (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (mu : Bytes) : prep.real H A s (J, X) g P mu = law (attempt (fixedHash H) A s J X g P mu) :=
  rfl
theorem prep_view (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (mu : Bytes) (b : Vec 6 Fq) : prep.view H A s (J, X) g P mu b =
      (drawnTo J X g).bind fun x => (unif AttemptPiece).bind fun p =>
        (law (outcome (fixedHash H) A s (update X J x) (update (fun K => maskImage A (P K)) J b)
          (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)).map Prod.fst := rfl

theorem prep_masks : prep.Masks := by
  intro H A s k g P mu
  obtain ⟨J, X⟩ := k
  refine ⟨ext_mean fun φ => ?_, fun r hr hn => ?_⟩
  · change mean ((law (attempt (fixedHash H) A s J X g P mu)).map fun r => (r.1.1, r.2.isSome)) φ =
      mean ((maskKey.bind fun e => (drawnTo J X g).bind fun x => (unif AttemptPiece).bind fun p =>
        (law (outcome (fixedHash H) A s (update X J x) (update (fun K => maskImage A (P K)) J (image A e))
          (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)).map Prod.fst).map
            fun v => (v, decide (Passes (image A s) (Wrapped.chal H mu v.1) v))) φ
    simp only [mean_map]
    unfold attempt
    simp only [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind, mean_map]
    conv_rhs => rw [mean_comm]
    refine congrArg _ (funext fun x => ?_)
    have e := mean_maskKey_dither A fun b u => mean (law (outcome (fixedHash H) A s (update X J x)
      (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J u) mu)) fun o =>
        φ (o.1, decide (Passes (image A s) (Wrapped.chal H mu o.1.1) o.1))
    simp only at e ⊢
    rw [e]
    refine congrArg _ (funext fun p => ?_)
    rw [settle, Gyre.Online.law_bind, mean_bind, hidden_update, dither'_update, law_outcome_wrapped, mean_pure, mean_pure]
    rw [Gyre.Online.law_pure, mean_pure]
    dsimp only
    simp only [chal_eq]
    split_ifs with hp <;> simp [hp]
  · change r ∈ (law (attempt (fixedHash H) A s J X g P mu)).support at hr
    have hl : Leaves (fun r : Shown × Option Sig => r.2 = none → r.1.2 = none) (attempt (fixedHash H) A s J X g P mu) := by
      refine leaves_bind_all _ fun x => leaves_bind_all _ fun p => leaves_bind_all _ fun o => ?_
      obtain ⟨v, ct, c⟩ := o
      by_cases hp : Passes (image A s) c v
      · exact fun h => by simp [hp] at h
      · exact fun _ => by simp [hp]
    exact support_law_of_leaves hl r hr hn

theorem prep_uniform (hu : UniformView) : prep.Uniform := by
  intro H A s k g P mu
  obtain ⟨J, X⟩ := k
  change (unif (Vec 6 Fq)).bind (fun b => (drawnTo J X g).bind fun x => (unif AttemptPiece).bind fun p =>
    (law (outcome (fixedHash H) A s (update X J x) (update (fun K => maskImage A (P K)) J b)
      (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)).map Prod.fst) = unif View
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map]
  rw [mean_comm]
  have e2 : ∀ x, (mean (unif (Vec 6 Fq)) fun b => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s
      (update X J x) (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu))
        fun o => φ o.1) =
      mean (unif (Vec 6 Fq × Vec 6 (Fin 16))) fun bu => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J (bu.1 + 0)) (update (fun K => dither'Of (P K)) J bu.2) mu)) fun o => φ o.1 := by
    intro x
    rw [mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    simp only [add_zero]
    exact mean_dither' fun u => mean (law (outcome (fixedHash H) A s (update X J x)
      (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J u) mu)) fun o => φ o.1
  simp only [e2]
  have e3 := congrArg (mean · fun o : View × Bytes × (Fin 256 → ℤ) => φ o.1)
    (hu H A s J X g (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) 0 mu)
  simp only [mean_bind, mean_map] at e3
  exact e3

theorem prep_fit (ho : OneLaw) : prep.Fit := by
  intro H A s k g P mu x σ h1 h2
  obtain ⟨J, X⟩ := k
  change law (attempt (fixedHash H) A s J X g P mu) (x, some σ) = .ofReal Gyre.Online.kappa *
    (law (Stock.attempt (fixedHash H) 55 A s mu) (some σ) * law (fit (fixedHash H) A (image A s) J X g P σ) (some x))
  have h := ho H A s J X g P mu x σ h1 h2
  dsimp only at h
  rw [Gyre.Online.pr_eq_law, Gyre.Online.pr_eq_law] at h
  have l : law ((· = (x, some σ)) <$> attempt (fixedHash H) A s J X g P mu) True =
      law (attempt (fixedHash H) A s J X g P mu) (x, some σ) := by
    rw [← mean_ind_true, Gyre.Online.law_map, mean_map]; exact mean_ind_eq _ _
  have r : law (do
      let answer ← Stock.attempt (fixedHash H) 55 A s mu
      pure (answer = some σ ∧ (← fit (fixedHash H) A (image A s) J X g P σ) = some x)) True =
      law (Stock.attempt (fixedHash H) 55 A s mu) (some σ) * law (fit (fixedHash H) A (image A s) J X g P σ) (some x) := by
    rw [← mean_ind_true, Gyre.Online.law_bind, mean_bind, ← mean_ind_eq, ← mean_mul_const]
    refine congrArg _ (funext fun o => ?_)
    rw [Gyre.Online.law_bind, mean_bind, ← mean_ind_eq, ← mean_mul]
    refine congrArg _ (funext fun f => ?_)
    rw [Gyre.Online.law_pure, mean_pure, ind_and]
  rw [l, r] at h
  have k0 : 0 ≤ Gyre.Online.kappa := by unfold Gyre.Online.kappa; positivity
  have fin : law (Stock.attempt (fixedHash H) 55 A s mu) (some σ) * law (fit (fixedHash H) A (image A s) J X g P σ) (some x) ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ (x, some σ)), h, ENNReal.ofReal_mul k0, ENNReal.ofReal_toReal fin]

theorem prep_rare : prep.Rare := fun _ _ t cf => (passes_le t cf).trans (by
  have a : (157 : ℝ≥0∞) / 1000 = .ofReal (157 / 1000) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have b : (19 : ℝ≥0∞) / 100 = .ofReal (19 / 100) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [a, b]; exact ENNReal.ofReal_le_ofReal (by norm_num))

end Nunatak
