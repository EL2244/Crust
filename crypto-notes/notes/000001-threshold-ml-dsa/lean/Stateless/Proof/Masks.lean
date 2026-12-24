import Stateless.Statement.Attempt
import Common.Tools.Mean
/-! # An attempt reads its masks only through `A m - m'`

The true attempt draws the lacking attempt piece `(m, m', u')` uniformly. Its view reads the masks only through
`A m - m'`, and the dither `u'` is drawn apart from them, so the view and the verdict have the law of the view on a
true `b = A m - m'` beside a fresh dither. A rejected attempt opens nothing. -/
noncomputable section
namespace Stateless
open Classical Function Common
open Nunatak (NoncePiece View cOf)
open scoped ENNReal

/-- Setting the lacking attempt piece sets its image `A m - m'`. -/
theorem maskImage_update (A : Mat) (P : Party → AttemptPiece) (J : Party) (p : AttemptPiece) :
    (fun j => maskImage A (update P J p j)) = update (fun j => maskImage A (P j)) J (maskImage A p) := by
  funext j
  by_cases h : j = J
  · subst h; simp
  · simp [h]

/-- Setting the lacking attempt piece sets its dither. -/
theorem dither'_update (P : Party → AttemptPiece) (J : Party) (p : AttemptPiece) :
    (fun j => (update P J p j).2.2) = update (fun j => (P j).2.2) J p.2.2 := by
  funext j
  by_cases h : j = J
  · subst h; simp
  · simp [h]

/-- What an attempt shows, read through `viewOn`: its view, and whether it passed. -/
theorem settle_view (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (p : AttemptPiece) (mu : Bytes) :
    (settle H A s J X (update P J p) mu).1.1 = viewOn H A s J X P mu (maskImage A p) p.2.2 ∧
      (settle H A s J X (update P J p) mu).2.isSome = decide (Passes (image A s)
        (cOf H mu (viewOn H A s J X P mu (maskImage A p) p.2.2).1) (viewOn H A s J X P mu (maskImage A p) p.2.2)) := by
  unfold settle viewOn
  simp only [maskImage_update, dither'_update]
  split_ifs with h <;> simp [h]

/-- The masks and a fresh dither have the law of a uniform attempt piece's `A m - m'` and dither. -/
theorem mean_maskImage_dither (A : Mat) (h : Vec 6 Fq → Vec 6 (Fin 16) → ℝ≥0∞) :
    (mean (unif AttemptPiece) fun p => mean (unif (Vec 6 (Fin 16))) (h (maskImage A p))) =
      mean (unif AttemptPiece) fun p => h (maskImage A p) p.2.2 := by
  rw [mean_unif_prod, mean_unif_prod]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_unif_prod, mean_unif_prod]
  refine congrArg _ (funext fun m' => ?_)
  show (mean (unif (Vec 6 (Fin 16))) fun _ => mean (unif (Vec 6 (Fin 16))) (h (maskImage A (m, m', 0)))) =
    mean (unif (Vec 6 (Fin 16))) fun b => h (maskImage A (m, m', 0)) b
  rw [mean_const]

/-- **The masks** are read only through `A m - m'`, and a rejected attempt opens nothing. -/
theorem masks : prep.Masks := by
  intro H A s k g P mu
  obtain ⟨J, X⟩ := k
  refine ⟨ext_mean fun φ => ?_, fun r hr hn => ?_⟩
  · change mean (((drawGiven J X g).bind fun x => (unif AttemptPiece).map fun p =>
        settle H A s J (update X J x) (update P J p) mu).map fun r => (r.1.1, r.2.isSome)) φ =
      mean ((maskKey.bind fun e => (drawGiven J X g).bind fun x => (unif (Vec 6 (Fin 16))).map fun u =>
        viewOn H A s J (update X J x) P mu (image A e) u).map
          fun v => (v, decide (Passes (image A s) (Wrapped.chal H mu v.1) v))) φ
    simp only [mean_map, mean_bind, maskKey]
    conv_rhs => rw [mean_comm]
    refine congrArg _ (funext fun x => ?_)
    refine (congrArg _ (funext fun p => ?_)).trans (mean_maskImage_dither A fun b u =>
      φ (viewOn H A s J (update X J x) P mu b u, decide (Passes (image A s)
        (Wrapped.chal H mu (viewOn H A s J (update X J x) P mu b u).1) (viewOn H A s J (update X J x) P mu b u)))).symm
    obtain ⟨h1, h2⟩ := settle_view H A s J (update X J x) P p mu
    rw [h1, h2]
    rfl
  · change r ∈ ((drawGiven J X g).bind fun x => (unif AttemptPiece).map fun p =>
        settle H A s J (update X J x) (update P J p) mu).support at hr
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    revert hn
    unfold settle
    dsimp only
    split_ifs <;> simp
end Stateless
