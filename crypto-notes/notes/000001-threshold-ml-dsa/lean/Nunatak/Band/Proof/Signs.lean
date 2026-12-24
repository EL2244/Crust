import Nunatak.Band.Proof.Facts
import Nunatak.Proof.Signs.Pass
/-! # An accepted attempt is a stock pass that signs

Under a fixed hash an attempt whose hidden values are all fixed has one outcome. If its test passes, the parts sum to `ψ`
and `ψ'`, so these lie in the windows, and the facts of a stock pass hold on the attempt's nonce. The low bits lie between
the bounds of the arcs that the test reads, so at most 55 coefficients take a hint. So the stock pass on the nonce signs
with the attempt's own signature (`StockPass`), and the stock verifier accepts it (`Signs`). -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open LowerBounds.Exact (fixedHash law)
open Gyre.Online (law_bind law_pure law_sample pr_eq_law passOut cOf ctOf)
open scoped BigOperators

/-- The outcome of `settle` under a fixed hash. -/
def settleOut (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets)
    (mu : Bytes) : Shown × Option Sig :=
  let X := update n.X n.J x
  let u := update n.u n.J u
  let w1 := highOf A X u
  let c := cOf H mu w1
  let v : View := (w1, psi'Of (commit A X u) c s, psiOf X c s)
  let out := shownOf (image A s) c n.J (n.parts A c v) ζ w1 (ditherInt (u 2))
  (out, out.2.map fun _ =>
    signature A (image A s) (ctOf H mu w1) c (gOf X) v (ditherSum fun K => dither (X K)) 0)

theorem settle_fixed (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets)
    (mu : Bytes) : settle (fixedHash H) A s n x u ζ mu = pure (settleOut H A s n x u ζ mu) := rfl

/-- The dithers of the three pieces sum to `u'_C` plus at most 30. -/
theorem dSum_range (u : Piece → Dither) (k : Fin (6 * 256)) :
    ditherInt (u 2) k ≤ dSum u k ∧ dSum u k ≤ ditherInt (u 2) k + 30 := by
  have h0 := (u 0 k).isLt
  have h1 := (u 1 k).isLt
  simp only [dSum, ditherInt, Fin.sum_univ_three]
  omega

/-- An accepted test on the parts of an attempt's view: the view's `ψ` and `ψ'` lie in the windows, the facts of a stock
pass hold, and at most 55 coefficients take a hint. -/
structure Accepted (A : Mat) (s : Pair) (X : Piece → NoncePiece) (u : Piece → Dither) (c : Fin 256 → ℤ) : Prop where
  facts : Facts A s X u c
  few : #{k | highBits (A.app (nonceOf X) - scale c (modq s.2) + scale c (modq (low (image A s)))) k ≠
    highOf A X u k} ≤ 55

/-- **An accepted test gives a stock pass.** -/
theorem accepted {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither} {c : Fin 256 → ℤ} {J : Piece}
    {known : Piece → ModPair} {ζ : Offsets} (hb : Gyre.Online.Bounds c s (image A s))
    (h : (shownOf (image A s) c J (complete J known (psiOf X c s, psi'Of (commit A X u) c s)) ζ (highOf A X u)
      (ditherInt (u 2))).2 ≠ none) : Accepted A s X u c := by
  have w := windows_of_accepts h
  rw [sum_complete] at w
  have F := facts hb w.1 w.2
  refine ⟨F, ?_⟩
  rw [shownOf_eq] at h
  dsimp only at h
  split_ifs at h with ok
  · have e := few_hints (ρ := lowBits (A.app (nonceOf X) - scale c (modq s.2))) (U := dSum u) ok
      (by rw [sum_complete]) F.psi' (dSum_range u)
    refine le_trans (card_le_card fun k hk => ?_) e
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    rw [Common.Regularity.highBits_apply, F.split k] at hk
    exact hk
  · exact absurd rfl h

/-- The signature of an accepted attempt is the stock pass's triple on its nonce. -/
theorem Accepted.signature_eq {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither} {c : Fin 256 → ℤ}
    (F : Accepted A s X u c) (ct : Bytes) :
    signature A (image A s) ct c (gOf X) (highOf A X u, psi'Of (commit A X u) c s, psiOf X c s)
      (ditherSum fun K => dither (X K)) 0 =
    ⟨ct, nonceOf X + scale c (modq s.1), makeHint (-scale c (modq (low (image A s))))
      (A.app (nonceOf X) - scale c (modq s.2) + scale c (modq (low (image A s))))⟩ := by
  unfold signature
  dsimp only
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
  rw [F.facts.read, Gyre.Online.rounded_key, Gyre.Online.rest_eq, Gyre.Online.makeHint_eq, F.facts.high]

theorem Accepted.weight_le {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither} {c : Fin 256 → ℤ}
    (F : Accepted A s X u c) : weight (makeHint (-scale c (modq (low (image A s))))
      (A.app (nonceOf X) - scale c (modq s.2) + scale c (modq (low (image A s))))) ≤ 55 := by
  simpa only [weight, Gyre.Online.makeHint_eq, F.facts.high, decide_eq_true_eq] using F.few

/-- The stock pass on the nonce of an accepted attempt signs with the attempt's signature. -/
theorem Accepted.pass {H : Bytes → Out} {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither}
    {mu : Bytes} (F : Accepted A s X u (cOf H mu (highOf A X u))) :
    passOut H A s mu (nonceOf X) = some (signature A (image A s) (ctOf H mu (highOf A X u)) (cOf H mu (highOf A X u))
      (gOf X) (highOf A X u, psi'Of (commit A X u) (cOf H mu (highOf A X u)) s, psiOf X (cOf H mu (highOf A X u)) s)
      (ditherSum fun K => dither (X K)) 0) := by
  unfold Gyre.Online.passOut
  dsimp only
  rw [F.facts.nonce]
  exact (if_pos ⟨F.facts.short, F.facts.small, F.facts.carry, F.weight_le⟩).trans (congrArg some (F.signature_eq _).symm)

/-- The outcome of an accepted attempt, read off `settleOut`. -/
theorem settleOut_some {H : Bytes → Out} {A : Mat} {s : Pair} {n : Named} {x : NoncePiece} {u : Dither} {ζ : Offsets}
    {mu : Bytes} {σ : Sig} (hs : Gyre.Online.Short s) (h : (settleOut H A s n x u ζ mu).2 = some σ) :
    Accepted A s (update n.X n.J x) (update n.u n.J u) (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) ∧
      σ = signature A (image A s) (ctOf H mu (highOf A (update n.X n.J x) (update n.u n.J u)))
        (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) (gOf (update n.X n.J x))
        (highOf A (update n.X n.J x) (update n.u n.J u),
          psi'Of (commit A (update n.X n.J x) (update n.u n.J u)) (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) s,
          psiOf (update n.X n.J x) (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) s)
        (ditherSum fun K => dither (update n.X n.J x K)) 0 := by
  unfold settleOut at h
  dsimp only at h
  rcases e : (shownOf (image A s) (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) n.J
    (n.parts A (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u)))
      (highOf A (update n.X n.J x) (update n.u n.J u),
        psi'Of (commit A (update n.X n.J x) (update n.u n.J u)) (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) s,
        psiOf (update n.X n.J x) (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) s)) ζ
    (highOf A (update n.X n.J x) (update n.u n.J u)) (ditherInt (update n.u n.J u 2))).2 with _ | ψ
  · rw [e] at h; cases h
  · rw [e, Option.map_some] at h
    refine ⟨accepted (J := n.J) (known := fun K => part A n.g K (n.X K) (n.u K)
      (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) (n.key K)) (ζ := ζ) (Gyre.Online.bounds _ hs _) ?_,
      (Option.some.inj h).symm⟩
    exact fun h' => Option.some_ne_none ψ (e.symm.trans h')

/-- A stock pass on the nonce of an accepted attempt gives the attempt's signature. -/
theorem passOut_of_settle {H : Bytes → Out} {A : Mat} {s : Pair} {n : Named} {x : NoncePiece} {u : Dither}
    {ζ : Offsets} {mu : Bytes} {σ : Sig} (hs : Gyre.Online.Short s) (h : (settleOut H A s n x u ζ mu).2 = some σ) :
    passOut H A s mu (nonceOf (update n.X n.J x)) = some σ := by
  obtain ⟨F, rfl⟩ := settleOut_some hs h
  exact F.pass

/-- **An accepted attempt is a stock pass**. -/
theorem stockPass : StockPass := by
  intro H A s n x u ζ mu h1 h2
  rw [pr_eq_law, law_bind, settle_fixed, law_pure, PMF.pure_bind]
  rcases e : (settleOut H A s n x u ζ mu).2 with _ | σ
  · simp [law_pure]
  · rw [Option.elim_some, law_bind, Nunatak.stockOn_fixed, law_pure, PMF.pure_bind, law_pure,
      passOut_of_settle ⟨h1, h2⟩ e]
    simp

/-- **Every accepted attempt gives a signature that the stock verifier accepts.** -/
theorem signs : Signs := by
  intro H a s n m h1 h2
  dsimp only
  rw [pr_eq_law, show digest (fixedHash H) (PK.of a (image a.2 s)) m =
    pure (Gyre.Online.muOf H (.of a (image a.2 s)) m) from rfl, pure_bind, law_bind]
  have hall : ∀ r ∈ (law (attempt (fixedHash H) a.2 s n (Gyre.Online.muOf H (.of a (image a.2 s)) m))).support,
      law (r.2.elim (pure True) (accepts (fixedHash H) 55 (PK.of a (image a.2 s)) m)) = PMF.pure True := by
    intro r hr
    simp only [attempt, law_bind, law_sample, settle_fixed, law_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hr
    obtain ⟨x, -, u, -, ζ, -, rfl⟩ := hr
    rcases e : (settleOut H a.2 s n x u ζ (Gyre.Online.muOf H (.of a (image a.2 s)) m)).2 with _ | σ
    · simp [law_pure]
    · rw [Option.elim_some, Gyre.Online.passOut_valid ⟨h1, h2⟩ (passOut_of_settle ⟨h1, h2⟩ e), law_pure]
  rw [← mean_ind_true, mean_bind, mean_congr _ (g' := fun _ => 1) fun r hr => by rw [hall r hr, mean_pure, ind_true],
    mean_const]
  simp
end Nunatak.Band
