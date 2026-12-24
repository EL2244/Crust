import Nunatak.Band.Proof.OneLaw.Backward
import Nunatak.Proof.OneLaw.Count
/-! # One distribution

Fix the hidden dither and the offsets, which the attempt and Fit draw alike. The attempt draws the hidden nonce piece
among the `q^1280` that give the rounding `g` (coverage at precision 17). The stock side draws its nonce from a box of
`2^(20·1280)` points and Fit draws the dither of the hidden nonce piece from `8^1280`. The map from the hidden nonce piece to
its nonce and its dither is one to one, and it matches the accepted draws with the stock draws that sign and fit (forward
and backward). So the two sides count the same draws, over spaces whose sizes differ by the factor
`κ₀ = (2^23/q)^1280`. -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common
open Finset hiding image
open Nunatak (mean_given_unif ratio_eq boxPair_injective passOut_range cards sum_top_update dither_apply)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (passOut pass pass_eq pr_eq_law kappa card_eq_of_images mean_unif_ind fromBox mean_boxInt
  fromBox_range exists_fromBox)
open scoped BigOperators ENNReal

variable {α β γ δ : Type}

/-- Three nested means in another order. -/
theorem mean_comm3 (p1 : PMF α) (p2 : PMF β) (p3 : PMF γ) (g : α → β → γ → ℝ≥0∞) :
    mean p1 (fun a => mean p2 fun b => mean p3 fun c => g a b c) =
      mean p2 fun b => mean p3 fun c => mean p1 fun a => g a b c := by
  rw [mean_comm]
  congr 1
  funext b
  rw [mean_comm]

/-- The nonce of an attempt for a rounding `g` given in advance. -/
def nonceAt (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) : Vec 5 Fq :=
  modq fun i => (∑ K, top (X K) i) - 2 * G * ((g i).val : ℤ) - G

/-- A hidden nonce piece is fixed by its nonce and its dither. -/
theorem nonceAt_injective (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) (J : Piece) :
    Injective fun x : NoncePiece => (nonceAt g (update X J x), dither x) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  funext i
  have e1 := congrFun h1 i
  have e2 := congrArg ZMod.val (congrFun h2 i)
  simp only [nonceAt, modq] at e1
  obtain ⟨n, hn⟩ := Common.Regularity.dvd_of_cast e1
  rw [sum_top_update, sum_top_update] at hn
  rw [dither_apply, dither_apply] at e2
  have ha := ZMod.val_lt (a i)
  have hb := ZMod.val_lt (b i)
  simp only [top] at hn
  refine ZMod.val_injective _ ?_
  simp only [q] at *
  omega

/-- The count for a fixed hidden dither and fixed offsets. -/
theorem oneLaw_count {H : Bytes → Out} {A : Mat} {s : Pair} {n : Named} {mu : Bytes} {xs : Shown} {σ : Sig}
    {u : Dither} {ζ : Offsets} (hs : Gyre.Online.Short s) :
    mean (given (unif NoncePiece) fun xJ => gOf (update n.X n.J xJ) = n.g)
        (fun xJ => ind (settleOut H A s n xJ u ζ mu = (xs, some σ))) =
      ENNReal.ofReal kappa * mean (boxInt 5 (-524287) 1048575) fun y => mean (unif (Vec 5 (ZMod 8))) fun d =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) n σ d u ζ = some xs) := by
  have hf : #{a : NoncePiece | gOf (update n.X n.J a) = n.g} = q ^ 1280 := by convert card_nonceFiber n.J n.X n.g
  rw [mean_given_unif _ _ (by rw [hf]; positivity), hf, mean_boxInt,
    ← mean_unif_prod (fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) =>
      ind (passOut H A s mu (modq (fromBox (-524287) v.1)) = some σ ∧ fitOut H A (image A s) n σ v.2 u ζ = some xs)),
    mean_unif_ind, cards,
    card_eq_of_images (g := fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) => (modq (fromBox (-524287) v.1), v.2))
      (j := fun xJ : NoncePiece => (nonceAt n.g (update n.X n.J xJ), dither xJ))
      (p' := fun xJ => gOf (update n.X n.J xJ) = n.g ∧ settleOut H A s n xJ u ζ mu = (xs, some σ))
      boxPair_injective (nonceAt_injective n.g n.X n.J) ?fwd ?bwd]
  · have hk : ENNReal.ofReal kappa ≠ 0 := (ENNReal.ofReal_pos.2 (by unfold kappa; positivity)).ne'
    rw [Nat.cast_pow]
    exact ratio_eq _ _ _ hk ENNReal.ofReal_ne_top
  case fwd =>
    rintro xJ ⟨hfib, hset⟩
    obtain ⟨h1, h2⟩ := forward hs hfib hset
    obtain ⟨v, hv⟩ := exists_fromBox (lo' := -524287) (w := 1048575)
      (y := centred (nonceOf (update n.X n.J xJ))) fun i => by have := passOut_range hs h1 i; omega
    have hm : modq (fromBox (-524287) v) = nonceOf (update n.X n.J xJ) := by rw [hv, modq_centred]
    refine ⟨(v, dither xJ), ?_, ?_, h2⟩
    · dsimp only
      rw [hm, show nonceOf (update n.X n.J xJ) = nonceAt (gOf (update n.X n.J xJ)) (update n.X n.J xJ) from rfl, hfib]
    · dsimp only; rw [hm]; exact h1
  case bwd =>
    rintro ⟨v, d⟩ ⟨h1, h2⟩
    obtain ⟨xJ, hg, hn, hd, hset⟩ := backward hs (y := fromBox (-524287) v)
      (fun i => by have := fromBox_range (-524287) v i; omega) h1 h2
    refine ⟨xJ, ?_, hg, hset⟩
    show (nonceAt n.g (update n.X n.J xJ), dither xJ) = (modq (fromBox (-524287) v), d)
    rw [← hg]
    exact Prod.ext hn hd

/-- `OneLaw` on masses. -/
theorem oneMass (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes) (xs : Shown) (σ : Sig)
    (hs : Gyre.Online.Short s) :
    law (attempt (fixedHash H) A s n mu) (xs, some σ) =
      ENNReal.ofReal kappa * (pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) n σ) (some xs)) := by
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (law (fit ..)), law_attempt, pass_eq, law_fit]
  simp only [mean_bind, mean_pure]
  rw [mean_comm3]
  simp only [oneLaw_count hs, ind_and, mean_mul, mean_mul_const]
  rw [← mean_comm3 (unif (Vec 5 (ZMod 8))) (unif Dither) n.draw]

/-- **One distribution** (`OneLaw`). -/
theorem oneLaw : OneLaw := by
  intro H A s n mu x σ h1 h2
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, Gyre.Online.law_map, mean_map, mean_ind_eq,
    oneMass H A s n mu x σ ⟨h1, h2⟩, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  simp only [Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const,
    mean_ind_eq]
  rfl
end Nunatak.Band
