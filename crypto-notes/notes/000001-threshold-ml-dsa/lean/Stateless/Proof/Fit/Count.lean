import Stateless.Proof.Draw
import Stateless.Statement.Attempt
import Nunatak.Proof.OneLaw.Count
import Stateless.Proof.Signs.Pass
/-! # One distribution: the count (Lemma 3)

Fix the lacking attempt piece. The attempt draws the lacking nonce piece among the `q^1280` that give the rounding `g`
(coverage). The stock side draws its nonce from a box of `2^(20·1280)` points, and Fit draws the dither from `8^1280`. The map
from the lacking nonce piece to its nonce and its dither is one to one, and it matches the accepted draws with the stock draws
that sign and fit (the forward and backward directions). So the two sides count the same draws, over spaces whose sizes
differ by the factor `κ = (2^23/q)^1280`. The forward direction is `forward`; the backward one is a premise here, which `Fit.Backward` proves. -/
noncomputable section
namespace Stateless
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (law fixedHash)
open Nunatak (G NoncePiece View top dither dither_apply mean_given_unif ratio_eq boxPair_injective passOut_range
  cards)
open Gyre.Online (passOut pass pass_eq kappa card_eq_of_images mean_unif_ind fromBox mean_boxInt fromBox_range
  exists_fromBox)
open scoped BigOperators ENNReal

/-- The nonce of an attempt for a rounding `g` given in advance. -/
def nonceAt (g : Vec 5 (ZMod 8)) (X : Party → NoncePiece) (P : Party → AttemptPiece) : Vec 5 Fq :=
  modq fun i => (∑ j, (top (X j) i - maskOf (P j) i)) - 2 * G * ((g i).val : ℤ) - G

theorem nonceOf_eq (X : Party → NoncePiece) (P : Party → AttemptPiece) : nonceOf X P = nonceAt (gOf X) X P := rfl

theorem sum_top_update (X : Party → NoncePiece) (J : Party) (x : NoncePiece) (i : Fin (5 * 256)) :
    ∑ j, top (update X J x j) i = top x i + ∑ j ∈ univ \ {J}, top (X j) i := by
  rw [← Finset.sum_update_of_mem (mem_univ J) (fun j => top (X j) i) (top x i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = J
  · subst h; simp
  · simp [h]

/-- A lacking nonce piece is fixed by its nonce and its dither. -/
theorem nonceAt_injective (g : Vec 5 (ZMod 8)) (X : Party → NoncePiece) (P : Party → AttemptPiece) (J : Party) :
    Injective fun x : NoncePiece => (nonceAt g (update X J x) P, dither x) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  funext i
  have e1 := congrFun h1 i
  have e2 := congrArg ZMod.val (congrFun h2 i)
  simp only [nonceAt, modq] at e1
  obtain ⟨n, hn⟩ := Common.Regularity.dvd_of_cast e1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_top_update, sum_top_update] at hn
  rw [dither_apply, dither_apply] at e2
  have ha := ZMod.val_lt (a i)
  have hb := ZMod.val_lt (b i)
  simp only [top] at hn
  refine ZMod.val_injective _ ?_
  simp only [q] at *
  omega

/-- The backward direction, as a premise: a stock pass on a nonce of the box that signs, and Fit's draws that rebuild a
passing view from its signature, come from one lacking nonce piece with the rounding `g`. -/
def Backward : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (g : Vec 5 (ZMod 8)) (P : Party → AttemptPiece) (mu : Bytes) (x : View × Option Rel) (σ : Sig) (y : Vec 5 ℤ)
    (u : Vec 5 (ZMod 8)) (p : AttemptPiece), Gyre.Online.Short s → (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) →
  passOut H A s mu (modq y) = some σ → fitOut H A (image A s) J X g P σ u p = some x →
    ∃ xJ : NoncePiece, gOf (update X J xJ) = g ∧ nonceOf (update X J xJ) (update P J p) = modq y ∧ dither xJ = u ∧
      settle H A s J (update X J xJ) (update P J p) mu = (x, some σ)

/-- Fit reads the nonce's pieces and the attempt pieces only away from the lacking piece. -/
theorem fitOut_update (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Party) (X : Party → NoncePiece)
    (g : Vec 5 (ZMod 8)) (P : Party → AttemptPiece) (σ : Sig) (u : Vec 5 (ZMod 8)) (p : AttemptPiece)
    (x : NoncePiece) (p' : AttemptPiece) :
    fitOut H A t J (update X J x) g (update P J p') σ u p = fitOut H A t J X g P σ u p := by
  have e : update (fun j => dither (update X J x j)) J u = update (fun j => dither (X j)) J u := by
    funext j; by_cases h : j = J
    · subst h; simp
    · simp [h]
  unfold fitOut
  rw [e, update_idem]

section Count
variable (hb : Backward)
  (hc : ∀ (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)), #{x : NoncePiece | gOf (update X J x) = g} = q ^ 1280)
include hb hc

/-- The count for a fixed lacking attempt piece. -/
theorem fit_count {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {X : Party → NoncePiece}
    {g : Vec 5 (ZMod 8)} {P : Party → AttemptPiece} {mu : Bytes} {x : View × Option Rel} {σ : Sig} {p : AttemptPiece}
    (hs : Gyre.Online.Short s) :
    mean (drawGiven J X g) (fun xJ => ind (settle H A s J (update X J xJ) (update P J p) mu = (x, some σ))) =
      ENNReal.ofReal kappa * mean (boxInt 5 (-524287) 1048575) fun y => mean (unif (Vec 5 (ZMod 8))) fun u =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) J X g P σ u p = some x) := by
  have hq : #{a : NoncePiece | gOf (update X J a) = g} = q ^ 1280 := hc J X g
  rw [drawGiven_given, mean_given_unif _ _ (by rw [hq]; positivity), hq, mean_boxInt,
    ← mean_unif_prod (fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) =>
      ind (passOut H A s mu (modq (fromBox (-524287) v.1)) = some σ ∧ fitOut H A (image A s) J X g P σ v.2 p = some x)),
    mean_unif_ind, cards,
    card_eq_of_images (g := fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) => (modq (fromBox (-524287) v.1), v.2))
      (j := fun xJ : NoncePiece => (nonceAt g (update X J xJ) (update P J p), dither xJ))
      (p' := fun xJ => gOf (update X J xJ) = g ∧ settle H A s J (update X J xJ) (update P J p) mu = (x, some σ))
      boxPair_injective (nonceAt_injective g X _ J) ?fwd ?bwd]
  · have hk : ENNReal.ofReal kappa ≠ 0 := (ENNReal.ofReal_pos.2 (by unfold kappa; positivity)).ne'
    rw [Nat.cast_pow]
    exact ratio_eq _ _ _ hk ENNReal.ofReal_ne_top
  case fwd =>
    rintro xJ ⟨hfib, hset⟩
    obtain ⟨h1, h2⟩ := forward hs hset
    rw [hfib, update_self, update_self, fitOut_update] at h2
    obtain ⟨v, hv⟩ := exists_fromBox (lo' := -524287) (w := 1048575)
      (y := centred (nonceOf (update X J xJ) (update P J p))) fun i => by have := passOut_range hs h1 i; omega
    have hm : modq (fromBox (-524287) v) = nonceOf (update X J xJ) (update P J p) := by rw [hv, modq_centred]
    refine ⟨(v, dither xJ), ?_, ?_, h2⟩
    · dsimp only
      rw [hm, nonceOf_eq, hfib]
    · dsimp only; rw [hm]; exact h1
  case bwd =>
    rintro ⟨v, u⟩ ⟨h1, h2⟩
    obtain ⟨xJ, hg, hn, hd, hset⟩ := hb H A s J X g P mu x σ (fromBox (-524287) v) u p hs
      (fun i => by have := fromBox_range (-524287) v i; omega) h1 h2
    refine ⟨xJ, ?_, hg, hset⟩
    show (nonceAt g (update X J xJ) (update P J p), dither xJ) = (modq (fromBox (-524287) v), u)
    rw [← hg]
    exact Prod.ext hn hd

/-- **Fit** (Lemma 3), from the two directions and the count of the fiber. -/
theorem fit_of : prep.Fit := by
  intro H A s k g P mu x σ h1 h2
  change ((drawGiven k.1 k.2 g).bind fun xJ => (unif AttemptPiece).map fun p =>
      settle H A s k.1 (update k.2 k.1 xJ) (update P k.1 p) mu)
      (x, some σ) = .ofReal kappa * (pass H A s mu (some σ) * fit H A (image A s) k.1 k.2 g P σ (some x))
  generalize k.1 = J
  generalize k.2 = X
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (fit ..), pass_eq, fit_eq]
  simp only [mean_bind, mean_map, mean_pure]
  rw [mean_comm]
  simp only [fit_count hb hc (⟨h1, h2⟩ : Gyre.Online.Short s)]
  rw [mean_mul]
  congr 1
  rw [mean_unif_prod (fun up : Vec 5 (ZMod 8) × AttemptPiece => ind (fitOut H A (image A s) J X g P σ up.1 up.2 = some x))]
  simp only [ind_and, mean_mul, mean_mul_const]
  rw [mean_comm]
end Count
end Stateless
