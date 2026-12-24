import Nunatak.Proof.OneLaw.Backward
import Common.Tools.Given
/-! # One distribution (Lemma 3)

Fix the hidden attempt piece. The attempt draws the hidden nonce piece among the `q^1280` that give the rounding `g`
(coverage). The stock side draws its nonce from a box of `2^(20·1280)` points and Fit draws the dither from `8^1280`.
The map from the hidden nonce piece to its nonce and its dither is one to one, and it matches the accepted draws with
the stock draws that sign and fit (forward and backward). So the two sides count the same draws, over spaces whose sizes
differ by the factor `κ = (2^23/q)^1280`. -/
noncomputable section
namespace Nunatak
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (passOut pass pass_eq pr_eq_law kappa kappa_eq card_vec card_eq_of_images mean_unif_ind fromBox
  mean_boxInt fromBox_injective fromBox_range exists_fromBox)
open scoped BigOperators ENNReal

variable {α : Type}

/-- The mean of an event under a uniform draw conditioned on a test is a ratio of counts. -/
theorem mean_given_unif [Fintype α] [Nonempty α] (P φ : α → Prop) [DecidablePred P] [DecidablePred φ]
    (h : #{a | P a} ≠ 0) :
    mean (given (unif α) P) (fun a => ind (φ a)) = #{a | P a ∧ φ a} / #{a | P a} := by
  have key := mul_mean_given (unif α) P (fun a => ind (φ a))
  rw [← mean_ind] at key
  have e1 : mean (unif α) (fun a => ind (P a)) = #{a | P a} / Fintype.card α := by
    rw [mean_unif_ind]; congr
  replace key := key.trans (mean_congr _ (g' := fun a => ind (P a ∧ φ a)) fun a _ => by
    split_ifs with hp <;> simp [ind, hp])
  rw [e1, mean_unif_ind] at key
  have hc : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hc' : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := by simp
  rw [ENNReal.eq_div_iff (by exact_mod_cast h) (by simp)]
  calc (#{a | P a} : ℝ≥0∞) * mean (given (unif α) P) (fun a => ind (φ a))
      = Fintype.card α * (#{a | P a} / Fintype.card α * mean (given (unif α) P) fun a => ind (φ a)) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel hc hc']
    _ = #{a | P a ∧ φ a} := by rw [key, ENNReal.mul_div_cancel hc hc']; congr

/-- The last step of the count, with the tests decided in any way. -/
theorem ratio_eq {β : Type} [Fintype β] (p : β → Prop) (i1 i2 : DecidablePred p) {k n : ℝ≥0∞} (hk0 : k ≠ 0)
    (hkt : k ≠ ⊤) : (@Finset.card β (@Finset.filter β p i1 univ) : ℝ≥0∞) / n =
      k * ((@Finset.card β (@Finset.filter β p i2 univ) : ℝ≥0∞) / (k * n)) := by
  rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hk0 hkt]
  congr

/-- The nonce of an attempt for a rounding `g` given in advance. -/
def nonceAt (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : Vec 5 Fq :=
  modq fun i => (∑ K, (top (X K) i - maskOf (P K) i)) - 2 * G * ((g i).val : ℤ) - G

theorem sum_top_update (X : Piece → NoncePiece) (J : Piece) (x : NoncePiece) (i : Fin (5 * 256)) :
    ∑ K, top (update X J x K) i = top x i + ∑ K ∈ univ \ {J}, top (X K) i := by
  rw [← Finset.sum_update_of_mem (mem_univ J) (fun K => top (X K) i) (top x i)]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h : K = J
  · subst h; simp
  · simp [h]

/-- A hidden nonce piece is fixed by its nonce and its dither. -/
theorem nonceAt_injective (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (J : Piece) :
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

/-- The box draw and Fit's dither are fixed by the nonce and the dither. -/
theorem boxPair_injective :
    Injective fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) => (modq (fromBox (-524287) v.1), v.2) := by
  rintro ⟨v, u⟩ ⟨v', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext (fromBox_injective (-524287) 1048575 (funext fun i => ?_)) h2
  have e := congrFun h1 i
  simp only [modq] at e
  obtain ⟨k, hk⟩ := Common.Regularity.dvd_of_cast e
  have r := fromBox_range (-524287) v i
  have r' := fromBox_range (-524287) v' i
  dsimp only
  omega

/-- A stock pass that signs has a nonce of the box. -/
theorem passOut_range {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 Fq} {σ : Sig}
    (hs : Gyre.Online.Short s) (h : passOut H A s mu y = some σ) (i : Fin (5 * 256)) :
    -524287 ≤ centred y i ∧ centred y i ≤ 524288 := by
  unfold passOut at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨hz, -⟩ := hc
  have hb' : Gyre.Online.Bounds (Gyre.Online.cOf H mu (highBits (A.app y))) s (image A s) := Gyre.Online.bounds _ hs _
  have hb := abs_le.1 (hb'.one i)
  have hzi := (size_lt_iff (by norm_num)).1 hz i
  generalize Gyre.Online.cOf H mu (highBits (A.app y)) = c at hb hzi
  have e : y i = (((y + scale c (modq s.1)) i).valMinAbs - scale c s.1 i : ℤ) := by
    push_cast
    rw [Pi.add_apply, Gyre.Online.scale_modq_apply]; ring
  change (centred (y + scale c (modq s.1)) i).natAbs < _ at hzi
  have hc := Common.Regularity.centred_of e (by simp only [centred] at hzi; omega) (by simp only [centred] at hzi; omega)
  change (y i).valMinAbs = _ at hc
  simp only [centred] at hzi ⊢
  omega

theorem cards : (Fintype.card (Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8)) : ℝ≥0∞) =
    ENNReal.ofReal kappa * (q : ℝ≥0∞) ^ 1280 := by
  rw [kappa_eq, Fintype.card_prod, Nat.cast_mul, card_vec, card_vec, Fintype.card_fin, ZMod.card, ← mul_pow]
  norm_num

/-- The count for a fixed hidden attempt piece. -/
theorem oneLaw_count (hc : Covers) {H : Bytes → Out} {A : Mat} {s : Pair} {J : Piece} {X : Piece → NoncePiece}
    {g : Vec 5 (ZMod 8)} {P : Piece → AttemptPiece} {mu : Bytes} {x : Shown} {σ : Sig} {p : AttemptPiece}
    (hs : Gyre.Online.Short s) :
    mean (given (unif NoncePiece) fun xJ => gOf (update X J xJ) = g)
        (fun xJ => ind (drawsSettleOut H A s J (update X J xJ) (update P J p) mu = (x, some σ))) =
      ENNReal.ofReal kappa * mean (boxInt 5 (-524287) 1048575) fun y => mean (unif (Vec 5 (ZMod 8))) fun u =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) J X g P σ u p = some x) := by
  have hf : #{a : NoncePiece | gOf (update X J a) = g} = q ^ 1280 := by convert card_nonceFiber_of hc J X g
  rw [mean_given_unif _ _ (by rw [hf]; positivity), hf, mean_boxInt,
    ← mean_unif_prod (fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) =>
      ind (passOut H A s mu (modq (fromBox (-524287) v.1)) = some σ ∧ fitOut H A (image A s) J X g P σ v.2 p = some x)),
    mean_unif_ind, cards,
    card_eq_of_images (g := fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) => (modq (fromBox (-524287) v.1), v.2))
      (j := fun xJ : NoncePiece => (nonceAt g (update X J xJ) (update P J p), dither xJ))
      (p' := fun xJ => gOf (update X J xJ) = g ∧ drawsSettleOut H A s J (update X J xJ) (update P J p) mu = (x, some σ))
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
      rw [hm, show nonceOf (update X J xJ) (update P J p) = nonceAt (gOf (update X J xJ)) (update X J xJ) (update P J p)
        from rfl, hfib]
    · dsimp only; rw [hm]; exact h1
  case bwd =>
    rintro ⟨v, u⟩ ⟨h1, h2⟩
    obtain ⟨xJ, hg, hn, hd, hset⟩ := backward hc hs (y := fromBox (-524287) v)
      (fun i => by have := fromBox_range (-524287) v i; omega) h1 h2
    refine ⟨xJ, ?_, hg, hset⟩
    show (nonceAt g (update X J xJ) (update P J p), dither xJ) = (modq (fromBox (-524287) v), u)
    rw [← hg]
    exact Prod.ext hn hd

/-- `OneLaw` on masses. -/
theorem oneMass (hc : Covers) (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) (mu : Bytes) (x : Shown) (σ : Sig) (hs : Gyre.Online.Short s) :
    law (attempt (fixedHash H) A s J X g P mu) (x, some σ) =
      ENNReal.ofReal kappa * (pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) J X g P σ) (some x)) := by
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (law (fit ..)), law_attempt, pass_eq, law_fit]
  simp only [mean_bind, mean_pure]
  rw [mean_comm]
  simp only [oneLaw_count hc hs]
  rw [mean_mul]
  congr 1
  simp only [ind_and, mean_mul, mean_mul_const]
  rw [mean_comm]

/-- **One distribution** (Lemma 3), from coverage alone. -/
theorem oneLaw_of_covers (hc : Covers) : OneLaw := by
  intro H A s J X g P mu x σ h1 h2
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  dsimp only
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, Gyre.Online.law_map, mean_map, mean_ind_eq,
    oneMass hc H A s J X g P mu x σ ⟨h1, h2⟩, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  simp only [Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const,
    mean_ind_eq]
  rfl

/-- **One distribution** (Lemma 3), beside the claim that an accepted attempt is a stock pass. Coverage suffices: the
forward direction reads the identities inside the proof of that claim, and not the claim itself. -/
theorem oneLaw_of (hc : Covers) (_hs : StockPass) : OneLaw := oneLaw_of_covers hc
end Nunatak
