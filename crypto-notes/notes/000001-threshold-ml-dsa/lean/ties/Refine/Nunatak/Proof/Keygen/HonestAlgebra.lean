import Refine.Nunatak.Proof.Keygen.Run
import Refine.Nunatak.Proof.Keygen.Bytes
import Nunatak.Engine.Proof.Check.HidesTop
import Nunatak.Engine.Witness.Check
import Common.Tools.Ring
/-! # The relations of an honest dealing, and the key that it gives -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Finset Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine

theorem three_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
theorem slot_replicate (n k j t : ℕ) (h : j < n) : Check.slot (List.replicate n k) j t = k * j + t := by
  simp [Check.slot, List.take_replicate, min_eq_left h.le, mul_comm]
theorem holds_replicate {n k : ℕ} {u v l₁ l₂ : ℕ → Fq}
    (h : ∀ r < 16 * n, ∑ t ∈ range k, u (k * r + t) * v (k * r + t) + l₁ r + l₂ r = 0) :
    Check.Holds (List.replicate n k) u v l₁ l₂ := by
  intro x hx j hj
  rw [List.length_replicate] at hj ⊢
  have e (t : ℕ) : x * (List.replicate n k).sum + Check.slot (List.replicate n k) j t = k * (x * n + j) + t := by
    rw [slot_replicate _ _ _ _ hj, List.sum_replicate, smul_eq_mul]; ring
  simp only [e, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj, if_true, Option.getD_some]
  exact h _ (by nlinarith)
theorem bits_sum (a b : ZMod 3) (w : ZMod 3) : ∑ t ∈ range 3, (if a = ((t : ℕ) : ZMod 3) then (1 : Fq) else 0) *
    (if b = w - ((t : ℕ) : ZMod 3) then 1 else 0) = if a + b = w then 1 else 0 := by
  have : ∀ a b w : ZMod 3, (∑ t ∈ range 3, (if a = ((t : ℕ) : ZMod 3) then (1 : ℕ) else 0) *
    (if b = w - ((t : ℕ) : ZMod 3) then 1 else 0)) = if a + b = w then 1 else 0 := by decide
  have := congrArg (Nat.cast : ℕ → Fq) (this a b w)
  simpa using this
/-- The dealer's relations hold. -/
theorem holds_dealer (xA xB : Digits) (o₁ : Dealt) :
    Check.Holds (shape 0) (u₀ xA) (v₀ xB) (negDealt o₁) (negDealt (dealtTwo xA xB o₁)) := by
  refine holds_replicate fun r hr => ?_
  have e : ∑ t ∈ range 3, u₀ xA (3 * r + t) * v₀ xB (3 * r + t) = if digitAt xA (r / 2) + digitAt xB (r / 2) =
      ((r % 2 + 1 : ℕ) : ZMod 3) then 1 else 0 := by
    rw [← bits_sum]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    have a : (3 * r + t) / 3 = r := by omega
    have b : (3 * r + t) % 3 = t := by omega
    simp only [u₀, v₀, a, b, if_pos (show 3 * r + t < 3 * 11264 by omega)]
  rw [e]
  simp only [negDealt, dealtAt, dif_pos (show r < 11264 by omega), dealtTwo]
  ring
/-- A signer's relations hold. -/
theorem holds_signer {p : Fin 3} (hp : p ≠ 0) (o : Dealt) (xC : Digits) (s : ModPair) :
    Check.Holds (shape p) (uOf o) (vOf xC) (negPiece s) (negPiece (dOf o xC s)) := by
  have : shape p = List.replicate 176 4 := by fin_cases p <;> first | rfl | exact absurd rfl hp
  rw [this]
  refine holds_replicate fun r hr => ?_
  simp only [negPiece, dOf, coeff_ofCoeffs _ (show r < 2816 by omega)]
  ring

/-- Coefficient c of the key: 3 x + x' - 4 for two digits. -/
def keyAt (x : Digits) (c : ℕ) : ℤ := 3 * ((digitAt x (2 * c)).val : ℤ) + (digitAt x (2 * c + 1)).val - 4
def keyOf (x : Digits) : Pair := (fun i => keyAt x i, fun i => keyAt x (5 * 256 + i))
theorem keyAt_le (x : Digits) (c : ℕ) : (keyAt x c).natAbs ≤ 4 := by
  have := ZMod.val_lt (digitAt x (2 * c)); have := ZMod.val_lt (digitAt x (2 * c + 1))
  unfold keyAt; omega
theorem keyOf_short (x : Digits) : size (keyOf x).1 ≤ 4 ∧ size (keyOf x).2 ≤ 4 :=
  ⟨Finset.sup_le fun _ _ => keyAt_le _ _, Finset.sup_le fun _ _ => keyAt_le _ _⟩
theorem digit_eq (a x : ZMod 3) : (if a = 1 then (1 : Fq) else 0) * (kOf x).2.1 + (if a = 2 then 1 else 0) * (kOf x).2.2 +
    (x.val : Fq) = ((a + x).val : Fq) := by
  fin_cases a <;> fin_cases x <;> decide
theorem digitAt_add (x y : Digits) (e : ℕ) : digitAt (x + y) e = digitAt x e + digitAt y e := by
  unfold digitAt; split <;> simp
theorem coeff_add (s s' : ModPair) (c : ℕ) : coeff (s + s') c = coeff s c + coeff s' c := by
  unfold coeff; split
  · rfl
  · split <;> simp
theorem pair_ext {s s' : ModPair} (h : ∀ c < 2816, coeff s c = coeff s' c) : s = s' := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [coeff] using h i (by omega)
  · have := h (5 * 256 + i) (by omega)
    unfold coeff at this
    rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)] at this
    simpa using this
/-- The three pieces sum to the key. -/
theorem pieces_sum (xA xB xC : Digits) (o₁ : Dealt) (sA sB : ModPair) :
    sA + sB + pieceC (dOf o₁ xC sA) (dOf (dealtTwo xA xB o₁) xC sB) xC =
      (modq (keyOf (xA + xB + xC)).1, modq (keyOf (xA + xB + xC)).2) := by
  refine pair_ext fun c hc => ?_
  have r : coeff (modq (keyOf (xA + xB + xC)).1, modq (keyOf (xA + xB + xC)).2) c = (keyAt (xA + xB + xC) c : Fq) :=
    coeff_ofCoeffs (fun c => (keyAt (xA + xB + xC) c : Fq)) hc
  have two (p : ℕ) (hp : p < 11264) : dealtAt (dealtTwo xA xB o₁) p = (if digitAt xA (p / 2) + digitAt xB (p / 2) =
      ((p % 2 + 1 : ℕ) : ZMod 3) then 1 else 0) - dealtAt o₁ p := by
    simp only [dealtAt, dif_pos hp, dealtTwo]
  have d₁ := digit_eq (digitAt xA (2 * c) + digitAt xB (2 * c)) (digitAt xC (2 * c))
  have d₂ := digit_eq (digitAt xA (2 * c + 1) + digitAt xB (2 * c + 1)) (digitAt xC (2 * c + 1))
  rw [r, coeff_add, coeff_add, pieceC, coeff_ofCoeffs _ hc, dOf, dOf, coeff_ofCoeffs _ hc, coeff_ofCoeffs _ hc]
  simp only [sum_range_succ, range_zero, sum_empty, uOf, vOf, two _ (show 4 * c + 0 < 11264 by omega),
    two _ (show 4 * c + 1 < 11264 by omega), two _ (show 4 * c + 2 < 11264 by omega), two _ (show 4 * c + 3 < 11264 by omega),
    if_pos (show 4 * c + 0 < 11264 by omega), if_pos (show 4 * c + 1 < 11264 by omega),
    if_pos (show 4 * c + 2 < 11264 by omega), if_pos (show 4 * c + 3 < 11264 by omega),
    show (4 * c + 0) % 4 = 0 by omega, show (4 * c + 1) % 4 = 1 by omega, show (4 * c + 2) % 4 = 2 by omega,
    show (4 * c + 3) % 4 = 3 by omega, show (4 * c + 0) / 4 = c by omega, show (4 * c + 1) / 4 = c by omega,
    show (4 * c + 2) / 4 = c by omega, show (4 * c + 3) / 4 = c by omega, show (4 * c + 0) % 2 = 0 by omega,
    show (4 * c + 1) % 2 = 1 by omega, show (4 * c + 2) % 2 = 0 by omega, show (4 * c + 3) % 2 = 1 by omega,
    show (4 * c + 0) / 2 = 2 * c by omega, show (4 * c + 1) / 2 = 2 * c by omega,
    show (4 * c + 2) / 2 = 2 * c + 1 by omega, show (4 * c + 3) / 2 = 2 * c + 1 by omega, keyAt, digitAt_add]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceLT, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, add_zero, reduceIte,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  linear_combination 3 * d₁ + d₂

theorem tOf_sum (A : Mat) (a b c : ModPair) : tOf A a + tOf A b + tOf A c = tOf A (a + b + c) := by
  simp only [tOf, Prod.fst_add, Prod.snd_add, app_add]; abel

/-! ## An honest proof passes -/

theorem shape_sum_cases (p : Fin 3) : (shape p).sum = 2112 ∨ (shape p).sum = 704 := by
  fin_cases p <;> simp [shape, List.sum_replicate, -List.reduceReplicate]
theorem shape_fits (p : Fin 3) : Check.Fits (shape p).sum := by
  rcases shape_sum_cases p with e | e <;> rw [e]
  exacts [Check.fits_2112, Check.fits_704]
theorem shape_count (p : Fin 3) (k : ℕ) (hk : k < 5) : Check.count (shape p).sum k ≤ 128 := by
  have := Check.count_rows k hk
  rcases shape_sum_cases p with e | e <;> rw [e] <;> omega
theorem nodes_injOn (G : FieldQ) : Set.InjOn G.nodes (Set.Iio (2 ^ 16)) := fun a ha b hb e => by
  simp only [FieldQ.nodes, dif_pos (show a < 2 ^ 16 from ha), dif_pos (show b < 2 ^ 16 from hb)] at e
  exact congrArg Fin.val (G.nd_inj e)
/-- The levels of an honest prover at the points pts. -/
def levelsAt (p : Fin 3) (u v l₁ l₂ : ℕ → Fq) (w st₁ : ℕ → field.E) (pv : field.E) (pts : Fin 5 → field.E) : Levels field :=
  fun i => cut (Check.level field.φ field.nodes (shape p) u v l₁ l₂ w st₁ pv pts i)
theorem levelsAt_fit (p u v l₁ l₂ w st₁ pv pts) (i : Fin 5) (k : Fin 128) (h : Check.count (shape p).sum i ≤ k) :
    levelsAt p u v l₁ l₂ w st₁ pv pts i k = 0 := if_neg (not_lt.2 h)
theorem seq_levelsAt (p u v l₁ l₂ w st₁ pv pts) (i : Fin 5) : seq (levelsAt p u v l₁ l₂ w st₁ pv pts i) =
    Check.level field.φ field.nodes (shape p) u v l₁ l₂ w st₁ pv pts i := by
  funext k
  unfold seq
  split
  · rfl
  · exact (if_neg (by have := shape_count p i i.isLt; omega)).symm
theorem levelsAt_pass {p u v l₁ l₂} (h : Check.Holds (shape p) u v l₁ l₂) (w st₁ pv pts) :
    Check.test (Check.pair₁ field.φ field.nodes (shape p) u l₁ w st₁ pts) (Check.pair₂ field.φ field.nodes (shape p) v l₂ w
      (fun i => seq (levelsAt p u v l₁ l₂ w st₁ pv pts i)) pv pts) := by
  rw [funext (seq_levelsAt p u v l₁ l₂ w st₁ pv pts)]
  exact Check.complete _ _ (nodes_injOn field) _ (shape_fits p) u v l₁ l₂ h w st₁ pv pts
theorem levelsAt_reads (p u v l₁ l₂ w st₁ pv) {pts pts' : Fin 5 → field.E} (i : Fin 5) (h : ∀ k < i, pts k = pts' k) :
    levelsAt p u v l₁ l₂ w st₁ pv pts i = levelsAt p u v l₁ l₂ w st₁ pv pts' i :=
  congrArg cut (Check.levelReads _ _ _ u v l₁ l₂ w st₁ pv pts pts' i h)

end Refine.Nunatak.Keygen.Honest
