import Refine.Nilas.Proof.Signs.Honest
import Nilas.Witness.Honest
import Fips204.Witness.Check
/-! # The parts of a run that signs: its draws, its noise and its challenge -/
noncomputable section
namespace Refine.Nilas.Signs
open Common Rust ShortLived
open Finset hiding image image_zero

/-! ## Draws -/
/-- A stream of bytes 255, on which each table draw gives 0, and one on which the first draw after 48 bytes gives -1. -/
def plain (_ : ℕ) : Fin 256 := 255
def marked (i : ℕ) : Fin 256 := if i = 63 then 240 else 255
theorem word_first (s : ℕ → Fin 256) {N p : ℕ} (h : p + 16 ≤ N) :
    word128 (first s N) p = number (List.ofFn fun b : Fin 16 => s (p + b)) :=
  congrArg number (List.ext_getElem (by simp [first]; omega) fun i _ _ => by
    simp only [first, List.getElem_take, List.getElem_drop, List.getElem_ofFn])
theorem base_full : base (number (List.ofFn fun _ : Fin 16 => 255)) = 0 := by decide +kernel
theorem base_marked : base (number (List.ofFn fun b : Fin 16 => marked (48 + b))) = -1 := by decide +kernel
theorem inside {u n a N i m : ℕ} (hN : a + 4096 * u * n ≤ N) (hi : i < n * 256) (hm : m < u) :
    a + 4096 * u * (i / 256) + 4096 * m + 16 * (i % 256) + 16 ≤ N := by
  have := Nat.mul_le_mul_left (4096 * u) (show i / 256 + 1 ≤ n by omega)
  rw [Nat.mul_add] at this
  omega
theorem drawn_zero {s : ℕ → Fin 256} {n a N : ℕ} {w} (hs : ∀ j, a ≤ j → s j = 255) (hN : a + 4096 * used w * n ≤ N) :
    drawnVec n w (first s N) a = 0 := funext fun i => by
  simp only [drawnVec, drawn, Pi.zero_apply]
  refine sum_eq_zero fun m hm => ?_
  rw [word_first s (inside hN i.isLt (mem_range.1 hm)), show (fun b : Fin 16 => s _) = fun _ => 255 from
    funext fun b => hs _ (by omega), base_full, mul_zero]
theorem drawn_marked {N : ℕ} {w} (h0 : w 0 = 1) (hu : 0 < used w) (hN : 48 + 4096 * used w * 5 ≤ N) :
    drawnVec 5 w (first marked N) 48 = -Nilas.unit 0 := funext fun i => by
  have far : ∀ m < used w, i.val ≠ 0 ∨ m ≠ 0 →
      base (word128 (first marked N) (48 + 4096 * used w * (i.val / 256) + 4096 * m + 16 * (i.val % 256))) = 0 := fun m hm c => by
    have : i.val / 256 ≠ 0 → 4096 ≤ 4096 * used w * (i.val / 256) := fun h => by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hu) (Nat.pos_of_ne_zero h); omega
    rw [word_first _ (inside hN i.isLt hm), show (fun b : Fin 16 => marked _) = fun _ => 255 from
      funext fun b => if_neg (by omega), base_full]
  have u : i = finProdFinEquiv ((0 : Fin 5), (⟨(0 : Fin 16).val, by omega⟩ : Fin 256)) ↔ i.val = 0 := by
    rw [Fin.ext_iff, finProdFinEquiv_apply_val]; rfl
  simp only [drawnVec, drawn, Pi.neg_apply, Nilas.unit, u]
  split
  · next c =>
    rw [sum_eq_single 0 (fun m hm c => by rw [far m (mem_range.1 hm) (.inr c), mul_zero]) fun c => absurd (mem_range.2 hu) c, c,
      word_first _ (by omega)]
    exact (congrArg₂ (· * ·) h0 base_marked).trans rfl
  · next c => exact sum_eq_zero fun m hm => by rw [far m (mem_range.1 hm) (.inl c), mul_zero]

/-! ## Noise -/
theorem decompose_small {r : Fq} (h : r.valMinAbs.natAbs ≤ 20000) : (decompose r).1 = 0 ∧ |(decompose r).2| ≤ 20000 := by
  have l : r.val < 8380417 := ZMod.val_lt r
  rw [ZMod.valMinAbs_def_pos] at h
  have hq : (q : ℕ) = 8380417 := rfl
  simp only [decompose_form, modpm, hq, abs_le] at h ⊢
  split_ifs at h ⊢ <;> omega
theorem highBits_small {v : Vec 6 Fq} (h : size (centred v) ≤ 20000) : highBits v = 0 := funext fun i => by
  simp [highBits_form, useHint_form, (decompose_small (size_le_iff.1 h i)).1]
theorem pick_small {A : Mat} {W : Vec 6 Fq} (h : size (centred (W + column A)) ≤ 20000) : ShortLived.pick 46818 A W = 0 := by
  have z : score 46818 (W + rot ((0 : Fin 16).val : ZMod 512) (column A)) = 0 := by
    rw [Fin.val_zero, Nat.cast_zero, rot_zero]
    exact sum_eq_zero fun i _ => by
      have := (decompose_small (size_le_iff.1 h i)).2
      rw [max_eq_right (by omega)]; rfl
  rw [ShortLived.pick, List.argmin_eq_some_iff.2 ⟨List.mem_finRange 0, fun κ _ => by rw [z]; exact sum_nonneg fun _ _ => sq_nonneg _,
    fun _ _ _ => Nat.zero_le _⟩]
  rfl
/-- Zero shares, spins that do not turn, and nonces whose sum is `-1` in the first place give a quiet session with `w₁ = 0`. -/
theorem quiet_run {A : Mat} {r} {q : Nilas.Asked 9} {y : ℕ → Common.Pair} {bits : ℕ} (hb : 2 ≤ bits) (hg : q.g = 0)
    (y1 : y 1 = (-Nilas.unit 0, 0)) (y2 : y 2 = 0) (ho : q.opened = [1, 2].map fun i => ShortLived.enc 9 (image A (y i)))
    (hκ : q.kappa = ShortLived.pick 46818 A (ShortLived.dec (Nilas.turned q.g q.opened)))
    (hw : q.w1 = steered 46818 A (ShortLived.dec (Nilas.turned q.g q.opened))) (ball : q.w1 = 0 → FullBall q.ct) :
    Quiet A r [1, 2] q (fun _ => 0) y bits := by
  have two {R : Type} [CommRing R] (a b : Vec 6 R) : Nilas.turned 0 [a, b] = a + b := by
    simp [Nilas.turned, Nilas.turn, List.zipIdx, rot_zero]
  have i1 : image A (y 1) = -column A := by
    rw [y1, image, modq_neg, app_neg, Nilas.app_unit, modq_zero, add_zero, Fin.val_zero, Nat.cast_zero, rot_zero]
  have i2 : image A (y 2) = 0 := by rw [y2, image_zero]
  have round := Nilas.rounding 9 0 [-column A, 0]
  rw [Quiet, hg]
  rw [hg] at hκ hw
  simp only [List.map_cons, List.map_nil, i1, i2] at ho round
  rw [← ho, two, add_zero, sub_neg_eq_add] at round
  generalize ShortLived.dec (Nilas.turned 0 q.opened) = W at *
  have small : size (centred (W + column A)) ≤ 20000 := by
    have : (Common.q : ℕ) = 8380417 := rfl
    simp only [List.length_cons, List.length_nil, this] at round; omega
  rw [pick_small small] at hκ
  rw [steered, pick_small small, Fin.val_zero, Nat.cast_zero, rot_zero, highBits_small small] at hw
  have E : Nilas.noise A q.c 0 r [1, 2] (fun _ => 0) y W = W + column A := by
    simp only [Nilas.noise, image_zero, Prod.snd_zero, modq_zero, Nilas.turned_zero, Nilas.low_zero, scale_zero]
    simp only [List.map_cons, List.map_nil, i1, i2]
    simp only [y1, y2, two, Prod.snd_zero, modq_zero, add_zero, sub_zero, sub_neg_eq_add]
  have Z : Nilas.responses 0 r q.c [1, 2] (fun _ => 0) y = [-Nilas.unit 0, 0] := by
    have z (g : ZMod 512) : rot g (0 : Vec 5 ℤ) = 0 := scale_zero _
    simp [Nilas.responses, Nilas.response, Nilas.turn, List.zipIdx, rot_zero, y1, y2, z, scale_zero]
  have p : 2 ≤ 2 ^ (bits - 1) := (Nat.pow_le_pow_right two_pos (show 1 ≤ bits - 1 by omega) :)
  simp only [E, Z, hκ, hw, Fin.val_zero, Nat.cast_zero, rot_zero, sub_self]
  refine ⟨by omega, ?_, ?_, fun z hz => ?_, ball hw⟩
  · simp [modq_zero, centred_zero, size]
  · have := highBits_small (v := 0) (by simp [centred_zero, size])
    simp [weight, Nilas.hintsFor, this]
  · refine (size_lt_iff (by omega)).2 fun i => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp only [Pi.neg_apply, Nilas.unit]; split <;> simp <;> omega
    · simp

/-! ## The challenge -/
open Fips204 Fips204.Witness Fips204.Twin
/-- The seed of a published key. -/
def seed : Bytes := Fips204.part verify65.pk 0 32
set_option maxRecDepth 100000 in
theorem ball_check : hash (seed ++ .replicate 1920 0) 64 (fun tr => hash (tr ++ [0, 0]) 64 fun mu =>
    hash (mu ++ .replicate 768 0) 48 fun ct => ball ml65 zetasN ct fun _ => true) = true := by decide +kernel
theorem ball_full : FullBall (real.h (real.h (real.h (seed ++ .replicate 1920 0) 64 ++ [0, 0]) 64 ++ .replicate 768 0) 48) := by
  have h := ball_check
  rw [hash_eq, hash_eq, hash_eq] at h
  obtain ⟨c, -, e, -⟩ := Twin.ball_spec h
  exact Option.isSome_iff_exists.2 ⟨c, sampleInBall_keeps _ bnd ⟨256, 408, 280, 8⟩ (by unfold Bound.Le; decide) _ e ▸
    ball_congr _ _ rfl _⟩
theorem seed_expands : seed.length = 32 ∧ (expandA ml65 real Refine.Mldsa.used seed).isSome := by
  have a := accepts_published.2.1
  unfold VerifyCase.Gives Fips204.verify at a
  split at a
  · cases a
  obtain ⟨v, a, e⟩ := Option.map_eq_some_iff.1 a
  obtain rfl : v = true := Option.some.inj e
  obtain ⟨l1, -, hA, -⟩ := Refine.Nilas.Witness.of_accepted a
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  exact ⟨l1, Option.isSome_iff_exists.2 ⟨A, expandA_keeps _ .least Refine.Mldsa.used (by unfold Bound.Le; decide) _ hA⟩⟩
theorem bitPack_zero {n : ℕ} (b : ℕ) : Common.bitPack b (fun _ : Fin n => 0) = .replicate (n * b / 8) 0 := by
  simp [Common.bitPack, List.ofFn_const]
end Refine.Nilas.Signs
