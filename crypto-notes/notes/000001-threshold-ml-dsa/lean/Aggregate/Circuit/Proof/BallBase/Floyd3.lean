import Aggregate.Circuit.Proof.BallBase.Floyd2

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout) (z : ℕ → W)

theorem binRow_ok (h4 : ∀ x ∈ step4 L, x.Ok z) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) {x : AndW}
    (hx : x ∈ binRowList L (place t).1) : x.Ok z :=
  h4 x (by
    rw [step4_eq]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 (place_bin ⟨t, by omega⟩ h1), hx⟩))

section Rows

variable {L z} (h4 : ∀ x ∈ step4 L, x.Ok z) {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t)
include h4 h1 h2 he

theorem row_at {a b c : WordExpr} (hx : (a.mask (bMask (place t).1), b.mask (bMask (place t).1),
      c.mask (bMask (place t).1), bMask (place t).1) ∈ binRowList L (place t).1) :
    ((a.eval z).getLsbD ((place t).2 + e) && (b.eval z).getLsbD ((place t).2 + e)) =
      (c.eval z).getLsbD ((place t).2 + e) :=
  (AndW.ok_push_iff a b c _ z).1 (binRow_ok L z h4 h1 h2 hx) _ (by have := run_le h1 h2; omega) (bMask_bit h1 h2 he)

theorem level_bit {i : ℕ} (hi : i < 4) :
    E L z i t e = (!(P L z (2 * i) e ^^ jbb L z t (2 * i)) && !(P L z (2 * i + 1) e ^^ jbb L z t (2 * i + 1))) := by
  have hp : ∀ b, ((bSame L (place t).1 b).eval z).getLsbD ((place t).2 + e) = !(P L z b e ^^ jbb L z t b) :=
    fun b => bSame_bit L z h1 h2 he b
  interval_cases i
  · have := row_at h4 h1 h2 he (a := bSame L (place t).1 0) (b := bSame L (place t).1 1)
      (c := wd (eqWd L 0 (place t).1)) (by simp [binRowList])
    rw [hp, hp, gb_wd] at this; exact this.symm
  · have := row_at h4 h1 h2 he (a := bSame L (place t).1 2) (b := bSame L (place t).1 3)
      (c := wd (eqWd L 1 (place t).1)) (by simp [binRowList])
    rw [hp, hp, gb_wd] at this; exact this.symm
  · have := row_at h4 h1 h2 he (a := bSame L (place t).1 4) (b := bSame L (place t).1 5)
      (c := wd (eqWd L 2 (place t).1)) (by simp [binRowList])
    rw [hp, hp, gb_wd] at this; exact this.symm
  · have := row_at h4 h1 h2 he (a := bSame L (place t).1 6) (b := bSame L (place t).1 7)
      (c := wd (eqWd L 3 (place t).1)) (by simp [binRowList])
    rw [hp, hp, gb_wd] at this; exact this.symm

theorem level4_bit : E L z 4 t e = (E L z 0 t e && E L z 1 t e) := by
  have := row_at h4 h1 h2 he (a := wd (eqWd L 0 (place t).1)) (b := wd (eqWd L 1 (place t).1))
    (c := wd (eqWd L 4 (place t).1)) (by simp [binRowList])
  rw [gb_wd, gb_wd, gb_wd] at this; exact this.symm

theorem level5_bit : E L z 5 t e = (E L z 2 t e && E L z 3 t e) := by
  have := row_at h4 h1 h2 he (a := wd (eqWd L 2 (place t).1)) (b := wd (eqWd L 3 (place t).1))
    (c := wd (eqWd L 5 (place t).1)) (by simp [binRowList])
  rw [gb_wd, gb_wd, gb_wd] at this; exact this.symm

theorem level6_bit : (E L z 6 t e ^^ (decide (1 ≤ e) && E L z 6 t (e - 1))) = (E L z 4 t e && E L z 5 t e) := by
  have := row_at h4 h1 h2 he (a := wd (eqWd L 4 (place t).1)) (b := wd (eqWd L 5 (place t).1))
    (c := bDiff L (place t).1 6) (by simp [binRowList])
  rw [gb_wd, gb_wd, bDiff_bit L z h1 h2 he] at this; exact this.symm

theorem level7_bit :
    ((E L z 6 t e ^^ (decide (1 ≤ e) && E L z 6 t (e - 1))) &&
      (((sigma L (t - 1)).eval z).getLsbD e ^^ signBit L z t)) =
      (((sigma L (t - 1)).eval z).getLsbD e ^^ (E L z 7 t e ^^ (decide (1 ≤ e) && E L z 7 t (e - 1)))) := by
  have := row_at h4 h1 h2 he (a := bDiff L (place t).1 6) (b := bOld L (place t).1 ^^^ bS L (place t).1)
    (c := bOld L (place t).1 ^^^ bDiff L (place t).1 7) (by simp [binRowList])
  rw [gb_xor, gb_xor, bDiff_bit L z h1 h2 he, bDiff_bit L z h1 h2 he, bOld_bit L z h1 h2 he,
    bS_bit L z h1 h2 he] at this
  exact this

end Rows

def ibW (b : ℕ) : W := BitVec.ofNat 64 ((List.range 49).foldl (fun a t => a + ((207 + t) / 2 ^ b % 2) * 2 ^ t) 0)

theorem ibW_bit : ∀ b : Fin 8, ∀ t : Fin 49, (ibW b).getLsbD t = (207 + (t : ℕ)).testBit b := by decide +kernel

theorem planeRow_mem (b : ℕ) (hb : b < 8) : planeRow L b ∈ step4 L := by
  rw [step4_eq]; exact List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)

theorem plane_bit (h4 : ∀ x ∈ step4 L, x.Ok z) {b t : ℕ} (hb : b < 8) (ht : t < 49) :
    P L z b t = if (z L.col).getLsbD t then (207 + t).testBit b else jbb L z t b := by
  have hp : t < 64 := by omega
  have := (AndW.ok_push_iff (wd L.col ^^^ kc ones)
    ((List.range 49).foldl (fun a t => a ^^^ jbit L t b (1#64 <<< t)) (kc (ibW b)))
    (wd (L.sibOut + b) ^^^ kc (ibW b)) (low 49) z).1 (h4 _ (planeRow_mem L b hb)) t hp
    (by rw [low_getLsbD _ _ hp]; simp [ht])
  rw [xorFold_bit_of z _ (fun t' => (jbb L z t' b && decide (t = t'))) t t (fun a t' => by
      rw [gb_xor, jbit_bit, one_shl_bit _ _ hp]) _ _ (List.nodup_range) (List.mem_range.2 ht)
      (fun t' _ hne => by simp [Ne.symm hne])] at this
  rw [gb_xor, gb_xor, gb_wd, gb_kc, gb_kc, gb_wd, ones_bit hp, ibW_bit ⟨b, hb⟩ ⟨t, ht⟩] at this
  simp only [decide_true, Bool.and_true] at this
  unfold P
  revert this
  cases (z L.col).getLsbD t <;> cases (207 + t).testBit b <;> cases jbb L z t b <;>
    cases (z (L.sibOut + b)).getLsbD t <;> simp

theorem bit_of_low49 {e : WordExpr} (h : e.eval z &&& low 49 = 0) {t : ℕ} (ht : t < 49) :
    (e.eval z).getLsbD t = false := by
  have := congrArg (fun x : W => x.getLsbD t) h
  simp only [BitVec.getLsbD_and, low_getLsbD _ _ (show t < 64 by omega)] at this
  simpa [ht] using this

theorem col_bit (hc : (linCol L).eval z &&& low 49 = 0) {t : ℕ} (ht : t < 49) :
    (z L.col).getLsbD t = (decide (1 ≤ t) && E L z 6 t (t - 1)) := by
  have := bit_of_low49 z hc ht
  have hp : t < 64 := by omega
  unfold linCol at this
  set f : ℕ → Bool := fun t' => ((z (eqWd L 6 (place t').1)).getLsbD ((place t').2 + t' - 1) && decide (t = t'))
    with hf
  have hF : ∀ a t', (((a ^^^ top L 6 t' (1#64 <<< t')).eval z).getLsbD t) = ((a.eval z).getLsbD t ^^ f t') := by
    intro a t'; rw [gb_xor, top, gb_sp, one_shl_bit _ _ hp]
  by_cases h0 : t = 0
  · subst h0
    rw [xorFold_bit_none z _ f 0 hF _ _ (fun t' ht' => by
        simp [List.mem_range'_1] at ht'; simp [hf]; omega), gb_wd] at this
    simpa using this
  · rw [xorFold_bit_of z _ f t t hF _ _ (List.nodup_range' ..) (by simp [List.mem_range'_1]; omega)
        (fun t' _ hne => by simp [hf, Ne.symm hne]), gb_wd, hf] at this
    simp only [decide_true, Bool.and_true] at this
    have h1 : 1 ≤ t := by omega
    have e1 : (place t).2 + t - 1 = (place t).2 + (t - 1) := by omega
    rw [e1] at this
    simp only [h1, decide_true, Bool.true_and, E]
    revert this; cases (z L.col).getLsbD t <;> cases (z (eqWd L 6 (place t).1)).getLsbD ((place t).2 + (t - 1)) <;> simp

theorem sp_bit (hs : (linSp L).eval z &&& low 49 = 0) {t : ℕ} (ht : t < 49) :
    SPb L z t = ((decide (1 ≤ t) && SPb L z (t - 1)) ^^ signBit L z t) := by
  have := bit_of_low49 z hs ht
  have hp : t < 64 := by omega
  unfold linSp at this
  rw [gb_xor, gb_xor, gb_wd, rot_one_bit _ _ hp, gb_mask, gb_wd, gb_wd, low_getLsbD _ _ (Nat.mod_lt _ (by norm_num))]
    at this
  unfold SPb signBit
  by_cases h0 : t = 0
  · subst h0; simp at this; simp
    revert this; cases (z L.sp).getLsbD 0 <;> cases (z (L.xofW 0)).getLsbD 0 <;> simp
  · have e1 : (t + 63) % 64 = t - 1 := by omega
    rw [e1] at this
    have a : t - 1 < 48 := by omega
    simp only [a, decide_true, Bool.and_true, show 1 ≤ t by omega, Bool.true_and] at this ⊢
    revert this; cases (z L.sp).getLsbD t <;> cases (z L.sp).getLsbD (t - 1) <;> cases (z (L.xofW 0)).getLsbD t <;> simp

theorem sign_bit (hg : (linSign L).eval z &&& low 49 = 0) {e : ℕ} (he : e < 49) :
    P L z 8 e = ((sigma L 48).eval z).getLsbD e := by
  have := bit_of_low49 z hg he
  unfold linSign at this
  rw [gb_xor, gb_wd] at this
  unfold P
  revert this; cases (z (L.sibOut + 8)).getLsbD e <;> cases ((sigma L 48).eval z).getLsbD e <;> simp

end Aggregate.Circuit.Rounds.Circ
