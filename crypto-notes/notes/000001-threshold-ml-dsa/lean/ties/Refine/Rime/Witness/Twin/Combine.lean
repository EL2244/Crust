import Refine.Rime.Witness.Twin.Images
import Refine.Rime.Statement.Coordinator
/-! # Combine and the bytes of the signature on natural numbers -/
namespace RimeTwin
open Common Finset Fips204.Twin ShortLived.Packed
open Fips204 (ml65 real)
open Rime (combine)
open Rime.Tie (sigBytes polys)

/-- The challenge that C holds, mod m. -/
noncomputable def ballN (m C : ℕ) : ℕ := poly m fun k => Nat.add (dig 2 C k) (m - 1)
theorem has_ball {m} (hm : 0 < m ∧ m ≤ 2 ^ 23) (C : ℕ) : Has m (ballN m C) fun k => ballOf C k := has_poly hm fun k => by
  rw [ballOf, Nat.add_eq]; push_cast; rw [ShortLived.Packed.minus hm.1]; ring

/-! ## Hints -/
def moveN (x : ℕ) : ℕ := now (highN x) fun a => now (Nat.mod x 523776) fun t =>
  cond (Nat.blt 0 t && Nat.ble t 261888) (Nat.mod (Nat.add a 1) 16) (Nat.mod (Nat.add a 15) 16)
theorem moveN_eq (x : Fq) : (useHint true x).val = moveN x.val := by
  have l : x.val < 8380417 := ZMod.val_lt _
  have e : (decompose x).1 = (highN x.val : ℕ) := by
    show _ = (((x.val + 261887) / 523776 % 16 : ℕ) : ℤ)
    simp only [decompose_form, modpm, q]; split_ifs <;> omega
  have p : 0 < (decompose x).2 ↔ 0 < x.val % 523776 ∧ x.val % 523776 ≤ 261888 := by
    simp only [decompose_form, modpm, q]; split_ifs <;> omega
  simp only [useHint_form, if_true, e, p, moveN, now_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq,
    show ∀ a b, Nat.mod a b = a % b from fun _ _ => rfl, Int.cast_natCast]
  split_ifs
  · rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one]
  · rw [← ZMod.val_natCast, Nat.cast_add, sub_eq_add_neg]; rfl
theorem highN_val (x : Fq) : (useHint false x).val = highN x.val := by
  rw [highN_eq]; exact ZMod.val_cast_of_lt (Nat.mod_lt _ (by decide))
/-- A bit for each place, from two vectors. -/
theorem is_bits {f g} {x : Vec 6 Fq} {w : Vec 6 (ZMod 16)} (hx : Is q 6 f x) (hw : Is 16 6 g w) (φ : ℕ → ℕ → Bool) :
    Is 2 6 (fun r => two 2 (fun a b => cond (φ a b) 0 1) (f r) (g r)) fun p => if φ (x p).val (w p).val then 0 else 1 :=
  hx.zip (by decide) hw fun p => by cases φ (x p).val (w p).val <;> rfl
theorem count_bits {f} {φ : Fin (6 * 256) → Bool} (h : Is 2 6 f fun p => if φ p then 0 else 1) : total 6 id f = #{p | φ p = false} := by
  rw [h.total, card_filter]
  exact sum_congr rfl fun p _ => by cases φ p <;> rfl
noncomputable def hintN (x w : ℕ → ℕ) (r : ℕ) : ℕ := two 2 (fun a b => cond (Nat.beq (highN a) b) 0 1) (x r) (w r)
theorem hint_iff (x : Fq) (w : ZMod 16) : Nat.beq (highN x.val) w.val = false ↔ useHint false x ≠ w := by
  rw [← Bool.not_eq_true, Nat.beq_eq, ← highN_val, (ZMod.val_injective 16).eq_iff]
theorem is_hints {f g} {x : Vec 6 Fq} {w : Vec 6 (ZMod 16)} (hx : Is q 6 f x) (hw : Is 16 6 g w) :
    Is 2 6 (hintN f g) fun p => if Nat.beq (highN (x p).val) (w p).val then 0 else 1 := is_bits hx hw fun a b => Nat.beq (highN a) b
def lines (H : ℕ → ℕ) : List Bytes := (List.range 6).map fun r => (List.finRange 256).filter fun j => Nat.beq (dig 64 (H r) j) 1
/-- The tests of Combine pass, and the signature has the digest d. -/
noncomputable def passes (ct d : Bytes) (w z x : ℕ → ℕ) : Bool := tab 6 (hintN x w) fun H =>
  Nat.beq (farN 5 524092 z) 0 && Nat.ble (total 6 id H) 55 && Nat.ble ((lines H).map List.length).sum 55 &&
  Nat.beq (total 6 id fun r => two 2 (fun a b => cond (Nat.beq (highN a) b || Nat.beq (moveN a) b) 0 1) (x r) (w r)) 0 &&
  hash (ct ++ enc 5 20 (fun r k => now (dig 64 (z r) k) fun a => cond (Nat.ble a 4190208) (524288 - a) (524288 + (8380417 - a))) ++
    hintBytes ml65 (lines H)) 32 fun y => decide (y = d)
theorem passes_spec {A t w ct d c z fw fz fx} (hw : Is 16 6 fw w) (hz : Is q 5 fz z)
    (hx : Is q 6 fx (A.app z - scale c (scaleUp (high t)))) (h : passes ct d fw fz fx = true) :
    ∃ s, combine A t w ct c z = some s ∧ real.h (sigBytes s) 32 = d := by
  simp only [passes, tab_eq, hash_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, w55⟩, h₃⟩, h₄⟩ := h
  have hH := (is_hints hx hw).cut
  rw [count_bits hH] at h₂
  rw [count_bits (is_bits hx hw fun a b => Nat.beq (highN a) b || Nat.beq (moveN a) b), card_eq_zero, filter_eq_empty_iff] at h₃
  simp only [hint_iff] at h₂
  generalize e : A.app z - scale c (scaleUp (high t)) = x at *
  let η : Vec 6 Bool := fun p => useHint false (x p) ≠ w p
  have few : weight η ≤ 55 := by simpa only [weight, η, decide_eq_true_eq] using h₂
  refine ⟨⟨ct, z, η⟩, ?_, ?_⟩
  · simp only [combine, Fin.getElem_fin, Vector.getElem_ofFn, show (A.app z - scale c fun i => ((high t i).val * 2 ^ 13 : Fq)) = x from e]
    refine if_pos ⟨(hz.small (by decide)).2 h₁, fun p => ?_, few⟩
    by_cases k : useHint false (x p) = w p
    · simp only [k, ne_eq, not_true_eq_false, decide_false]
    · have := h₃ (mem_univ p)
      rw [Bool.or_eq_false_iff, hint_iff, not_and, Bool.not_eq_false, Nat.beq_eq, ← moveN_eq, (ZMod.val_injective 16).eq_iff] at this
      simp only [k, ne_eq, not_false_eq_true, decide_true, this k]
  · have at' {n α} (v : Vec n α) (r) (hr : r < n) (k) (hk : k < 256) : (polys v)[r][k] = v (finProdFinEquiv (⟨r, hr⟩, ⟨k, hk⟩)) := by
      simp only [polys, Vector.getElem_ofFn]
    have rows : lines (cut 6 (hintN fx fw)) = (polys η).toList.map Fips204.places := List.ext_getElem (by simp [lines]) fun r a _ => by
      have hr : r < 6 := by simpa [lines] using a
      simp only [lines, List.getElem_map, List.getElem_range, Vector.getElem_toList, Fips204.places]
      refine List.filter_congr fun j _ => ?_
      rw [(hH ⟨r, hr⟩).dig j, Fin.getElem_fin, at' _ r hr j j.isLt]
      simp only [ShortLived.Packed.row, η, ← hint_iff]
      generalize Nat.beq (highN _) _ = b
      cases b <;> rfl
    rw [rows, (hintBytes_eq (p := ml65) _).1] at w55
    rw [rows, (hintBytes_eq (p := ml65) _).2 w55, ← enc_eq _ (fun x => ((524288 : ℤ) - x).toNat) (polys (centred z)) _ fun r hr k hk => ?_] at h₄
    · rewrite [sigBytes, Fips204.sigEncode_form]; simp only [Fips204.bitPack_form]; exact h₄
    have l : (z (finProdFinEquiv (⟨r, hr⟩, ⟨k, hk⟩))).val < 8380417 := ZMod.val_lt _
    rw [now_eq, (hz ⟨r, hr⟩).dig ⟨k, hk⟩, at' _ r hr k hk, centred, ZMod.valMinAbs_def_pos]
    simp only [ShortLived.Packed.row, Bool.cond_eq_ite, Nat.ble_eq, q]
    split_ifs <;> omega
end RimeTwin
