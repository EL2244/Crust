import MoulinUnaided.Proof.Box.AlgRingRoot
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Alg
open Classical Finset Shared.Games
variable {S : Type} [AddCommGroup S] {n : ℕ}

theorem at_of (s : Both S) (gm : Fin 128 → S) {i : ℕ} (hi : i < 2946) : (KeyVec.of s gm).at i =
    if i < 1280 then nth s.1 i else if i < 2816 then nth s.2 (i - 1280) else nth gm (i - 2816) := by
  have e : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
  rw [KeyVec.«at», nth, dif_pos (by omega)]
  simp only [KeyVec.of, Fin.val_ofNat, e]
theorem nth_val {α : Type} [Zero α] (v : Fin n → α) (i : Fin n) : nth v i = v i := dif_pos i.2
theorem s_of (s : Both S) (gm : Fin 128 → S) : (KeyVec.of s gm).s = s := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := i.2
    exact (at_of s gm (by omega)).trans (by rw [if_pos (by omega), nth_val])
  · have := i.2
    exact (at_of s gm (by omega)).trans (by rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, nth_val])
theorem gm_of (s : Both S) (gm : Fin 128 → S) : (KeyVec.of s gm).gm = gm := funext fun i => by
  have := i.2
  exact (at_of s gm (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, nth_val])
theorem at_add (v w : KeyVec S) (i : ℕ) : (v + w).at i = v.at i + w.at i := by
  simp only [KeyVec.«at», nth]
  split_ifs
  · rfl
  · exact (add_zero _).symm
theorem s_add (v w : KeyVec S) : (v + w).s = v.s + w.s :=
  Prod.ext (funext fun _ => at_add ..) (funext fun _ => at_add ..)
theorem gm_add (v w : KeyVec S) : (v + w).gm = v.gm + w.gm := funext fun _ => at_add ..

theorem inRange_keyOf (e : Signs) : InRange (keyOf e) := by
  refine ⟨size_le_iff_abs.2 fun i => ?_, size_le_iff_abs.2 fun i => ?_⟩
  · have := (e.1 i).2
    simp only [keyOf, abs_le]
    omega
  · have := (e.2 i).2
    simp only [keyOf, abs_le]
    omega
theorem valMinAbs_small {x : ℤ} (h : |x| ≤ 15) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [abs_le] at h
  rw [Set.mem_Ioc, show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl]
  omega
theorem _root_.MoulinUnaided.Box.reads : Reads := ⟨fun s gm => ⟨s_of s gm, gm_of s gm⟩, inRange_keyOf, fun _ h =>
  Prod.ext (funext fun i => valMinAbs_small ((size_le_iff_abs.1 h.1 i).trans (by norm_num)))
    (funext fun i => valMinAbs_small ((size_le_iff_abs.1 h.2 i).trans (by norm_num)))⟩

theorem cell_lt (gr : Fp) : gr.val / 2 ^ 37 < 120 := by
  have : gr.val < 16476570255361 := gr.val_lt
  omega
theorem _root_.MoulinUnaided.Box.cells : Cells := fun r gv gr => by
  have e (j : Fin 120) : gr.val / 2 ^ 37 = j.val ↔ (⟨_, cell_lt gr⟩ : Fin 120) = j := by rw [Fin.ext_iff]
  simp only [hots, e, sum_ite_eq, mem_filter, mem_univ, true_and]
  exact if_congr Iff.rfl rfl rfl

theorem val_of_pass {x : ℤ} (h1 : -2 ^ 40 ≤ x) (h2 : x < Moulin.P) (h : (x : Fp).val < 2 ^ 20 * q) : ((x : Fp).val : ℤ) = x := by
  have e : ((x : Fp).val : ℤ) = x % (16476570255361 : ℤ) := ZMod.val_intCast x
  have h2 : x < 16476570255361 := h2
  have h : (x : Fp).val < 2 ^ 20 * 8380417 := h
  omega
theorem _root_.MoulinUnaided.Box.reduces : Reduces := fun A s qm hs h => funext fun c => by
  have ha (j k) : |(A c.divNat j k).valMinAbs| ≤ 4190208 := by
    have : (A c.divNat j k).valMinAbs.natAbs ≤ 8380417 / 2 := ZMod.natAbs_valMinAbs_le _
    rw [Int.abs_eq_natAbs]
    omega
  have h1 : |∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat| ≤ 5 * (256 * (4190208 * 4)) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ =>
      abs_ringMul_le (ha j) (size_le_iff_abs.1 hs.1) j _).trans_eq (by simp))
  have h2 := abs_le.1 (size_le_iff_abs.1 hs.2 c)
  have h3 := (qm c).2
  rw [abs_le] at h1
  have e := val_of_pass (by unfold q; omega) (by unfold q Moulin.P; omega) (h c)
  rw [reduced, ← Int.cast_natCast, opened, e]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
    cast_ringMul, ZMod.coe_valMinAbs]
  rfl
end MoulinUnaided.Box.Alg
