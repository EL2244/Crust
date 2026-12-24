import Whiteout.Statement.Steer
import Common.Ladder.Proof.Ring
/-! # The steering rule meets the conditions of the proof -/
noncomputable section
namespace Whiteout
open Common Classical Finset Function

/-- `f` lies within `e/2` points of the exact phase of `x`. -/
def Close (x : Fq) (f e : ℤ) : Prop := ∃ X : ℤ, (X : Fq) = x ∧ |2 * (65536 * X - 8380417 * f)| ≤ e * 8380417
theorem cast_q : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
theorem close_phase (x : Fq) : Close x (phase x) 1 := by
  refine ⟨x.val - 8380417 * ((65536 * x.val + 4190208) / 8380417 / 65536), ?_, ?_⟩
  · rw [Int.cast_sub, Int.cast_mul, cast_q, zero_mul, sub_zero]; simp
  · rw [abs_le, phase]; omega
theorem Close.neg {x f e} (h : Close x f e) : Close (-x) (-f) e := by
  obtain ⟨X, hX, hb⟩ := h
  refine ⟨-X, by rw [Int.cast_neg, hX], ?_⟩
  rw [abs_le] at *; omega
theorem Close.add {x y f g e e'} (h : Close x f e) (h' : Close y g e') : Close (x + y) (f + g) (e + e') := by
  obtain ⟨X, hX, hb⟩ := h
  obtain ⟨Y, hY, hb'⟩ := h'
  refine ⟨X + Y, by rw [Int.cast_add, hX, hY], ?_⟩
  rw [abs_le] at *; omega
theorem Close.cell {x f} (h : Close x f 3) :
    (x - 523776 * ((((f + 2048) % 65536 / 4096 : ℤ) : ZMod 16).val : Fq)).valMinAbs.natAbs ≤ 261888 + 256 := by
  obtain ⟨X, hX, hb⟩ := h
  have hv : ((((f + 2048) % 65536 / 4096 : ℤ) : ZMod 16).val : ℤ) = (f + 2048) % 65536 / 4096 := by
    rw [ZMod.val_intCast]; omega
  refine Ladder.size_le_of_int (e := X - 8380417 * ((f + 2048) / 65536) - 523776 * ((f + 2048) % 65536 / 4096)) ?_ ?_
  · generalize (((f + 2048) % 65536 / 4096 : ℤ) : ZMod 16).val = u at hv ⊢
    rw [Int.cast_sub, Int.cast_sub, Int.cast_mul, cast_q, zero_mul, sub_zero, hX, ← hv]; push_cast; rfl
  · rw [abs_le] at hb; omega

/-- A rotation moves each coefficient to one place, with a sign, in every ring alike. -/
theorem rot_at {n : ℕ} (g : ZMod 512) (i : Fin (n * 256)) : ∃ (j : Fin (n * 256)) (b : Bool),
    ∀ (S : Type) [CommRing S] (v : Vec n S), rot g v i = if b then -v j else v j := by
  have hg : g.val < 512 := ZMod.val_lt g
  let m : Fin 256 := ⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨finProdFinEquiv (i.divNat, i.modNat - m), (256 ≤ g.val) != (i.modNat < i.modNat - m), fun S _ v => ?_⟩
  unfold rot scale ringMul
  rw [sum_eq_single (i.modNat - m) (fun e _ he => ?_) (by simp)]
  · rw [sub_sub_cancel]
    by_cases h1 : 256 ≤ g.val <;> by_cases h2 : i.modNat < i.modNat - m
    all_goals
      have h3 : (g.val = m) = ¬ 256 ≤ g.val := by simp only [m, eq_iff_iff]; omega
      have h4 : (g.val = m + 256) = (256 ≤ g.val) := by simp only [m, eq_iff_iff]; omega
      simp [h1, h2, h3, h4, ← not_lt]
  · have hne : i.modNat - e ≠ m := fun h => he (by rw [← h, sub_sub_cancel])
    have h5 : ((i.modNat - e : Fin 256) : ℕ) ≠ g.val % 256 := fun h => hne (Fin.ext h)
    have h6 := (i.modNat - e).2
    generalize i.modNat - e = d at h5 h6
    have a : ¬ g.val = d := by omega
    have b : ¬ g.val = d + 256 := by omega
    simp [a, b]

theorem close_rot (g : ZMod 512) (v : Vec 6 Fq) (i) : Close (rot g v i) (rot g (phase ∘ v) i) 1 := by
  obtain ⟨j, b, h⟩ := rot_at g i
  rw [h Fq v, h ℤ (phase ∘ v), comp_apply]
  split_ifs
  · exact (close_phase (v j)).neg
  · exact close_phase (v j)

theorem candidate_near (U : Tuning) (A : Mat) (w : Vec 6 Fq) (j : Fin 256) :
    Near (w + (rot U.a (column A 0) + rot U.b (column A 1))) (U.candidate A w j) := by
  refine le_trans (card_le_card (t := univ.map U.near) fun i hi => ?_) (by simp)
  by_contra hn
  have e : U.candidate A w j i = cells A w U.a U.b i := by
    rw [Tuning.candidate, filter_false_of_mem fun b _ h => hn (mem_map.2 ⟨b, mem_univ _, h.1⟩), sum_empty, add_zero]
  have h1 := (mem_filter.1 hi).2
  have h2 := (((close_phase (w i)).add (close_rot U.a (column A 0) i)).add (close_rot U.b (column A 1) i)).cell
  simp only [centred, Pi.sub_apply, Pi.add_apply, e, ← add_assoc] at h1
  exact absurd h2 (not_le.2 h1)

theorem candidate_inj (U : Tuning) (A : Mat) (w : Vec 6 Fq) : Injective (U.candidate A w) := fun j j' h => by
  have key (j : Fin 256) (b : Fin 8) : U.candidate A w j (U.near b) =
      cells A w U.a U.b (U.near b) + if j.val.testBit b then (if U.up b then 1 else -1) else 0 := by
    rw [Tuning.candidate, sum_filter, sum_eq_single b (fun c _ hc => if_neg fun h => hc (U.near.injective h.1)) (by simp)]
    simp
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 8
  · have := congrFun h (U.near ⟨i, hi⟩)
    rw [key, key, add_right_inj] at this
    revert this
    cases j.val.testBit i <;> cases j'.val.testBit i <;> cases U.up ⟨i, hi⟩ <;> decide
  · have h8 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (j.2.trans_le h8), Nat.testBit_eq_false_of_lt (j'.2.trans_le h8)]

attribute [local irreducible] Ball in
theorem steering : Steering := fun N A ball spin known U hb => by
  refine ⟨hb, fun s t w => candidate_inj _ A w, fun s t => ⟨fun κ => rot κ.1 (column A 0) + rot κ.2 (column A 1),
    fun w j => ⟨((U s t w).a, (U s t w).b), candidate_near _ A w j⟩⟩, fun s t w c j h => ?_⟩
  exact of_decide_eq_true (List.mem_filter.1 (List.argmin_mem h)).2
end Whiteout
