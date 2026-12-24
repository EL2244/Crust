import RobustTables.Proof.Rate.Pick

/-! # Lists with no pick are rare under a fresh coin -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open scoped ENNReal
namespace Blank
variable {p : Profile}

/-- All of `n` independent draws meet a test. -/
theorem mean_all {α : Type} (μ : PMF α) (E : α → Prop) (n : ℕ) :
    mean (each n fun _ => μ) (fun v => ind (∀ j, E (v j))) = mean μ (fun a => ind (E a)) ^ n := by
  induction n with
  | zero => rw [each_zero, mean_pure', pow_zero, ind_pos fun j => j.elim0]
  | succ n ih =>
    simp only [each_succ, mean_bind', mean_pure', Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mean_mul, ih, mean_mul_const]
    rw [pow_succ']
theorem share_le : challengeShare ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [← mean_ind, ENNReal.ofReal_one]; exact mean_ind_le_one ..)
/-- The chance of no pick. -/
theorem miss : mean pickLaw (fun c => c.elim 1 fun _ => 0) = .ofReal ((1 - challengeShare) ^ 16) := by
  have e (v : Fin 16 → Chal) : (firstAdmitted v).elim (1 : ℝ≥0∞) (fun _ => 0) = ind (∀ j, ¬ Admitted (v j)) := by
    cases h : firstAdmitted v with
    | none => exact (ind_pos fun j => by simpa using List.find?_eq_none.1 h (v j) (List.mem_map_of_mem (List.mem_finRange j))).symm
    | some c =>
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
      exact (ind_neg fun a => a j (by simpa using List.find?_some h)).symm
  rw [pickLaw, Common.mean_map']
  simp only [e]
  rw [mean_all ballLaw (fun c => ¬ Admitted c), ENNReal.ofReal_pow (sub_nonneg.2 share_le), challengeShare, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  exact congrArg (· ^ 16) (ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm ..).trans (mean_ind_add_not ..)))

variable (key : Key) (l : Listing p) (κ : Toss) (mu : Bytes)
theorem leaves_gap (xs : List Position) (i : ℕ) : Leaves (· ≤ 1) (gap key l κ mu xs i) := by
  induction xs generalizing i with
  | nil => exact zero_le_one
  | cons x xs ih =>
    rw [gap]
    generalize pickAt key.1.2 l κ mu i x.commit = d
    refine leaves_bind d fun c => ?_
    cases c
    exacts [le_refl 1, ih _]
theorem only_gap (l' : Listing p) (xs : List Position) (i : ℕ) : Only (Look.In l') (gap key l κ mu xs i) := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih => rw [gap]; refine (only_pickAt ..).bind fun c => ?_; cases c; exacts [trivial, ih _]
variable {key l κ mu}
theorem expect_gap (ok : p.Ok) (hA : Spread key.1.2) (hm : mu.length = 64) (s : Faces p) {N : ℕ} (xs : List Position) (i : ℕ) (T : Tab (Cell.Val (p := p)))
    (hT : Tab.size T + (33 * xs.length : ℕ) ≤ N) (h0 : ∀ i', i ≤ i' → T (.shift κ l i') = none) :
    expect key s T (gap key l κ mu xs i) ≤ xs.length * (.ofReal ((1 - challengeShare) ^ 16) + .ofReal ((N + 33) * bits 378)) := by
  induction xs generalizing i T with
  | nil => exact (expect_pure ..).trans_le zero_le
  | cons x xs ih =>
    obtain ⟨a, b⟩ := freshPick p key s T l κ mu i x.commit N
    rw [gap, expect_bind, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _ : ℝ≥0∞)]
    refine le_trans (mean_mono _ (g' := fun r => r.1.elim 1 (fun _ => 0) +
      xs.length * (.ofReal ((1 - challengeShare) ^ 16) + .ofReal ((N + 33) * bits 378))) fun r hr => ?_) ((mean_add_const ..).trans_le (add_le_add_left ?_ _))
    · obtain ⟨b₁, b₂, -⟩ := b r hr
      cases r.1 with
      | none => exact (expect_pure ..).trans_le le_self_add
      | some c =>
        refine (ih (i + 1) r.2 ((add_le_add_left b₁ _).trans (le_of_eq_of_le ?_ hT)) fun i' h => ?_).trans le_add_self
        · rw [List.length_cons]; push_cast; ring
        · exact (b₂ (.shift κ l i') nofun fun e => by have := (Cell.shift.inj e).2.2; omega).trans (h0 i' (by omega))
    · rw [← miss]
      exact a ok hA hm (le_self_add.trans hT) (h0 i le_rfl) (fun c => c.elim 1 fun _ => 0) fun c => by cases c; exacts [le_refl 1, zero_le_one]
theorem numbers (N n : ℕ) (hn : n ≤ 16) : n * ENNReal.ofReal (((N + 531 : ℕ) + 33) * bits 378) + 1 * .ofReal (N * bits 512) ≤ stale N := by
  have p1 := Honest.bits_pos 378; have p2 := Honest.bits_pos 512
  rw [one_mul, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : bits 512 ≤ bits 378 := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have c : bits 370 = 256 * bits 378 := by
    rw [bits, bits, show (-370 : ℝ) = (8 : ℕ) + -378 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast]; norm_num
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have n1 : (n : ℝ) ≤ 16 := by exact_mod_cast hn
  have d : n * ((N + 564) * bits 378) ≤ 16 * ((N + 564) * bits 378) := by gcongr
  have e : N * bits 512 ≤ N * bits 378 := by gcongr
  rw [c]; push_cast; nlinarith
end Blank
open Blank

theorem blankOk : BlankOk := fun p key n₁ N ok hA small => by
  have top (l : Listing p) : Leaves (· ≤ 1) ((blankGauge p key n₁ N).val l) := by
    show Leaves _ (if _ then _ else _)
    split_ifs
    exacts [leaves_onList _ _ fun _ _ => leaves_gap .., zero_le_one]
  refine ⟨⟨fun _ => zero_le_one, zero_le_one, (mean_const ..).le⟩, ⟨(add_le_add (min_le_left ..) small).trans (by norm_num), fun l _ => ?_⟩, fun l => ?_,
    fun s T l hT ⟨hc, h0, len, _⟩ => ?_⟩
  · simpa only [id_map'] using leaves_map (f := fun t : ℝ≥0∞ => t) (v := (· ≤ 17)) (fun t h => h.trans (by norm_num)) (top l)
  · show Only _ (if _ then _ else _)
    split_ifs
    exacts [only_onList _ _ fun _ _ => only_gap .., trivial]
  · show _ ≤ min _ _ + _
    rw [← min_add_add_right]
    refine le_min (le_add_right (expect_le _ _ _ (top l))) ?_
    show expect key s T (if _ then _ else _) ≤ _
    split_ifs with h
    swap
    · exact (expect_pure ..).trans_le zero_le
    refine (onList_le key s T hT hc h0 (fun _ _ => leaves_gap ..) fun κ mu T' hm hT' h' _ =>
      expect_gap (N := N + 531) ok hA hm s _ 0 T' ?_ fun i _ => h' i).trans ?_
    · refine (add_le_add_left hT' _).trans ?_
      exact_mod_cast (by omega : N + 3 + 33 * l.positions.length ≤ N + 531)
    · rw [mul_add, add_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg n₁), ENNReal.ofReal_natCast]
      exact add_le_add (mul_le_mul_left (Nat.cast_le.2 h) _) (numbers N _ len)

end RobustTables.Rate
