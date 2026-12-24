import MoulinTables.Witness.Script
import MoulinTables.Witness.Shares
import MoulinCores.Witness.Stolen
import Common.LowBits.Proof.Divisor

/-! # The premises of the controls on lists can be met -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
open MoulinCores.Witness (flipped ball_flipped dull ball_dull mul_neg_conj partZero)

theorem stock_key : ∃ s ∈ Stock.key.support, KeyTest s ∧ s.1 0 ≠ 0 := by
  by_contra c
  have g := keysPass
  have a := partZero.1
  rw [← mean_ind] at g a
  have := g.trans ((mean_ind_mono _ (E' := fun s : Pair => s.1 0 = 0) fun s hs h => by_contra fun n => c ⟨s, hs, h, n⟩).trans a)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
theorem some_admitted : ∃ o : Out, sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o) := by
  by_contra c
  have := challengesPass
  rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o _ h => c ⟨o, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  norm_num at this
theorem shift_ne {c : Chal} (hc : c ≠ 0) {s : Vec 5 ℤ} (hs : s 0 ≠ 0) : scale c s ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := LowBits.noZeroDivisor c hc (fun e => (s (finProdFinEquiv (0, e)) : ℝ)) fun e => hs (by
    have : s (finProdFinEquiv (0, 0)) = 0 := by simpa using congrFun e 0
    exact this)
  have := congrArg (Int.cast : ℤ → ℝ) (congrFun h (finProdFinEquiv (0, j)))
  refine hj (Eq.trans ?_ (this.trans Int.cast_zero))
  have d : (finProdFinEquiv ((0 : Fin 5), j)).divNat = 0 ∧ (finProdFinEquiv ((0 : Fin 5), j)).modNat = j :=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply ((0 : Fin 5), j))
  simp only [LowBits.times, scale, ringMul, d.1, d.2, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id]

/-- A function under which the challenge follows the length of the message. -/
theorem by_length (o o' o'' : Out) : ∃ H : Bytes → Out, ∀ (pk : PK) (w : High),
    H (commitment H pk [] w) = o ∧ H (commitment H pk [0] w) = o' ∧ H (commitment H pk [0, 0] w) = o'' := by
  let H : Bytes → Out := fun x => if x.length = 48 then (if x.head? = some 0 then o else if x.head? = some 1 then o' else o'')
    else if x.length = 832 then fun _ => x.head?.getD 0 else fun _ => .ofNat 256 (x.length - 64)
  have head (m : ℕ) (b : Fin 256) (l : Bytes) : (take (m + 1) (fun _ => b) ++ l).head? = some b := by
    rw [take, List.ofFn_const, List.replicate_succ (n := 255), List.take_succ_cons, List.cons_append, List.head?_cons]
  have H48 (x : Bytes) (hx : x.length = 48) : H x = if x.head? = some 0 then o else if x.head? = some 1 then o' else o'' := if_pos hx
  have H832 (x : Bytes) (hx : x.length = 832) : H x = fun _ => x.head?.getD 0 := (if_neg (by omega)).trans (if_pos hx)
  have H' (x : Bytes) (hx : x.length ≠ 48) (hy : x.length ≠ 832) : H x = fun _ => .ofNat 256 (x.length - 64) := (if_neg hx).trans (if_neg hy)
  clear_value H
  have e (pk : PK) (m : Bytes) (hm : m.length ≤ 2) (w : High) : H (commitment H pk m w) =
      if some (Fin.ofNat 256 m.length) = some 0 then o else if some (Fin.ofNat 256 m.length) = some 1 then o' else o'' := by
    have l : (take 64 (H pk.encode) ++ m).length = 64 + m.length := by rw [List.length_append, length_take64]
    rw [commitment, H' (take 64 (H pk.encode) ++ m) (by omega) (by omega), l, Nat.add_sub_cancel_left,
      H832 (take 64 _ ++ w1Encode w) (by rw [List.length_append, length_take64, length_w1Encode]), head 63, Option.getD_some,
      H48 _ (length_take48 _), ← head 47 (Fin.ofNat 256 m.length) [], List.append_nil]
  exact ⟨H, fun pk w => ⟨by rw [e _ _ (by simp), if_pos (by decide)], by rw [e _ _ (by simp), if_neg (by decide), if_pos (by decide)],
    by rw [e _ _ (by simp), if_neg (by decide), if_neg (by decide)]⟩⟩
theorem double_zero {x : ℤ} (b : |x| ≤ 196) (z : (x : Fq) - (-x : ℤ) = 0) : x = 0 := by
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, show ((q : ℕ) : ℤ) = 8380417 from rfl] at z
  have := Int.eq_zero_of_abs_lt_dvd z (by rw [abs_le] at b; rw [abs_lt]; constructor <;> linarith [b.1, b.2])
  linarith
theorem twice_ne {c : Chal} {s : Vec 5 ℤ} (h : scale c s ≠ 0) (b : size (scale c s) ≤ 196) : modq (scale c s) - modq (scale (-c) s) ≠ 0 := by
  rw [neg_scale]
  generalize scale c s = v at *
  exact fun z => h (funext fun i => double_zero (by exact_mod_cast size_le_iff_abs.1 b i) (congrFun z i))
attribute [local irreducible] Ball in
theorem ball_ne {c : Chal} (h : c ∈ Ball) : c ≠ 0 := fun z => by
  rw [z, Challenge.ball_eq] at h; simp [Challenge.ball, Challenge.weight] at h
theorem admitted_zero : Admitted 0 := by simp [Admitted, MoulinCores.sideSquares, Negacyclic.mul]

attribute [local irreducible] Ball sampleInBall commitment in
/-- Witness: a stock key that passes its test, a function in place of the hash and three messages meet the premises of the controls on lists, with the
challenges `c`, `-c` and 0 for a `c` with 49 signs. The value `(c - (-c)) s₁` is not zero modulo `q`. -/
theorem steady_met : ∃ (H : Bytes → Out) (key : Key) (m m' m'' : Bytes) (c : Chal), key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ c ∈ Ball ∧ Steady H key m c ∧ Steady H key m' (-c) ∧ Steady H key m'' 0 ∧
    modq (scale c key.2.1) - modq (scale (-c) key.2.1) ≠ 0 := by
  obtain ⟨o, ho, ha⟩ := some_admitted
  obtain ⟨s, hs, hk, h0⟩ := stock_key
  obtain ⟨H, e⟩ := by_length o (flipped o) dull
  exact ⟨H, (0, s), [], [0], [0, 0], sampleInBall o, hs, hk, (Stock.key_short hs).1, (Stock.key_short hs).2, ho,
    ⟨ha, fun w => by rw [(e _ w).1]⟩, ⟨by rw [Admitted, mul_neg_conj]; exact ha, fun w => by rw [(e _ w).2.1, ball_flipped]⟩,
    ⟨admitted_zero, fun w => by rw [(e _ w).2.2, ball_dull]⟩,
    twice_ne (shift_ne (ball_ne ho) h0) (size_scale_challenge_int o (Stock.key_short hs).1)⟩

end MoulinTables.Witness
