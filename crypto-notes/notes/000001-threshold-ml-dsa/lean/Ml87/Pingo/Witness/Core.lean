import Ml87.Pingo.Statement.Attempts
import Ml87.Glaze.JointTest.Witness.Wins
import Ml87.Glaze.JointTest.Proof.Steering
/-! # The game on attempts can be won, and controls on the bits of cells and pads -/
noncomputable section
namespace Ml87.Pingo.Witness
open Common Common.KeyOnly Classical Function Finset
open _root_.JointTest (inside)
open _root_.JointTest.Witness (pr_one w0)
open scoped ENNReal

section Wins
open Common (image)
variable (T : Test)
/-- Signs the empty message with the response zero and no hint. -/
def zeroSigner : T.Player (Bytes × Sig) := fun _ => do
  let k : Public ← call (R := Two (fun _ => Out) T.Reply) (.inr (.inl ()))
  let mu ← digest (fun y => call (R := Two (fun _ => Out) T.Reply) (.inl y)) k.pk []
  let y ← call (R := Two (fun _ => Out) T.Reply) (.inl (mu ++ w1Encode 0))
  pure ([], ⟨take 64 y, 0, fun _ => false⟩)
set_option maxRecDepth 8000 in
theorem zero_forges (N : Test.Counts) (κ : T.Known) : T.forgery N (pure (κ, 0)) (zeroSigner T) = 1 := by
  refine pr_one _ fun g a ha => ?_
  obtain ⟨m, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨d, hd, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
  have z : Common.image m.2 0 = 0 := by funext i; simp [Common.image, Mat.app, modq, ringMul]
  let pk : PK := Key.pub (m, 0) |>.pk
  let mu := take 64 (g (take 64 (g pk.encode) ++ []))
  let ct := take 64 (g (mu ++ w1Encode 0))
  have e : a = (((size (centred (0 : Common.Vec 7 Fq)) < 524288 - 120 ∧ ct = take 64 (g (mu ++ w1Encode fun i => useHint false
      ((pk.A.app 0 - scale (sampleInBall (g ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight (fun _ => false) ≤ 75) ∧
      ([] : Bytes) ∉ ([] : List Bytes)) := (PMF.mem_support_pure_iff _ _).1 ha
  have p : pk = PK.of m 0 := by simp only [pk, Key.pub, Public.pk, z]
  rw [e]
  refine ⟨⟨⟨?_, ?_⟩, by simp [weight]⟩, by simp⟩
  · have : centred (0 : Common.Vec 7 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · rw [p, w0]
theorem counted : (zeroSigner T).Calls 3 1 := fun _ =>
  ⟨⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩,
   ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩

end Wins
/-- **The game can be won.** In each design, under the key zero, three calls of the hash and one call of the game forge for certain. -/
theorem wins (T : Test) : (zeroSigner T).Calls 3 1 ∧ ∀ N κ, T.forgery N (pure (κ, 0)) (zeroSigner T) = 1 := ⟨counted T, zero_forges T⟩

theorem uneven {n : ℕ} (hn : n ≠ 0) (p : PMF (Fin n → Fq)) (hp : ∀ w, p w ≤ ((8380416 : ℕ) ^ n : ℝ≥0∞)⁻¹) :
    p.map (fun w i => (((w i).val / 511 : ℕ) : ZMod (2 ^ 14))) ≠ unif _ := fun e => by
  classical
  let S : Finset Fq := {a | ((a.val / 511 : ℕ) : ZMod (2 ^ 14)) = (100 : ℕ)}
  have c : #S ≤ 511 := by
    refine (card_le_card_of_injOn (t := range 511) (fun a => a.val % 511) (fun a _ => mem_range.2 (Nat.mod_lt _ (by norm_num)))
      fun a ha a' ha' e => ?_).trans_eq (card_range _)
    have l : a.val < 8380417 := ZMod.val_lt a
    have l' : a'.val < 8380417 := ZMod.val_lt a'
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (mem_filter.1 ha).2
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (mem_filter.1 ha').2
    simp only at e
    exact ZMod.val_injective _ (by omega)
  have m : unif (Fin n → ZMod (2 ^ 14)) (fun _ => (100 : ℕ)) ≤ (511 : ℕ) ^ n * ((8380416 : ℕ) ^ n : ℝ≥0∞)⁻¹ := by
    rw [← e, PMF.map_apply]
    refine (tsum_eq_sum (s := Fintype.piFinset fun _ => S) fun w hw => if_neg fun h => hw
      (Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, (congrFun h i).symm⟩)).trans_le ?_
    refine (sum_le_card_nsmul _ _ _ fun w _ => (show _ ≤ p w by split_ifs; exacts [le_rfl, zero_le]).trans (hp w)).trans ?_
    rw [nsmul_eq_mul, Fintype.card_piFinset, Fin.prod_const, Nat.cast_pow]
    gcongr
  rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← div_eq_mul_inv, ← one_div,
    ENNReal.div_le_iff (by simp) (ENNReal.natCast_ne_top _), ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul] at m
  have : 8380416 ^ n ≤ (511 * 2 ^ 14) ^ n := by rw [mul_pow]; exact_mod_cast m
  exact absurd this (not_le.2 (Nat.pow_lt_pow_left (by norm_num) hn))
/-- **Control.** With cells of 14 bits the cells of a uniform image are not uniform. -/
theorem fourteen_bits : inside.map (cells 14) ≠ unif (Pad 14) :=
  uneven (n := 8 * 256) (by norm_num) inside fun w => by
    rw [_root_.JointTest.Proof.inside_apply]
    split_ifs
    exacts [le_rfl, zero_le]

/-- **Control.** With cells of three bits or fewer, some string is a challenge input with a chance above `2⁻⁸⁰⁰⁰`, under all rules. -/
theorem few_bits (b : ℕ) (hb : b ≤ 3) (R : Rules b) (k : Public) (mu : Bytes) :
    ∃ s, 1 / 2 ^ 8000 < (unif (Pad b)).toOuterMeasure {x | ∃ j, s = mu ++ w1Encode (R.high k x j)} := by
  refine ⟨mu ++ w1Encode (R.high k 0 0), lt_of_lt_of_le ?_ (((unif (Pad b)).toOuterMeasure_apply_singleton 0).ge.trans
    (MeasureTheory.measure_mono (Set.singleton_subset_iff.2 ⟨0, rfl⟩)))⟩
  rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, one_div, ENNReal.inv_lt_inv, ← pow_mul]
  exact_mod_cast Nat.pow_lt_pow_right one_lt_two (show b * (8 * 256) < 8000 by omega)

/-- **Pads.** A pad of `b` bits makes a cell of `b` bits uniform. **Control:** under a pad of ten bits, the cells `x` and `x + 1024` of 11 bits never give the same padded value, so
the value shows a bit of the cell. -/
theorem pads : (∀ (b : ℕ) (x : ZMod (2 ^ b)), (unif (ZMod (2 ^ b))).map (x + ·) = unif _) ∧
    ∀ (x : ZMod (2 ^ 11)) (p p' : Fin (2 ^ 10)), x + p.val ≠ x + 1024 + p'.val := by
  refine ⟨fun b x => unif_map_equiv (Equiv.addLeft x), fun x p p' e => ?_⟩
  rw [add_assoc, add_right_inj, show (1024 : ZMod (2 ^ 11)) + p'.val = (1024 + p'.val : ℕ) by push_cast; rfl,
    ZMod.natCast_eq_natCast_iff'] at e
  omega

end Ml87.Pingo.Witness
