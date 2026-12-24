import RimeCapped.Witness.ControlClaims
import RimeCapped.Proof.BasicsGrid
import Common.Tools.Verify
import Common.LowBits.Proof.Divisor
/-! # Combine, places and two responses -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {Q : Type} {R : Q → Type}

/-! ## Combine -/
theorem combine_h (k : PK) (ct : Bytes) (c : Challenge) (a : Vec 6 Fq) (z : Vec 5 ℤ) :
    (combine k ct c (highBits a) z).h = makeHint (a - reached k c z) (reached k c z) := by
  funext p; simp [combine, makeHint_form]
/-- Near a, the hints lead to the high bits of a. -/
theorem hint_of_near {k : PK} {ct : Bytes} {c : Challenge} {a : Vec 6 Fq} {z : Vec 5 ℤ}
    (h : size (centred (a - reached k c z)) < 261888) (p : Place) :
    useHint ((combine k ct c (highBits a) z).h p) (reached k c z p) = highBits a p := by
  have := useHint_makeHint_vec (r := reached k c z) h
  rw [add_sub_cancel] at this
  rw [combine_h, ← this]
theorem w1At_combine {k : PK} {ct : Bytes} {o : Out} {w : Vec 6 (ZMod 16)} {z : Vec 5 ℤ}
    (h : ∀ p, useHint ((combine k ct (sampleInBall o) w z).h p) (reached k (sampleInBall o) z p) = w p) :
    w1At k (combine k ct (sampleInBall o) w z) o = w := funext h
theorem recompute_fixed (H : Bytes → Out) (k : PK) (msg : Bytes) (s : Sig) :
    recompute (fun x => (pure (H x) : Prog Q R Out)) k msg s =
      pure (take 64 (H (take 64 (H k.encode) ++ msg)), w1At k s (H s.ct), sampleInBall (H s.ct)) := rfl
/-- If the hints lead to w and z is short, the verifier accepts at the input of μ and w. -/
theorem combine_passes (H : Bytes → Out) (k : PK) (msg : Bytes) (w : Vec 6 (ZMod 16)) (z : Vec 5 ℤ) :
    let mu := take 64 (H (take 64 (H k.encode) ++ msg)); let ct := take 48 (H (mu ++ w1Encode w)); let c := sampleInBall (H ct)
    let σ := combine k ct c w z
    (∀ p, useHint (σ.h p) (reached k c z p) = w p) → size z < 524288 - 196 →
      w1At k σ (H σ.ct) = w ∧ size (centred σ.z) < 524288 - 196 ∧
      recompute (fun x => (pure (H x) : Prog Q R Out)) k msg σ = pure (mu, w, c) ∧
      verify (fun x => (pure (H x) : Prog Q R Out)) k msg σ = pure True := by
  intro mu ct c σ h hz
  have e : w1At k σ (H σ.ct) = w := w1At_combine h
  have s : size (centred σ.z) < 524288 - 196 := (size_centred_modq z).trans_lt hz
  refine ⟨e, s, by rw [recompute_fixed, e]; rfl, ?_⟩
  rw [verify_fixed, e]
  exact congrArg pure (eq_true (And.intro s (Eq.refl ct)))
theorem reached_sum {T : ℕ} (b : Rho × Mat) (c : Challenge) (u : Vec 5 ℤ) (y s : Fin T → Pair) :
    reached (.of b (∑ l, image b.2 (s l))) c (u + ∑ l, ((y l).1 + scale c (s l).1)) = b.2.app (modq u) + ∑ l, image b.2 (y l) -
      modq (∑ l, ((y l).2 + scale c (s l).2)) + scale c (modq (Common.low (∑ l, image b.2 (s l)))) := by
  simp only [reached, PK.of]
  rw [verifier_point, add_left_inj]
  simp only [Common.image, modq_add, modq_sum, modq_scale, app_add, app_sum, app_scale, scale_add, scale_sum, sum_add_distrib]
  abel
theorem passes : Passes := fun _ H b u y s a msg =>
  ⟨reached_sum b _ u y s, fun hz h => (combine_passes H _ msg (highBits a) _ (hint_of_near h) hz).2.2⟩

/-! ## Two responses -/
theorem scale_injective {n : ℕ} {c : Challenge} (hc : c ≠ 0) : Injective (scale (S := ℤ) (n := n) c) := fun x y e => by
  rw [← sub_eq_zero, ← scale_sub] at e
  rw [← sub_eq_zero]
  generalize x - y = u at e
  funext i
  by_contra hi
  obtain ⟨j, hj⟩ := LowBits.noZeroDivisor c hc (fun e => (u (finProdFinEquiv (i.divNat, e)) : ℝ)) fun e => hi (by
    have := congrFun e i.modNat
    rw [Negacyclic.pair_div_mod, Pi.zero_apply] at this
    rw [Pi.zero_apply]; exact_mod_cast this)
  have := congrFun e (finProdFinEquiv (i.divNat, j))
  simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Pi.zero_apply, Int.cast_id] at this
  exact hj (by unfold LowBits.times; beta_reduce; exact_mod_cast this)
theorem scale_sub_injective : ∀ c c' : Challenge, c ≠ c' → Injective fun s : Vec 5 ℤ => scale (c - c') s :=
  fun _ _ h => scale_injective (sub_ne_zero.2 h)

/-! ## Places -/
/-- If the values on I have the greater gain, the set is I, whatever the keys. -/
theorem places_steer {A : Mat} {x : ρ.Low} (keys : ρ.Keys) {e : Fin ρ.J} {I : Places ρ.m} {hi lo : ZMod ρ.L} (g : ρ.gain lo < ρ.gain hi)
    (s : 6 * ρ.m * ρ.score hi + (1536 - 6 * ρ.m) * ρ.score lo ≤ ρ.S0)
    (h : ∀ p, x p + ((moved A e p + ρ.dA / 2) / ρ.dA : ℕ) = if p ∈ I.1 then hi else lo) : places A x keys e = some I := by
  have above (p p' : Place) (hp : p ∈ I.1) (hp' : p' ∉ I.1) :
      (ρ.nK * ρ.gain lo - (keys p').val : ℤ) < ρ.nK * ρ.gain hi - (keys p).val := by
    have := (keys p).2
    have : (ρ.nK : ℤ) * (ρ.gain lo + 1) ≤ ρ.nK * ρ.gain hi := by gcongr; exact_mod_cast g
    have : (0 : ℤ) ≤ (keys p').val := by positivity
    nlinarith
  have set : ({p | #{p' : Place | p'.divNat = p.divNat ∧ (ρ.nK * ρ.gain (if p ∈ I.1 then hi else lo) - (keys p).val : ℤ) <
      ρ.nK * ρ.gain (if p' ∈ I.1 then hi else lo) - (keys p').val} < ρ.m} : Finset Place) = I.1 := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    by_cases hp : p ∈ I.1
    · refine iff_of_true ((card_lt_card ⟨fun p' h' => ?_, fun c => ?_⟩).trans_eq (I.2 p.divNat)) hp
      · simp only [mem_filter, mem_univ, true_and, if_pos hp] at h' ⊢
        refine ⟨by_contra fun n => ?_, h'.1⟩
        rw [if_neg n] at h'
        exact lt_asymm h'.2 (above p p' hp n)
      · simpa using c (mem_filter.2 ⟨hp, rfl⟩)
    · refine iff_of_false (not_lt.2 ((I.2 p.divNat).ge.trans (card_le_card fun p' h' => ?_))) hp
      simp only [mem_filter, mem_univ, true_and, if_neg hp] at h' ⊢
      exact ⟨h'.2, by rw [if_pos h'.1]; exact above p' p h'.1 hp⟩
  have sum : ∑ p : Place, ρ.score (if p ∈ I.1 then hi else lo) ≤ ρ.S0 := by
    simp only [apply_ite ρ.score, sum_ite, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter, card_places]
    rw [show #{p : Place | p ∉ I.1} = 1536 - 6 * ρ.m by rw [← card_places I, filter_not, filter_mem_eq_inter, univ_inter, card_univ_diff]; simp]
    exact s
  simp only [places, h, set]
  rw [dif_pos ⟨sum, I.2⟩]

/-! ## Zero -/
theorem index_zero : (index 0 : ρ.Index) = 0 := funext fun p => by simp [index]
theorem steps_zero (I : Places ρ.m) : steps I 0 = 0 := funext fun i => sum_eq_zero fun p _ => by
  rcases Nat.eq_zero_or_pos ρ.dB with h | h
  · simp [h]
  · rw [Pi.zero_apply, zero_add, Int.ediv_eq_zero_of_lt (by positivity) (by omega), Int.cast_zero]
theorem highs_zero {A : Mat} {e : Fin ρ.J} (h : ρ.offset e = 0) (I : Places ρ.m) : highs A e I 0 0 = 0 := funext fun p => by
  have : ((ρ.L'' / 2 : ℕ) : ZMod ρ.L'').val = ρ.L'' / 2 := ZMod.val_cast_of_lt (Nat.div_lt_self ρ.L''.pos one_lt_two)
  simp only [highs, moved, h, modq_zero, app_zero, Pi.zero_apply, zero_add, this, sub_self, sum_const_zero, ZMod.val_zero]
  norm_num
end RimeCapped.Wit
