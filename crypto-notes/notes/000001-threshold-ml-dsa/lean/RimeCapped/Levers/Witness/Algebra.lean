import RimeCapped.Levers.Witness.Claims
import RimeCapped.Levers.Proof.BasicsGrid
import RimeCapped.Witness.Algebra
/-! # The sums, Combine on c', and candidates that agree off I -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
open scoped ENNReal
variable {ρ : Row}

theorem reached_offset {T : ℕ} (b : Rho × Mat) (c c₀ : Challenge) (u : Vec 5 ℤ) (y s : Fin T → Pair) : let t := ∑ l, image b.2 (s l)
    reached (PK.of b t) c (u + ∑ l, ((y l).1 + scale (c - c₀) (s l).1)) = b.2.app (modq u) - scale c₀ (scaleUp (high t)) + ∑ l, image b.2 (y l) -
      modq (∑ l, ((y l).2 + scale (c - c₀) (s l).2)) + scale (c - c₀) (modq (Common.low t)) := by
  intro t
  have := reached_sum b (c - c₀) u y s
  have e (v : Vec 6 Fq) : scale c v = scale (c - c₀) v + scale c₀ v := by rw [← add_scale, sub_add_cancel]
  simp only [reached, PK.of] at this ⊢
  rw [e, ← sub_sub, this]; abel
theorem passes : Passes := fun _ H b c₀ u y s a msg =>
  ⟨reached_offset b _ c₀ u y s, fun hz h => (combine_passes H _ msg (highBits a) _ (hint_of_near h) hz).2.2⟩

/-- The centred refinement at the place p, and the value a before it is reduced modulo q - 1. -/
def fineAt (I : ρ.Places) (r : ρ.Fine) (p : Place) : ℤ :=
  ∑ i with p ∈ I.1 ∧ number I p = i.val, (((r i + (ρ.L'' / 2 : ℕ)).val : ℤ) - (ρ.L'' / 2 : ℕ))
def lifted (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : ρ.Fine) (p : Place) : ℤ := ρ.dA p * (k p).val + ρ.dB * fineAt I r p + (o p).val
theorem position_eq (o : Vec 6 Fq) (I : ρ.Places) (k : ρ.Index) (r : ρ.Fine) (p : Place) : position o I k r p = lifted o I k r p % 8380416 := rfl
/-- A sum of indices, times the step, is the sum of the points modulo q - 1. -/
theorem step_sum (h : ρ.Divides) (p : Place) {ι : Type} (s : Finset ι) (k : ι → ZMod (16 * ρ.Ls p)) :
    ∃ n : ℤ, (ρ.dA p * (∑ l ∈ s, k l).val : ℤ) = ∑ l ∈ s, (ρ.dA p * (k l).val : ℤ) + 8380416 * n := by
  have e : ((∑ l ∈ s, ((k l).val : ℤ) : ℤ) : ZMod (16 * ρ.Ls p)) = (((∑ l ∈ s, k l).val : ℤ) : ZMod (16 * ρ.Ls p)) := by simp
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have d : (ρ.dA p : ℤ) * ρ.Ls p = 523776 := by exact_mod_cast dA_mul h p
  refine ⟨n, ?_⟩
  rw [← mul_sum, sub_eq_iff_eq_add'.1 hn]
  push_cast
  linear_combination (16 * n) * d
theorem fineAt_sum {T : ℕ} (I : ρ.Places) (r : Fin T → Vec 6 ℤ) (p : Place) (h : p ∈ I.1 → 2 * |∑ l, (r l p + ρ.dB / 2) / ρ.dB| < ρ.L'') :
    fineAt I (∑ l, steps I (r l)) p = if p ∈ I.1 then ∑ l, (r l p + ρ.dB / 2) / ρ.dB else 0 := by
  split_ifs with hp
  · rw [fineAt, sum_eq_single_of_mem ⟨number I p, number_lt I hp⟩ (by simp [hp]) fun i hi ne => absurd (Fin.ext (mem_filter.1 hi).2.2.symm) ne,
      Finset.sum_apply]
    simp only [steps_number I _ hp]
    rw [← Int.cast_sum, centre_val (h hp)]
  · simp [fineAt, hp]

theorem sums : Sums := by
  intro ρ h h0 A o I y r p p' p'' wrap lie a
  have hL : ρ.Divides := divides ((Dvd.intro _ rfl).trans h) h0
  have ha : a = position o I (∑ l, index (image A (y l))) (∑ l, steps I (r l)) := by simp only [a, sum_add_distrib, add_sub_cancel_right]
  refine ⟨fun n => congrArg (· + ρ.moves I a n) (funext fun x => ?_), ?_⟩
  · exact (high_of_int (by rw [ha, position_eq]; omega) (by rw [ha, position_eq]; omega)).symm
  rcases le_or_gt (q / 2) ρ.T with big | few
  · exact (size_centred_le _).trans (by omega)
  refine size_le_iff.2 fun x => ?_
  have dB : (0 : ℤ) < ρ.dB := by exact_mod_cast dB_pos h
  have short (l) : |r l x| ≤ (8380416 : ℕ) := size_le_iff_abs.1 (Nat.le_of_lt_succ (lie l).1) x
  have fine := fineAt_sum I r x (wrap x)
  have point (l) : (ρ.dA x * (index (image A (y l)) x : ZMod (16 * ρ.Ls x)).val : ℤ) = (image A (y l) x).val := by
    have := val_point hL (index (image A (y l))) x
    rw [point_index hL fun x => ((lie l).2 x).1] at this
    exact_mod_cast this.symm
  have one (l) : ∃ w v : ℤ, ((image A (y l) x).val + ρ.dB * if x ∈ I.1 then (r l x + ρ.dB / 2) / ρ.dB else 0 : ℤ) =
      (image A (y l) x + r l x).val + 8380416 * w + v ∧ (-1 ≤ v ∧ v ≤ 2) ∧ ((image A (y l) x + r l x).val : ℤ) < 8380416 := by
    obtain ⟨⟨c0, c1⟩, f⟩ := (lie l).2 x
    split_ifs at f ⊢ with hx
    · have BA : ρ.dB ∣ ρ.dA x := Dvd.intro _ (dB_mul h (scored_of_mem I hx))
      have BQ : (ρ.dB : ℤ) ∣ 8380416 := by exact_mod_cast (BA.trans (Dvd.intro _ (dA_mul hL x))).trans (by norm_num : 523776 ∣ 8380416)
      have f1 : ((image A (y l) x + r l x).val : ℤ) < 8380416 := by exact_mod_cast f.2
      obtain ⟨w, v, e, b⟩ := one_step dB BQ (by exact_mod_cast BA.trans c0) (by exact_mod_cast f.1) (Int.natCast_nonneg _) (by exact_mod_cast c1) f1
        ((short l).trans_lt (by norm_num)) (val_add_int _ _)
      exact ⟨w, v, e, b, f1⟩
    · rw [f, Int.cast_zero, add_zero (image A (y l) x)]
      exact ⟨0, 0, by ring, by omega, by exact_mod_cast c1⟩
  choose w v e1 b1 b2 using one
  obtain ⟨n, hn⟩ := step_sum hL x univ fun l => index (image A (y l)) x
  set F : ℤ := ∑ l, ((image A (y l) x + r l x).val : ℤ) with hF
  have total : lifted o I (∑ l, index (image A (y l))) (∑ l, steps I (r l)) x = F + ∑ l, v l + (o x).val + 8380416 * (n + ∑ l, w l) := by
    have := sum_congr (s₁ := univ) rfl fun l _ => e1 l
    rw [lifted, fine, Finset.sum_apply, hn]
    simp only [point, sum_add_distrib, ← mul_sum, sum_ite_irrel, sum_const_zero] at this ⊢
    linear_combination this
  have F0 : 0 ≤ F := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have F1 : F ≤ ρ.T * 8380415 := (sum_le_sum (g := fun _ => 8380415) fun l _ => by have := b2 l; omega).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  have v0 : -(ρ.T : ℤ) ≤ ∑ l, v l := le_trans (by simp) (sum_le_sum fun l _ => (b1 l).1)
  have v1 : ∑ l, v l ≤ ρ.T * 2 := (sum_le_sum fun l _ => (b1 l).2).trans_eq (by simp)
  have o1 : (o x).val < 8380417 := ZMod.val_lt _
  have few : ρ.T < 4190208 := few
  refine size_le_of_int (e := ∑ l, v l + (F + ∑ l, v l + (o x).val) / 8380416) ?_ (by omega)
  have img : (o + ∑ l, image A ((y l).1, (y l).2 + r l)) x = (((o x).val + F : ℤ) : Fq) := by
    simp only [hF, Common.image, modq_add, Pi.add_apply, Finset.sum_apply, modq, Int.cast_add, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val, add_assoc]
  rw [Pi.sub_apply, img, modq, ha, position_eq, total, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  show (8380417 : ℤ) ∣ _
  omega

/-- The high bits of a. -/
def highs (a : Vec 6 ℤ) : Top := fun p => (((a p + 261888 - 1) / 523776 : ℤ) : ZMod 16)
theorem highs_pad (h : ρ.Divides) (o : Vec 6 Fq) (I : ρ.Places) (x : ρ.Low) (r : ρ.Fine) (d : Top) :
    highs (position o I (pad x d) r) = highs (position o I (pad x 0) r) + d := funext fun p => by
  have d' : (ρ.dA p : ℤ) * ρ.Ls p = 523776 := by exact_mod_cast dA_mul h p
  have l : lifted o I (pad x d) r p = lifted o I (pad x 0) r p + 523776 * (d p).val := by
    simp only [lifted, val_pad, Pi.zero_apply, ZMod.val_zero]
    push_cast
    linear_combination ((d p).val : ℤ) * d'
  have c : d p = (((d p).val : ℤ) : ZMod 16) := by simp
  rw [Pi.add_apply, highs, highs, position_eq, position_eq, l]
  generalize ((d p).val : ℤ) = y at c ⊢
  rw [c, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
  generalize lifted o I (pad x 0) r p = z
  push_cast
  omega
/-- A uniform string meets a named one at all places off S with the chance 16^(#S - N). -/
theorem agree_off {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ZMod 16) :
    mean (unif (Fin N → ZMod 16)) (fun d => ind (∀ p ∉ S, d p = w p)) = .ofReal (16 ^ (#S - N : ℤ)) := by
  have c : #{d : Fin N → ZMod 16 | ∀ p ∉ S, d p = w p} = 16 ^ #S := by
    rw [show ({d | ∀ p ∉ S, d p = w p} : Finset (Fin N → ZMod 16)) = Fintype.piFinset fun p => if p ∈ S then univ else {w p} from
      Finset.ext fun d => by simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]; exact forall_congr' fun p => by split_ifs with h <;> simp [h],
      Fintype.card_piFinset]
    simp only [apply_ite card, card_univ, ZMod.card, card_singleton, prod_ite_mem, univ_inter, prod_const]
  rw [mean_unif]
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  congr 1
  · have c' : ((#{d : Fin N → ZMod 16 | ∀ p ∉ S, d p = w p} : ℕ) : ℝ≥0∞) = 16 ^ #S := by rw [c]; norm_num
    rw [← c', card_filter, Nat.cast_sum]
    exact sum_congr rfl fun d _ => by unfold ind; split_ifs <;> simp
  · simp [ZMod.card]
theorem named : Named := fun ρ h h0 o I r => by
  have hL := divides h h0
  refine ⟨fun z n w => ?_, fun w hw => ⟨fun _ a n => w n - highs a, fun _ a n n' e => hw (sub_left_injective e), fun k n => add_sub_cancel _ _⟩⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← mean_ind, ← unif_map_equiv (padEquiv ρ), mean_map, unif_prod, mean_bind]
  refine mean_le _ fun x _ => ?_
  rw [mean_map]
  refine le_trans (mean_mono _ fun d _ => ind_mono fun e p hp => ?_) ((agree_off I.1 (w - highs (position o I (pad x 0) r))).trans_le (by rw [card_places]; rfl))
  have := congrFun (show candidate I (position o I (pad x d) r) n = w from e) p
  rw [show candidate I (position o I (pad x d) r) n p = highs (position o I (pad x d) r) p + _ from rfl, z _ _ p hp, add_zero, highs_pad hL] at this
  rw [Pi.sub_apply, ← this, Pi.add_apply, add_sub_cancel_left]
theorem hint_dir (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 8380416) :
    useHint true (x : Fq) = (((x + 261888 - 1) / 523776 : ℤ) : ZMod 16) + if 0 < within x then 1 else -1 := by
  have v : (((x : Fq).val : ℕ) : ℤ) = x := by
    rw [ZMod.val_intCast]; show x % 8380417 = x; omega
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  have c (u w : ℤ) (h : (16 : ℤ) ∣ w - u) : (u : ZMod 16) = w := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 16).2 h
  have e : useHint true (x : Fq) = (((decompose (x : Fq)).1 + (if 0 < (decompose (x : Fq)).2 then 1 else -1) : ℤ) : ZMod 16) := by
    simp only [useHint_form, if_true]; split_ifs <;> push_cast <;> ring
  have e' : ((((x + 261888 - 1) / 523776 : ℤ) : ZMod 16) + if 0 < within x then 1 else -1) =
      (((x + 261888 - 1) / 523776 + (if 0 < within x then 1 else -1) : ℤ) : ZMod 16) := by split_ifs <;> push_cast <;> ring
  rw [e, e']
  refine c _ _ ?_
  simp only [decompose_form, modpm, v, hq, within]
  by_cases a : x % 523776 ≤ 523776 / 2 <;> simp only [a, if_true, if_false]
  · by_cases b : x - x % 523776 = 8380417 - 1 <;> simp only [b, if_true, if_false] <;> split_ifs <;> omega
  · by_cases b : x - (x % 523776 - 523776) = 8380417 - 1 <;> simp only [b, if_true, if_false] <;> split_ifs <;> omega
theorem signs : Signs := by
  refine ⟨fun ρ _ b y s c F e β => reached_offset b c ρ.fixed (ρ.off (b, _) F e β) y s, fun r t o I k f n p h => ?_⟩
  have b : 0 ≤ position o I k f p ∧ position o I k f p < 8380416 := by rw [position_eq]; omega
  rw [show modq (position o I k f) p = ((position o I k f p : ℤ) : Fq) from rfl, hint_dir _ b.1 b.2]
  have m : Levers.moves I.1 (position o I k f) n p = if 0 < within (position o I k f p) then 1 else -1 := by
    unfold Levers.moves; exact if_pos (by by_contra c; exact h (if_neg c))
  rw [← m]; rfl
end RimeCapped.Levers.Wit
