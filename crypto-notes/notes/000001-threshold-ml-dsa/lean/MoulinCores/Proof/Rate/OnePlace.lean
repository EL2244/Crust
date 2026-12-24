import MoulinCores.Proof.Rate.SpreadCount
import MoulinCores.Proof.Rate.Plan
import Common.Tools.GaussTail
import Common.Tools.Norm

/-! # One place: the error before the noise, against a sum of signs -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.Negacyclic Finset
open scoped ENNReal

theorem root_convex (b x y t : ℝ) (hb : 0 ≤ b) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    √((t * x + (1 - t) * y) ^ 2 + b) ≤ t * √(x ^ 2 + b) + (1 - t) * √(y ^ 2 + b) := by
  have s0 : 0 ≤ 1 - t := by linarith
  have a := Real.sq_sqrt (show 0 ≤ x ^ 2 + b by positivity)
  have a' := Real.sq_sqrt (show 0 ≤ y ^ 2 + b by positivity)
  have c : x * y + b ≤ √(x ^ 2 + b) * √(y ^ 2 + b) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hb (sq_nonneg (x - y))])
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left c (mul_nonneg t0 s0)
  generalize √(x ^ 2 + b) = A at *
  generalize √(y ^ 2 + b) = B at *
  have e : (t * A + (1 - t) * B) ^ 2 = t ^ 2 * (x ^ 2 + b) + (1 - t) ^ 2 * (y ^ 2 + b) + 2 * (t * (1 - t) * (A * B)) := by
    rw [← a, ← a']; ring
  rw [e]
  nlinarith
theorem bowl_bowl (L c b : ℕ) : Bowl (bowl L c b) := by
  refine ⟨fun x y t t0 t1 => ?_, fun x => (Real.exp_pos _).le⟩
  have r := root_convex b x y t (Nat.cast_nonneg b) t0 t1
  refine le_trans (Real.exp_le_exp.2 ?_) (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) t0 (by linarith) (by ring : t + (1 - t) = 1))
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left r this]
theorem root_move {b x y D : ℝ} (hb : 0 ≤ b) (h : |x - y| ≤ D) : √(x ^ 2 + b) ≤ D + √(y ^ 2 + b) := by
  have d0 : 0 ≤ D := (abs_nonneg _).trans h
  have a := Real.sq_sqrt (show 0 ≤ y ^ 2 + b by positivity)
  have l : |y| ≤ √(y ^ 2 + b) := Real.abs_le_sqrt (by linarith)
  have m : |x| ≤ D + |y| := by have := abs_add_le (x - y) y; rw [sub_add_cancel] at this; linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x ^ 2 ≤ (D + |y|) ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) m 2
  nlinarith [sq_abs y, mul_le_mul_of_nonneg_left l d0]

/-! ## One residue -/
theorem mean_plain {F : ℕ → ℝ} (h : ∀ r, 0 ≤ F r) : mean plainResidue (fun x => .ofReal (F x.val)) = .ofReal (avg 8380416 F) := by
  rw [plainResidue, mean_map, ← mean_range 8380416 h]
  refine congrArg _ (funext fun x => ?_)
  rw [ZMod.val_cast_of_lt (x.2.trans (by norm_num [q]))]
/-- The low part, less one half. -/
def lowAt (x : Fq) : ℝ := (modpm x.val 8192 : ℤ) - 1 / 2
theorem avg_low (G : ℝ → ℝ) : avg 8380416 (fun r => G ((modpm r 8192 : ℤ) - 1 / 2)) = avg 8192 fun r => G (r - ((8192 : ℕ) - 1) / 2) := by
  have e : ∀ u, avg 8192 (fun r => G ((modpm (8192 * u + r : ℕ) 8192 : ℤ) - 1 / 2)) = avg 8192 fun r => G (r - ((8192 : ℕ) - 1) / 2) := by
    intro u
    refine congrArg (· / ((8192 : ℕ) : ℝ)) ?_
    have s1 := sum_range_add (fun r : ℕ => G ((modpm (8192 * u + r : ℕ) 8192 : ℤ) - 1 / 2)) 4097 4095
    have s2 := sum_range_add (fun r : ℕ => G (r - ((8192 : ℕ) - 1) / 2)) 4095 4097
    refine s1.trans (Eq.trans ?_ s2.symm)
    refine (add_comm _ _).trans (congrArg₂ (· + ·) (sum_congr rfl fun r hr => congrArg G ?_) (sum_congr rfl fun r hr => congrArg G ?_)) <;>
      have := mem_range.1 hr
    · rw [show modpm (8192 * u + (4097 + r) : ℕ) 8192 = r - 4095 by unfold modpm; push_cast; split_ifs <;> omega]
      push_cast; ring
    · rw [show modpm (8192 * u + r : ℕ) 8192 = r by unfold modpm; push_cast; split_ifs <;> omega]
      push_cast; ring
  refine (avg_blocks 8192 1023 _).trans ?_
  simp only [e]
  generalize avg 8192 _ = y
  rw [avg, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by norm_num)]
theorem under_low : Under plainResidue lowAt [2048, 1024, 512, 256, 256] := fun Φ hΦ a =>
  (mean_plain (F := fun r => Φ (a + ((modpm r 8192 : ℤ) - 1 / 2))) fun _ => hΦ.nonneg _).trans_le
    (ENNReal.ofReal_le_ofReal ((avg_low fun y => Φ (a + y)).trans_le (centred_low Φ hΦ a)))
theorem under_neg_low : Under plainResidue (fun x => -lowAt x) [2048, 1024, 512, 256, 256] := fun Φ hΦ a =>
  (mean_plain (F := fun r => Φ (a + -((modpm r 8192 : ℤ) - 1 / 2))) fun _ => hΦ.nonneg _).trans_le
    (ENNReal.ofReal_le_ofReal ((avg_low fun y => Φ (a + -y)).trans_le (by
      simpa only [← sub_eq_add_neg, avg_reflect] using centred_low Φ hΦ a)))
/-- The remainder inside the cell, centred. -/
def restAt (x : Fq) : ℝ := (x.val % 4092 : ℕ) - 4091 / 2
theorem avg_cells (G : ℕ → ℝ → ℝ) : avg 8380416 (fun r => G (r / 4092) ((r % 4092 : ℕ) - 4091 / 2)) =
    avg 2048 fun u => avg 4092 fun r => G u (r - ((4092 : ℕ) - 1) / 2) := by
  refine (avg_blocks 4092 2048 _).trans (avg_congr fun u _ => avg_congr fun r hr => ?_)
  rw [show (4092 * u + r) / 4092 = u by omega, show (4092 * u + r) % 4092 = r by omega]
  congr 1; push_cast; ring
theorem under_rest : Under plainResidue restAt [1024, 512, 512] := fun Φ hΦ a =>
  (mean_plain (F := fun r => Φ (a + ((r % 4092 : ℕ) - 4091 / 2))) fun _ => hΦ.nonneg _).trans_le
    (ENNReal.ofReal_le_ofReal ((avg_cells fun _ y => Φ (a + y)).trans_le (avg_le (by norm_num) fun _ _ => centred_rest Φ hΦ a)))
theorem under_neg_rest : Under plainResidue (fun x => -restAt x) [1024, 512, 512] := fun Φ hΦ a =>
  (mean_plain (F := fun r => Φ (a + -((r % 4092 : ℕ) - 4091 / 2))) fun _ => hΦ.nonneg _).trans_le
    (ENNReal.ofReal_le_ofReal ((avg_cells fun _ y => Φ (a + -y)).trans_le (avg_le (by norm_num) fun _ _ => by
      simpa only [← sub_eq_add_neg, avg_reflect] using centred_rest Φ hΦ a)))
/-- The rounding of the sum of the cells, from its parity. -/
def turnAt (n : ℕ) : ℝ := 4092 * (n % 2 : ℕ) - 2046
theorem under_last (κ : ℕ) : Under plainResidue (fun x => restAt x + turnAt (x.val / 4092 + κ)) [2048, 1024, 512, 512] := fun Φ hΦ a => by
  refine (mean_plain (F := fun r => Φ (a + ((r % 4092 : ℕ) - 4091 / 2 + turnAt (r / 4092 + κ)))) fun _ => hΦ.nonneg _).trans_le
    (ENNReal.ofReal_le_ofReal ((avg_cells fun u y => Φ (a + (y + turnAt (u + κ)))).trans_le ?_))
  refine (avg_blocks 2 1024 _).trans_le (avg_le (by norm_num) fun u _ => ?_)
  have one (v : ℕ) : avg 4092 (fun r => Φ (a + (r - ((4092 : ℕ) - 1) / 2 + turnAt v))) ≤ spread [1024, 512, 512] Φ (a + turnAt v) :=
    (avg_congr fun r _ => congrArg Φ (by ring)).trans_le (centred_rest Φ hΦ (a + turnAt v))
  have p := (hΦ.spread [1024, 512, 512]).pair (x := 2046) (w := 2048) (by norm_num [abs_of_nonneg]) a
  have a0 := one (2 * u + 0 + κ)
  have a1 := one (2 * u + 1 + κ)
  rw [avg_two, spread]
  rcases Nat.mod_two_eq_zero_or_one κ with h | h
  · rw [show turnAt (2 * u + 0 + κ) = -2046 by rw [turnAt, show (2 * u + 0 + κ) % 2 = 0 by omega]; norm_num] at a0 ⊢
    rw [show turnAt (2 * u + 1 + κ) = 2046 by rw [turnAt, show (2 * u + 1 + κ) % 2 = 1 by omega]; norm_num] at a1 ⊢
    rw [← sub_eq_add_neg] at a0
    linarith
  · rw [show turnAt (2 * u + 0 + κ) = 2046 by rw [turnAt, show (2 * u + 0 + κ) % 2 = 1 by omega]; norm_num] at a0 ⊢
    rw [show turnAt (2 * u + 1 + κ) = -2046 by rw [turnAt, show (2 * u + 1 + κ) % 2 = 0 by omega]; norm_num] at a1 ⊢
    rw [← sub_eq_add_neg] at a1
    linarith

/-! ## All terms, and the product with the challenge -/
theorem Under.coord {α : Type} {m : ℕ} {μ : PMF α} {g : α → ℝ} {ws : List ℝ} (h : Under μ g ws) (i : Fin m) :
    Under (each m fun _ => μ) (fun x => g (x i)) ws := fun Φ hΦ a =>
  (Gauss.mean_each_coord (fun _ => μ) i fun y => .ofReal (Φ (a + g y))).trans_le (h Φ hΦ a)
/-- The centred error of the terms at one place. -/
def termsAt {T : ℕ} (κ : ℕ) (i : Place) (d : Fin T → Vec 6 Fq) : ℝ := ∑ j, restAt (d j i) + turnAt (∑ j, (d j i).val / 4092 + κ)
theorem under_terms {T n : ℕ} (h : T = n + 1) (κ : ℕ) (i : Place) : Under (each T fun _ => each _ fun _ => plainResidue) (termsAt κ i)
    (copies n [1024, 512, 512] ++ [2048, 1024, 512, 512]) := fun Φ hΦ a => by
  subst h
  have rest := Under.sum (under_rest.coord i) (under_neg_rest.coord i) n (fun _ => 1) n (fun _ => by simp) (by simp)
  rw [mean_each_succ, mean_comm]
  refine le_trans (le_of_eq ?_) (rest.two (fun w => (under_last (∑ j, (w j i).val / 4092 + κ)).coord i) hΦ a)
  refine congrArg _ (funext fun w => congrArg _ (funext fun x => ?_))
  simp only [termsAt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, add_assoc]
  congr 2; ring
/-- The factor of each place in one coefficient of a product with `c`. -/
def factorAt (c : Chal) (i l : Place) : ℤ :=
  if l.divNat = i.divNat then (if l.modNat ≤ i.modNat then c (i.modNat - l.modNat) else -c (i.modNat - l.modNat)) else 0
theorem scale_eq (c : Chal) (v : Vec 6 ℤ) (i : Place) : scale c v i = ∑ l, factorAt c i l * v l := by
  rw [sum_places, sum_eq_single i.divNat (fun j _ hj => sum_eq_zero fun x _ => by
    rw [factorAt, divNat_pair, if_neg hj]; simp) (by simp)]
  simp only [scale, ringMul, factorAt, divNat_pair, modNat_pair, if_true, Int.cast_id]
theorem sum_factor (c : Chal) (i : Place) : ∑ l, |factorAt c i l| = ∑ k, |c k| := by
  rw [sum_places, sum_eq_single i.divNat (fun j _ hj => sum_eq_zero fun x _ => by
    rw [factorAt, divNat_pair, if_neg hj]; simp) (by simp),
    ← Equiv.sum_comp (Equiv.subLeft i.modNat) fun k => |c k|]
  refine sum_congr rfl fun e _ => ?_
  simp only [factorAt, divNat_pair, modNat_pair, if_true, Equiv.subLeft_apply]
  split_ifs <;> simp
theorem abs_factorAt_le {c : Chal} (h : Fit c) (i l : Place) : |factorAt c i l| ≤ 1 := by
  unfold factorAt; split_ifs <;> simp [h.2.1]
theorem scale_near {c : Chal} (h : Fit c) (t : Vec 6 Fq) (i : Place) :
    |((scale c (low t) i : ℤ) : ℝ) - ∑ l, factorAt c i l * lowAt (t l)| ≤ 49 / 2 := by
  have e : ((scale c (low t) i : ℤ) : ℝ) - ∑ l, factorAt c i l * lowAt (t l) = (∑ l, factorAt c i l : ℤ) / 2 := by
    rw [scale_eq]; push_cast
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun l _ => by simp only [lowAt, low_form]; ring
  have b : |∑ l, factorAt c i l| ≤ 49 := (abs_sum_le_sum_abs _ _).trans ((sum_factor c i).trans_le h.2.2)
  rw [e, abs_div, abs_two]
  exact div_le_div_of_nonneg_right (by exact_mod_cast b) zero_le_two

theorem error_near {p : Profile} {τ : ℕ} (hr : p.r = 11) (hr' : p.r₂ = 10) (hT : p.T = 2 * τ + 1) (hτ : τ ≤ 12)
    (d : Fin p.T → Vec 6 Fq) (i : Place) : |(errorOf p d i : ℝ) - termsAt (65 + τ) i d| ≤ 3 / 2 * p.T := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, (d j i).val / 4092 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ j, (d j i).val % 4092 := ⟨_, rfl⟩
  have c1 : C ≤ p.T * 2048 := by
    simpa [← hC] using sum_le_card_nsmul univ (fun j => (d j i).val / 4092) 2048 fun j _ => by
      have : (d j i).val < 8380417 := ZMod.val_lt _
      omega
  have r1 : R ≤ p.T * 4091 := by
    simpa [← hR] using sum_le_card_nsmul univ (fun j => (d j i).val % 4092) 4091 fun j _ => by omega
  have s : ∑ j, d j i = (4092 * C + R : ℕ) := by
    rw [hC, hR, mul_sum, ← sum_add_distrib, Nat.cast_sum]
    exact sum_congr rfl fun j _ => by rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
  have tot : p.total (List.ofFn d) i = (2 * C + 128 + p.T + 2) / 4 * 2 % 2048 := by
    simp only [Profile.total, hr, hr', List.map_ofFn, List.sum_ofFn, Function.comp, hC]
    rfl
  obtain ⟨m, hm⟩ : ∃ m, m = (2 * C + 128 + p.T + 2) / 4 * 2 / 2048 := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π, π = (C + (65 + τ)) % 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (2 * C + 128 + p.T + 2) / 4 * 2 % 2048 := ⟨_, rfl⟩
  have j1 : J + 2048 * m + π = C + 65 + τ := by omega
  have m1 : m ≤ p.T := by omega
  have e : errorOf p d i = R - 4092 * (τ + 1 - π) - m := by
    simp only [errorOf, centred, Pi.add_apply, Pi.sub_apply, List.sum_ofFn, Finset.sum_apply, Profile.moved, tot, s, hr, ← hJ]
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> simp only [q] <;> omega⟩
    have j2 : (J : Fq) + 2048 * m + π = C + 65 + τ := by exact_mod_cast congrArg (Nat.cast (R := Fq)) j1
    rw [show (q - 1) / 2 ^ 11 = 4092 from rfl, show (261888 : Vec 6 Fq) i = 261888 from rfl]
    push_cast
    linear_combination (-4092 : Fq) * j2 + (m : Fq) * q_zero
  have t : termsAt (65 + τ) i d = R - p.T * (4091 / 2) + (4092 * π - 2046) := by
    simp only [termsAt, restAt, turnAt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hC, ← hπ, hR, Nat.cast_sum]
  have m2 : (m : ℝ) ≤ p.T := by exact_mod_cast m1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have T' : (p.T : ℝ) = 2 * τ + 1 := by exact_mod_cast hT
  rw [e, t, abs_le]
  push_cast
  constructor <;> linarith only [m0, m2, T', Nat.cast_nonneg (α := ℝ) τ]

theorem map_copies (m : ℕ) (l : List ℕ) (f : ℕ → ℝ) : (List.replicate m l).flatten.map f = copies m (l.map f) := by
  rw [copies, List.map_flatten, List.map_replicate]
theorem weights_eq (n : ℕ) : (weights n).map (fun w : ℕ => (256 : ℝ) * w) =
    copies 49 [2048, 1024, 512, 256, 256] ++ (copies n [1024, 512, 512] ++ [2048, 1024, 512, 512]) := by
  rw [weights, List.map_append, List.map_append, map_copies, map_copies]
  simp only [List.map_cons, List.map_nil]
  norm_num

theorem place_le {p : Profile} {c : Chal} {τ L c₀ b M : ℕ} (i : Place) (hr : p.r = 11) (hr' : p.r₂ = 10) (hT : p.T = 2 * τ + 1)
    (hτ : τ ≤ 12) (fit : Fit c) (hL : hintTilt p = L / 100) (hb : p.T * p.dev.2 ^ 2 + 250 ^ 2 ≤ b)
    (hc : 356 + 49 / 2 + 3 / 2 * (p.T : ℝ) ≤ c₀) (ok : meanBelow L c₀ b M (weights (2 * τ)) = true) :
    mean (each _ fun _ => plainResidue) (fun t : Vec 6 Fq => mean (each p.T fun _ => each _ fun _ => plainResidue) fun d =>
      .ofReal (Real.exp (49 * load p (errorOf p d i + scale c (low t) i)))) ≤ .ofReal (M / 10000) := by
  have s := Under.sum under_low under_neg_low _ (factorAt c i) 49 (abs_factorAt_le fit i) ((sum_factor c i).trans_le fit.2.2)
  refine le_trans (mean_mono _ fun t _ => mean_mono _ fun d _ => ENNReal.ofReal_le_ofReal ?_)
    ((s.two (fun _ => under_terms hT (65 + τ) i) (bowl_bowl L c₀ b) 0).trans
      (ENNReal.ofReal_le_ofReal (weights_eq _ ▸ meanBelow_sound ok)))
  have e1 := error_near hr hr' hT hτ d i
  have e2 := scale_near fit t i
  have r := root_move (b := b) (x := errorOf p d i + scale c (low t) i)
    (y := 0 + (∑ l, factorAt c i l * lowAt (t l) + termsAt (65 + τ) i d)) (D := 49 / 2 + 3 / 2 * p.T) (Nat.cast_nonneg b) (by
      rw [abs_le] at e1 e2 ⊢; constructor <;> linarith)
  refine Real.exp_le_exp.2 ?_
  have up := Real.sqrt_le_sqrt (add_le_add_right hb (((errorOf p d i : ℝ) + scale c (low t) i) ^ 2))
  rw [load, add_assoc, hL, show ((q : ℕ) : ℝ) - 6784 = 8373633 by norm_num [q]]
  have key : ∀ X Y : ℝ, 356 + X ≤ c₀ + Y → 49 * (16 * (L / 100) * (356 + X) / 8373633) ≤ 784 * (L / 100) * (c₀ + Y) / 8373633 :=
    fun X Y h => by linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) L)]
  exact key _ _ (by linarith only [r, hc, up])

theorem onePlace : OnePlace := by
  intro p c i ok rows fit
  have dev := (priced_sq ok rows.1).2.2
  simp only [deviation] at dev
  rw [Real.sq_sqrt (by positivity), Profile.sure] at dev
  obtain ⟨⟨hr, hr', -, -⟩, ⟨hT, hf, -⟩ | ⟨hT, hf, -⟩⟩ := rows
  · refine (place_le (τ := 8) i hr hr' hT (by norm_num) fit ?_ ?_ ?_ below_large).trans_eq ?_
    · rw [hintTilt, if_pos hT]; norm_num
    · rw [hT, hf] at dev; rw [hT]; norm_num at dev ⊢; linarith
    · rw [hT]; norm_num
    · rw [if_pos hT]; norm_num
  · refine (place_le (τ := 6) i hr hr' hT (by norm_num) fit ?_ ?_ ?_ below_alone).trans_eq ?_
    · rw [hintTilt, if_neg (by omega)]; norm_num
    · rw [hT, hf] at dev; rw [hT]; norm_num at dev ⊢; linarith
    · rw [hT]; norm_num
    · rw [if_neg (by omega)]; norm_num

end MoulinCores.Rate
