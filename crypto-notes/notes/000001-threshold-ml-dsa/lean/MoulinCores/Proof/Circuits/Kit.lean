import MoulinCores.Proof.Circuits.Lifts

/-! # The coin, the kit and the covered places -/
noncomputable section
namespace MoulinCores.Circuits
open Common Common.KeyOnly SeedEngine SeedEngine.Proof Finset Function Classical
open scoped ENNReal

/-! ## The coin -/
section Coin
variable (k : ℕ) (D : Fin 10 → Table 15 47)
theorem low_add (x : ℕ → Bit) (i j) : low x (i + j) = low x i + 2 ^ i * low (fun l => x (i + l)) j := by
  simp only [low, sum_range_add, mul_sum, pow_add, mul_assoc]
theorem low_digits (ω : CoinSources) : low (digitBit D ω) 40 = ∑ i : Fin 10, 16 ^ i.val * ((D i).pick (ω.1 i)).val := by
  have h (d : ℕ) (hd : d ≤ 10) : low (digitBit D ω) (4 * d) =
      ∑ i ∈ range d, 16 ^ i * if h : i < 10 then ((D ⟨i, h⟩).pick (ω.1 ⟨i, h⟩)).val else 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.mul_succ, low_add, ih (by omega), sum_range_succ, dif_pos (show d < 10 by omega), pow_mul,
        ← (D _).number_chosen (a := 4) rfl, ← number_fun]
      refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl (congrArg number (funext fun l => ?_)))
      have a : (4 * d + l.val) / 4 = d := by omega
      have b : (4 * d + l.val) % 4 = l.val := by omega
      simp only [digitBit, dif_pos (show 4 * d + l.val < 40 by omega), a, b]
  rw [h 10 le_rfl, ← Fin.sum_univ_eq_sum_range (fun i => 16 ^ i * if h : i < 10 then ((D ⟨i, h⟩).pick (ω.1 ⟨i, h⟩)).val else 0)]
  exact sum_congr rfl fun i _ => by rw [dif_pos i.2]
theorem top_lt {k : ℕ} (hk : Scale k) : topMasses k 1 < 2 ^ 47 := by
  have L : 0.4 ≤ circle k := by rcases hk with rfl | rfl | rfl <;> norm_num [circle, stepSize]
  have e : Real.exp (-(circle k / 2)) ≤ 0.9 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (circle k / 2)]
  rw [topMasses, restAtZero, if_neg (by decide), nearest, Nat.floor_lt (by positivity)]
  push_cast; linarith
/-- The top bit, as a value in `Fin 2`. -/
def topOf (u : Fin 47 → Bit) : Fin 2 := if number u < topMasses k 1 then 1 else 0
theorem low_coin {k : ℕ} (hk : Scale k) (ω : CoinSources) : low (coinBit k D ω) 41 =
    let e := ∑ i : Fin 10, 16 ^ i.val * ((D i).pick (ω.1 i)).val
    if topOf k ω.2 = 1 then 2 ^ 40 + e % 2 ^ 29 else e := by
  have t : topCarries k ω 47 = if number ω.2 < topMasses k 1 then 1 else 0 := by
    rw [topCarries, below_eq, low_bitAt, Nat.mod_eq_of_lt (top_lt hk), ← number_eq]
  have two : (1 + 1 : Bit) = 0 := rfl
  simp only [← low_digits, topOf]
  rw [low_succ]
  by_cases h : number ω.2 < topMasses k 1 <;> simp only [h, if_true, if_false] at t ⊢
  · rw [low_mod _ (by norm_num), show 40 = 29 + 11 from rfl, low_add,
      low_congr (y := digitBit D ω) fun j hj => by simp only [coinBit, if_pos hj],
      low_congr (x := fun l => coinBit k D ω (29 + l)) (y := fun _ => 0) fun j hj => by
        simp only [coinBit, if_neg (show ¬ 29 + j < 29 by omega), if_pos (show 29 + j < 40 by omega), t, two, mul_zero]]
    simp [coinBit, t, low, ZMod.val_one, add_comm]
  · rw [low_congr (y := digitBit D ω) fun j hj => by simp only [coinBit, if_pos hj, t, add_zero, mul_one, ite_self]]
    simp [coinBit, t]
theorem mean_top {k : ℕ} (hk : Scale k) (g : Fin 2 → ℝ≥0∞) :
    mean (unif (Fin 47 → Bit)) (fun u => g (topOf k u)) = mean (byMass (topMasses k)) g := by
  have s := (aliasTables.2.2.2 k hk).2
  have lt := top_lt hk
  rw [Fin.sum_univ_two] at s
  have one : #{u : Fin (2 ^ 47) | u.val < topMasses k 1} = topMasses k 1 := by rw [Fin.card_filter_val_lt]; exact min_eq_right lt.le
  have zero : #{u : Fin (2 ^ 47) | ¬ u.val < topMasses k 1} = topMasses k 0 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ 47)))) fun u => u.val < topMasses k 1
    rw [one, card_univ, Fintype.card_fin] at this
    omega
  refine (mean_unif_congr (numberEquiv 47) fun u => g (if u.val < topMasses k 1 then 1 else 0)).trans ?_
  rw [mean_unif, mean, tsum_fintype, Fin.sum_univ_two, CoinCheck.byMass_eq _ (aliasTables.2.2.2 k hk).2 (by positivity),
    CoinCheck.byMass_eq _ (aliasTables.2.2.2 k hk).2 (by positivity), Fintype.card_fin]
  simp only [apply_ite g, sum_ite, sum_const, one, zero, nsmul_eq_mul, ENNReal.add_div, div_eq_mul_inv]
  ring
theorem mean_coin {k : ℕ} (hk : Scale k) (h : ∀ i, (D i).Draws (digitMasses k i)) (g : ℕ → ℝ≥0∞) :
    mean (unif CoinSources) (fun ω => g (low (coinBit k D ω) 41)) = mean (coin k) g := by
  simp only [low_coin D hk, coin, mean_bind', mean_pure']
  rw [mean_unif_prod, unif_pi, ← mean_each_map 10 (fun _ => unif (Pick 4 47)) _ (fun i => (D i).pick)
    fun i g => h i ▸ (D i).mean_pick (a := 4) rfl g]
  exact mean_congr _ fun π _ => mean_top hk fun top =>
    g (if top = 1 then 2 ^ 40 + (∑ i : Fin 10, 16 ^ i.val * ((D i).pick (π i)).val) % 2 ^ 29 else ∑ i : Fin 10, 16 ^ i.val * ((D i).pick (π i)).val)

/-! ## The cells -/
theorem cellBit_eq (e : ℕ) (ω : KitBits) (c : Fin 64) :
    cellBit k D e ω c = if c.val = (e + number ω.1 + low (coinBit k D ω.2) 41) % 2 ^ 41 / 2 ^ 35 then 1 else 0 := by
  set o := plus (maskBit e ω) (coinBit k D ω.2)
  have a : low o 41 = (e + number ω.1 + low (coinBit k D ω.2) 41) % 2 ^ 41 := by
    rw [low_plus, maskBit, low_plus, low_bitAt, ← number_eq, Nat.mod_add_mod, add_assoc, Nat.mod_add_mod, add_assoc]
  have b : low o 41 / 2 ^ 35 = number (topSix k D e ω) := by
    rw [show 41 = 35 + 6 from rfl, low_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_lt ..), zero_add, ← number_fun]
    rfl
  rw [← a, b, cellBit]
  generalize topSix k D e ω = x
  split_ifs with h
  · simp only [h, bitAt_number]
    exact prod_eq_one fun i _ => by generalize x i = y; revert y; decide
  · by_contra ne
    refine h ((number_bitAt (n := 6) c.2).symm.trans (congrArg number (funext fun i => ?_)))
    have := prod_ne_zero_iff.1 ne i (mem_univ i)
    revert this; generalize x i = y; generalize bitAt c i = z; revert y z; decide
end Coin

/-! ## The covered difference -/
variable {n : ℕ}
theorem lifted_sub {x x' : ZMod (2 ^ (n + 1))} (θ) (h : square x = square x') :
    (parity x = parity x' → lifted x θ = lifted x' θ) ∧ (parity x ≠ parity x' → parity (lifted x θ) ≠ parity (lifted x' θ)) := by
  refine ⟨fun e => by rw [eq_of_square h e], fun e e' => e ?_⟩
  have u : parityHom n (Ring.inverse (-1 - 2 * root θ)) = 1 := by
    have := ((isUnit_step (root θ)).ringInverse.map (parityHom n)).ne_zero
    revert this; generalize parityHom n _ = y; revert y; decide
  simp only [lifted, parity_eq, map_mul, u, mul_one, map_sub] at e' ⊢
  exact sub_left_injective e'
/-- Two numbers modulo `2^41` that differ by `2^i` times an integer agree in bit `i` exactly if the integer is even. -/
theorem bitAt_shift (a b : ZMod (2 ^ 41)) {i : ℕ} (hi : i < 41) (M : ℤ) (h : a - b = ((2 ^ i * M : ℤ) : ZMod (2 ^ 41))) :
    bitAt a.val i = bitAt b.val i ↔ (M : Bit) = 0 := by
  obtain ⟨K, hK⟩ : ((2 ^ 41 : ℕ) : ℤ) ∣ a.val - b.val - 2 ^ i * M := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at h ⊢; simp only [ZMod.natCast_zmod_val]; rw [h, sub_self]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi
  have e : (a.val : ℤ) = b.val + 2 ^ i * (M + 2 * (2 ^ d * K)) := by
    have : ((2 ^ 41 : ℕ) : ℤ) = 2 ^ i * 2 ^ d * 2 := by rw [hd]; push_cast; ring
    rw [this] at hK; linear_combination hK
  have q : ((a.val / 2 ^ i : ℕ) : ℤ) = (b.val / 2 ^ i : ℕ) + (M + 2 * (2 ^ d * K)) := by
    push_cast; rw [e, Int.add_mul_ediv_left _ _ (by positivity)]
  have r := congrArg (Int.cast : ℤ → Bit) q
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : Bit) = 0 from rfl, zero_mul, add_zero] at r
  rw [bitAt, bitAt, r, add_eq_left]
theorem flips (ϱ) (β β' θ : Roots 40 41) (i : Fin 41) (sq : ∀ j, square (β j) = square (β' j)) (lo : ∀ j < i, parity (β j) = parity (β' j)) :
    bitAt (difference ϱ β θ).val i = bitAt (difference ϱ β' θ).val i ↔ parity (β i) = parity (β' i) := by
  set d : Fin 41 → ℤ := fun j => ((lifted (β' j) (θ j)).val : ℤ) - (lifted (β j) (θ j)).val
  have split : ∑ j : Fin 41, 2 ^ j.val * d j = 2 ^ i.val * ∑ j : Fin 41, if i ≤ j then 2 ^ (j.val - i.val) * d j else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    · simp [d, (lifted_sub (θ j) (sq j)).1 (lo j (not_le.1 h))]
  rw [bitAt_shift _ _ i.2 _ (by
    rw [← split]; simp only [difference, weighed, d, sub_sub_sub_cancel_left, ← sum_sub_distrib, ← mul_sub]; push_cast; rfl)]
  rw [Int.cast_sum, sum_eq_single i (fun j _ ne => ?_) (by simp), if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
  · simp only [d, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    exact ⟨fun e => by_contra fun ne => (lifted_sub (θ i) (sq i)).2 ne e.symm, fun e => by rw [(lifted_sub (θ i) (sq i)).1 e]⟩
  · split_ifs with h
    · have : j.val - i.val ≠ 0 := by have : i.val ≠ j.val := fun e => ne (Fin.ext e.symm); have : i.val ≤ j.val := h; omega
      simp [show (2 : Bit) = 0 from rfl, this]
    · rfl
theorem mean_difference (ϱ : ZMod (2 ^ 41)) (θ : Roots 40 41 → Roots 40 41) (G : Roots 40 41 → ZMod (2 ^ 41) → ℝ≥0∞) :
    mean (unif (Roots 40 41)) (fun β => G (fun i => square (β i)) (difference ϱ β (θ fun i => square (β i)))) =
      mean (unif (Roots 40 41)) fun β => mean (unif (ZMod (2 ^ 41))) (G fun i => square (β i)) := by
  let back (s : Roots 40 41) (b : Fin 41 → Bit) : Roots 40 41 := fun i => turn (b i) (root (s i))
  have hb (β : Roots 40 41) (b) (i) : square (back (fun i => square (β i)) b i) = square (β i) ∧ parity (back (fun i => square (β i)) b i) = b i :=
    ⟨(square_turn ..).trans (root_square _).2, by simp only [back, parity_turn, (root_square _).1, zero_add]⟩
  have e (β : Roots 40 41) : back (fun i => square (β i)) (fun i => parity (β i)) = β :=
    funext fun i => eq_of_square (hb β (fun i => parity (β i)) i).1 (hb β (fun i => parity (β i)) i).2
  refine Eq.trans (mean_congr _ fun β _ => ?_) ((mean_roots fun s b => G s (difference ϱ (back s b) (θ s))).trans (mean_congr _ fun β _ => ?_))
  · rw [e]
  · have inj : Injective fun b => difference ϱ (back (fun i => square (β i)) b) (θ fun i => square (β i)) := fun b b' h => by
      have all (m : ℕ) : ∀ i : Fin 41, i.val < m → b i = b' i := by
        induction m with
        | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
        | succ m ih =>
          intro i hi
          rw [← (hb β b i).2, ← (hb β b' i).2]
          refine (flips ϱ _ _ (θ fun i => square (β i)) i (fun j => (hb β b j).1.trans (hb β b' j).1.symm) fun j hj => ?_).1
            (congrArg (fun x => bitAt x.val i) h)
          rw [(hb β b j).2, (hb β b' j).2]; exact ih j (by have : j.val < i.val := hj; omega)
      exact funext fun i => all 41 i i.2
    exact mean_unif_congr (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩)) _

theorem covered : Covered := ⟨fun _ _ _ => unif_map_sub _, fun ϱ θ => ext_mean fun g => by
  simp only [mean_map', mean_bind', mean_pure']
  exact mean_difference ϱ θ fun s u => g (s, u), flips⟩

theorem kitLaw : KitLaw := fun D p key V κ known hk h => by
  refine ⟨ext_mean fun g => ?_, fun r hr c => ?_⟩
  · simp only [kitRun, Vault.answer, mean_map, mean_map', mean_bind', mean_pure', number_fun]
    refine mean_congr _ fun hidden _ => (mean_comm ..).trans ?_
    rw [← mean_coin D hk h]
    exact mean_congr _ fun ω _ => mean_difference _ id fun s u =>
      g (((), { V with kits := update V.kits κ ⟨known, hidden, low (coinBit p.k D ω) 41⟩ }), s, u)
  · simp only [kitRun, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨hidden, -, β, -, ω, -, rfl⟩ := hr
    simp only [cellBit_eq, Kit.cell, number_fun]
    refine if_congr (Eq.congr_right (congrArg (· / 2 ^ 35) ?_)) rfl rfl
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [difference, lifted_true, weighed_bits, Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]

end MoulinCores.Circuits
