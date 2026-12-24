import Common.Tools.RoundingCount
import LowerBounds.Bytes.Spectral.Witness.Main
/-! # The standard's test on `z` lies in the class, and the key part must stay out of the view

FIPS 204's nonce and its test on `z`, under any distribution of challenges such as its own, meet the premises of the
rows for ML-DSA-65 with no error, at a pass rate of 3/5 or more and with at most `2^25600` outputs. The same attempt has a single
output once the view holds the key and the nonce, as `t` and `w` fix them. A nonce that reads the key breaks the core, and
with no simulation the shift alone passes on few outputs. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace LowerBounds.Bytes.Spectral.Witness
open Common Classical Finset
open scoped ENNReal

/-- A challenge that is not zero, with coefficients whose sizes sum to at most 49. -/
abbrev Challenge := {c : Fin 256 → ℤ // c ≠ 0 ∧ ∑ k, |c k| ≤ (49 : ℕ)}
/-- The product with a challenge. -/
def times (c : Fin 256 → ℤ) : Vec 5 ℤ →+ Vec 5 ℤ := .mk' (scale c) (Common.scale_add c)
/-- The vectors of size at most `B`. -/
def within (n B : ℕ) : Finset (Vec n ℤ) := Fintype.piFinset fun _ => Icc (-B : ℤ) B

theorem mem_within {n B : ℕ} {z : Vec n ℤ} : z ∈ within n B ↔ size z < B + 1 := by
  rw [within, Fintype.mem_piFinset, size_lt_iff (by omega)]
  exact forall_congr' fun i => by rw [mem_Icc]; omega
theorem card_within (n B : ℕ) : #(within n B) = (2 * B + 1) ^ (n * 256) := by
  rw [within, Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega
attribute [irreducible] within

theorem nonce_mass {n : ℕ} {s : Vec n ℤ} (hs : size s ≤ 196) (z : Vec n ℤ) :
    boxInt n (-524287) 1048575 (z - s) * ind (size z < 524288 - 196) =
      ((1048575 + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ (n * 256) * ind (size z < 524288 - 196) := by
  by_cases hz : size z < 524288 - 196
  · congr 1
    rw [boxInt_apply, if_pos fun i => ?_]
    have := size_le_iff.1 hs i
    have := (size_lt_iff (by norm_num)).1 hz i
    simp only [Pi.sub_apply]; omega
  · rw [ind_neg hz, mul_zero, mul_zero]

theorem rate_ge {n : ℕ} {s : Vec n ℤ} (hs : size s ≤ 196) (h : 3 * (1048575 + 1) ^ (n * 256) ≤ (2 * 524091 + 1) ^ (n * 256) * 5) :
    3 / 5 ≤ mean (boxInt n (-524287) 1048575) fun y => ind (size (y + s) < 524288 - 196) := by
  rw [mean, ← (Equiv.subRight s).tsum_eq]
  simp only [Equiv.subRight_apply, sub_add_cancel, nonce_mass hs]
  rw [tsum_eq_sum (s := within n 524091) fun z hz => by rw [ind_neg fun e => hz (mem_within.2 e), mul_zero],
    sum_congr rfl fun z hz => by rw [ind_pos (p := size z < 524288 - 196) (mem_within.1 hz), mul_one], sum_const, card_within,
    nsmul_eq_mul, ← ENNReal.inv_pow, ← Nat.cast_pow, ← div_eq_mul_inv]
  have p : 0 < (1048575 + 1) ^ (n * 256) := by positivity
  generalize (1048575 + 1) ^ (n * 256) = a at h p
  generalize (2 * 524091 + 1) ^ (n * 256) = b at h
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 p.ne')) (.inl (ENNReal.natCast_ne_top _)), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.div_le_iff (by norm_num) (by norm_num)]
  exact_mod_cast h

/-- The standard's nonce passes the test on `z` with chance 3/5 or more, under each shift of size at most `β`. -/
theorem pass_rate {s : Vec 5 ℤ} (hs : size s ≤ 196) :
    3 / 5 ≤ mean (boxInt 5 (-524287) 1048575) fun y => ind (size (y + s) < 524288 - 196) := rate_ge hs (by decide +kernel)

theorem shift_short (c : Challenge) {u : Vec 5 ℤ} (hu : u ∈ (boxInt 5 (-4) 8).support) : size (scale c.1 u) ≤ 196 :=
  (size_scale_le c.2.2 u).trans (Nat.mul_le_mul_left 49 (size_le_iff.2 fun i => by have := boxInt_range hu i; omega : size u ≤ 4))

/-- The signer holds the whole key, and the view is the challenge. -/
def standard (D : PMF Challenge) : Attempt Challenge (Vec 5 ℤ) (Vec 5 ℤ) where
  view := D
  key _ := boxInt 5 (-4) 8
  nonce _ := boxInt 5 (-524287) 1048575
  base _ := 0
  act c := times c.1
  pass c u y := ind (size (y + scale c.1 u) < 524288 - 196)
  keep c u y := ind (size (y + scale c.1 u) < 524288 - 196)
  outs _ := within 5 524091
  pass_le _ _ _ := le_rfl
  keep_le _ _ _ := ind_le_one _
  lands c u y h := by
    have e : size (y + scale c.1 u) < 524091 + 1 := by_contra fun e => h (ind_neg e)
    rw [add_zero]; exact mem_within.2 e

/-- **The standard's test meets the premises** of the rows with no error, at a pass rate of 3/5 or more, with 3,200 bytes. -/
theorem standard_met (D : PMF Challenge) : Stock 1 (standard D) ∧ (∀ c, #((standard D).outs c) ≤ 2 ^ (8 * 3200)) ∧
    (∃ sim, (standard D).error sim = 0) ∧ 3 / 5 ≤ (standard D).rate := by
  have n : (2 * 524091 + 1) ^ (5 * 256) ≤ 2 ^ (8 * 3200) := by decide +kernel
  refine ⟨fun c => ⟨fun u => (one_mul _).le, c.1, c.2.1, fun _ => rfl⟩, fun _ => (card_within 5 524091).trans_le n,
    ⟨fun _ z => boxInt 5 (-524287) 1048575 (z - 0) * ind (size z < 524288 - 196), ?_⟩,
    le_mean _ fun c _ => le_mean _ fun u hu => pass_rate (shift_short c hu)⟩
  refine le_zero_iff.1 (mean_le _ fun c _ => mean_le _ fun u hu => le_of_eq (ENNReal.tsum_eq_zero.2 fun z => ?_))
  have : (standard D).shown c u z = boxInt 5 (-524287) 1048575 (z - 0) * ind (size z < 524288 - 196) := by
    refine Eq.trans ?_ ((nonce_mass (shift_short c hu) z).trans (nonce_mass (size_zero.trans_le (Nat.zero_le _)) z).symm)
    show boxInt 5 (-524287) 1048575 (z - 0 - scale c.1 u) * ind (size (z - 0 - scale c.1 u + scale c.1 u) < _) = _
    rw [sub_zero, sub_add_cancel]
  rw [this, tsub_self, add_zero]

/-- A challenge of 49 signs exists. -/
theorem challenge_exists : ∃ c : Challenge, ∑ k, |c.1 k| = 49 :=
  ⟨⟨fun k => if k.val < 49 then 1 else 0, fun e => by simpa using congrFun e 0, by decide +kernel⟩, by decide +kernel⟩

/-- The same key, nonce and test, with a view that holds the key and the nonce. -/
def seen (c : Challenge) : Attempt (Vec 5 ℤ × Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) where
  view := (boxInt 5 (-4) 8).bind fun u => (boxInt 5 (-524287) 1048575).map (u, ·)
  key v := .pure v.1
  nonce v := .pure v.2
  base _ := 0
  act _ := times c.1
  pass v u y := ind (u = v.1 ∧ y = v.2 ∧ size (y + scale c.1 u) < 524288 - 196)
  keep v u y := ind (u = v.1 ∧ y = v.2 ∧ size (y + scale c.1 u) < 524288 - 196)
  outs v := {v.2 + scale c.1 v.1}
  pass_le _ _ _ := le_rfl
  keep_le _ _ _ := ind_le_one _
  lands v u y h := by
    obtain ⟨rfl, rfl, -⟩ : u = v.1 ∧ y = v.2 ∧ _ := by_contra fun e => h (ind_neg e)
    rw [add_zero]; exact mem_singleton_self _

/-- Control: over the view, key and nonce keep their distributions and their independence, a simulation from the view is exact and the rate
stays at 3/5 or more, yet there is one output. So the view must leave the key part hidden. -/
theorem hidden_needed (c : Challenge) : (∀ v, #((seen c).outs v) ≤ 1) ∧ (∃ sim, (seen c).error sim = 0) ∧
    3 / 5 ≤ (seen c).rate := by
  refine ⟨fun _ => (card_singleton _).le, ⟨fun v => (seen c).shown v v.1, ?_⟩, ?_⟩
  · refine le_zero_iff.1 (mean_le _ fun v _ => ((mean_pure v.1 _).trans ?_).le)
    simp only [tsub_self, add_zero, tsum_zero]
  · show _ ≤ mean ((boxInt 5 (-4) 8).bind _) _
    rw [mean_bind]
    refine le_mean _ fun u hu => ?_
    rw [mean_map]
    refine (pass_rate (shift_short c hu)).trans (mean_mono _ fun y _ => ?_)
    show _ ≤ mean (PMF.pure u) fun u' => mean (PMF.pure y) ((seen c).pass (u, y) u')
    rw [mean_pure, mean_pure]
    exact ind_mono fun h => ⟨rfl, rfl, h⟩

/-- No nonce and no rejection: the response is the shift itself. -/
def shiftOnly (c : Challenge) : Attempt Unit (Vec 5 ℤ) (Vec 5 ℤ) where
  view := pure ()
  key _ := boxInt 5 (-4) 8
  nonce _ := .pure 0
  base _ := 0
  act _ := times c.1
  pass _ u y := ind (y = 0 ∧ size u < 4 + 1)
  keep _ _ _ := 1
  outs _ := (within 5 4).image (scale c.1)
  pass_le _ _ _ := ind_le_one _
  keep_le _ _ _ := le_rfl
  lands _ u y h := by
    obtain ⟨rfl, e⟩ : y = 0 ∧ size u < 4 + 1 := by_contra fun e => h (ind_neg e)
    rw [zero_add, zero_add]; exact mem_image_of_mem _ (mem_within.2 e)

/-- Control at the standard's sizes: the key part is hidden and the attempt always passes, with at most `2^4059` outputs. So the rows
need the simulation. -/
theorem simulation_needed_at_size (c : Challenge) : Stock 1 (shiftOnly c) ∧ (∀ v, #((shiftOnly c).outs v) ≤ 2 ^ 4059) ∧
    1 ≤ (shiftOnly c).rate := by
  have n : (2 * 4 + 1) ^ (5 * 256) ≤ 2 ^ 4059 := by decide +kernel
  refine ⟨fun _ => ⟨fun u => (one_mul _).le, c.1, c.2.1, fun _ => rfl⟩,
    fun _ => card_image_le.trans ((card_within 5 4).trans_le n), le_mean _ fun _ _ => le_mean _ fun u hu => le_mean _ fun y hy => ?_⟩
  exact (ind_pos ⟨(PMF.mem_support_pure_iff _ _).1 hy,
    Nat.lt_succ_of_le (size_le_iff.2 fun i => by have := boxInt_range hu i; omega)⟩).ge

/-- Control: a nonce that is minus the key part always shows 0, and the core inequality fails for one output. So the nonce
must be drawn apart from the key part. -/
theorem apart_needed : (∀ u z : ℤ, ind (z = 0) ≤ (PMF.pure (-u) : PMF ℤ) (z - u)) ∧
    ¬ mean bit (fun _ => ∑ z ∈ ({0} : Finset ℤ), min (ind (z = 0)) (ind (z = 0))) ^ (2 * 1) ≤
      #({0} : Finset ℤ) * returns bit 1 * (∑ z ∈ ({0} : Finset ℤ), ind (z = 0)) ^ 1 :=
  ⟨fun u z => by by_cases e : z = 0 <;> simp [ind, e], injective_needed.2⟩

end LowerBounds.Bytes.Spectral.Witness
