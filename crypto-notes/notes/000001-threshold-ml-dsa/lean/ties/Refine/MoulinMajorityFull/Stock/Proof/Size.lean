import MoulinMajority.Proof.Combined.Print
import Refine.MoulinMajorityFull.Stock.Statement.Plain
import Refine.MoulinMajorityFull.Proof.ClaimStopValues
import Refine.MoulinMajorityFull.Stock.Proof.Top
/-! # Values of the bound, and the plain form

The stops grow with the counts of calls, so their values at 2^128 and 2^180 calls bound them below these counts. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Finset Common Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

/-! ## The stops -/
theorem stops_mono {v v' : Common.Gains} {M : ℕ} (hs : ∀ μ, 0 ≤ μ → v.search 2 (calls (sent M)) μ ≤ v'.search 2 (calls (sent M)) μ)
    (hc : v.collide 2 (calls (sent M)) (1 / 2 ^ 512) ≤ v'.collide 2 (calls (sent M)) (1 / 2 ^ 512))
    (hE : v.freshE 2 (calls (sent M)) M (3 / 2 ^ 512) ≤ v'.freshE 2 (calls (sent M)) M (3 / 2 ^ 512))
    (h0 : 0 ≤ v.freshX 2 (calls (sent M)) M (3 / 2 ^ 512))
    (hX : v.freshX 2 (calls (sent M)) M (3 / 2 ^ 512) ≤ v'.freshX 2 (calls (sent M)) M (3 / 2 ^ 512)) : stops v M ≤ stops v' M := by
  have h1 := hs _ mu3_nonneg
  have h2 := hs _ ballChance_nonneg
  have h3 : blankB v M ≤ blankB v' M := blankB_le_of v M _ _ _ le_rfl hE h0 hX
  unfold stops
  dsimp only
  gcongr
theorem mixed_mono {q d h q' d' h' : ℕ} (hq : q ≤ q') (hd : d ≤ d') (hh : h ≤ h') (M : ℕ) :
    stops (Mix.mixed q d h) M ≤ stops (Mix.mixed q' d' h') M := by
  have hq' : (q : ℝ) ≤ q' := by exact_mod_cast hq
  have hd' : (d : ℝ) ≤ d' := by exact_mod_cast hd
  have hh' : (h : ℝ) ≤ h' := by exact_mod_cast hh
  refine stops_mono (fun μ _ => ?_) ?_ ?_ (Real.sqrt_nonneg _) ?_ <;> simp only [Mix.mixed, Mix.price, Gains.quantum] <;> gcongr
theorem counted_mono {h h' : ℕ} (hh : h ≤ h') (M : ℕ) : stops (Gains.counted h) M ≤ stops (Gains.counted h') M := by
  have hh' : (h : ℝ) ≤ h' := by exact_mod_cast hh
  have n1 : (1 : ℝ) ≤ (calls (sent M) : ℕ) := by exact_mod_cast (show 1 ≤ calls (sent M) by unfold calls; omega)
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  refine stops_mono (fun μ _ => ?_) ?_ ?_ le_rfl le_rfl <;> simp only [Gains.counted] <;> gcongr
  push_cast; linarith
theorem longBall_le (v : Gains) (M : ℕ) : longBall v M ≤ stops v M := by
  have := blankB_nonneg v M
  have h1 := le_max_left 0 (v.search 2 (calls (sent M)) (spentChance Moulin.P + spentChance q + auditChance))
  have h2 := le_max_left 0 (v.collide 2 (calls (sent M)) (1 / 2 ^ 512))
  have h3 : (0 : ℝ) ≤ M * (3 / 2 ^ 512) := by positivity
  unfold stops longBall
  dsimp only
  linarith
set_option exponentiation.threshold 400 in
/-- The three terms beside the game's bound are at most 2^-92 at up to 2^180 calls. -/
theorem rest_mixed {k : Kit G} {M q d h : ℕ} (caps : OnBytes.Caps k (sent M)) (reach : Reach k M) (clash : keyClash k ≤ 1 / 2 ^ 200)
    (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 180) :
    stops (Mix.mixed q d h) M + clashes k + longBall (Mix.mixed q d h) M ≤ 1 / 2 ^ 92 := by
  have h1 := (add_le_add_left (mixed_mono hq hd hh M) _).trans (mixed180S k M caps reach clash)
  have hn := calls_le96 k M caps reach
  have hq' : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have hd' : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have hh' : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have h3 : longBall (Mix.mixed q d h) M ≤ (1 / 2 ^ 64 + 2 * (1 / 2 ^ 48)) ^ 2 :=
    max_le (by positivity) (qsearch_le q d h _ _ (1 / 2 ^ 310) _ _ ballChance_nonneg ballChance_le310 (by positivity) (by positivity)
      (le_trans (by gcongr) (by norm_num : ((2 : ℝ) ^ 96 + 2 * 2 ^ 180) * (1 / 2 ^ 310) ≤ (1 / 2 ^ 64) ^ 2))
      (le_trans (by gcongr) (by norm_num : (2 : ℝ) * 2 ^ 32 * 2 ^ 180 * (1 / 2 ^ 310) ≤ (1 / 2 ^ 48) ^ 2)))
  linarith [show (1 : ℝ) / 2 ^ 93 + (1 / 2 ^ 64 + 2 * (1 / 2 ^ 48)) ^ 2 ≤ 1 / 2 ^ 92 by norm_num]
theorem rest_counted {k : Kit G} {M h : ℕ} (caps : OnBytes.Caps k (sent M)) (reach : Reach k M) (clash : keyClash k ≤ 1 / 2 ^ 200)
    (hh : h ≤ 2 ^ 180) : stops (Gains.counted h) M + clashes k + longBall (Gains.counted h) M ≤ 1 / 2 ^ 92 := by
  have h1 := (add_le_add_left (counted_mono hh M) _).trans (counted180S k M caps reach clash)
  have h3 := longBall_le (Gains.counted h) M
  linarith [clashes_nonneg k, show (1 : ℝ) / 2 ^ 128 + 1 / 2 ^ 128 ≤ 1 / 2 ^ 92 by norm_num]

/-! ## The plain form -/
theorem plain_form (q d h M : ℕ) (R Y Z : ℝ) : OnBytes.bound q d (h + own M : ℕ) R 0 Y Z + 1 / 2 ^ 92 = plainBound q d h M R Y Z := by
  simp only [OnBytes.bound, plainBound, quantumTerm, classicalTerm, latticeTerm, own, add_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
theorem plainFor_of {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop} {N : ℕ}
    {P : (G : Setup) → Program G} (h : OnCode N P)
    (hwin : ∀ (G : Setup) (k : Kit G), k.Ok → ∀ g o (w : World (P G) g), win k g o w → Defeated k g o w) : PlainFor win N P := by
  intro G k M ok tk caps reach clash r Y Z
  obtain ⟨h1, h2⟩ := h G k M ok tk caps reach r Y Z
  have mono (A : Attacker G (Forgery G)) : chance k N (P G) r (win k) A ≤ chance k N (P G) r (Defeated k) A := by
    have := chance_map_le k N (P G) r id (win := win k) (win' := Defeated k) (hwin G k ok) A
    rwa [show (fun pk => id <$> A pk) = A from funext fun pk => bind_ret' _] at this
  refine ⟨fun A q d h hA hq hd hh hs hS => (mono _).trans ((h1 A q d h hA hq hd hh hs hS).trans ?_),
    fun A h hA hh hs hS => (mono _).trans ((h2 A h hA hh hs hS).trans ?_)⟩
  · rw [← plain_form]
    exact add_le_add_right (rest_mixed caps reach clash hq hd (by omega)) _
  · have e := plain_form 0 0 h M G.maxKeys Y Z
    rw [Nat.cast_zero] at e
    rw [← e, bound, Nat.cast_zero]
    exact add_le_add_right (rest_counted caps reach clash (by omega)) _
/-- With no approval at all, each committee has too few. -/
theorem underapproved_of {P : Program G} {g : Tables} (k : Kit G) (ok : G.Ok) (w : World P g) (r : Saved) (c m : Bytes)
    (h : ∀ i, ¬ Approved w i c m) : Underapproved k w r c m := by
  intro ρ some _
  rw [filter_false_of_mem fun i _ => h _, card_empty]
  obtain e | ⟨e, -⟩ := (ok.2 ρ).2.2
  · exact absurd e some.ne_empty
  · have := (ok.2 ρ).2.1
    unfold Setup.f at this; omega
/-- The signers that consented are corrupt or back the message. -/
theorem forged_of_unbacked {P : Program G} {g : Tables} {k : Kit G} {o : Forgery G} {w : World P g} (h : ForgesUnbacked k g o w) :
    Forged k g o w := by
  obtain ⟨r, hv, few⟩ := h
  refine ⟨r, hv, .inr fun ⟨ρ, S, hS, hne, hT, all⟩ => absurd (few ρ (hne.mono hS)) (not_lt.2 (hT.trans (card_le_card fun j hj => ?_)))⟩
  refine mem_filter.2 ⟨hS hj, (Classical.em _).imp_right fun c => ?_⟩
  obtain ⟨s, a, b, d⟩ := all j (mem_sdiff.2 ⟨hj, c⟩)
  exact ⟨s, S, a, b, hj, hS, d⟩
theorem plain_of {N : ℕ} {P : (G : Setup) → Program G} (h : OnCode N P) : Plain N P :=
  ⟨plainFor_of h fun _ _ _ _ _ _ h => h, plainFor_of h fun _ _ _ _ _ _ => .inl,
    plainFor_of h fun _ _ _ _ _ _ u => .inl (forged_of_unbacked u), plainFor_of h fun _ _ _ _ _ _ ⟨s, hs, hu⟩ => .inl ⟨s, hs, .inl hu⟩,
    plainFor_of h fun _ k ok _ _ w ⟨⟨s, hs⟩, hu⟩ => .inl ⟨s, hs, .inl (underapproved_of k ok.1 w s _ _ hu)⟩⟩

/-! ## Values -/
set_option exponentiation.threshold 6000
/-- A power just below 1 of a number near 2^-k costs a factor of at most 1.19, if it lowers the exponent by at most 1/4. -/
theorem pow_le_near {x c θ : ℝ} {k : ℕ} (x0 : 0 ≤ x) (c1 : 1 ≤ c) (hx : x ≤ c / 2 ^ k) (t0 : 0 ≤ θ) (t1 : θ ≤ 1)
    (hk : k - 1 / 4 ≤ k * θ) : x ^ θ ≤ 1.19 * c / 2 ^ k := by
  have r : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.19 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have a : (2 : ℝ) ^ k / 1.19 ≤ (2 ^ k) ^ θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two hk)
    rw [Real.rpow_sub two_pos]
    gcongr
  calc x ^ θ ≤ (c / 2 ^ k) ^ θ := Real.rpow_le_rpow x0 hx t0
    _ = c ^ θ / (2 ^ k) ^ θ := Real.div_rpow (by linarith) (by positivity) θ
    _ ≤ c / (2 ^ k / 1.19) := by gcongr; exact Real.rpow_le_self_of_one_le c1 t1
    _ = _ := by field_simp
theorem inner_near {Y : ℝ} {i : ℕ} (y0 : 0 ≤ Y) (hi : i ≤ 128) (hy : Y ≤ 1 / 2 ^ i) :
    (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) ≤ 1.19 * 1.26 / 2 ^ i := by
  have i' : (i : ℝ) ≤ 128 := by exact_mod_cast hi
  have p : (1 : ℝ) / 2 ^ 128 ≤ 1 / 2 ^ i := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hi)
  have e1 : (1 : ℝ) / 2 ^ 4900 ≤ 0.001 * (1 / 2 ^ 128) := by norm_num
  have e2 : (1 : ℝ) / 2 ^ 134 ≤ 0.016 * (1 / 2 ^ 128) := by norm_num
  have a := pow_le_near (x := Y + 1 / 2 ^ 4900) (c := 1.001) (θ := 511 / 512) (k := i) (by positivity) (by norm_num)
    (by rw [div_eq_mul_one_div 1.001]; linarith) (by norm_num) (by norm_num) (by linarith)
  refine pow_le_near (by positivity) (by norm_num) ?_ (by norm_num) (by norm_num) (by linarith)
  rw [div_eq_mul_one_div 1.26]
  rw [div_eq_mul_one_div (1.19 * 1.001)] at a
  linarith
/-- Below from a bound a^2 on the quantum part, a bound r^2 on the part under the root, and their sum. -/
theorem below_of {Q H R i : ℕ} {z a r x : ℝ} (hQ : Q ≤ 2 ^ 128) (hH : H ≤ 2 ^ 128) (hi : i ≤ 128) (a0 : 0 ≤ a) (r0 : 0 ≤ r)
    (ha : 2 ^ 32 * (Q : ℝ) / 2 ^ 254 ≤ a ^ 2)
    (hr : z + (H + 2 ^ 93) / 2 ^ 254 + 1 / 2 ^ 82 + 1.001 * R * (1 / 2 ^ 1000 + 1.02 * (1.19 * 1.26 / 2 ^ i)) ≤ r ^ 2)
    (hx : (2.001 * a + 1 / 2 ^ 160 + r) ^ 2 + 1 / 2 ^ 92 ≤ x) : Below Q H R (1 / 2 ^ i) z x := by
  intro G k M q d h Y Z caps reach clash hq hd hh hR y0 hY hZ
  have hM := M_le52 k M caps reach
  have hR' : (G.maxKeys : ℝ) ≤ R := by exact_mod_cast hR
  have hq' : (q : ℝ) ≤ Q := by exact_mod_cast hq
  have hd' : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have hh' : ((h + own M : ℕ) : ℝ) ≤ H + 2 ^ 93 := by
    have : (h : ℝ) ≤ H := by exact_mod_cast hh
    unfold own; push_cast; linarith
  have fig (q d : ℝ) (h1 : d * q / 2 ^ 254 ≤ a ^ 2) :
      OnBytes.bound q d (h + own M : ℕ) G.maxKeys 0 Y Z ≤ (2.001 * a + 1 / 2 ^ 160 + r) ^ 2 :=
    OnBytes.figure_le (Nat.cast_nonneg _) a0 r0 h1 (inner_near y0 hi hY) (le_trans (by rw [add_zero]; gcongr) hr) le_rfl
  have f1 := fig q d (le_trans (by gcongr) ha)
  have f2 := fig 0 0 (by simpa using sq_nonneg a)
  have big : Q ≤ 2 ^ 180 := hQ.trans (by norm_num)
  have big' : H ≤ 2 ^ 180 := hH.trans (by norm_num)
  have s1 := rest_mixed caps reach clash (hq.trans big) hd (hh.trans big')
  have s2 := rest_counted caps reach clash (hh.trans big')
  rw [← plain_form]
  unfold bound
  rw [Nat.cast_zero]
  exact ⟨by linarith, by linarith, by linarith⟩
theorem le_rpow_of {x y θ : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : y ≤ x) (t0 : 0 < θ) (t1 : θ ≤ 1) : y ≤ x ^ θ :=
  (Real.self_le_rpow_of_le_one y0 y1 t1).trans (Real.rpow_le_rpow y0 h t0.le)
theorem floor_le (q d h R Y Z : ℝ) (h0 : 0 ≤ h) (R0 : 0 ≤ R) (y0 : 0 ≤ Y) (y1 : Y ≤ 1) (z0 : 0 ≤ Z) :
    1 / 2 ^ 82 + Z + R * Y ≤ OnBytes.bound q d h R 0 Y Z := by
  have a : Y ≤ (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) :=
    le_rpow_of y0 y1 (le_add_of_nonneg_right (by positivity)) (by norm_num) (by norm_num)
  have b : Y ≤ (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) :=
    le_rpow_of y0 y1 (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 134 by positivity]) (by norm_num) (by norm_num)
  unfold OnBytes.bound
  generalize (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) = t at b
  have e : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  generalize (1 : ℝ) / 2 ^ 1000 = ε at e
  have c : 1 / 2 ^ 82 + Z + R * Y ≤ Z + h / 2 ^ 254 + 1 / 2 ^ 82 + 0 + 1.001 * R * (ε + 1.02 * t) := by
    have : R * Y ≤ 1.001 * R * (ε + 1.02 * t) := by nlinarith [mul_nonneg R0 y0, mul_nonneg R0 e, mul_le_mul_of_nonneg_left b R0]
    linarith [show 0 ≤ h / 2 ^ 254 by positivity]
  refine (c.trans_eq (Real.sq_sqrt (le_trans (by positivity) c)).symm).trans ?_
  gcongr
  exact le_add_of_nonneg_left (by positivity)
theorem ceiling_le (i : ℕ) (hi : i ≤ 128) (R : ℕ) (z : ℝ) (z0 : 0 ≤ z) :
    Below (2 ^ 128) (2 ^ 128) R (1 / 2 ^ i) z (1.07 * (1 / 2 ^ 82 + z + 1.6 * R / 2 ^ i)) := by
  have p : (1 : ℝ) / 2 ^ 128 ≤ 1 / 2 ^ i := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hi)
  have e : (1 : ℝ) / 2 ^ 1000 ≤ 0.001 * (1 / 2 ^ 128) := by norm_num
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  rw [show 1.6 * (R : ℝ) / 2 ^ i = 1.6 * (R * (1 / 2 ^ i)) by ring]
  have u0 : 0 ≤ (R : ℝ) * (1 / 2 ^ i) := by positivity
  set S : ℝ := 1 / 2 ^ 82 + z + 1.6 * (R * (1 / 2 ^ i)) with hS
  have S0 : 1 / 2 ^ 82 ≤ S := by linarith
  have sq : √(1.001 * S) ^ 2 = 1.001 * S := Real.sq_sqrt (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 82 by positivity])
  have low : 1 / 2 ^ 41 ≤ √(1.001 * S) := Real.le_sqrt_of_sq_le (by linarith [show ((1 : ℝ) / 2 ^ 41) ^ 2 = 1 / 2 ^ 82 by norm_num])
  refine below_of (a := 1 / 2 ^ 47) (r := √(1.001 * S)) le_rfl le_rfl hi (by norm_num) (Real.sqrt_nonneg _) (by norm_num) ?_ ?_
  · rw [sq, show (1.19 * 1.26 : ℝ) / 2 ^ i = 1.19 * 1.26 * (1 / 2 ^ i) by ring]
    have f : (R : ℝ) * (1 / 2 ^ 1000) ≤ R * (0.001 * (1 / 2 ^ i)) := mul_le_mul_of_nonneg_left (by linarith) R0
    have c : (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 93) / 2 ^ 254 ≤ 0.001 * (1 / 2 ^ 82) := by norm_num
    generalize (1 : ℝ) / 2 ^ 1000 = ε at f
    nlinarith
  · have c : 2.001 * ((1 : ℝ) / 2 ^ 47) + 1 / 2 ^ 160 ≤ 0.0313 * (1 / 2 ^ 41) := by norm_num
    have d : (2.001 * (1 / 2 ^ 47) + 1 / 2 ^ 160 + √(1.001 * S)) ^ 2 ≤ (1.0313 * √(1.001 * S)) ^ 2 := by gcongr; linarith
    rw [mul_pow, sq] at d
    linarith [show (1 : ℝ) / 2 ^ 92 ≤ 0.001 * (1 / 2 ^ 82) by norm_num]
theorem sizes : Sizes where
  floor := floor_le
  ceiling := ceiling_le
  calls64 := below_of (i := 116) (a := 1 / 2 ^ 79) (r := 1.00041 / 2 ^ 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  classical128 := below_of (i := 92) (a := 0) (r := 0.9 / 2 ^ 34) (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  classicalOneKey := below_of (i := 92) (a := 0) (r := 1.12 / 2 ^ 41) (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  quantum128 := below_of (i := 56) (a := 1 / 2 ^ 47) (r := 0.9 / 2 ^ 16) le_rfl le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  quantumOneKey := below_of (i := 56) (a := 1 / 2 ^ 47) (r := 1.004 / 2 ^ 24) le_rfl le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Refine.MoulinMajorityFull.Stock
