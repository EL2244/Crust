import Aggregate.Proof.Tail
import Aggregate.Proof.Family
import Digest.Main
/-! The constants for five ring members. The kernel checks each inequality between fractions. -/
noncomputable section
namespace Aggregate.Tail
open Finset Digest.Family

theorem step {η h : ℕ} {r a : ℚ} (x : ℚ) (hr : 0 ≤ r) (h1 : r ^ h ≤ x) (h2 : moment η x ≤ a) : moment η (r ^ h) ≤ a :=
  (moment_mono η (pow_nonneg hr h) h1).trans h2
theorem blocks {r M γ : ℚ} (nb e : ℕ) (c c' : ℚ) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hγ : 0 ≤ γ) (h1 : c ≤ r ^ 1000)
    (h2 : c' ≤ r ^ e) (h : M ≤ γ * (c ^ nb * c')) : M ≤ γ * r ^ (1000 * nb + e) := by
  rw [pow_add, pow_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hc h1 nb) h2 hc'
    (pow_nonneg (hc.trans h1) nb)) hγ)
theorem secret {η n T : ℕ} {R m : ℚ} (hR : 0 ≤ R) (h : moment η R ≤ m) :
    moment η R ^ n / R ^ T ≤ m ^ n / R ^ T :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (moment_nonneg η hR) h n) (pow_nonneg hR T)
theorem halves {x a b : ℚ} (h : x ≤ a) (ha : a ≤ 1 / 2 ^ 277) (hb : b ≤ 1 / 2 ^ 277) :
    ((1 : ℕ) : ℚ) * x + b ≤ 1 / 2 ^ 276 := by
  have : (1 : ℚ) / 2 ^ 277 + 1 / 2 ^ 277 = 1 / 2 ^ 276 := by decide +kernel
  rw [Nat.cast_one, one_mul, ← this]
  exact add_le_add (h.trans ha) hb
theorem const_prod (n : ℕ) {x a : ℚ} (h0 : 0 ≤ x) (h : x ≤ a) : ∏ _a : Fin 1, ∏ _v : Fin n, x ≤ a ^ n := by
  simpa using pow_le_pow_left₀ h0 h n
theorem prod_period (f : ℕ → ℚ) (m : ℕ) : ∏ v ∈ range (16 * m), f (v % 16) = (∏ j ∈ range 16, f j) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, prod_range_add, ih, pow_succ]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hj)])
theorem ring_prod (r a₁ a₂ a₃ : ℚ) (hr : 0 ≤ r) (h1 : moment 6 (r ^ 827) ≤ a₁) (h2 : moment 6 (r ^ 511) ≤ a₂)
    (h3 : moment 6 (r ^ 128) ≤ a₃) : ∏ v : Fin 4096, moment 6 (r ^ half (if v.val % 16 < 5 then 1654 else
      if v.val % 16 < 10 then 1022 else if v.val % 16 = 10 then 255 else 0)) ≤ (a₁ ^ 5 * a₂ ^ 5 * a₃) ^ 256 := by
  have one : moment 6 1 = 1 := by decide +kernel
  have n := fun h => moment_nonneg 6 (pow_nonneg hr h)
  rw [Fin.prod_univ_eq_prod_range (fun v => moment 6 (r ^ half (if v % 16 < 5 then 1654 else if v % 16 < 10 then 1022
    else if v % 16 = 10 then 255 else 0))) 4096, show 4096 = 16 * 256 from rfl, prod_period fun j =>
      moment 6 (r ^ half (if j < 5 then 1654 else if j < 10 then 1022 else if j = 10 then 255 else 0))]
  have e : ∏ j ∈ range 16, moment 6 (r ^ half (if j < 5 then 1654 else if j < 10 then 1022 else if j = 10 then 255
      else 0)) = moment 6 (r ^ 827) ^ 5 * moment 6 (r ^ 511) ^ 5 * moment 6 (r ^ 128) := by
    simp only [prod_range_succ, prod_range_zero, half]
    norm_num [one, pow_succ (moment 6 _), mul_assoc]
  rw [e]
  have := n 827; have := n 511; have := n 128
  have := (n 827).trans h1; have := (n 511).trans h2
  gcongr

theorem ring_pinned : Pinned (ring 4096) 0.531 := by
  refine ⟨⟨2693800, 2670, 4554 / 4553, 15 / 8, 98464010267196143074 / 2 ^ 120⟩,
    ⟨by norm_num, by norm_num, by decide +kernel, fun g => ?_⟩, by decide +kernel, ?_⟩
  · refine (ring_prod (4554 / 4553) (1504253723444384444 / 2 ^ 60) (1352237987658482266 / 2 ^ 60)
      (1198189441078808326 / 2 ^ 60) (by norm_num)
      (step (1382533513882065351 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))
      (step (1289843029399044818 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))
      (step (1185790220027155442 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))).trans' (le_of_eq ?_) |>.trans
      (blocks 2693 800 (1470536022121155914364 / 2 ^ 70) (1407344671821022610235 / 2 ^ 70) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact Fin.prod_univ_one _
  · exact halves (a := (1657324662872342528 / 2 ^ 60) ^ 4096 / (15 / 8) ^ 2671) (secret (by norm_num) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem tree_pinned : Pinned treeRing 0.986 := by
  refine ⟨⟨2691900, 2670, 4578 / 4577, 15 / 8, 149322963275211231837 / 2 ^ 120⟩,
    ⟨by norm_num, by norm_num, by decide +kernel, fun g => ?_⟩, by decide +kernel, ?_⟩
  · refine (ring_prod (4578 / 4577) (1501992066883876500 / 2 ^ 60) (1351053058392165801 / 2 ^ 60)
      (1197944599568581692 / 2 ^ 60) (by norm_num)
      (step (1381217646953234778 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))
      (step (1289084333816946586 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))
      (step (1185615467532822200 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))).trans' (le_of_eq ?_) |>.trans
      (blocks 2691 900 (1468843777218556948250 / 2 ^ 70) (1437103399041671858238 / 2 ^ 70) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact Fin.prod_univ_one _
  · exact halves (a := (1657324662872342528 / 2 ^ 60) ^ 4096 / (15 / 8) ^ 2671) (secret (by norm_num) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem flat_pinned : Pinned flatRing 0.967 := by
  refine ⟨⟨1857300, 8046, 2351 / 2350, 34 / 27, 775583553294159678 / 2 ^ 120⟩,
    ⟨by norm_num, by norm_num, by decide +kernel, fun g => ?_⟩, by decide +kernel, ?_⟩
  · have h : moment 128 ((2351 / 2350) ^ half 127) ≤ 1383978071478919184 / 2 ^ 60 :=
      step (1184744819760294824 / 2 ^ 60) (by norm_num) (by decide +kernel) (by
        simp only [moment, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    refine le_trans (b := (1383978071478919184 / 2 ^ 60) ^ 4096) ?_
      (blocks 1857 300 (1806618901565512898654 / 2 ^ 70) (1341311822209625418875 / 2 ^ 70) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have h0 : 0 ≤ moment 128 ((2351 / 2350) ^ half 127) := moment_nonneg _ (by positivity)
    dsimp only
    generalize moment 128 ((2351 / 2350) ^ half 127) = x at h h0 ⊢
    exact const_prod 4096 h0 h
  · exact halves (a := (1730247244368320439 / 2 ^ 60) ^ 4096 / (34 / 27) ^ 8047) (secret (by norm_num) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem flat12_pinned : Pinned flat12 0.956 := by
  refine ⟨⟨1743000, 8046, 2325 / 2324, 34 / 27, 80716936339491709872 / 2 ^ 120⟩,
    ⟨by norm_num, by norm_num, by decide +kernel, fun g => ?_⟩, by decide +kernel, ?_⟩
  · have h1 : moment 128 ((2325 / 2324) ^ 64) ≤ 1386956507888866917 / 2 ^ 60 :=
      step (1185105692842445195 / 2 ^ 60) (by norm_num) (by decide +kernel) (by
        simp only [moment, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    have h2 : moment 128 ((2325 / 2324) ^ 4) ≤ 1165682884442394838 / 2 ^ 60 :=
      step (1154907160129189738 / 2 ^ 60) (by norm_num) (by decide +kernel) (by
        simp only [moment, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    refine le_trans (b := ((1386956507888866917 / 2 ^ 60) ^ 15 * (1165682884442394838 / 2 ^ 60)) ^ 256) ?_
      (blocks 1743 0 (1815236452291295516153 / 2 ^ 70) 1 (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have n1 : 0 ≤ moment 128 ((2325 / 2324) ^ 64) := moment_nonneg _ (by positivity)
    have n2 : 0 ≤ moment 128 ((2325 / 2324) ^ 4) := moment_nonneg _ (by positivity)
    have e : ∀ v : ℕ, moment 128 ((2325 / 2324 : ℚ) ^ half (if v % 16 = 15 then 7 else 127)) =
        (fun j => if j = 15 then moment 128 ((2325 / 2324) ^ 4) else moment 128 ((2325 / 2324) ^ 64)) (v % 16) := by
      intro v; by_cases h : v % 16 = 15 <;> simp only [h, if_true, if_false, half]
    dsimp only
    rw [Fin.prod_univ_one]
    simp only [e]
    generalize moment 128 ((2325 / 2324) ^ 64) = x at h1 n1 ⊢
    generalize moment 128 ((2325 / 2324) ^ 4) = y at h2 n2 ⊢
    rw [Fin.prod_univ_eq_prod_range (fun v => (fun j => if j = 15 then y else x) (v % 16)) 4096,
      show 4096 = 16 * 256 from rfl, prod_period fun j => if j = 15 then y else x]
    have : ∏ j ∈ range 16, (if j = 15 then y else x) = x ^ 15 * y := by
      simp only [prod_range_succ, prod_range_zero]; norm_num; left; ring
    rw [this]
    have := n1.trans h1
    gcongr
  · exact halves (a := (1730247244368320439 / 2 ^ 60) ^ 4096 / (34 / 27) ^ 8047) (secret (by norm_num) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem flat14_pinned : Pinned flat14 0.936 := by
  refine ⟨⟨230400, 8046, 306 / 305, 34 / 27, 299838185872388827670 / 2 ^ 120⟩,
    ⟨by norm_num, by norm_num, by decide +kernel, fun g => ?_⟩, by decide +kernel, ?_⟩
  · have h : moment 128 ((306 / 305) ^ half 15) ≤ 1373864867834243693 / 2 ^ 60 :=
      step (1183511376438661482 / 2 ^ 60) (by norm_num) (by decide +kernel) (by
        simp only [moment, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    refine le_trans (b := (1373864867834243693 / 2 ^ 60) ^ 4096) ?_
      (blocks 230 400 (31166413708549242646623 / 2 ^ 70) (4372547644760933905694 / 2 ^ 70) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have h0 : 0 ≤ moment 128 ((306 / 305) ^ half 15) := moment_nonneg _ (by positivity)
    dsimp only
    generalize moment 128 ((306 / 305) ^ half 15) = x at h h0 ⊢
    exact const_prod 4096 h0 h
  · exact halves (a := (1730247244368320439 / 2 ^ 60) ^ 4096 / (34 / 27) ^ 8047) (secret (by norm_num) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem ringFigures : RingFigures := ⟨ring_pinned, tree_pinned, flat_pinned, flat12_pinned, flat14_pinned⟩

theorem ind_chance {β : Type} (μ : PMF β) (q : β → Prop) {_ : ∀ z, Decidable (q z)} :
    (∑' z, μ z * ind (q z)).toReal = Digest.chance (μ.map fun z => decide (q z)) := by
  rw [Digest.chance, PMF.map_apply]
  refine congrArg _ (tsum_congr fun z => ?_)
  by_cases c : q z <;> simp [ind, c]

theorem ringTails : RingTails := by
  intro Place _ hN p hp
  have key : ∀ p w, Room p → p.limit ≤ 2 ^ 64 → Pinned p w → (familyDigest p Place).Binds (allNarrow p) ∧
      (familyDigest p Place).wide (allNarrow p) ≤ 1 / 2 ^ 276 := fun p w hr hl ⟨c, h1, _, h3⟩ =>
    ⟨(Proof.familyBinds (Digest.Main.familyDecoding p) (Digest.Main.familyDecodingNarrow p)
      (Digest.Main.familyWorldTrapdoor p) hr).2, (tailBound p Place c h1 (hN ▸ hl)).trans (by
        rw [hN]
        refine (Rat.cast_le.2 h3).trans_eq ?_
        rw [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat])⟩
  have known : ∀ p k, Room p → DecodesBut p k → (familyDigest p Place).Binds (allNarrow p) ∧
      (familyDigest p Place).wide (allNarrow p) ≤ 1 / 2 ^ k := fun p k hr h =>
    ⟨(Proof.familyBinds (Digest.Main.familyDecoding p) (Digest.Main.familyDecodingNarrow p)
      (Digest.Main.familyWorldTrapdoor p) hr).2, by
      rw [one_div, ← inv_pow]
      exact ((wide_eq (D := familyDigest p Place) (allNarrow p)).trans (ind_chance _ _)).trans_le
        (@h Place _ (fun a b => Classical.propDecidable (a = b)) hN.le).1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact known _ _ (Digest.Main.members.2 4096).1 Digest.Main.ringDecodes
  · exact known _ _ (Digest.Main.members.2 1008).2.2.1 Digest.Main.shownDecodes
  · exact key _ _ (Digest.Main.members.2 6048).1 (by norm_num) tree_pinned
  · exact key _ _ (fun _ _ _ => by norm_num) (by norm_num) flat_pinned
  · exact key _ _ (fun _ _ _ => by dsimp only; split_ifs <;> norm_num) (by norm_num) flat12_pinned
  · exact key _ _ (fun _ _ _ => by norm_num) (by norm_num) flat14_pinned
end Aggregate.Tail
