import NistP.Protocol.UndecidedCount
import NistP.Protocol.VartimeHalfOnly521
import NistP.Models.Vartime.P521Avx2Exact
import NistP.Models.Vartime.P521Avx512fHalfNetExact
/-! # P-521 in four and eight lanes of doubles: the models seldom give up -/
set_option exponentiation.threshold 600
set_option maxRecDepth 100000

namespace NistP.Vartime
open Curve Finset Models.Vartime

theorem Near.of {E D : ℕ} {k s a : ℤ} {p : ℕ} (h : |k - 2 ^ p * s| ≤ D * 2 ^ p) (d : (s - a).natAbs + D ≤ E) : Near E k p a := by
  have : |2 ^ p * (s - a)| ≤ (E - D) * 2 ^ p := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ p), mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.natCast_natAbs]; omega) (by positivity)
  rw [Near, show k - 2 ^ p * a = k - 2 ^ p * s + 2 ^ p * (s - a) by ring]
  exact (abs_add_le ..).trans (by linarith)

theorem Near.small {E : ℕ} {k a : ℤ} {p : ℕ} (h : |k| ≤ 2 ^ p) (d : a.natAbs < E) : Near E k p a :=
  .of (D := 1) (s := 0) (by simpa using h) (by omega)

theorem Near.sign {E : ℕ} {k a : ℤ} {p : ℕ} (h : Near E k.natAbs p a) : Near E k p (a * sgn (k < 0)) := by
  unfold Near sgn at *
  by_cases c : k < 0 <;> simp only [c, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
  · rwa [show k - 2 ^ p * (a * -1) = -(k.natAbs - 2 ^ p * a) by rw [Int.natCast_natAbs, abs_of_neg c]; ring, abs_neg]
  · rwa [mul_one, ← Int.natAbs_of_nonneg (not_lt.1 c)]

theorem rest_abs (x B : ℕ) (h : 0 < B) : |(2 * x + 1 : ℤ) - B * (2 * (x / B : ℕ) + 1)| ≤ B := by
  have := Nat.mod_lt x h
  rw [show (2 * x + 1 : ℤ) - B * (2 * (x / B : ℕ) + 1) = 2 * (x % B : ℕ) + 1 - B by
    have := Nat.div_add_mod x B; zify at this ⊢; linear_combination (-2) * this, abs_le]
  omega

/-- A target of `oddDom` is not zero, and its first entry is short. -/
theorem not_target {C : Curve} {l k₀ k₁ τ} (h : oddDom l k₀ k₁ τ) {u v w : ℤ} (e : u = 0 ∧ v = 0 ∧ w = 0 ∨ 2 ≤ u.natAbs) :
    ¬ (u = τ.1 ∧ v = τ.2.1 ∧ (w : C.S) * 1 = τ.2.2) := by
  obtain ⟨-, -, -, -, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rintro ⟨e1, e2, e3⟩
  rcases h with rfl | rfl | rfl | rfl <;> dsimp only at e1 e2 e3 <;> rcases e with ⟨rfl, rfl, rfl⟩ | e <;> first | omega | simp at e3

/-! ## Four lanes of doubles -/
section
open P521Avx2

/-- STATUS: P-521, four lanes of doubles: for scalars other than one fixed number, at most 208 points leave the model of `a G + b P` inconclusive. -/
theorem p521Avx2_seldom2 : Seldom2 p521Avx2Two 1 208 := by
  classical
  refine seldom2_of_rels {0} le_rfl fun a _ b hb => ⟨((mul2Rels a.val b.val).map fun r => ((r.2 : P521.S), (r.1 : P521.S))).toFinset,
    (List.toFinset_card_le _).trans ((List.length_map _).le.trans (mul2Rels_length ..)), fun P hP z => ?_⟩
  obtain ⟨r, hr, e⟩ := coreMul2_exact (isAff_coords hP) fixed_g (ZMod.val_lt a) (ZMod.val_lt b) z
  refine ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem hr), fun h => mul2Rels_ne _ (by simpa using hb) (ZMod.val_lt b) r hr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Prod.fst h)), ?_⟩
  rw [intCast_smul, intCast_smul, add_comm]; exact e

theorem sp_near {k : ℕ} (odd : k % 2 = 1) {j : ℕ} (hj : j ≤ 27) : |k - 2 ^ (10 * j) * sp (k / 2 + 2 ^ 269) 27 j| ≤ (1 : ℕ) * 2 ^ (10 * j) := by
  have := rest_abs (k / 2 + 2 ^ 269) (1024 ^ j) (by positivity)
  have e : (1024 : ℤ) ^ j * 1024 ^ (27 - j) = 2 * 2 ^ 269 := by rw [← pow_add, Nat.add_sub_cancel' hj]; norm_num
  rw [pow_mul, sp, show (k : ℤ) = 2 * (k / 2 : ℕ) + 1 by omega]
  push_cast at this ⊢
  convert this using 2
  · linear_combination e
  · norm_num

theorem sp_zero {k : ℕ} (odd : k % 2 = 1) : sp (k / 2 + 2 ^ 269) 27 0 = k := by
  rw [sp, pow_zero, Nat.div_one, show (1024 : ℤ) ^ (27 - 0) = 2 * ((2 ^ 269 : ℕ) : ℤ) by norm_num]
  generalize 2 ^ 269 = B
  omega

theorem gp_near (s : Bool) (y j : ℕ) : |sgn s * (2 * y + 1) - 2 ^ (10 * j) * gp s y j| ≤ (1 : ℕ) * 2 ^ (10 * j) := by
  have := rest_abs y (1024 ^ j) (by positivity)
  rw [pow_mul, gp, mul_left_comm, ← mul_sub, abs_mul, show |sgn s| = 1 by cases s <;> rfl]
  push_cast at this ⊢
  simpa using this

theorem rels4_near (s : Bool) {k₀ k₁ l h : ℕ} (o₀ : k₀ % 2 = 1 ∧ k₀ ≤ 2 ^ 261) (o₁ : k₁ % 2 = 1 ∧ k₁ ≤ 2 ^ 261) (hl : l < 2 ^ 260)
    (hh : h < 2 ^ 260) : ∀ r ∈ rels4 s k₀ k₁ l h, ∃ p ≤ 261, Near 4096 k₀ p r.1 ∧ Near 4096 k₁ p r.2.1 ∧
      Near 4096 (sgn s * (2 * l + 1)) p r.2.2.1 ∧ Near 4096 (sgn s * (2 * h + 1)) p r.2.2.2 ∧ (p = 0 →
        r = ((k₀ : ℤ), (k₁ : ℤ), sgn s * (2 * l + 1), sgn s * (2 * h + 1)) ∨ 2 ≤ (k₀ - r.1).natAbs) := by
  have b : ∀ {y : ℕ}, y < 2 ^ 260 → |sgn s * (2 * y + 1)| ≤ 2 ^ 261 := fun h => by unfold sgn; rw [abs_le]; split <;> omega
  have c : ∀ {k : ℕ}, k ≤ 2 ^ 261 → |(k : ℤ)| ≤ 2 ^ 261 := fun h => by rw [abs_le]; omega
  simp only [rels4, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, diffSum, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
  refine ⟨fun i _ => ?_, fun j hj => ?_⟩
  · have d₀ := (sd_odd (lanes k₀) i).2
    have d₁ := (sd_odd (lanes k₁) i).2
    have d₂ := (digit_odd' s l 27 (i - 1)).2
    have d₃ := (digit_odd' s h 27 (i - 1)).2
    generalize sd (lanes k₀) i = u₀, sd (lanes k₁) i = u₁, digit s l 27 (i - 1) = u₂, digit s h 27 (i - 1) = u₃ at *
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> exact ⟨261, le_rfl, .small (c o₀.2) (by omega), .small (c o₁.2) (by omega),
      .small (b hl) (by omega), .small (b hh) (by omega), fun p => absurd p (by decide)⟩
  · have d₀ := sd_odd (k₀ / 2 + 2 ^ 269) j
    have d₁ := (sd_odd (k₁ / 2 + 2 ^ 269) j).2
    have d₂ := (digit_odd' s l 27 j).2
    have d₃ := (digit_odd' s h 27 j).2
    have e₀ := sp_step (x := k₀ / 2 + 2 ^ 269) (show j < 27 by omega)
    have e₁ := sp_step (x := k₁ / 2 + 2 ^ 269) (show j < 27 by omega)
    have e₂ := gp_step (s := s) (y := l) (show j + 1 < 27 by omega)
    have e₃ := gp_step (s := s) (y := h) (show j + 1 < 27 by omega)
    have n₀ := sp_near o₀.1 (show j ≤ 27 by omega)
    have n₁ := sp_near o₁.1 (show j ≤ 27 by omega)
    have n₂ := gp_near s l j
    have n₃ := gp_near s h j
    have z : 10 * j = 0 → sp (k₀ / 2 + 2 ^ 269) 27 j = k₀ ∧ sp (k₁ / 2 + 2 ^ 269) 27 j = k₁ ∧ gp s l j = sgn s * (2 * l + 1) ∧
        gp s h j = sgn s * (2 * h + 1) := fun p => by
      obtain rfl : j = 0 := by omega
      exact ⟨sp_zero o₀.1, sp_zero o₁.1, by simp [gp], by simp [gp]⟩
    generalize sd (k₀ / 2 + 2 ^ 269) j = u₀, sd (k₁ / 2 + 2 ^ 269) j = u₁, digit s l 27 j = u₂, digit s h 27 j = u₃,
      sp (k₀ / 2 + 2 ^ 269) 27 j = v₀, sp (k₁ / 2 + 2 ^ 269) 27 j = v₁, gp s l j = v₂, gp s h j = v₃,
      sp (k₀ / 2 + 2 ^ 269) 27 (j + 1) = w₀, sp (k₁ / 2 + 2 ^ 269) 27 (j + 1) = w₁, gp s l (j + 1) = w₂, gp s h (j + 1) = w₃ at *
    refine ⟨?_, ?_⟩ <;> refine ⟨10 * j, by omega, .of n₀ (by omega), .of n₁ (by omega), .of n₂ (by omega), .of n₃ (by omega),
      fun p => ?_⟩ <;> obtain ⟨z₀, z₁, z₂, z₃⟩ := z p
    · exact .inr (by omega)
    · exact .inl (by rw [Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, ← e₀, ← e₁, ← e₂, ← e₃, z₀, z₁, z₂, z₃])

/-- The scalars within `N` of 0. -/
noncomputable def nearZero (C : Curve) (N : ℕ) : Finset C.S := (range N).image Nat.cast ∪ (range N).image fun i : ℕ => -(i : C.S)

theorem nearZero_card (C : Curve) (N : ℕ) : #(nearZero C N) ≤ 2 * N :=
  (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by rw [card_range]; omega))

theorem far_of_not_near {C : Curve} {N : ℕ} {t : C.S} (h : t ∉ nearZero C N) : N ≤ t.val ∧ N ≤ C.n - t.val := by
  refine ⟨not_lt.1 fun c => h (mem_union_left _ (mem_image.2 ⟨_, mem_range.2 c, ZMod.natCast_zmod_val t⟩)),
    not_lt.1 fun c => h (mem_union_right _ (mem_image.2 ⟨_, mem_range.2 c, ?_⟩))⟩
  rw [Nat.cast_sub (ZMod.val_lt t).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

/-- The numbers do not fit, or a relation of the list holds. -/
def Avx2Stops (k₀ k₁ k₂ k₃ : ℤ) (P Q : P521.Point) : Prop :=
  let k := fun i => ([k₀, k₁, k₂, k₃].getD i 0).natAbs
  let s := fun i => decide ([k₀, k₁, k₂, k₃].getD i 0 < 0)
  HalfFits k s → ∃ r ∈ halfRels4 k s, r.1 • P + r.2.1 • Q + r.2.2.1 • P521.G + r.2.2.2 • (2 : ℤ) ^ 260 • P521.G = 0

theorem p521Avx2_stops {k₀ k₁ k₂ k₃ P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) (z : (p521Avx2Four k₀ k₁ k₂ k₃ true P Q).2.2 = 0) :
    Avx2Stops k₀ k₁ k₂ k₃ P Q := fun fit => by
  rw [p521Avx2Four, ite_eq_left rfl] at z
  exact coreHalf_exact (isAff_coords hP) (isAff_coords hQ) fixed_g fixed_h fit z

theorem avx2_nearRel {g} (hg : ∀ {k₀ k₁ k₂ k₃ P Q}, P ≠ 0 → Q ≠ 0 → (g k₀ k₁ k₂ k₃ true P Q).2.2 = 0 → Avx2Stops k₀ k₁ k₂ k₃ P Q) :
    NearRel' 260 g 1 260 261 261 4096 4096 261 (nearZero P521 (2 ^ 260)) (oddDom 261) := fun k₀ k₁ τ dom t ht => by
  have n : P521.n < 2 ^ 521 ∧ P521.n % 2 = 1 := by decide +kernel
  have v := ZMod.val_lt t
  have far := far_of_not_near ht
  clear ht
  have e : t.val % 2 ^ 260 + 2 ^ 260 * (t.val / 2 ^ 260) = t.val := Nat.mod_add_div ..
  obtain ⟨A, hA, a1, a2, a3, a4⟩ : ∃ A, makeOdd params521.n t.val = A ∧ A.1 % 2 = 1 ∧ 2 ^ 260 ≤ A.1 ∧ A.1 < 2 ^ 521 ∧
      ((sgn A.2 * A.1 : ℤ) : P521.S) = t := by
    refine ⟨_, rfl, ?_⟩
    rw [makeOdd, show params521.n = P521.n from rfl]
    split
    · exact ⟨by assumption, far.1, by omega, by simp [sgn]⟩
    · exact ⟨by omega, far.2, by omega, by simp [sgn, Nat.cast_sub v.le]⟩
  obtain ⟨s1, s2, s3⟩ : 2 * lowHalf A.1 + 1 + (2 * highHalf A.1 + 1) * 2 ^ 260 = A.1 ∧ lowHalf A.1 < 2 ^ 260 ∧ highHalf A.1 < 2 ^ 260 := by
    unfold lowHalf highHalf; norm_num only at a2 a3 ⊢; omega
  obtain ⟨b₀, b₁, o₀, o₁, -⟩ := id dom
  rw [abs_le] at b₀ b₁
  refine ⟨sgn A.2 * (2 * lowHalf A.1 + 1), sgn A.2 * (2 * highHalf A.1 + 1), ?_, by unfold sgn; rw [abs_le]; split <;> omega,
    by unfold sgn; rw [abs_le]; split <;> omega, fun P Q hP hQ z => ?_⟩
  · rw [mul_one, ← a4]; congr 1; zify at s1; linear_combination sgn A.2 * s1
  obtain ⟨r, hr, rel⟩ := hg hP hQ z (by
    simp only [HalfFits, List.getD_cons_zero, List.getD_cons_succ, Int.natAbs_natCast, e, hA, decide_eq_decide]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      iff_of_false (not_lt.2 (Int.natCast_nonneg _)) (not_lt.2 (Int.natCast_nonneg _)), v.le, a2⟩)
  simp only [halfRels4, List.getD_cons_zero, List.getD_cons_succ, Int.natAbs_natCast, e, hA, List.mem_map,
    show ¬ ((t.val % 2 ^ 260 : ℕ) : ℤ) < 0 by omega, decide_false, Bool.xor_false] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨p, hp, n₀, n₁, n₂, n₃, last⟩ := rels4_near A.2 (k₀ := k₀.natAbs) (k₁ := k₁.natAbs) (by omega) (by omega) s2 s3 r hr
  have odd := rels4_odd A.2 _ _ (by omega) r hr
  refine ⟨p, hp, _, _, _, _, by unfold sgn; split <;> split <;> omega, n₀.sign, n₁.sign, n₂, n₃, ?_, fun p0 => not_target dom ?_⟩
  · rw [mul_one, intCast_smul, ← rel]; module
  · refine (last p0).imp (fun e => ?_) fun e => ?_
    · subst e; unfold sgn; simp only [sub_self, zero_mul, add_zero, and_true, decide_eq_true_eq]; split <;> split <;> omega
    · unfold sgn; simp only [decide_eq_true_eq]; split <;> omega

/-- STATUS: P-521, four lanes of doubles: for odd numbers up to `2 ^ 261`, the halves of a scalar `t` and a set mask, the model of the sum of four multiples gives up
only at relations near its scalars, or for `t` within `2 ^ 260` of 0. -/
theorem p521Avx2_nearRel : NearRel' 260 p521Avx2Four 1 260 261 261 4096 4096 261 (nearZero P521 (2 ^ 260)) (oddDom 261) :=
  avx2_nearRel p521Avx2_stops

theorem avx2_seldom {g} (hg : ∀ {k₀ k₁ k₂ k₃ P Q}, P ≠ 0 → Q ≠ 0 → (g k₀ k₁ k₂ k₃ true P Q).2.2 = 0 → Avx2Stops k₀ k₁ k₂ k₃ P Q) :
    Seldom4 260 g (oddDom 261) (2 ^ 302) ∧ Seldom2 (preparedSum 260 g) (2 ^ 262) (2 ^ 61) :=
  have c := nearZero_card P521 (2 ^ 260)
  ⟨((avx2_nearRel hg).seldom4 one_ne_zero oddDom_ok 125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      (fun _ _ _ h => h) ((Nat.add_le_add_left c _).trans (by decide +kernel)),
    ((avx2_nearRel hg).prepared one_ne_zero (by decide) (by decide) (fun _ _ o₀ o₁ b₀ b₁ => ⟨(1, 0, 0), b₀, b₁.trans (by norm_num), o₀, o₁, by simp⟩) 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      ((Nat.add_le_add_left c _).trans (by decide +kernel)) (by decide +kernel)⟩

end

/-! ## Eight lanes of doubles -/
section
open P521Avx512f

theorem part_near (y : ℕ) {i : ℕ} (hi : i ≤ 53) : |signed y - 2 ^ (5 * i) * part y i| ≤ (1 : ℕ) * 2 ^ (5 * i) := by
  have := rest_abs y (32 ^ i) (by positivity)
  have e : (32 : ℤ) ^ i * 32 ^ (53 - i) = 2 ^ 265 := by rw [← pow_add, Nat.add_sub_cancel' hi]; norm_num
  rw [pow_mul, part, signed]
  push_cast at this ⊢
  convert this using 2
  · linear_combination e
  · norm_num

theorem part_near' (y : ℕ) {i : ℕ} (hi : i < 53) : |signed y - 2 ^ (5 * i + 1) * (16 * part y (i + 1))| ≤ (16 : ℕ) * 2 ^ (5 * i + 1) := by
  have := part_near y (i := i + 1) hi
  rw [show 5 * (i + 1) = 5 * i + 1 + 4 by omega, pow_add] at this
  rw [← mul_assoc]
  exact this.trans_eq (by push_cast; ring)

theorem rels4_near' {a b c d : ℕ} (ha : a < 2 ^ 265) (hb : b < 2 ^ 265) (hc : c < 2 ^ 265) (hd : d < 2 ^ 265) :
    ∀ r ∈ rels4 a b c d, ∃ p ≤ 265, Near 64 (signed a) p r.1 ∧ Near 64 (signed b) p r.2.1 ∧ Near 64 (signed c) p r.2.2.1 ∧
      Near 64 (signed d) p r.2.2.2 ∧ (p = 0 → r = (signed a, signed b, signed c, signed d)) := by
  have s : ∀ {y : ℕ}, y < 2 ^ 265 → |signed y| ≤ 2 ^ 265 := fun h => by unfold signed; rw [abs_le]; omega
  simp only [rels4, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, diffSum, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
  refine ⟨fun i _ => ?_, fun i hi => ?_⟩ <;> have := digit_odd a (5 * i) <;> have := digit_odd b (5 * i) <;>
    have := digit_odd c (5 * i) <;> have := digit_odd d (5 * i)
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact ⟨265, le_rfl, .small (s ha) (by omega), .small (s hb) (by omega), .small (s hc) (by omega),
      .small (s hd) (by omega), nofun⟩
  · refine ⟨⟨?_, ?_⟩, 5 * i, by omega, .of (part_near a (by omega)) (by omega), .of (part_near b (by omega)) (by omega),
      .of (part_near c (by omega)) (by omega), .of (part_near d (by omega)) (by omega), fun p => ?_⟩
    iterate 2 exact ⟨5 * i + 1, by omega, .of (part_near' a (by omega)) (by omega), .of (part_near' b (by omega)) (by omega),
      .of (part_near' c (by omega)) (by omega), .of (part_near' d (by omega)) (by omega), nofun⟩
    have z : ∀ y, part y 0 = signed y := fun y => by rw [part, signed]; norm_num; ring
    obtain rfl : i = 0 := by omega
    simp only [z]

/-- The numbers do not fit, or a relation of the list holds. -/
def Avx512fStops (k₀ k₁ k₂ k₃ : ℤ) (P Q : P521.Point) : Prop :=
  (k₀ % 2 = 1 ∧ k₁ % 2 = 1) ∧ (∀ k ∈ [k₀, k₁, k₂, k₃], k.natAbs < 2 ^ 264) → ∃ r ∈ relsOf k₀ k₁ (k₂ + k₃ * 2 ^ 260), named P Q r = 0

theorem p521Avx512f_stops {tab : ℤ → P521.F × P521.F} (ht : IsDigitTable tab) {k₀ k₁ k₂ k₃ P Q} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (z : (p521Avx512fFour tab k₀ k₁ k₂ k₃ true P Q).2.2 = 0) : Avx512fStops k₀ k₁ k₂ k₃ P Q := fun fit => by
  have n : 2 ^ 265 < P521.n ∧ P521.n < 2 ^ 521 := by decide +kernel
  simp only [p521Avx512fFour] at z
  rw [ite_eq_left ⟨trivial, fit⟩] at z
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at fit
  rw [relsOf]
  generalize hT : (if (k₂ + k₃ * 2 ^ 260) % 2 = 1 then k₂ + k₃ * 2 ^ 260 else k₂ + k₃ * 2 ^ 260 + P521.n) = T at z ⊢
  have hTs : -2 ^ 525 < T ∧ T < 2 ^ 525 := by rw [← hT]; split <;> omega
  have c₀ : signsOf 264 k₀ < 2 ^ 265 := by unfold signsOf; omega
  have c₁ : signsOf 264 k₁ < 2 ^ 265 := by unfold signsOf; omega
  have c₂ : signsOf 529 T % 2 ^ 265 < 2 ^ 265 := Nat.mod_lt _ (by positivity)
  have c₃ : signsOf 529 T / 2 ^ 265 < 2 ^ 265 := by unfold signsOf; omega
  have w {y : ℕ} (h : y < 2 ^ 265) : (y : P521.F).val = y := val_of_lt (by omega)
  have := Model.coreHalf_exact tab ht ((w c₀).trans_lt c₀) ((w c₁).trans_lt c₁) ((w c₃).trans_lt c₃) (isAff_coords hP) (isAff_coords hQ) z
  rwa [w c₀, w c₁, w c₂, w c₃, Nat.mod_mod] at this

theorem avx512f_nearRel {g} (hg : ∀ {k₀ k₁ k₂ k₃ P Q}, P ≠ 0 → Q ≠ 0 → (g k₀ k₁ k₂ k₃ true P Q).2.2 = 0 → Avx512fStops k₀ k₁ k₂ k₃ P Q) :
    NearRel 260 g 1 265 258 64 64 265 (oddDom 263) := fun k₀ k₁ τ dom t => by
  have n : P521.n < 2 ^ 521 ∧ P521.n % 2 = 1 := by decide +kernel
  have v := ZMod.val_lt t
  obtain ⟨b₀, b₁, o₀, o₁, -⟩ := id dom
  rw [abs_le] at b₀ b₁
  obtain ⟨T, hT⟩ : ∃ T, (if (t.val : ℤ) % 2 = 1 then (t.val : ℤ) else t.val + P521.n) = T := ⟨_, rfl⟩
  have hTs : T % 2 = 1 ∧ 0 < T ∧ T < 2 ^ 522 := by rw [← hT]; split <;> omega
  have c₀ : signsOf 264 k₀ < 2 ^ 265 := by unfold signsOf; omega
  have c₁ : signsOf 264 k₁ < 2 ^ 265 := by unfold signsOf; omega
  have c₂ : signsOf 529 T % 2 ^ 265 < 2 ^ 265 := Nat.mod_lt _ (by positivity)
  have c₃ : signsOf 529 T / 2 ^ 265 < 2 ^ 265 := by unfold signsOf; omega
  have e : signed (signsOf 529 T % 2 ^ 265) + 2 ^ 265 * signed (signsOf 529 T / 2 ^ 265) = T :=
    signed_long hTs.1 (by unfold signsOf; omega)
  have s₂ : |signed (signsOf 529 T % 2 ^ 265)| ≤ 2 ^ 265 := by unfold signed; rw [abs_le]; omega
  refine ⟨_, signed (signsOf 529 T / 2 ^ 265), ?_, s₂, by rw [abs_le] at s₂ ⊢; omega, fun P Q hP hQ z => ?_⟩
  · rw [mul_one, mul_comm, e, ← hT]; split <;> simp
  obtain ⟨r, hr, rel⟩ := hg hP hQ z ⟨⟨o₀, o₁⟩, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega⟩
  rw [show ((t.val % 2 ^ 260 : ℕ) : ℤ) + (t.val / 2 ^ 260 : ℕ) * 2 ^ 260 = t.val by omega, relsOf, hT] at hr
  obtain ⟨p, hp, n₀, n₁, n₂, n₃, last⟩ := rels4_near' c₀ c₁ c₂ c₃ r hr
  rw [signed_odd o₀ (by unfold signsOf; omega)] at n₀ last
  rw [signed_odd o₁ (by unfold signsOf; omega)] at n₁ last
  have odd := rels4_odd c₀ _ _ _ r hr
  refine ⟨p, hp, _, _, _, _, by omega, n₀, n₁, n₂, n₃, ?_, fun p0 => not_target dom (.inl ?_)⟩
  · rw [mul_one, intCast_smul, mul_comm]; exact rel
  · rw [last p0]; simp

/-- STATUS: P-521, eight lanes of doubles: for odd numbers up to `2 ^ 263`, the halves of a scalar, a set mask and a correct table of
digits, the model of the sum of four multiples gives up only at relations near its scalars. -/
theorem p521Avx512f_nearRel {tab : ℤ → P521.F × P521.F} (ht : IsDigitTable tab) :
    NearRel 260 (p521Avx512fFour tab) 1 265 258 64 64 265 (oddDom 263) := avx512f_nearRel (p521Avx512f_stops ht)

theorem avx512f_seldom {g} (hg : ∀ {k₀ k₁ k₂ k₃ P Q}, P ≠ 0 → Q ≠ 0 → (g k₀ k₁ k₂ k₃ true P Q).2.2 = 0 → Avx512fStops k₀ k₁ k₂ k₃ P Q) :
    Seldom4 260 g (oddDom 263) (2 ^ 285) ∧ Seldom2 (preparedSum 260 g) (2 ^ 21) (2 ^ 37) :=
  ⟨((avx512f_nearRel hg).prime.seldom4 one_ne_zero oddDom_ok 128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).mono (fun _ _ _ h => h) (by decide +kernel),
    ((avx512f_nearRel hg).prime.prepared one_ne_zero (by decide) (by decide)
      (fun _ _ o₀ o₁ b₀ b₁ => ⟨(1, 0, 0), b₀.trans (by decide +kernel), b₁.trans (by norm_num), o₀, o₁, by simp⟩) 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel) (by decide +kernel)⟩

end

end NistP.Vartime
