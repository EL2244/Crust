import NistP.Models.Vartime.P384Avx2HalfExact
import NistP.Models.Vartime.P384Avx512fHalfExact
import NistP.Protocol.VartimeBackends384
import NistP.Protocol.UndecidedCount

/-! # P-384 in doubles: the models of the variable-time sums seldom give up -/
set_option exponentiation.threshold 400

namespace NistP.Vartime
open NistP.Sched NistP.Models NistP.Models.Vartime
open NistP.Models.P384Avx512f (nth halfSigns oddWords)

private theorem seldom2_of_list {f : P384.S → P384.S → P384.Point → Fast P384} {E N : ℕ} (odd : Finset ℕ) (hE : odd.card ≤ E)
    {rels : ℕ → ℕ → List (ℤ × ℤ)} (hN : ∀ a b, (rels a b).length ≤ N)
    (ne : ∀ a b, b ∉ odd → b < P384.n → ∀ r ∈ rels a b, ¬ (P384.n : ℤ) ∣ r.2)
    (h : ∀ a b P, P ≠ 0 → (f a b P).2.2 = 0 → ∃ r ∈ rels a.val b.val, r.1 • P384.G + r.2 • P = 0) : Seldom2 f E N := by
  classical
  refine seldom2_of_rels (odd.image (↑)) (Finset.card_image_le.trans hE) fun a _ b hb =>
    ⟨((rels a.val b.val).map fun r => ((r.2 : P384.S), (r.1 : P384.S))).toFinset,
      (List.toFinset_card_le _).trans ((List.length_map _).trans_le (hN _ _)), fun P hP z => ?_⟩
  obtain ⟨r, m, e⟩ := h a b P hP z
  refine ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem m), fun z => ne _ _ (fun o => hb ?_) (ZMod.val_lt b) r m ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨_, o, ZMod.natCast_zmod_val b⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Prod.fst z)
  · rwa [Curve.intCast_smul, Curve.intCast_smul, add_comm]

/-- STATUS: P-384 on four lanes of doubles: for `a` and `b` other than one fixed number the model of `a G + b P` is inconclusive on at most 117 finite points. -/
theorem p384Avx2_seldom2 : Seldom2 p384Avx2Two 1 117 :=
  seldom2_of_list {0} le_rfl (fun a b => (P384Avx2.Exact.rels_length a b).le)
    (fun _ _ h hb => P384Avx2.Exact.rels_ne (by simpa using h) hb) fun _ _ _ hP z =>
    P384Avx2.Exact.coreMul2_undecided (isAff_coords hP) z

/-- STATUS: P-384 on eight lanes of doubles: for `a` and `b` outside a set of at most three numbers the model of `a G + b P` is inconclusive on at most 62 finite points. -/
theorem p384Avx512f_seldom2 : Seldom2 p384Avx512fTwo 3 62 :=
  seldom2_of_list _ Finset.card_le_three (fun a b => (P384Avx512f.Exact.rels_length a b).le)
    (fun _ _ h hb => P384Avx512f.Exact.rels_ne h hb) fun _ _ _ hP z =>
    P384Avx512f.Exact.coreMul2_undecided (hf := 2⁻¹) (isAff_coords hP) z

private theorem both_aff {P Q : P384.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∀ t < 2, IsAff (both P Q t) (both (coords P) (coords Q) t).1 (both (coords P) (coords Q) t).2 := fun t ht => by
  interval_cases t
  exacts [isAff_coords hP, isAff_coords hQ]

namespace ByteColumns
open Models.Vartime.ByteColumns

/-- The entries for `2 ^ 192 G`, as multiples of that point. -/
def high (c : ℕ) : List Tooth := (byte 1 c).map fun t => (t.1, t.2 - 192)

theorem val_teethG (y c : ℕ) : val y (teethG c) = val y (byte 0 c) + val y (high c) * 2 ^ 192 := by
  rw [teethG, val_append, show byte 1 c = shift 192 (high c) by simp [byte, high, shift, List.range_succ], val_shift, mul_comm]

theorem val_gatheredG (y : ℕ) : ∀ i, val y (gathered 8 24 teethG i) =
    val y (gathered 8 24 (byte 0) i) + val y (gathered 8 24 high i) * 2 ^ 192
  | 0 => by rw [gathered, gathered, gathered, val_teethG]
  | i + 1 => by rw [val_gathered, val_gathered, val_gathered, val_gatheredG y i, val_teethG]; ring

theorem weights : (∀ c < 24, weight (teethP c) ≤ 255) ∧ (∀ c < 24, weight (byte 0 c) ≤ 255) ∧ (∀ c < 24, weight (high c) ≤ 255) ∧
    weight (gathered 8 24 (byte 0) 23) ≤ 2 ^ 192 ∧ weight (gathered 8 24 high 23) ≤ 2 ^ 192 := by decide +kernel

theorem near_window {col : ℕ → List Tooth} (h : ∀ c < 24, weight (col c) ≤ 255) (x : ℕ) (s t : Bool) {i w : ℕ} (hi : i < 23)
    (hw : w = 7 ∨ w = 8) : Near 512 (sgn s * val x (gathered 8 24 col 23)) (8 * (23 - i) - w)
      (2 ^ w * (sgn s * val x (gathered 8 24 col i)) + sgn t * (sgn s * val x (col (22 - i)))) := by
  have a := gathered_near h x (23 - i) (by omega)
  have b : |val x (col (22 - i))| ≤ 255 := (abs_val_le x _).trans (by exact_mod_cast h _ (by omega))
  rw [show 23 - (23 - i) = i by omega, show 8 * (23 - i) = 8 * (23 - i) - w + w by omega, pow_add] at a
  have p : (0 : ℤ) < 2 ^ (8 * (23 - i) - w) := by positivity
  unfold Near
  generalize (2 : ℤ) ^ (8 * (23 - i) - w) = q at *
  rw [abs_le] at *
  have c₁ := mul_le_mul_of_nonneg_left b.1 p.le
  have c₂ := mul_le_mul_of_nonneg_left b.2 p.le
  push_cast
  rcases hw with rfl | rfl <;> cases s <;> cases t <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> linarith [a.1, a.2]

/-- The form of `NearRel`, from the list of relations. -/
theorem near {ws : List (ℕ × Bool)} (hw : ∀ w ∈ ws, w.1 = 7 ∨ w.1 = 8) {k : ℕ → ℕ} {minus : ℕ → Bool}
    (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192) (y : ℕ) : ∀ r ∈ rels ws k minus y, ∃ p ≤ 192, ∃ a₂ a₃ : ℤ,
      r.2.2 = a₂ + a₃ * 2 ^ 192 ∧ Near 512 (sgn (minus 0) * k 0) p r.1 ∧ Near 512 (sgn (minus 1) * k 1) p r.2.1 ∧
      Near 512 (val y (gathered 8 24 (byte 0) 23)) p a₂ ∧ Near 512 (val y (gathered 8 24 high 23)) p a₃ ∧
      (p = 0 → (r.1 = sgn (minus 0) * k 0 ∧ r.2.1 = sgn (minus 1) * k 1 ∧ r.2.2 = val y (gathered 8 24 teethG 23)) ∨
        2 ≤ |sgn (minus 0) * k 0 - r.1|) := by
  have whole : ∀ t < 2, (k t : ℤ) = val ((k t + 2 ^ 192) >>> 1) (gathered 8 24 teethP 23) := fun t ht => by
    rw [val_perm _ checks.2.2.1, short_signs (hk t ht)]
  have abs_sgn : ∀ s (v : ℤ), |sgn s * v| = |v| := fun s v => by cases s <;> simp [sgn]
  simp only [rels, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, List.forall_mem_map]
  refine ⟨fun c hc => ?_, fun i hi w m => ?_⟩
  · have small : ∀ {K a : ℤ}, |K| ≤ 2 ^ 192 → |a| ≤ 255 → Near 512 K 192 a := fun h₁ h₂ =>
      (near_of_small (D := 255) h₁ h₂).mono (by norm_num)
    have b : ∀ {col : ℕ → List Tooth}, (∀ c < 24, weight (col c) ≤ 255) → ∀ x, |val x (col c)| ≤ 255 := fun h x =>
      (abs_val_le x _).trans (by exact_mod_cast h c hc)
    have K : ∀ t < 2, |sgn (minus t) * (k t : ℤ)| ≤ 2 ^ 192 := fun t ht => by
      rw [abs_sgn, Nat.abs_cast]; exact_mod_cast (hk t ht).2.le
    have n₀ := small (K 0 (by omega)) ((abs_sgn (minus 0) _).trans_le (b weights.1 ((k 0 + 2 ^ 192) >>> 1)))
    have n₁ := (abs_sgn (minus 1) _).trans_le (b weights.1 ((k 1 + 2 ^ 192) >>> 1))
    have g₂ : |val y (gathered 8 24 (byte 0) 23)| ≤ 2 ^ 192 := (abs_val_le _ _).trans (by exact_mod_cast weights.2.2.2.1)
    have g₃ : |val y (gathered 8 24 high 23)| ≤ 2 ^ 192 := (abs_val_le _ _).trans (by exact_mod_cast weights.2.2.2.2)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ByteColumns.column, ByteColumns.triple]
    exact ⟨⟨192, le_rfl, 0, 0, by simp, n₀, small (K 1 (by omega)) n₁, small g₂ (by simp), small g₃ (by simp), nofun⟩,
      ⟨192, le_rfl, 0, 0, by simp, n₀, small (K 1 (by omega)) ((abs_neg _).trans_le n₁), small g₂ (by simp), small g₃ (by simp), nofun⟩,
      ⟨192, le_rfl, _, _, val_teethG y c, n₀, small (K 1 (by omega)) n₁, small g₂ (b weights.2.1 y), small g₃ (b weights.2.2.1 y), nofun⟩,
      192, le_rfl, -val y (byte 0 c), -val y (high c), by rw [val_teethG]; ring, n₀, small (K 1 (by omega)) n₁,
      small g₂ ((abs_neg _).trans_le (b weights.2.1 y)), small g₃ ((abs_neg _).trans_le (b weights.2.2.1 y)), nofun⟩
  · have a₂ := near_window weights.2.1 y false w.2 hi (hw w m)
    have a₃ := near_window weights.2.2.1 y false w.2 hi (hw w m)
    rw [show sgn false = 1 from rfl, one_mul] at a₂ a₃
    simp only [sofar, ByteColumns.column, ByteColumns.triple, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨8 * (23 - i) - w.1, by omega, _, _, by rw [val_gatheredG, val_teethG]; ring,
      whole 0 (by omega) ▸ near_window weights.1 _ _ _ hi (hw w m), whole 1 (by omega) ▸ near_window weights.1 _ _ _ hi (hw w m),
      a₂, a₃, fun p => ?_⟩
    obtain ⟨rfl, e⟩ : i = 22 ∧ w.1 = 8 := by have := hw w m; omega
    rw [e, whole 0 (by omega), whole 1 (by omega), val_gathered _ 8 24 teethP 22, val_gathered _ 8 24 teethP 22,
      val_gathered _ 8 24 teethG 22]
    simp only [Nat.sub_self, Nat.reduceSub]
    cases w.2
    · rw [show sgn false = 1 from rfl]; exact .inl ⟨by ring, by ring, by ring⟩
    · have := Int.one_le_abs fun z : val ((k 0 + 2 ^ 192) >>> 1) (teethP 0) = 0 => column_ne _ (c := 0) (by omega) (z ▸ dvd_zero _)
      rw [show sgn true = -1 from rfl, show ∀ s u v : ℤ, s * (2 ^ 8 * u + v) - (2 ^ 8 * (s * u) + -1 * (s * v)) = s * (2 * v) from
        fun _ _ _ => by ring, abs_sgn, abs_mul, abs_two]
      exact .inr (by omega)

/-- `NearRel` for a design with these columns, whose tables of `G` have the unit `γ` and whose signs for `t` are `y t`. -/
theorem nearRel {ws : List (ℕ × Bool)} (hw : ∀ w ∈ ws, w.1 = 7 ∨ w.1 = 8) {fits : ℕ → Prop} [DecidablePred fits]
    (hf : ∀ w < P384.n, fits w) {core : P384.Point → P384.Point → (ℕ → ℕ) → (ℕ → Bool) → ℕ → List P384.F} {γ : P384.S} {y : ℕ → ℕ}
    (hy : ∀ t : P384.S, (val (y t.val) (places 384) : P384.S) * γ = t)
    (h : ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ k m w, nth (core P Q k m w) 2 = 0 →
      ∃ r ∈ rels ws k m (y w), point (both P Q) (γ • P384.G) r = 0) :
    NearRel 192 (fun k₀ k₁ k₂ k₃ good P Q => guarded fits (core P Q) k₀ k₁ k₂ k₃ good) γ 192 192 512 512 192 (oddDom 192) := by
  intro k₀ k₁ τ ⟨b₀, b₁, o₀, o₁, hτ⟩ t
  have e : ((val (y t.val) (gathered 8 24 (byte 0) 23) + val (y t.val) (gathered 8 24 high 23) * 2 ^ 192 : ℤ) : P384.S) * γ = t := by
    rw [← val_gatheredG, val_perm _ checks.2.2.2, hy]
  refine ⟨_, _, e, (abs_val_le _ _).trans (by exact_mod_cast weights.2.2.2.1),
    (abs_val_le _ _).trans (by exact_mod_cast weights.2.2.2.2), fun P Q hP hQ z => ?_⟩
  have lt : t.val < P384.n := ZMod.val_lt t
  have short : ∀ {k : ℤ}, |k| ≤ 2 ^ 192 → k % 2 = 1 → k.natAbs % 2 = 1 ∧ k.natAbs < 2 ^ 192 := fun {k} b o => by
    rw [abs_le] at b; omega
  have w : t.val % 2 ^ 192 + 2 ^ 192 * (t.val / 2 ^ 192) = t.val := Nat.mod_add_div ..
  have n384 : P384.n < 2 ^ 192 * 2 ^ 192 := by decide +kernel
  simp only [guarded, Int.natAbs_natCast, w] at z
  rw [if_pos ⟨trivial, short b₀ o₀, short b₁ o₁, ⟨Int.natCast_nonneg _, Nat.mod_lt _ (by positivity)⟩,
    ⟨Int.natCast_nonneg _, Nat.div_lt_of_lt_mul (lt.trans n384)⟩, hf _ lt⟩] at z
  obtain ⟨r, m, q⟩ := h P Q hP hQ _ _ _ z
  obtain ⟨p, hp, a₂, a₃, e₂, n₀, n₁, n₂, n₃, last⟩ := near hw (fun t ht => by
    interval_cases t; exacts [short b₀ o₀, short b₁ o₁]) _ r m
  have s : ∀ k : ℤ, sgn (decide (k < 0)) * k.natAbs = k := fun k => by
    clear * -; by_cases h : k < 0 <;> simp only [sgn, h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega
  simp only [ite_true, one_ne_zero, ite_false, s] at n₀ n₁ last
  refine ⟨p, hp, r.1, r.2.1, a₂, a₃, fun z => rels_ne hw r m (z.1 ▸ dvd_zero _), n₀, n₁, n₂, n₃, ?_, fun p0 ⟨t₀, t₁, t₂⟩ => ?_⟩
  · rw [← e₂, mul_smul, Curve.intCast_smul]; exact q
  · rcases last p0 with ⟨l₀, l₁, l₂⟩ | l
    · rw [show ∀ a b c d : ℤ, a - b + (c - d) * 2 ^ 192 = a + c * 2 ^ 192 - (b + d * 2 ^ 192) from fun _ _ _ _ => by ring, ← e₂, l₂,
        val_gatheredG, sub_self, Int.cast_zero, zero_mul] at t₂
      rw [l₀, sub_self] at t₀
      rw [l₁, sub_self] at t₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl <;> simp at t₀ t₁ t₂
    · rw [t₀] at l
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl <;> simp at l

end ByteColumns

/-- STATUS: P-384 on four lanes of doubles: on odd numbers below `2 ^ 192`, finite points, a multiple of `G` below `n` and a set mask, the model for numbers of
half the length gives up only at a relation whose coefficients, not all zero, are within 512 of `k₀, k₁, κ₂, κ₃` divided by one power of two,
where `κ₂` and `κ₃` are at most `2 ^ 192` in size and `κ₂ + 2 ^ 192 κ₃` is the multiple of `G` modulo `n`. -/
theorem p384Avx2_nearRel : NearRel 192 p384Avx2Four 1 192 192 512 512 192 (oddDom 192) :=
  ByteColumns.nearRel (ws := P384Avx2.Half.windows) (y := P384Avx2.oddSigns) (by decide) (fun _ _ => trivial)
    (fun t => by
      rw [mul_one, ← Curve.smul_left_inj P384.G_ne_zero, Curve.intCast_smul,
        P384Avx2.oddSigns_val P384.G_ne_zero ((ZMod.val_lt t).trans (by decide +kernel)), Curve.val_smul])
    fun P Q hP hQ k m w z => by
      rw [one_smul]
      exact P384Avx2.Half.coreHalf_undecided (mul_inv_cancel₀ three_ne384) (both_aff hP hQ) z

/-- STATUS: P-384 on eight lanes of doubles: on odd numbers below `2 ^ 192`, finite points, a multiple of `G` below `n` and a set mask, the model for
numbers of half the length gives up only at a relation whose coefficients, not all zero, are within 512 of `k₀, k₁, κ₂, κ₃` divided by one power
of two, where `κ₂` and `κ₃` are at most `2 ^ 192` in size and `κ₂ + 2 ^ 192 κ₃` is the multiple of the half of `G` modulo `n`. -/
theorem p384Avx512f_nearRel : NearRel 192 p384Avx512fFour 2⁻¹ 192 192 512 512 192 (oddDom 192) := by
  have two := P384.two_ne_zero_S
  have half : (2 : ℤ) • (2⁻¹ : P384.S) • P384.G = P384.G := by
    rw [← Curve.intCast_smul, smul_smul, Int.cast_ofNat, mul_inv_cancel₀ two, one_smul]
  refine ByteColumns.nearRel (ws := P384Avx512f.Half.windows) (y := halfSigns) (by decide) (fun _ h => half_fits h)
    (core := fun P Q k m w => P384Avx512f.Half.coreHalf 2⁻¹ (entryAt (doubleTables oddWords 2)) k m w (both (coords P) (coords Q)))
    (fun t => ?_) fun P Q hP hQ k m w z => ?_
  · rw [← Curve.smul_left_inj P384.G_ne_zero, mul_smul, Curve.intCast_smul, ← Curve.val_smul t]
    exact half_signs half (half_fits (ZMod.val_lt t))
  · obtain ⟨H, h2, r⟩ := P384Avx512f.Half.coreHalf_undecided (both_aff hP hQ) z
    obtain rfl : H = (2⁻¹ : P384.S) • P384.G := by
      rw [← h2, ← Curve.intCast_smul, smul_smul, Int.cast_ofNat, inv_mul_cancel₀ two, one_smul]
    exact r

end NistP.Vartime
