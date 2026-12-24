import NistP.Protocol.UndecidedCount
import NistP.Protocol.VartimeIfma256Tables
import NistP.Models.Vartime.P384Ifma512Exact
import NistP.Models.Vartime.P384Ifma256Exact
import NistP.Models.Vartime.P384Ifma128HalfExact
/-!
# P-384, IFMA designs: the models that recode by themselves seldom give up
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime
open NistP.Vartime Finset

theorem Columns.near {m w E : ℕ} {D : ℤ} {d u : ℕ → ℕ → ℤ} (h : Columns m w D d u) (hw : 0 < w) (hD : D = 2 ^ w - 1) (hE : (E : ℤ) = 2 * D + 1)
    {τ : ℤ × ℤ × ℤ} (hτ : τ ∈ [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, 0, 1)]) {r : Four} (hr : r ∈ columnRels m d u) {P Q : P384.Point}
    (e : r.point P Q = 0) :
    ∃ p ≤ w * m, ∃ a₀ a₁ a₂ a₃ : ℤ, ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧
      Near E (u 0 0) p a₀ ∧ Near E (u 1 0) p a₁ ∧ Near E (u 2 0) p a₂ ∧ Near E (u 3 0) p a₃ ∧
      a₀ • P + a₁ • Q + (((a₂ + a₃ * 2 ^ 192 : ℤ) : P384.S) * 1) • P384.G = 0 ∧
      (p = 0 → ¬ (u 0 0 - a₀ = τ.1 ∧ u 1 0 - a₁ = τ.2.1 ∧ ((u 2 0 - a₂ + (u 3 0 - a₃) * 2 ^ 192 : ℤ) : P384.S) * 1 = τ.2.2)) := by
  obtain ⟨c, hc, hr⟩ := mem_columnRels.1 hr
  have p : (0 : ℤ) < 2 ^ w - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) hw.ne')
  have o := (h.shape hw hc (B := |u 0 c| + |u 1 c| + 2 * D) (fun t ht => by
    have := abs_nonneg (u 0 c); have := abs_nonneg (u 1 c); interval_cases t <;> omega) hr).1
  have small : ∀ t < 4, ∀ a, |a| ≤ D → Near E (u t 0) (w * m) a := fun t ht a ha => by
    have := h.upper_le ht m le_rfl
    rw [Nat.sub_self, hD] at this
    have := le_of_mul_le_mul_left this p
    have q : (0 : ℤ) < 2 ^ (w * m) := by positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos q, hE]
    nlinarith [mul_le_mul_of_nonneg_left ha q.le]
  have near : ∀ t < 4, ∀ a, |a| ≤ 2 * D → Near E (u t 0) (w * c) (u t c - a) := fun t ht a ha => by
    have := h.lower_le ht c hc.le
    rw [hD] at this
    have := le_of_mul_le_mul_left this p
    have q : (0 : ℤ) < 2 ^ (w * c) := by positivity
    rw [Near, mul_sub, ← sub_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos q, hE]
    nlinarith [mul_le_mul_of_nonneg_left ha q.le]
  have s := fun t ht => h.size t ht c hc
  have s' : ∀ t < 4, |-d t c| ≤ D := fun t ht => by rw [abs_neg]; exact s t ht
  have s2 : ∀ t < 4, |2 * d t c| ≤ 2 * D := fun t ht => by have := abs_le.1 (s t ht); rw [abs_le]; omega
  have z : |(0 : ℤ)| ≤ D := by rw [hD]; exact p.le
  have z2 : ∀ t < 4, Near E (u t 0) (w * c) (u t c) := fun t ht => by simpa using near t ht 0 (by rw [abs_zero] at z ⊢; omega)
  have top : w * m ≠ 0 := Nat.mul_ne_zero hw.ne' (by omega)
  have le : w * c ≤ w * m := Nat.mul_le_mul_left _ hc.le
  have key : ∃ p ≤ w * m, Near E (u 0 0) p r.1 ∧ Near E (u 1 0) p r.2.1 ∧ Near E (u 2 0) p r.2.2.1 ∧ Near E (u 3 0) p r.2.2.2 ∧
      (p = 0 → r = (u 0 0, u 1 0, u 2 0, u 3 0) ∨ (u 0 0 - r.1) % 4 = 2) := by
    simp only [columnAt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, le_rfl, small 0 (by omega) _ (s 0 (by omega)), small 1 (by omega) _ (s 1 (by omega)), small 2 (by omega) _ z,
        small 3 (by omega) _ z, fun e => absurd e top⟩
    · exact ⟨_, le_rfl, small 0 (by omega) _ (s 0 (by omega)), small 1 (by omega) _ (s' 1 (by omega)), small 2 (by omega) _ z,
        small 3 (by omega) _ z, fun e => absurd e top⟩
    · exact ⟨_, le_rfl, small 0 (by omega) _ (s 0 (by omega)), small 1 (by omega) _ (s 1 (by omega)), small 2 (by omega) _ (s 2 (by omega)),
        small 3 (by omega) _ (s 3 (by omega)), fun e => absurd e top⟩
    · exact ⟨_, le_rfl, small 0 (by omega) _ (s 0 (by omega)), small 1 (by omega) _ (s 1 (by omega)), small 2 (by omega) _ (s' 2 (by omega)),
        small 3 (by omega) _ (s' 3 (by omega)), fun e => absurd e top⟩
    · exact ⟨_, le, z2 0 (by omega), z2 1 (by omega), z2 2 (by omega), z2 3 (by omega), fun e => by
        obtain rfl : c = 0 := (Nat.mul_eq_zero.1 e).resolve_left hw.ne'
        exact .inl rfl⟩
    · exact ⟨_, le, near 0 (by omega) _ (s2 0 (by omega)), near 1 (by omega) _ (s2 1 (by omega)), near 2 (by omega) _ (s2 2 (by omega)),
        near 3 (by omega) _ (s2 3 (by omega)), fun e => by
          obtain rfl : c = 0 := (Nat.mul_eq_zero.1 e).resolve_left hw.ne'
          have := h.odd 0 (by omega) 0 hc
          exact .inr (by simp only; omega)⟩
  obtain ⟨p, hp, n0, n1, n2, n3, k⟩ := key
  refine ⟨p, hp, r.1, r.2.1, r.2.2.1, r.2.2.2, fun z => by omega, n0, n1, n2, n3, by rw [mul_one, Curve.intCast_smul]; exact e, fun z => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases k z with rfl | k
  · rcases hτ with rfl | rfl | rfl | rfl <;> simp
  · rcases hτ with rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem seldom2_of_list {f : P384.S → P384.S → P384.Point → Fast P384} {rels : ℕ → ℕ → List (ℤ × ℤ)} {N : ℕ} (odd : List ℕ)
    (hN : ∀ a b, (rels a b).length = N) (ne : ∀ a < P384.n, ∀ b < P384.n, b ∉ odd → ∀ r ∈ rels a b, ¬ (P384.n : ℤ) ∣ r.2)
    (h : ∀ a b P, P ≠ 0 → (f a b P).2.2 = 0 → ∃ r ∈ rels a.val b.val, r.1 • P384.G + r.2 • P = 0) : Seldom2 f odd.length N := by
  classical
  refine seldom2_of_rels (odd.map Nat.cast).toFinset ((List.toFinset_card_le _).trans (List.length_map _).le) fun a _ b hb => ?_
  refine ⟨((rels a.val b.val).map fun r => ((r.2 : P384.S), (r.1 : P384.S))).toFinset,
    (List.toFinset_card_le _).trans (by rw [List.length_map, hN]), fun P hP z => ?_⟩
  obtain ⟨r, hr, e⟩ := h a b P hP z
  refine ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem hr), fun k => ne _ a.val_lt _ b.val_lt (fun m => hb ?_) r hr ?_, ?_⟩
  · exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, m, ZMod.natCast_zmod_val b⟩)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Prod.fst k)
  · rw [Curve.intCast_smul, Curve.intCast_smul, add_comm]; exact e

private theorem sgn_natAbs (k : ℤ) : sgn (decide (k < 0)) * (k.natAbs : ℤ) = k := by
  by_cases h : k < 0 <;> simp only [sgn, h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega

private theorem cast_odd (t : P384.S) :
    ((sgn (makeOdd params384.n t.val).2 * (makeOdd params384.n t.val).1 : ℤ) : P384.S) * 1 = t := by
  obtain ⟨-, -, -, c⟩ := makeOdd_spec (n := params384.n) (by decide +kernel) t.val_lt
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P384.n).2 c
  rw [Int.cast_sub, Int.cast_natCast t.val, ZMod.natCast_zmod_val, sub_eq_zero] at this
  exact (mul_one _).trans this

private theorem halves (t : P384.S) : t.val % 2 ^ 192 < 2 ^ 192 ∧ t.val / 2 ^ 192 < 2 ^ 192 ∧
    t.val % 2 ^ 192 + 2 ^ 192 * (t.val / 2 ^ 192) = t.val ∧ t.val < params384.n := by
  have : t.val < 2 ^ 192 * 2 ^ 192 := t.val_lt.trans (by decide +kernel)
  exact ⟨Nat.mod_lt _ (by positivity), Nat.div_lt_of_lt_mul this, Nat.mod_add_div _ _, t.val_lt⟩

private theorem upper_zero {m w : ℕ} {d u : ℕ → ℕ → ℤ} (h : Columns m w (2 ^ w - 1) d u) (hw : 0 < w) {t : ℕ} (ht : t < 4) :
    |u t 0| ≤ 2 ^ (w * m) := by
  have := h.upper_le ht m le_rfl
  rw [Nat.sub_self] at this
  have := le_of_mul_le_mul_left this (sub_pos.2 (one_lt_pow₀ (by norm_num) hw.ne'))
  omega

/-! ## IFMA-512 -/
section
open NistP.Models.Vartime.P384Ifma512
open private split384 odd_lt from NistP.Models.Vartime.P384Ifma512

/-- STATUS: P-384, IFMA-512 design: but for three values of the scalars, the model of `a G + b P` is inconclusive for at most 144 points. -/
theorem p384Ifma512_seldom2 : Seldom2 p384Ifma512Two 3 144 :=
  seldom2_of_list [0, special, params384.n - special] mul2Rels_length (fun _ ha _ hb => mul2Rels_ne ha hb)
    fun a b _ hP z => coreMul2_exact constants (isAff_coords hP) a.val_lt b.val_lt z

/-- STATUS: P-384, IFMA-512 design: for two odd numbers of at most 192 bits, the halves of a scalar and a set mask, the model gives up only at a relation
whose coefficients are within 511 of the numbers divided by a power of two. -/
theorem p384Ifma512_nearRel : NearRel (C := P384) 192 p384Ifma512Four 1 192 192 511 511 192 (oddDom 192) := by
  intro k₀ k₁ τ ⟨b₀, b₁, o₀, o₁, hτ⟩ t
  obtain ⟨t₀, t₁, t₂, t₃⟩ := halves t
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  rw [abs_le] at b₀ b₁
  obtain ⟨k, ek⟩ : ∃ k : ℕ → ℕ, k = fun i => ([k₀, k₁, (t.val % 2 ^ 192 : ℕ), (t.val / 2 ^ 192 : ℕ)].getD i 0).natAbs := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ m : ℕ → Bool, m = fun i => decide ([k₀, k₁, (t.val % 2 ^ 192 : ℕ), (t.val / 2 ^ 192 : ℕ)].getD i 0 < 0) := ⟨_, rfl⟩
  have e : k 0 = k₀.natAbs ∧ k 1 = k₁.natAbs ∧ k 2 = t.val % 2 ^ 192 ∧ k 3 = t.val / 2 ^ 192 := by
    rw [ek]; exact ⟨rfl, rfl, Int.natAbs_natCast _, Int.natAbs_natCast _⟩
  have s : m 0 = decide (k₀ < 0) ∧ m 1 = decide (k₁ < 0) ∧ m 2 = false ∧ m 3 = false := by
    rw [em]; exact ⟨rfl, rfl, decide_eq_false (Int.natCast_nonneg _).not_gt, decide_eq_false (Int.natCast_nonneg _).not_gt⟩
  have w : k 2 + 2 ^ 192 * k 3 = t.val := by rw [e.2.2.1, e.2.2.2, t₂]
  have ok : HalfOk k m := ⟨by omega, by omega, fun i hi => by interval_cases i <;> omega, by rw [s.2.2.1, s.2.2.2], .inr (w ▸ t₃.le)⟩
  have cols := Digits.columns (bits_half ok)
  obtain ⟨a₁, a₂, -⟩ := odd_lt (.inr t₃.le) (t₃.trans hn)
  have hf : ∀ {k}, k % 2 = 1 → k < 2 ^ 192 → upper (P384Ifma512.signBits 192 k) 0 = k := fun ho hk => by
    simp only [upper, P384Ifma512.signBits, pow_zero, Nat.div_one, Nat.sub_zero]
    omega
  have u : (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m).up 0 0 = k₀ ∧ (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m).up 1 0 = k₁ ∧
      (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m).up 2 0 + (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m).up 3 0 * 2 ^ 192 =
        sgn (makeOdd params384.n t.val).2 * (makeOdd params384.n t.val).1 := by
    simp only [Digits.up, digitsHalf, Digits.of, List.getD_cons_zero, List.getD_cons_succ, show min 0 2 = 0 from rfl, show min 1 2 = 1 from rfl,
      show min 2 2 = 2 from rfl, show min 3 2 = 2 from rfl, w, s,
      Bool.false_xor, mul_assoc, ← mul_add, (split384 a₁ a₂).2.2, and_true]
    rw [hf ok.1 (ok.2.2.1 0 (by omega)), hf ok.2.1 (ok.2.2.1 1 (by omega)), e.1, e.2.1]
    exact ⟨sgn_natAbs _, sgn_natAbs _⟩
  refine ⟨_, _, by rw [u.2.2]; exact cast_odd t, upper_zero cols (by omega) (t := 2) (by omega),
    upper_zero cols (by omega) (t := 3) (by omega), fun P Q hP hQ z => ?_⟩
  rw [p384Ifma512Four, ← ek, ← em, coreHalf, ite_eq_left ⟨rfl, ok⟩] at z
  obtain ⟨_, hq, z⟩ := sumHalf_exact constants (isAff_coords hP) (isAff_coords hQ) ok z
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have := cols.near (E := 511) (by omega) (by norm_num) (by norm_num) hτ hr z
  rwa [u.1, u.2.1] at this

/-- STATUS: P-384, IFMA-512 design: on checks that hold, with odd numbers of half the length, the model gives up only at one of at most `2 ^ 224` relations for each pair of
numbers, and on prepared points, but for `2 ^ 22` values of the scalars, for at most `2 ^ 48` points. -/
theorem p384Ifma512_counts : Seldom4 (C := P384) 192 p384Ifma512Four (oddDom 192) (2 ^ 224) ∧
    Seldom2 (preparedSum (C := P384) 192 p384Ifma512Four) (2 ^ 22) (2 ^ 48) :=
  ⟨(p384Ifma512_nearRel.seldom4 one_ne_zero oddDom_ok 92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      (fun _ _ _ h => h) (by decide +kernel),
    (p384Ifma512_nearRel.prepared one_ne_zero (by decide) (by decide) (fun _ _ a b c d => ⟨(0, 1, 0), c, d, a, b, by simp⟩) 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel) (by decide +kernel)⟩

/-- An exception is needed: for this pair one relation of the list holds of every point. -/
example : ∃ r ∈ mul2Rels special (params384.n - special), (P384.n : ℤ) ∣ r.1 ∧ (P384.n : ℤ) ∣ r.2 := by decide +kernel

end

/-! ## IFMA-256 -/
section
open NistP.Models.Vartime.P384Ifma256
open NistP.Models.P384Avx512f (oddScalar mulSigns nth)

private theorem piece_whole {k L : ℕ} (o : k % 2 = 1) (h : k < 2 ^ (L + 1)) : piece ((k + 2 ^ (L + 1)) >>> 1) 0 (L + 1) = k := by
  rw [piece, pow_zero, Nat.div_one, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), ← Nat.cast_ofNat, ← Nat.cast_pow, pow_succ 2 L] 
  rw [pow_succ] at h
  omega

/-- STATUS: P-384, IFMA-256 design: but for three values of the scalars, the model of `a G + b P`, with the making of its tables, is inconclusive for
at most 144 points. -/
theorem p384Ifma256_seldom2 : Seldom2 p384Ifma256Two 3 144 :=
  have en : ∀ j < 4, ∀ i < 8, (tableOf (partTeeth j 0).1 (partTeeth j 0).2).entry i = ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j) := by
    decide +kernel
  seldom2_of_list [0, special, params384.n - special] mul2Rels_length (fun a _ _ hb => mul2Rels_ne a hb)
    fun _ _ P hP z => coreMul2_exact hP (tab := planeEntry (mul2Tables P)) (fun j hj i hi => by
      rw [en j hj i hi]; exact planeTables_ok (P := fun _ => P) (fun _ _ => isAff_coords hP) _ rfl j hj i hi) mul2_tables z

/-- STATUS: P-384, IFMA-256 design: for two odd numbers of at most 192 bits, the halves of a scalar and a set mask, the model gives up only at a relation
whose coefficients are within 511 of the numbers divided by a power of two. -/
theorem p384Ifma256_nearRel : NearRel (C := P384) 192 p384Ifma256Four 1 192 192 511 511 192 (oddDom 192) := by
  intro k₀ k₁ τ ⟨b₀, b₁, o₀, o₁, hτ⟩ t
  obtain ⟨t₀, t₁, t₂, t₃⟩ := halves t
  rw [abs_le] at b₀ b₁
  obtain ⟨k, ek⟩ : ∃ k : ℕ → ℕ, k = fun i => if i = 0 then k₀.natAbs else k₁.natAbs := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ m : ℕ → Bool, m = fun i => if i = 0 then decide (k₀ < 0) else decide (k₁ < 0) := ⟨_, rfl⟩
  have cols := half_columns k m t.val
  obtain ⟨a₁, a₂, -⟩ := makeOdd_spec (n := params384.n) (by decide +kernel) t₃
  have u : halfUp k m t.val 0 0 = k₀ ∧ halfUp k m t.val 1 0 = k₁ ∧ halfUp k m t.val 2 0 + halfUp k m t.val 3 0 * 2 ^ 192 =
      sgn (makeOdd params384.n t.val).2 * (makeOdd params384.n t.val).1 := by
    simp only [halfUp, bytes, Nat.reduceLT, Nat.lt_irrefl, ite_true, ite_false, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, ek, em,
      Nat.one_ne_zero, oddScalar]
    rw [piece_whole (L := 191) (by omega) (by omega), piece_whole (L := 191) (by omega) (by omega), mul_assoc, ← mul_add, add_comm (piece _ 0 _),
      mul_comm _ (2 ^ 192), ← piece_add _ 0 192 192, mulSigns, oddScalar, piece_whole (L := 383) a₁ (a₂.trans_lt (by decide +kernel))]
    exact ⟨sgn_natAbs _, sgn_natAbs _, rfl⟩
  refine ⟨_, _, by rw [u.2.2]; exact cast_odd t, upper_zero cols (by omega) (t := 2) (by omega),
    upper_zero cols (by omega) (t := 3) (by omega), fun P Q hP hQ z => ?_⟩
  have en : ∀ j < 4, ∀ i < 8, (tableOf (halfTeeth (j % 2) 0).1 (halfTeeth (j % 2) 0).2).entry i =
      ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (4 * (j % 2)) := by decide +kernel
  simp only [p384Ifma256Four, guarded, Int.natAbs_natCast, t₂] at z
  rw [ite_eq_left ⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, t₀⟩, ⟨by omega, t₁⟩, t₃.le⟩] at z
  obtain ⟨_, hq, z⟩ := coreHalf_exact (P := both P Q) (k := k) (minus := m) (w := t.val) (tab := planeEntry (halfTables P Q))
    (fun i hi => by interval_cases i; exacts [hP, hQ]) (fun j hj i hi => by
      rw [en j hj i hi]
      refine planeTables_ok (P := fun j => both P Q (j / 2)) (fun j hj => ?_)
        (p := fun j => both (Vartime.coords P) (Vartime.coords Q) (j / 2)) (fun j => 4 * (j % 2)) rfl j hj i hi
      interval_cases j
      exacts [isAff_coords hP, isAff_coords hP, isAff_coords hQ, isAff_coords hQ]) half_tables (by rw [ek, em]; exact z)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have := cols.near (E := 511) (by omega) (by norm_num) (by norm_num) hτ hr z
  rwa [u.1, u.2.1] at this

/-- STATUS: P-384, IFMA-256 design: on checks that hold, with odd numbers of half the length, the model gives up only at one of at most `2 ^ 224` relations for each pair of
numbers, and on prepared points, but for `2 ^ 22` values of the scalars, for at most `2 ^ 48` points. -/
theorem p384Ifma256_counts : Seldom4 (C := P384) 192 p384Ifma256Four (oddDom 192) (2 ^ 224) ∧
    Seldom2 (preparedSum (C := P384) 192 p384Ifma256Four) (2 ^ 22) (2 ^ 48) :=
  ⟨(p384Ifma256_nearRel.seldom4 one_ne_zero oddDom_ok 92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      (fun _ _ _ h => h) (by decide +kernel),
    (p384Ifma256_nearRel.prepared one_ne_zero (by decide) (by decide) (fun _ _ a b c d => ⟨(0, 1, 0), c, d, a, b, by simp⟩) 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel) (by decide +kernel)⟩

example : ∃ r ∈ mul2Rels special (params384.n - special), (P384.n : ℤ) ∣ r.1 ∧ (P384.n : ℤ) ∣ r.2 := by decide +kernel

theorem p384Ifma256_isSum4 : IsSum4 (C := P384) 192 p384Ifma256Four :=
  have en : ∀ j < 4, ∀ i < 8, (tableOf (halfTeeth (j % 2) 0).1 (halfTeeth (j % 2) 0).2).entry i =
      ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (4 * (j % 2)) := by decide +kernel
  ifma256_isSum4 (tab := fun P Q => planeEntry (halfTables P Q)) fun P hP Q hQ j hj i hi => by
    rw [en j hj i hi]
    refine planeTables_ok (P := fun j => both P Q (j / 2)) (fun j hj => ?_)
      (p := fun j => both (Vartime.coords P) (Vartime.coords Q) (j / 2)) (fun j => 4 * (j % 2)) rfl j hj i hi
    interval_cases j
    exacts [isAff_coords hP, isAff_coords hP, isAff_coords hQ, isAff_coords hQ]

end

/-! ## IFMA-128 -/
section
open NistP.Models.Vartime.P384Ifma128.Half
open private oddPair_spec from NistP.Models.Vartime.P384Ifma128Half

/-- STATUS: P-384, IFMA-128 design: for two odd numbers of at most 193 bits, the halves of a scalar and a set mask, the model gives up only at a relation
whose coefficients are within 63 of the numbers divided by a power of two. -/
theorem p384Ifma128_nearRel_long : NearRel' (C := P384) 192 p384Ifma128Four 1 192 193 193 63 63 195 ∅ (oddDom 193) := by
  intro k₀ k₁ τ ⟨b₀, b₁, o₀, o₁, hτ⟩ t _
  obtain ⟨t₀, t₁, t₂, t₃⟩ := halves t
  rw [abs_le] at b₀ b₁
  generalize t.val % 2 ^ 192 = d at *
  generalize t.val / 2 ^ 192 = e at *
  have ok : Ok k₀ k₁ d e := ⟨o₀, o₁, by omega, by omega, by omega, by omega⟩
  have u := fun t ht => (numbers_spec ok t ht).2
  have cols := columns fun t ht => (numbers_spec ok t ht).1
  have size : |(oddPair d e).1| ≤ 2 ^ 193 ∧ |(oddPair d e).2| ≤ 2 ^ 193 := by
    have hn : params384.n % 2 ^ 192 < 2 ^ 192 ∧ params384.n / 2 ^ 192 < 2 ^ 192 := by decide +kernel
    unfold oddPair
    generalize params384.n % 2 ^ 192 = u at *
    generalize params384.n / 2 ^ 192 = v at *
    by_cases c : (d : ℤ) % 2 = 0 <;> simp only [c, ite_true, ite_false] <;> split <;> simp only [abs_le] <;> omega
  refine ⟨(oddPair d e).1, (oddPair d e).2, ?_, size.1, size.2, fun P Q hP hQ z => ?_⟩
  · have := (oddPair_spec ok.2.2.2.2.1 ok.2.2.2.2.2).2.2.2.2
    rw [P384.zsmul_eq_zsmul_iff P384.G_ne_zero] at this
    rw [mul_one, (ZMod.intCast_eq_intCast_iff _ _ _).2 this, ← ZMod.natCast_zmod_val t, ← t₂]
    push_cast; ring
  obtain ⟨_, hq, z⟩ := coreHalf_exact (mul_inv_cancel₀ three_ne384) (mul_inv_cancel₀ (by
    rw [show (4 : P384.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne384 two_ne384)) constants (isAff_coords hP) (isAff_coords hQ) ok z
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have := cols.near (E := 63) (by omega) (by norm_num) (by norm_num) hτ hr z
  rwa [u 0 (by omega), u 1 (by omega), u 2 (by omega), u 3 (by omega)] at this

theorem p384Ifma128_nearRel : NearRel' (C := P384) 192 p384Ifma128Four 1 192 193 193 63 63 195 ∅ (oddDom 192) := fun k₀ k₁ τ h =>
  p384Ifma128_nearRel_long k₀ k₁ τ ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2⟩

/-- STATUS: P-384, IFMA-128 design: on checks that hold, with odd numbers of half the length, the model gives up only at one of at most `2 ^ 216` relations for each pair of
numbers, and on prepared points, but for `2 ^ 18` values of the scalars, for at most `2 ^ 36` points. -/
theorem p384Ifma128_counts : Seldom4 (C := P384) 192 p384Ifma128Four (oddDom 193) (2 ^ 216) ∧
    Seldom2 (preparedSum (C := P384) 192 p384Ifma128Four) (2 ^ 18) (2 ^ 36) :=
  ⟨(p384Ifma128_nearRel_long.seldom4 one_ne_zero oddDom_ok 94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      (fun _ _ _ h => h) (by decide +kernel),
    (p384Ifma128_nearRel.prepared one_ne_zero (by decide) (by decide) (fun _ _ a b c d => ⟨(0, 1, 0), c, d, a, b, by simp⟩) 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel) (by decide +kernel)⟩

end

end NistP.Models.Vartime
