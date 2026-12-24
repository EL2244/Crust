import NistP.Models.Vartime.P521Avx2Apart
/-! # P-521, AVX2, variable time: for numbers that fit, the models give `Z = 0` only if an addition is exceptional -/
set_option exponentiation.threshold 600
set_option maxRecDepth 4000

namespace NistP.Models.Vartime.P521Avx2
open NistP.Formulas Finset

local notation "𝔽" => P521.F

variable {P Q : P521.Point} {f : 𝔽} {p q : 𝔽 × 𝔽}

theorem gap_ne (hP : On P p f) (hQ : On Q q f) (h : Spaced P Q) : q.1 - p.1 ≠ 0 := by
  obtain ⟨x, y, u, hf, e1, -⟩ := hP
  obtain ⟨x', y', w, -, e3, -⟩ := hQ
  rw [e1, e3, ← sub_mul]
  exact mul_ne_zero (sub_ne_zero.2 fun c => ((u.x_eq_iff w).1 c.symm).elim h.ne.1 h.ne.2) (pow_ne_zero _ hf)

theorem factor_ne {m : ℕ} {a b : ℕ → 𝔽 × 𝔽} {A B : ℕ → P521.Point} (hA : ∀ i < m, On (A i) (a i) f)
    (hB : ∀ i < m, On (B i) (b i) f) (h : ∀ i < m, Spaced (A i) (B i)) : factor m a b ≠ 0 :=
  prod_ne_zero_iff.2 fun i hi => gap_ne (hA i (mem_range.1 hi)) (hB i (mem_range.1 hi)) (h i (mem_range.1 hi))

theorem On.frame (h : On P p f) : f ≠ 0 := let ⟨_, _, _, hf, _⟩ := h; hf

theorem On.ne_zero (h : On P p f) : P ≠ 0 := let ⟨_, _, a, _⟩ := h; a.ne_zero

theorem odd_smul_ne (hP : P ≠ 0) {c : ℤ} (odd : c % 2 = 1) (h : c.natAbs < 2 ^ 64) : c • P ≠ 0 := fun e =>
  not_dvd (by omega) (h.trans (by decide +kernel)) ((P521.zsmul_eq_zero_iff hP c).1 e)

theorem windows_ne {T : List 𝔽} (hT : TablesOk P T) {g : ℕ → 𝔽 × 𝔽} {n m x : ℕ} (hg : FixedOk Q n g) {d : ℕ → ℤ}
    (odd : ∀ i, d i % 2 = 1) (hd : ∀ i, (d i).natAbs < 2 * n) (ap : ∀ i < m, Spaced (sd x i • P) (d i • Q)) :
    (windows T g m (ten x) d).2.1 ≠ 0 := by
  have f0 := (hT 0 (by omega)).1.frame
  have hP : P ≠ 0 := by simpa using (hT 0 (by omega)).1.ne_zero
  have lo := fun i => signedEntry_on (fun i h => (hT i h).1) (d := 2 * (ten x i % 32 : ℕ) - 31) (by omega) (by omega)
  have hi := fun i => signedEntry_on (fun i h => (hT i h).2) (d := 2 * (ten x i / 32 : ℕ) - 31) (by omega)
    (by have := ten_lt' x i; omega)
  have one := factor_ne (m := m) (fun i _ => lo i) (fun i _ => hi i) fun i _ => by
    have := ten_lt' x i
    refine ⟨fun e => odd_smul_ne hP (c := (2 * (ten x i % 32 : ℕ) - 31 : ℤ) - (2 * (ten x i / 32 : ℕ) - 31) * 32) (by omega) (by omega) ?_,
      fun e => odd_smul_ne hP (c := (2 * (ten x i % 32 : ℕ) - 31 : ℤ) + (2 * (ten x i / 32 : ℕ) - 31) * 32) (by omega) (by omega) ?_⟩ <;>
      rw [← e] <;> module
  have hf := mul_ne_zero f0 one
  dsimp only [windows]
  refine mul_ne_zero hf (factor_ne (f := tableFrame T * factor m (fun i => signedEntry (lowTable T) (2 * (ten x i % 32 : ℕ) - 31))
      fun i => signedEntry (highTable T) (2 * (ten x i / 32 : ℕ) - 31)) (A := fun i => sd x i • P) (B := fun i => d i • Q) (fun i hi' => ?_) (fun i _ => ?_) ap)
  · convert levelSum_on one hi' (lo i) (hi i) using 1
    rw [smul_smul, ← add_zsmul, sd]
    congr 1
    omega
  · simpa only [one_mul] using lift_on (signedEntry_on hg (odd i) (hd i)) hf

theorem tenDoublings_ne {s : Acc 𝔽} (h : AccOk P f s) (hz : s.Z ≠ 0) :
    ∃ X Y Z, tenDoublings s = [X, Y, Z] ∧ Rep.jac ((1024 : ℤ) • P) X Y (Z * f) := by
  have four : ∀ {P : P521.Point}, P ≠ 0 → (4 : ℤ) • P ≠ 0 := fun h => P521.small_smul_ne h (m := 4) (by norm_num) (by norm_num)
  have all : ∀ d, ∃ nu m U k Y Z, dbl2_slope_frame.prog.eval^[d] [s.nu, s.m, s.U, s.k, s.Y, s.Z] = [nu, m, U, k, Y, Z] ∧
      Rep.jacSlope ((4 : ℤ) ^ d • P) nu m U k Y (Z * f) := fun d => by
    induction d with
    | zero => exact ⟨_, _, _, _, _, _, rfl, by simpa using (h hz).1⟩
    | succ d ih =>
      obtain ⟨nu, m, U, k, Y, Z, e, j⟩ := ih
      obtain ⟨_, _, _, _, _, Z', e'⟩ := dbl2_slope_frame.shape nu m U k Y Z
      refine ⟨_, _, _, _, _, _, by rw [Function.iterate_succ_apply', e, e'], ?_⟩
      obtain ⟨_, _, a, -⟩ := id j
      rw [pow_succ', mul_smul]
      exact dbl2_slope_frame.correct P521.two_ne' P521.three_ne' j e' (four a.ne_zero)
  obtain ⟨nu, m, U, k, Y, Z, e, j⟩ := all 4
  obtain ⟨X', Y', Z', e'⟩ := dbl2_slope_last_frame_4m6s.shape nu m U k Y Z
  refine ⟨X', Y', Z', by rw [tenDoublings, e, e'], ?_⟩
  obtain ⟨_, _, a, -⟩ := id j
  have := dbl2_slope_last_frame_4m6s.correct P521.two_ne' P521.three_ne' j e' (four a.ne_zero)
  rwa [smul_smul] at this

theorem add_ne {X Y Z : 𝔽} (h : Rep.jac P X Y (Z * f)) (hQ : On Q p f) (ap : Spaced P Q) : (add [X, Y, Z] p).Z ≠ 0 := by
  obtain ⟨X', Y', Z', nu, m, U, k, e⟩ := madd_slope_frame.shape X Y Z p.1 p.2 2⁻¹
  simp only [add, e, accOf, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨_, _, -, z, -⟩ := (madd_slope_frame.correct P521.two_ne' P521.three_ne' (mul_inv_cancel₀ P521.two_ne') h hQ e
    ap.ne.1 ap.ne.2).2
  exact left_ne_zero_of_mul z

theorem ladder_ne {e : ℕ → 𝔽 × 𝔽} {E S : ℕ → P521.Point} : ∀ {m : ℕ} {s : Acc 𝔽}, (∀ j < m, On (E j) (e j) f) →
    (∀ j < m, S j = (1024 : ℤ) • S (j + 1) + E j) → (∀ j < m, Spaced ((1024 : ℤ) • S (j + 1)) (E j)) → AccOk (S m) f s → s.Z ≠ 0 →
    (ladder e m s).Z ≠ 0
  | 0, _, _, _, _, _, z => z
  | j + 1, s, he, hS, ap, h, z => by
    obtain ⟨X, Y, Z, q, r⟩ := tenDoublings_ne h z
    rw [ladder, q]
    refine ladder_ne (fun i hi => he i (by omega)) (fun i hi => hS i (by omega)) (fun i hi => ap i (by omega)) ?_
      (add_ne r (he j (by omega)) (ap j (by omega)))
    rw [hS j (by omega)]
    exact add_ok (fun _ => r) (he j (by omega))

theorem start_ne : (start f p).Z ≠ 0 := one_ne_zero

variable {g h : ℕ → 𝔽 × 𝔽}

theorem mul2FromTables_ne {T : List 𝔽} (hT : TablesOk P T) (hg : FixedOk P521.G 1024 g) {a K : ℕ} (ha : a ≤ P521.n)
    (hK : K < 2 ^ 520)
    (ap : Mul2Apart P (makeOdd params521.n a).2 (K / 2 + 2 ^ 519) ((makeOdd params521.n a).1 / 2) (K % 2 == 0)) :
    (mul2FromTables T g a K).2.2 ≠ 0 := by
  have lt : (makeOdd params521.n a).1 < 2 ^ 521 := by
    have : params521.n < 2 ^ 521 := by decide +kernel
    have ha : a ≤ params521.n := ha
    unfold makeOdd; split <;> simp only <;> omega
  simp only [mul2FromTables]
  generalize makeOdd params521.n a = A at *
  have hf := windows_ne hT hg (fun i => (digit_odd' A.2 (A.1 / 2) 52 i).1) (fun i => (digit_odd' A.2 (A.1 / 2) 52 i).2) ap.lane
  obtain ⟨fr, w⟩ := windows_on hT hg hf
  have w := fun i hi => w i hi (ten_lt' _ _) (digit_odd' ..).1 (digit_odd' ..).2
  have e : 1024 ^ (51 + 1) = 2 * 2 ^ 519 ∧ 2 ^ 520 = 2 * 2 ^ 519 ∧ 2 ^ 521 = 4 * 2 ^ 519 := by decide +kernel
  generalize hW : windows T g 52 (ten (K / 2 + 2 ^ 519)) (digit A.2 (A.1 / 2) 52) = W at *
  let S := fun j => sp (K / 2 + 2 ^ 519) 52 j • P + gp A.2 (A.1 / 2) j • P521.G
  have hS : ∀ j < 51, S j = (1024 : ℤ) • S (j + 1) + (sd (K / 2 + 2 ^ 519) j • P + digit A.2 (A.1 / 2) 52 j • P521.G) :=
    fun j hj => by simp only [S]; rw [sp_step (by omega : j < 52), gp_step (by omega : j + 1 < 52)]; module
  have top : AccOk (S 51) W.2.1 (start W.2.1 (W.1 51)) := by
    simp only [S]; rw [sp_top (m := 51) (by omega), gp_top (m := 51) (by omega)]; exact start_ok (w 51 (by omega))
  have z := ladder_ne (fun j hj => w j (by omega)) hS ap.step top start_ne
  have l := ladder_ok (fun j hj => w j (by omega)) hS top z
  refine mul_ne_zero ?_ hf
  split
  · rename_i c
    have o := negIf_on (lift_on (hT 0 (by omega)).1 (right_ne_zero_of_mul (fr ▸ hf))) true
    rw [← fr] at o
    refine add_ne l.2 o ?_
    have := ap.last (by simp [c])
    simp only [sgn, ite_true, Nat.cast_zero, mul_zero, zero_add, one_smul, neg_smul]
    exact ⟨by rw [sub_neg_eq_add]; exact this.2, by rw [← sub_eq_add_neg]; exact this.1⟩
  · exact z

/-- STATUS: P-521, AVX2, variable time: the model of `[a] G + [b] P` gives `Z = 0` only if one of the relations
`mul2Rels a b` holds between `G` and `P`. -/
theorem coreMul2_exact (hP : IsAff P p.1 p.2) (hg : FixedOk P521.G 1024 g) {a b : ℕ} (ha : a < P521.n) (hb : b < P521.n)
    (z : (coreMul2 g a b p).2.2 = 0) : ∃ r ∈ mul2Rels a b, r.1 • P521.G + r.2 • P = 0 := by
  by_contra c
  refine mul2FromTables_ne (tables_ok (negIf_on ⟨_, _, hP, one_ne_zero, by simp, by simp⟩ (makeShort 520 params521.n b).2)) hg ha.le
    (makeShort_spec (t := 520) (n := params521.n) (by decide +kernel) hb).1 (.of_rels fun r hr e => c ?_) z
  exact ⟨_, List.mem_map_of_mem hr, by rw [mul_smul]; exact e⟩

theorem ten_lanes (k j : ℕ) : ten (lanes k) (j + 1) = ten (k / 2 + 2 ^ 269) j := ten_shift' _ j

theorem digit_short (s : Bool) {x : ℕ} (h : x < 2 ^ 260) (j : ℕ) : (digit s x 27 j).natAbs < 2 * 512 := by
  have := ten_lt' x j
  have t : j + 1 = 27 → ten x j = 0 := fun e => by
    obtain rfl : j = 26 := by omega
    rw [ten, Nat.div_eq_of_lt (by norm_num at h ⊢; exact h)]
  unfold digit sgn; split <;> split <;> omega

theorem halfFromTables_ne {P₀ P₁ H : P521.Point} {T₀ T₁ : List 𝔽} (t₀ : TablesOk P₀ T₀) (t₁ : TablesOk P₁ T₁)
    (hg : FixedOk P521.G 1024 g) (hh : FixedOk H 512 h) {k₀ k₁ low high : ℕ} {s : Bool} (a₀ : k₀ < 2 ^ 262) (a₁ : k₁ < 2 ^ 262)
    (hl : low < 2 ^ 261) (hi : high < 2 ^ 261) (ap : HalfApart P₀ P₁ H s k₀ k₁ (low / 2) (high / 2)) :
    (halfFromTables T₀ T₁ g h k₀ k₁ s low high).2.2 ≠ 0 := by
  have d₀ := fun i => digit_odd' s (low / 2) 27 (i - 1)
  have d₁ := fun i => digit_short s (x := high / 2) (by omega) (i - 1)
  have f₀ : (halfWindows T₀ g k₀ s (low / 2)).2.1 ≠ 0 := windows_ne t₀ hg (fun i => (d₀ i).1) (fun i => (d₀ i).2) ap.first
  have f₁ : (halfWindows T₁ h k₁ s (high / 2)).2.1 ≠ 0 := windows_ne t₁ hh (fun i => (digit_odd' ..).1) d₁ ap.second
  have w₀ := fun i hi => lift_on ((windows_on t₀ hg f₀).2 i hi (ten_lt' _ _) (d₀ i).1 (d₀ i).2) (mul_ne_zero P521.two_ne' f₁)
  have w₁ := fun i hi => lift_on ((windows_on t₁ hh f₁).2 i hi (ten_lt' _ _) (digit_odd' ..).1 (d₁ i)) (mul_ne_zero P521.two_ne' f₀)
  simp only [halfFromTables]
  change ∀ i < 28, On _ (lift _ ((halfWindows T₀ g k₀ s (low / 2)).1 i)) ((halfWindows T₀ g k₀ s (low / 2)).2.1 * _) at w₀
  change ∀ i < 28, On _ (lift _ ((halfWindows T₁ h k₁ s (high / 2)).1 i)) ((halfWindows T₁ h k₁ s (high / 2)).2.1 * _) at w₁
  generalize halfWindows T₀ g k₀ s (low / 2) = u₀ at *
  generalize halfWindows T₁ h k₁ s (high / 2) = u₁ at *
  rw [show u₀.2.1 * (2 * u₁.2.1) = 2 * u₀.2.1 * u₁.2.1 by ring] at w₀
  rw [mul_comm u₁.2.1] at w₁
  have hm := factor_ne w₀ w₁ ap.cross
  have w := fun j (hj : j < 27) => levelSum_on (i := j + 1) hm (by omega) (w₀ _ (by omega)) (w₁ _ (by omega))
  simp only [show ∀ k, 1024 * (k / 2 + 2 ^ 269) + 512 = lanes k from fun _ => rfl, ten_lanes, Nat.add_sub_cancel] at w
  have e : 1024 ^ (26 + 1) = 512 * 2 ^ 261 ∧ 2 ^ 269 = 256 * 2 ^ 261 ∧ 2 ^ 262 = 2 * 2 ^ 261 := by decide +kernel
  refine mul_ne_zero (ladder_ne (S := fun j => sp (k₀ / 2 + 2 ^ 269) 27 j • P₀ + gp s (low / 2) j • P521.G +
      (sp (k₁ / 2 + 2 ^ 269) 27 j • P₁ + gp s (high / 2) j • H)) (fun j hj => w j (by omega)) (fun j hj => ?_) ap.step ?_ start_ne)
    (w 0 (by omega)).frame
  · rw [sp_step (by omega : j < 27), sp_step (x := k₁ / 2 + 2 ^ 269) (by omega : j < 27), gp_step (by omega : j + 1 < 27),
      gp_step (y := high / 2) (by omega : j + 1 < 27), sd, sd]
    module
  · rw [sp_top (m := 26) (by omega), sp_top (m := 26) (by omega), gp_top (m := 26) (by omega), gp_top (m := 26) (by omega)]
    exact start_ok (w 26 (by omega))

theorem halves_lt {A : ℕ} (lt : A < 2 ^ 521) :
    A % 2 ^ 260 + 2 ^ 260 * (1 - A / 2 ^ 260 % 2) < 2 ^ 261 ∧ A / 2 ^ 260 - (1 - A / 2 ^ 260 % 2) < 2 ^ 261 := by
  norm_num only at lt ⊢
  omega

/-- STATUS: P-521, AVX2, variable time: for numbers and signs that it accepts, the model of the sum of four multiples gives
`Z = 0` only if one of the relations `halfRels4 k s` holds among the two points, `G` and `2 ^ 260 G`. -/
theorem coreHalf_exact {P₀ P₁ : P521.Point} {p₀ p₁ : 𝔽 × 𝔽} (a₀ : IsAff P₀ p₀.1 p₀.2) (a₁ : IsAff P₁ p₁.1 p₁.2)
    (hg : FixedOk P521.G 1024 g) (hh : FixedOk ((2 : ℤ) ^ 260 • P521.G) 512 h) {k : ℕ → ℕ} {s : ℕ → Bool} (fit : HalfFits k s)
    (z : (coreHalf g h k s p₀ p₁).2.2 = 0) :
    ∃ r ∈ halfRels4 k s, r.1 • P₀ + r.2.1 • P₁ + r.2.2.1 • P521.G + r.2.2.2 • (2 : ℤ) ^ 260 • P521.G = 0 := by
  by_contra c
  simp only [coreHalf] at z
  split at z
  swap
  · rename_i n; exact n fit
  obtain ⟨-, -, b₀, b₁, -, -, -, ht, -⟩ := fit
  have lt : (makeOdd params521.n (k 2 + 2 ^ 260 * k 3)).1 < 2 ^ 521 := by
    have : params521.n < 2 ^ 521 := by decide +kernel
    unfold makeOdd; split <;> simp only <;> omega
  refine halfFromTables_ne (tables_ok (negIf_on ⟨_, _, a₀, one_ne_zero, by simp, by simp⟩ (s 0)))
    (tables_ok (negIf_on ⟨_, _, a₁, one_ne_zero, by simp, by simp⟩ (s 1))) hg hh b₀ b₁ (halves_lt lt).1 (halves_lt lt).2
    (.of_rels fun r hr e => c ?_) z
  exact ⟨_, List.mem_map_of_mem hr, by rw [mul_smul, mul_smul]; exact e⟩

end NistP.Models.Vartime.P521Avx2
