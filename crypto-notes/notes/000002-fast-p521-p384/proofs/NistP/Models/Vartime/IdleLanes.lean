import NistP.Models.Vartime.P384Ifma128Half
import NistP.Models.Vartime.P521Avx2

/-!
# Idle lanes in two designs for public data

In these designs a zero denominator means "undecided", so an idle lane cannot make a result wrong.  The theorems say
when its factors of the denominator vanish: never alone where it repeats a used lane, and for some inputs where it adds
other points.
-/
namespace NistP.Models.Vartime

namespace P384Ifma128.Half

private theorem without_eq {F : Type} [Field F] (d : ℕ → F) {i : ℕ} : ∀ {n : ℕ}, n ≤ i →
    without d i n = ∏ j ∈ Finset.range n, d j
  | 0, _ => rfl
  | n + 1, h => by rw [without, if_neg (by omega), without_eq d (by omega), Finset.prod_range_succ]

variable {F : Type} [Field F] {p q : ℕ → F × F}

theorem factor_copy (h2 : (2 : F) ≠ 0) (hp : p 39 = p 38) (hq : q 39 = q 38) :
    factor p q ≠ 0 ↔ ∀ j < 39, (q j).1 ≠ (p j).1 := by
  rw [factor, without_eq _ le_rfl, mul_ne_zero_iff, and_iff_right h2, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_range, sub_ne_zero]
  refine ⟨fun h j hj => h j (by omega), fun h j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact h j hj
  · rw [hp, hq]; exact h 38 (by omega)

theorem level_copy (hp : p 39 = p 38) (hq : q 39 = q 38) : level p q 39 = level p q 38 := by
  have : without (fun j => (q j).1 - (p j).1) 39 40 = without (fun j => (q j).1 - (p j).1) 38 40 := by
    have e : ∀ d : ℕ → F, without d 39 40 = without d 39 38 * d 38 ∧ without d 38 40 = without d 38 38 * d 39 :=
      fun d => ⟨rfl, rfl⟩
    rw [(e _).1, (e _).2, without_eq _ (by omega), without_eq _ le_rfl, hp, hq]
  simp only [level, this, hp, hq]

/-- STATUS: P-384, IFMA on two lanes, numbers of half the length: the fortieth lane repeats the one before it, so the factor of
each of the two levels is zero only if one of the 39 used pairs has equal x-coordinates. -/
theorem idle_lane (h2 : (2 : F) ≠ 0) (tP tQ g : ℕ → F × F) (a b d e : ℕ) (f : F) :
    let s := fun j => signed (decide (five a j < 16) ^^ decide (five e j < 16)) (level (ofP tP a) (ofQ tQ a b) j)
    (factor (ofP tP a) (ofQ tQ a b) ≠ 0 ↔ ∀ j < 39, (ofQ tQ a b j).1 ≠ (ofP tP a j).1) ∧
      (factor (ofG g d e f) s ≠ 0 ↔ ∀ j < 39, (s j).1 ≠ (ofG g d e f j).1) :=
  ⟨factor_copy h2 rfl rfl, factor_copy h2 rfl (by simp only [level_copy (p := ofP tP a) (q := ofQ tQ a b) rfl rfl]; rfl)⟩

end P384Ifma128.Half

namespace P521Avx2

variable {P Q : P521.Point} {T : List P521.F} {g : ℕ → P521.F × P521.F} {n : ℕ}

private theorem gap_ne_zero_iff {A B : P521.Point} {u v : P521.F × P521.F} {f : P521.F} (hA : On A u f) (hB : On B v f) :
    v.1 - u.1 ≠ 0 ↔ A - B ≠ 0 ∧ A + B ≠ 0 := by
  obtain ⟨x, y, a, hf, e, -⟩ := hA
  obtain ⟨x', y', b, -, e', -⟩ := hB
  rw [e, e', ← sub_mul, mul_ne_zero_iff, and_iff_left (pow_ne_zero 2 hf), sub_ne_zero, ne_comm, ne_eq, a.x_eq_iff b,
    not_or, sub_ne_zero, ne_eq, ne_eq, add_eq_zero_iff_eq_neg]

/-- The denominator of the windows is zero exactly if in some lane the multiple of the given point is plus or minus the entry of the
fixed table. -/
theorem windows_ne_zero_iff (hT : TablesOk P T) (hg : FixedOk Q n g) {m : ℕ} {v : ℕ → ℕ} {d : ℕ → ℤ}
    (hv : ∀ i < m, v i < 1024 ∧ d i % 2 = 1 ∧ (d i).natAbs < 2 * n) :
    (windows T g m v d).2.1 ≠ 0 ↔
      ∀ i < m, (2 * (v i : ℤ) - 1023) • P - d i • Q ≠ 0 ∧ (2 * (v i : ℤ) - 1023) • P + d i • Q ≠ 0 := by
  obtain ⟨x, y, hP, hf, -⟩ := (hT 0 (by omega)).1
  have hP : P ≠ 0 := by simpa using hP.ne_zero
  have lo := fun i (hi : i < m) => signedEntry_on (fun i h => (hT i h).1) (d := 2 * (v i % 32 : ℕ) - 31) (by omega) (by omega)
  have hi := fun i (hi : i < m) => signedEntry_on (fun i h => (hT i h).2) (d := 2 * (v i / 32 : ℕ) - 31) (by omega)
    (by have := (hv i hi).1; omega)
  have nz : ∀ c : ℤ, c % 2 = 1 → -2000 < c → c < 2000 → c • P ≠ 0 := fun c h0 h1 h2 => by
    rcases lt_or_gt_of_ne (show c ≠ 0 by omega) with h | h
    · simpa using P521.small_smul_ne hP (m := -c) (by omega) (by omega)
    · exact P521.small_smul_ne hP h (by omega)
  simp only [windows]
  generalize hl : (fun i => signedEntry (lowTable T) (2 * (v i % 32 : ℕ) - 31)) = l
  generalize hh : (fun i => signedEntry (highTable T) (2 * (v i / 32 : ℕ) - 31)) = h
  have lo : ∀ i < m, On ((2 * (v i % 32 : ℕ) - 31 : ℤ) • P) (l i) (tableFrame T) := fun i c => hl ▸ lo i c
  have hi : ∀ i < m, On ((2 * (v i / 32 : ℕ) - 31 : ℤ) • (32 : ℤ) • P) (h i) (tableFrame T) := fun i c => hh ▸ hi i c
  have f1 : factor m l h ≠ 0 := Finset.prod_ne_zero_iff.2 fun i c => by
    have c := Finset.mem_range.1 c
    have := (hv i c).1
    refine (gap_ne_zero_iff (lo i c) (hi i c)).2 ?_
    rw [smul_smul, ← sub_smul, ← add_zsmul]
    exact ⟨nz _ (by omega) (by omega) (by omega), nz _ (by omega) (by omega) (by omega)⟩
  have f2 := mul_ne_zero hf f1
  rw [mul_ne_zero_iff, and_iff_right f2, factor, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_range]
  refine forall₂_congr fun i c => ?_
  have e := lift_on (signedEntry_on hg (hv i c).2.1 (hv i c).2.2) f2
  rw [one_mul] at e
  have w := levelSum_on f1 c (lo i c) (hi i c)
  rw [smul_smul, ← add_zsmul, show 2 * ((v i % 32 : ℕ) : ℤ) - 31 + (2 * (v i / 32 : ℕ) - 31) * 32 = 2 * v i - 1023 by omega] at w
  exact gap_ne_zero_iff w e

/-- STATUS: P-521 on four AVX2 lanes, numbers of half the length: of the 28 lanes for a point `P` one is idle; it makes `P` and adds the
entry of the lowest window, `d Q`, to it.  The denominator is zero exactly if a used lane is exceptional or `P = ± d Q`. -/
theorem idle_lane (hT : TablesOk P T) (hg : FixedOk Q n g) {k x : ℕ} {s : Bool}
    (hd : ∀ j, (digit s x 27 j).natAbs < 2 * n) :
    (halfWindows T g k s x).2.1 ≠ 0 ↔
      (∀ j < 27, (2 * (ten (k / 2 + 2 ^ 269) j : ℤ) - 1023) • P - digit s x 27 j • Q ≠ 0 ∧
        (2 * (ten (k / 2 + 2 ^ 269) j : ℤ) - 1023) • P + digit s x 27 j • Q ≠ 0) ∧
      P - digit s x 27 0 • Q ≠ 0 ∧ P + digit s x 27 0 • Q ≠ 0 := by
  have shift : ∀ y j, ten (1024 * y + 512) (j + 1) = ten y j := fun y j => by
    rw [ten, ten, pow_succ', ← Nat.div_div_eq_div_mul, show (1024 * y + 512) / 1024 = y by omega]
  have zero : ∀ y, ten (1024 * y + 512) 0 = 512 := fun y => by simp only [ten]; omega
  rw [halfWindows, windows_ne_zero_iff hT hg (m := 28) (v := ten _) (d := fun i => digit s x 27 (i - 1)) fun i _ =>
    ⟨Nat.mod_lt _ (by norm_num), by unfold digit sgn; split <;> split <;> omega, hd _⟩, Nat.forall_lt_succ_left, and_comm]
  simp only [shift, zero, Nat.add_sub_cancel, Nat.zero_sub, Nat.cast_ofNat, Int.reduceMul, Int.reduceSub, one_smul]

private theorem idle_on (hT : TablesOk P T) (hg : FixedOk Q n g) {k x : ℕ} {s : Bool}
    (hd : (digit s x 27 0).natAbs < 2 * n) (hz : (halfWindows T g k s x).2.1 ≠ 0) :
    On (P + digit s x 27 0 • Q) ((halfWindows T g k s x).1 0) (halfWindows T g k s x).2.1 := by
  have zero : ∀ y, ten (1024 * y + 512) 0 = 512 := fun y => by simp only [ten]; omega
  rw [halfWindows] at hz ⊢
  have a := (windows_on hT hg hz).2 0 (by omega) (by rw [zero]; omega)
    (by unfold digit sgn; split <;> split <;> omega) hd
  rwa [zero, show (2 * ((512 : ℕ) : ℤ) - 1023) = 1 by norm_num, one_smul] at a

private theorem join_gap {A B : P521.Point} {u v : ℕ → P521.F × P521.F} {f f' : P521.F} (a : On A (u 0) f) (b : On B (v 0) f') :
    gap (fun i => lift (2 * f') (u i)) (fun i => lift (2 * f) (v i)) 0 ≠ 0 ↔ A - B ≠ 0 ∧ A + B ≠ 0 := by
  obtain ⟨_, _, _, h, _⟩ := id a
  obtain ⟨_, _, _, h', _⟩ := id b
  have a := lift_on a (mul_ne_zero P521.two_ne' h')
  have b := lift_on b (mul_ne_zero P521.two_ne' h)
  rw [show f' * (2 * f) = f * (2 * f') by ring] at b
  rw [gap]
  exact gap_ne_zero_iff a b

/-- STATUS: The same design then adds the points of the two idle lanes.  Where their denominators are nonzero, the factor of this
sum is zero exactly if
`P₀ + d Q = ± (P₁ + e H)` for the digits `d`, `e` of the lowest windows. -/
theorem idle_join {P₀ P₁ H : P521.Point} {T₀ T₁ : List P521.F} {h : ℕ → P521.F × P521.F} {n' : ℕ} (t₀ : TablesOk P₀ T₀)
    (t₁ : TablesOk P₁ T₁) (hg : FixedOk Q n g) (hh : FixedOk H n' h) {k₀ k₁ x y : ℕ} {s : Bool}
    (hd : (digit s x 27 0).natAbs < 2 * n) (he : (digit s y 27 0).natAbs < 2 * n') :
    let w₀ := halfWindows T₀ g k₀ s x
    let w₁ := halfWindows T₁ h k₁ s y
    let A := P₀ + digit s x 27 0 • Q
    let B := P₁ + digit s y 27 0 • H
    w₀.2.1 ≠ 0 → w₁.2.1 ≠ 0 →
      (gap (fun i => lift (2 * w₁.2.1) (w₀.1 i)) (fun i => lift (2 * w₀.2.1) (w₁.1 i)) 0 ≠ 0 ↔ A - B ≠ 0 ∧ A + B ≠ 0) :=
  fun f₀ f₁ => join_gap (idle_on t₀ hg hd f₀) (idle_on t₁ hh he f₁)

end P521Avx2
end NistP.Models.Vartime
