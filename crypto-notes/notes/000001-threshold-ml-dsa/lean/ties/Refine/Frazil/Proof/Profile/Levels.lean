import Refine.Frazil.Proof.Profile.Facts
/-! # The levels are those of the model -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}
open _root_.MoulinTables (lead index)
open _root_.MoulinTables.Row

/-- a / b bounds the root of x from below, and (a + 1) / b from above. -/
theorem root_between {x : ℝ} (a b : ℕ) (hb : 0 < b) (h1 : (a : ℝ) ^ 2 ≤ x * b ^ 2) (h2 : x * b ^ 2 ≤ (a + 1) ^ 2) :
    (a : ℝ) / b ≤ √x ∧ √x ≤ (a + 1) / b := by
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · exact Real.le_sqrt_of_sq_le (by rw [div_pow, div_le_iff₀ (by positivity)]; exact h1)
  · exact Real.sqrt_le_iff.2 ⟨by positivity, by rw [div_pow, le_div_iff₀ (by positivity)]; exact h2⟩
/-- The level over the circle. -/
theorem ratio (r : MoulinTables.Row) : r.level / r.circle =
    (match r with | .three => 9.13 | .twoSmall => 9.14 | _ => 9.12) * 3140 * √r.v₁ / 2 ^ r.n := by
  have hv : 0 < r.v₁ := by cases r <;> norm_num [v₁, v₂]
  have hs : 0 < r.step₁ := by cases r <;> norm_num [step₁, k₁, k₂, Common.q]
  have hr : 0 < √r.v₁ := Real.sqrt_pos.2 hv
  have e : r.v₁ = √r.v₁ * √r.v₁ := (Real.mul_self_sqrt hv.le).symm
  unfold level circle
  generalize √r.v₁ = s at *
  rw [e]
  cases r <;> field_simp
theorem ceil_level {x : ℝ} {L : ℕ} (h1 : (L : ℝ) - 1 < x) (h2 : x ≤ L) : (L : ℝ) = 2 ^ 40 * (⌈x⌉ / 2 ^ 40) := by
  rw [show ⌈x⌉ = (L : ℤ) from Int.ceil_eq_iff.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩]
  push_cast; field_simp
theorem root83 : (1632993161855452065 : ℝ) / 10 ^ 18 ≤ √(8 / 3) ∧ √(8 / 3) ≤ (1632993161855452065 + 1) / 10 ^ 18 := by
  have := root_between (x := 8 / 3) 1632993161855452065 (10 ^ 18) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast this
theorem root68 : (1505545305418161989 : ℝ) / 10 ^ 18 ≤ √(6.8 / 3) ∧ √(6.8 / 3) ≤ (1505545305418161989 + 1) / 10 ^ 18 := by
  have := root_between (x := 6.8 / 3) 1505545305418161989 (10 ^ 18) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast this
theorem lead_three (m L a : ℕ) (h1 : a ^ 2 ≤ (m + 1) * 10 ^ 24) (h2 : (m + 1) * 10 ^ 24 ≤ (a + 1) ^ 2)
    (lo : (L : ℚ) - 1 < 2 ^ 40 * (9.13 * 3140 * (1632993161855452065 / 10 ^ 18) / 2 ^ 17 + 10.9 * (a / 10 ^ 12) / 2 ^ 22 + 25 * (m + 2) / 506115506930881))
    (hi : 2 ^ 40 * (9.13 * 3140 * (1632993161855452066 / 10 ^ 18) / 2 ^ 17 + 10.9 * ((a + 1) / 10 ^ 12) / 2 ^ 22 + 25 * (m + 2) / 506115506930881) ≤ (L : ℚ)) :
    (L : ℝ) = 2 ^ 40 * lead m := by
  have r := root_between (x := m + 1) a (10 ^ 12) (by norm_num) (by exact_mod_cast h1.trans_eq (by norm_num)) (by exact_mod_cast (le_of_eq (by norm_num)).trans h2)
  have s := root83
  have lo := (Rat.cast_lt (K := ℝ)).2 lo
  have hi := (Rat.cast_le (K := ℝ)).2 hi
  have pr : (MoulinTables.prime : ℝ) = 506115506930881 := by norm_num [MoulinTables.prime, Common.q]
  unfold lead
  rw [ratio, pr]
  simp only [v₁, v₂, n]
  push_cast at lo hi r
  refine ceil_level ?_ ?_ <;> norm_num at * <;> linarith [r.1, r.2, s.1, s.2]
theorem lead_two (r : MoulinTables.Row) (m L M a c : ℕ) (ℓ v : ℚ) (hM : MoulinTables.Two.modulus m = M)
    (hr : r.level / r.circle = ℓ * √v) (h0 : 0 ≤ ℓ) (s : (c : ℝ) / 10 ^ 18 ≤ √v ∧ √v ≤ (c + 1) / 10 ^ 18)
    (h1 : (a : ℚ) ^ 2 ≤ (m + 1) * (1 / 2 ^ 44 + 7450 / M ^ 2) * 10 ^ 36) (h2 : (m + 1) * (1 / 2 ^ 44 + 7450 / M ^ 2) * 10 ^ 36 ≤ ((a : ℚ) + 1) ^ 2)
    (lo : (L : ℚ) - 1 < 2 ^ 40 * (ℓ * (c / 10 ^ 18) + 10.9 * (a / 10 ^ 18) + 448 / M))
    (hi : 2 ^ 40 * (ℓ * ((c + 1) / 10 ^ 18) + 10.9 * ((a + 1) / 10 ^ 18) + 448 / M) ≤ (L : ℚ)) :
    (L : ℝ) = 2 ^ 40 * MoulinTables.Two.lead r m := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  have lo := (Rat.cast_lt (K := ℝ)).2 lo
  have hi := (Rat.cast_le (K := ℝ)).2 hi
  have h0 : (0 : ℝ) ≤ ℓ := by exact_mod_cast h0
  have e : ((10.9 : ℚ) : ℝ) = 10.9 := by norm_num
  push_cast at h1 h2 lo hi
  have q := root_between (x := (m + 1) * (1 / 2 ^ 44 + 7450 / M ^ 2)) a (10 ^ 18) (by norm_num) (h1.trans_eq (by norm_num)) ((le_of_eq (by norm_num)).trans h2)
  have s1 := mul_le_mul_of_nonneg_left s.1 h0
  have s2 := mul_le_mul_of_nonneg_left s.2 h0
  unfold MoulinTables.Two.lead MoulinTables.Two.scatter
  rw [hr, hM]
  push_cast at q
  generalize √((m + 1 : ℝ) * (1 / 2 ^ 44 + 7450 / M ^ 2)) = y at *
  generalize (ℓ : ℝ) * √v = z at *
  refine ceil_level ?_ ?_ <;> norm_num at * <;> linarith [q.1, q.2]

/-- The known seeds, the level and a root, for the rows in three rounds. -/
def threes : List (ℕ × ℕ × ℕ) := [(2, 392717419247, 1732050807568), (3, 392718184876, 2000000000000), (9, 392721505934, 3162277660168), (20, 392725564251, 4582575694955), (119, 392743771059, 10954451150103), (125, 392744544038, 11224972160321), (714, 392788874764, 26739483914241), (1715, 392830835710, 41424630354415), (27131, 393183131647, 164717940735063), (24309, 393157982937, 155916644396934), (1081574, 395684158919, 1039987980699777),
  (14, 392723536683, 3872983346207), (75581, 393498027456, 274921807065208), (203489, 394001436783, 451098658831967), (490313, 394713296251, 700224249794306), (11, 392722368356, 3464101615137), (39467, 393280133178, 198665548095285), (24321, 393158092882, 155955121749816)]
theorem threes_hold : ∀ x ∈ threes, (x.2.1 : ℝ) = 2 ^ 40 * lead x.1 := by
  intro x hx
  simp only [threes, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lead_three 2 392717419247 1732050807568 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 3 392718184876 2000000000000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 9 392721505934 3162277660168 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 20 392725564251 4582575694955 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 119 392743771059 10954451150103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 125 392744544038 11224972160321 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 714 392788874764 26739483914241 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 1715 392830835710 41424630354415 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 27131 393183131647 164717940735063 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 24309 393157982937 155916644396934 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 1081574 395684158919 1039987980699777 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 14 392723536683 3872983346207 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 75581 393498027456 274921807065208 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 203489 394001436783 451098658831967 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 490313 394713296251 700224249794306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 11 392722368356 3464101615137 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 39467 393280133178 198665548095285 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_three 24321 393158092882 155955121749816 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- The same for two rounds: row 2 or 2s, the known seeds and the level. -/
def twos : List (Bool × ℕ × ℕ) := [(false, 2, 362484245176), (false, 3, 362487260375), (false, 9, 362500339346), (false, 20, 362516321788), (false, 119, 362588023734), (false, 125, 362591067874), (false, 714, 362765650803), (false, 1715, 362930900984), (true, 27131, 197999901908), (false, 24309, 364219265803), (true, 1081574, 201248897262),
  (false, 14, 362508336831), (true, 75581, 197492799590), (true, 203489, 198357741062), (true, 490313, 199580824875), (false, 11, 362503735734), (true, 39467, 197118418959), (true, 24321, 197901294963)]
theorem ratio_two : two.level / two.circle = ((9.12 * 3140 / 2 ^ 18 : ℚ) : ℝ) * √((8 / 3 : ℚ) : ℝ) := by
  rw [ratio]; simp only [v₁, v₂, n]; push_cast; norm_num; ring
theorem ratio_small : twoSmall.level / twoSmall.circle = ((9.14 * 3140 / 2 ^ 17 : ℚ) : ℝ) * √((6.8 / 3 : ℚ) : ℝ) := by
  rw [ratio]; simp only [v₁, v₂, n]; push_cast; norm_num; ring
theorem twos_hold : ∀ x ∈ twos, (x.2.2 : ℝ) = 2 ^ 40 * MoulinTables.Two.lead (if x.1 then two else twoSmall) x.2.1 := by
  have s1 : ((1632993161855452065 : ℕ) : ℝ) / 10 ^ 18 ≤ √((8 / 3 : ℚ) : ℝ) ∧ √((8 / 3 : ℚ) : ℝ) ≤ ((1632993161855452065 : ℕ) + 1) / 10 ^ 18 := by
    push_cast; exact root83
  have s2 : ((1505545305418161989 : ℕ) : ℝ) / 10 ^ 18 ≤ √((6.8 / 3 : ℚ) : ℝ) ∧ √((6.8 / 3 : ℚ) : ℝ) ≤ ((1505545305418161989 : ℕ) + 1) / 10 ^ 18 := by
    rw [show ((6.8 / 3 : ℚ) : ℝ) = 6.8 / 3 by norm_num]; push_cast; exact root68
  intro x hx
  simp only [twos, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lead_two _ 2 362484245176 95041567 1626289900232 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 3 362487260375 95041567 1877877823359 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 9 362500339346 95041567 2969185544667 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 20 362516321788 95041567 4302758635711 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 119 362588023734 95041567 10285560440924 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 125 362591067874 95041567 10539563143845 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 714 362765650803 95041567 25106741925311 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 1715 362930900984 95041567 38895197341703 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 27131 197999901908 95041567 154660084007877 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 24309 364219265803 95041567 146396204402785 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 1081574 201248897262 259106347 426029695762472 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 14 362508336831 95041567 3636494768041 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 75581 197492799590 259106347 112621353319535 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 203489 198357741062 259106347 184791966779971 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 490313 199580824875 259106347 286845934416132 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 11 362503735734 95041567 3252579800464 _ _ _ (by decide) ratio_small (by norm_num) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 39467 197118418959 259106347 81383078058814 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lead_two _ 24321 197901294963 95041567 146432332286624 _ _ _ (by decide) ratio_two (by norm_num) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem ceil_div (a b : ℕ) (hb : 0 < b) : ⌈(a : ℝ) / b⌉ = (ceilDiv a b : ℕ) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have d1 := Nat.div_add_mod (a + b - 1) b
  have d2 := Nat.mod_lt (a + b - 1) hb
  rw [Int.ceil_eq_iff, lt_div_iff₀ b0, div_le_iff₀ b0, ceilDiv]
  generalize (a + b - 1) / b = k at *
  have l1 : k * b < a + b := by rw [Nat.mul_comm]; omega
  have l2 : a ≤ k * b := by rw [Nat.mul_comm]; omega
  constructor
  · have : (k * b : ℝ) < a + b := by exact_mod_cast l1
    push_cast; linarith
  · exact_mod_cast l2
theorem index_of (D L M : ℕ) (hM : 0 < M) : ⌈128 * ((D : ℝ) / M + L / 2 ^ 40)⌉ = (ceilDiv (128 * (2 ^ 40 * D + L * M)) (2 ^ 40 * M) : ℕ) := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← ceil_div _ _ (by positivity)]
  congr 1
  push_cast; field_simp; ring
/-- The index of the verdict bit. -/
theorem index_eq {m L : ℕ} (h : (L : ℝ) = 2 ^ 40 * lead m) (D : MoulinTables.Fp) :
    index m D = (ceilDiv (128 * (2 ^ 40 * D.val + L * P)) (2 ^ 40 * P) : ℕ) := by
  rw [index, show lead m = L / 2 ^ 40 by rw [h]; field_simp]
  exact index_of D.val L P (by decide)

/-- The count of sets, from T, N and f. -/
def countOf (t n f : ℕ) : ℕ := match (seedsOf t n f).1 with
  | .All => n.choose f
  | .Covering => if n = 9 then 12 else 39468
  | .Signers => if n = 9 then 10 else 24322
theorem levels_holds : Levels := by
  intro p h hf
  refine ⟨rfl, ?_⟩
  have m := h.mem_loose hf
  have s : setCount p = countOf p.t.val p.n.val p.f.val := by unfold setCount countOf; rw [← h.seeds_eq]; cases p.seeds <;> rfl
  have k : known p = countOf p.t.val p.n.val p.f.val - 1 := by rw [known, s]
  rw [const_eq] at m
  split_ifs with e
  · have : (known p, p.level.val) ∈ threes.map fun x => (x.1, x.2.1) := k ▸
      (by decide +kernel : ∀ x ∈ allRows ++ newRows, x.1 = true →
        (countOf x.2.1 x.2.2.1 x.2.2.2.1 - 1, x.2.2.2.2.2[3]!) ∈ threes.map fun x => (x.1, x.2.1)) _ m (by simp [e])
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 this
    have l := threes_hold x hx
    rw [(Prod.mk.inj ex).1, (Prod.mk.inj ex).2] at l
    refine ⟨l, fun D => ?_⟩
    rw [index_eq l, firstCell, (h.cells_three e).1]
    rfl
  · have : (decide (17 < p.n.val), known p, p.level.val) ∈ twos ∧ (p.n.val ≤ 17 → known p + 1 < 2 ^ 15) ∧ known p + 1 ≤ 5200300 ∧ 0 < known p := k ▸
      (by decide +kernel : ∀ x ∈ allRows ++ newRows, x.1 = false → let m := countOf x.2.1 x.2.2.1 x.2.2.2.1 - 1
        (decide (17 < x.2.2.1), m, x.2.2.2.2.2[3]!) ∈ twos ∧ (x.2.2.1 ≤ 17 → m + 1 < 2 ^ 15) ∧ m + 1 ≤ 5200300 ∧ 0 < m) _ m (by simp [e])
    obtain ⟨a, b, c, d⟩ := this
    have l := twos_hold _ a
    have pr : primes p = List.ofFn (MoulinTables.Two.primes (known p)) := by
      unfold primes MoulinTables.Two.primes
      rw [show setCount p = known p + 1 by unfold known at *; omega]
      split_ifs <;> rfl
    rcases h.two e with ⟨x, y, z⟩ | ⟨x, y, z⟩
    · refine ⟨by simpa [x, rowOf, y] using l, pr, ?_⟩
      rcases z with z | z <;> simp [MoulinTables.Two.Fits, rowOf, y, z, c]
    · refine ⟨by simpa [Nat.not_lt.2 x, rowOf, y] using l, pr, ?_⟩
      have := b x
      simp [MoulinTables.Two.Fits, rowOf, y, z, c]; omega

end Refine.Frazil.Proof
