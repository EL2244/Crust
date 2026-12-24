import NistP.Small.A64.Parts
import NistP.Cert.Inv.NeonGroup
/-! # The steps of INVERT and what joins the groups -/
namespace NistP.Small.A64
open Isa Isa.Sym NistP.Inversion NistP.Small.Inv
set_option maxRecDepth 10000
set_option exponentiation.threshold 700
variable {F : Calls}

theorem quarter {g : ℤ} (b : |g| < 2 ^ 61) : ((word (4 * g) >>> 2 &&& ~~~(BitVec.allOnes 64 <<< 62) ||| (0 : W) <<< 62) <<< 2).sshiftRight 2 = word g := by
  have := word_toNat (4 * g); have := word_toNat g; rw [abs_lt] at b; word_numbers
theorem halved {g : ℤ} (b : |g| < 2 ^ 61) : ((word (2 * g) >>> 1 &&& ~~~(BitVec.allOnes 64 <<< 63) ||| (0 : W) <<< 63) <<< 1).sshiftRight 1 = word g := by
  have := word_toNat (2 * g); have := word_toNat g; rw [abs_lt] at b; word_numbers
theorem odd_four (g : ℤ) : 0#64 >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 2) ||| (word (4 * g) >>> 2 &&& ~~~(BitVec.allOnes 64 <<< 1) ||| (0 : W) <<< 1) <<< 2 = if g % 2 = 0 then 0 else 4 := by
  have := word_toNat (4 * g); split <;> word_numbers
theorem odd_two (g : ℤ) : 0#64 >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 1) ||| (word (2 * g) >>> 1 &&& ~~~(BitVec.allOnes 64 <<< 1) ||| (0 : W) <<< 1) <<< 1 = if g % 2 = 0 then 0 else 2 := by
  have := word_toNat (2 * g); split <;> word_numbers
theorem negative {a : ℤ} (b : |a| < 2 ^ 62) : word a >>> 63 &&& ~~~(BitVec.allOnes 64 <<< 1) ||| (0 : W) <<< 1 = if a < 0 then 1 else 0 := by
  have := word_toNat a; rw [abs_lt] at b; split <;> word_numbers
theorem is_zero {a : ℤ} (b : |a| < 2 ^ 62) : word a = 0 ↔ a = 0 := by
  have := word_toNat a; rw [abs_lt] at b; rw [← BitVec.toNat_inj]; simp; omega

/-- Before step k: f, then 4g or 2g, and t and c of gen/a64invert.go -/
def Held (k : ℕ) (w : List W) (s : Inversion.State) : Prop := ∃ t c, w = [word s.f, word ((if k % 2 = 0 then 4 else 2) * s.g), t, c] ∧
  (k % 3 = 0 → t = word (-s.y)) ∧ (k % 3 ≠ 0 → c = word s.y) ∧ (k % 3 = 1 → 0 ≤ s.y → t = word (-s.y))

set_option hygiene false in
macro "one_step " f:ident : tactic => `(tactic| (
  have by2 : |-y| < 2 ^ 62 := by rwa [abs_neg]
  open_fn $f
  obtain ⟨e0, e1, e2, e3⟩ := e
  simp only [← e0, ← e1, ← e2, ← e3, odd_four, odd_two, negative by1, negative by2, is_zero by2, doubled, word_shl_one] at s ⊢
  clear e0 e1 e2 e3
  casesm* _ ∧ _
  have q : (y < 0 ∧ ¬0 ≤ y ∧ ¬-y < 0 ∧ ¬-y = 0) ∨ (¬y < 0 ∧ 0 ≤ y ∧ ¬-y < 0 ∧ -y = 0) ∨ (¬y < 0 ∧ 0 ≤ y ∧ -y < 0 ∧ ¬-y = 0) := by omega
  rcases Int.emod_two_eq_zero_or_one g with p | p <;> rcases q with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;>
    simp only [*, quarter bg, halved bg, Held, step, periodThree, publicKind, Inversion.bit, sign] <;>
    simp [word_sub, word_add, word_neg, show ∀ a, word a + 1#64 = word (a + 1) from word_add_one,
      show ∀ a, word a ^^^ 18446744073709551615#64 = word (-a - 1) from xor_word_ones] <;>
    (repeat' apply And.intro) <;> intros <;> first | rfl | (congr 1; omega) | exact ht (by omega) | skip))

variable {y f g : ℤ} {t c : W}
theorem first_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) :
    Held 1 (f384.first.eval F [word f, word (4 * g), word (-y), word (g + 2 ^ 61)]) (step (periodThree 0) ⟨y, f, g + 2 ^ 61⟩) := by
  have par : (g + 2 ^ 61) % 2 = g % 2 := by omega
  generalize g + 2 ^ 61 = h at par
  one_step f384.first
theorem step0_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) :
    Held 1 (f384.step0.eval F [word f, word (4 * g), word (-y), c]) (step (periodThree 0) ⟨y, f, g⟩) := by one_step f384.step0
theorem step1_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) (ht : 0 ≤ y → t = word (-y)) :
    Held 2 (f384.step1.eval F [word f, word (2 * g), t, word y]) (step (periodThree 1) ⟨y, f, g⟩) := by one_step f384.step1
theorem step2_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) :
    Held 3 (f384.step2.eval F [word f, word (4 * g), t, word y]) (step (periodThree 2) ⟨y, f, g⟩) := by one_step f384.step2
theorem step3_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) :
    Held 4 (f384.step3.eval F [word f, word (2 * g), word (-y), c]) (step (periodThree 3) ⟨y, f, g⟩) := by one_step f384.step3
theorem step4_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) (ht : 0 ≤ y → t = word (-y)) :
    Held 5 (f384.step4.eval F [word f, word (4 * g), t, word y]) (step (periodThree 4) ⟨y, f, g⟩) := by one_step f384.step4
theorem step5_eq (ho : f % 2 = 1) (bg : |g| < 2 ^ 61) (by1 : |y| < 2 ^ 62) :
    Held 6 (f384.step5.eval F [word f, word (2 * g), t, word y]) (step (periodThree 5) ⟨y, f, g⟩) := by one_step f384.step5

theorem held_step {b k : ℕ} {w s} (h : ∀ j < 6, ∀ x, F.fn (b + j) x = ([f384.step0, f384.step1, f384.step2, f384.step3, f384.step4, f384.step5].getD j default).eval F x)
    (r : Held k w s) (ho : s.f % 2 = 1) (bg : |s.g| < 2 ^ 61) (hy : |s.y| < 2 ^ 62) : Held (k + 1) (F.fn (b + k % 6) w) (step (periodThree k) s) := by
  have six (j w s) : Held j w s ↔ Held (j % 6) w s := by simp only [Held, Nat.mod_mod_of_dvd j (show 2 ∣ 6 by decide), Nat.mod_mod_of_dvd j (show 3 ∣ 6 by decide)]
  rw [h _ (Nat.mod_lt _ (by decide)), six, Nat.add_mod, ← six, show periodThree k = periodThree (k % 6) by simp only [periodThree, Nat.mod_mod_of_dvd k (show 3 ∣ 6 by decide)]]
  rw [six] at r
  have := Nat.mod_lt k (show 0 < 6 by decide)
  generalize k % 6 = j at *
  obtain ⟨t, c, rfl, a, d, e⟩ := r
  interval_cases j
  exacts [a rfl ▸ step0_eq ho bg hy, d (by decide) ▸ step1_eq ho bg hy (e rfl), d (by decide) ▸ step2_eq ho bg hy, a rfl ▸ step3_eq ho bg hy, d (by decide) ▸ step4_eq ho bg hy (e rfl),
    d (by decide) ▸ step5_eq ho bg hy]

theorem steps_eq {a b : ℕ} (h1 : ∀ x, F.fn a x = f384.first.eval F x)
    (h : ∀ j < 6, ∀ x, F.fn (b + j) x = ([f384.step0, f384.step1, f384.step2, f384.step3, f384.step4, f384.step5].getD j default).eval F x)
    (s : Inversion.State) (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40) : let z := run periodThree ⟨s.y, (s.low 30).f, (s.low 30).g + 2 ^ 61⟩ 30
    ∃ t, (Lag.stepsFn a b).eval F [word (s.low 30).f, word (4 * (s.low 30).g), word (-s.y), word ((s.low 30).g + 2 ^ 61)] = [word z.f, word (4 * z.g), word (-z.y), t] := by
  have lo := s.low_odd ho (N := 30) (by decide)
  have small (j) (hj : j < 30) : |(run periodThree ⟨s.y, (s.low 30).f, (s.low 30).g + 2 ^ 61⟩ (j + 1)).g| < 2 ^ 61 := by
    have e := (run_add_high periodThree (s.low 30) lo (j + 1) (60 - j) 0 1).1
    simp only [zero_mul, add_zero, mul_zero, mul_one, one_mul, zero_add, show j + 1 + (60 - j) = 61 by omega] at e
    erw [e]
    have a := abs_lt.1 (run_low_abs_lt periodThree s ho (N := 30) (by decide) (j + 1)).2
    have r := abs_lt.1 (mat_abs_qr_lt periodThree (s.low 30) j).2
    have p : (2 : ℤ) ^ 61 = 2 ^ (60 - j) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
    have q : (2 : ℤ) ^ 30 ≤ 2 ^ (60 - j) := pow_le_pow_right₀ (by decide) (by omega)
    rw [abs_lt, p]; dsimp only; constructor <;> nlinarith [mul_le_mul_of_nonneg_left (show (mat periodThree (s.low 30) (j + 1)).r + 1 ≤ 2 ^ (j + 1) by omega) (show (0 : ℤ) ≤ 2 ^ (60 - j) by positivity),
      mul_le_mul_of_nonneg_left (show -2 ^ (j + 1) + 1 ≤ (mat periodThree (s.low 30) (j + 1)).r by omega) (show (0 : ℤ) ≤ 2 ^ (60 - j) by positivity)]
  generalize hx : (_ :: _ : List W) = x
  obtain ⟨σ, sat, e, r⟩ := opened (F := F) (Lag.stepsFn a b) x (by rfl) (by subst hx; rfl)
  have := (NistP.Cert.Inv.Neon.chained_sat (C := F) (σ := σ) (k := 4) (rest := []) (fun j w => if j = 0 then w = x else Held j w (run periodThree ⟨s.y, (s.low 30).f, (s.low 30).g + 2 ^ 61⟩ j))
    ((List.range' 1 29).map (b + · % 6)) a 4 0 (nodes 0 4) (by rw [List.append_nil]; exact sat) (fun j d w hj hw => ?_) (by rw [if_pos rfl, nodes_eval]; exact e.symm)).1
  · obtain ⟨t, c, e, ht, -⟩ : Held 30 _ (run periodThree _ 30) := this
    exact ⟨c, r.trans (ht rfl ▸ e)⟩
  have pad {k w z} (h : Held k w z) : Held k (NistP.Cert.Inv.Neon.pad 4 w) z := by obtain ⟨t, c, rfl, h⟩ := h; exact ⟨t, c, rfl, h⟩
  simp only [Nat.zero_add, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at hw ⊢
  rcases j with _ | j
  · cases hj; rw [if_pos rfl] at hw; subst hw hx
    rw [h1]; exact pad (first_eq lo (by simp only [State.low]; rw [abs_lt]; omega) (by omega))
  · rw [if_neg (by omega)] at hw
    simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨m, hm, rfl⟩ := hj
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hm
    simp only [List.length_range'] at lt
    have := run_y_abs_le periodThree ⟨s.y, (s.low 30).f, (s.low 30).g + 2 ^ 61⟩ (j + 1)
    rw [List.getElem_range', Nat.one_mul, Nat.add_comm 1]
    exact pad (held_step h hw (run_odd periodThree ⟨s.y, (s.low 30).f, (s.low 30).g + 2 ^ 61⟩ lo _) (small j (by omega)) (by dsimp only at this; omega))

theorem open_eq (f g : ℤ) (ho : f % 2 = 1) (g0 : 0 ≤ g) (g1 : g < 2 ^ 30) : ∃ i : ℤ, (2 : ℤ) ^ 40 ∣ i * f - 1 ∧ f384.open.eval F [word f, word (4 * g)] = [word g, word i, word (g + 2 ^ 61)] := by
  obtain ⟨i, e', d⟩ := inv40_word ho
  refine ⟨i, d, ?_⟩
  open_fn f384.open
  obtain ⟨e0, e1⟩ := e
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := s
  have := word_toNat (4 * g); have := word_toNat g; have := word_toNat (g + 2 ^ 61)
  refine ⟨by rw [h14, ← e1]; word_numbers, ?_, by rw [h15, ← e1]; word_numbers⟩
  have b : σ 3 = 3 * σ 0 := by rw [h3, h2, doubled, shl_one]; grind
  rw [← e', e0, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, b]; rfl

theorem low_half (a : W) : a >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 32) ||| (0 : W) <<< 32 = word (a.toNat % 2 ^ 32) := by
  have := word_toNat (a.toNat % 2 ^ 32); word_numbers

theorem next_eq (g i : ℤ) (w : W) : ∃ a b : ℤ, f384.next.eval F [word g, word i, w] = [word a, word b] ∧ (2 : ℤ) ^ 32 ∣ a - (W.sval (w >>> 32) 32 - g * i * W.sval (w >>> 0) 32) ∧ (2 : ℤ) ^ 32 ∣ b - 4 * a := by
  open_fn f384.next
  obtain ⟨e0, e1, rfl⟩ := e
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := s
  have low (a : ℤ) : ((word a).toNat : ℤ) % 2 ^ 32 = a % 2 ^ 32 := by have := word_toNat a; omega
  have hi : σ 9 = word ((σ 2).toNat / 2 ^ 32) := by have := word_toNat ((σ 2).toNat / 2 ^ 32); have := (σ 2).isLt; rw [h9]; word_numbers
  simp only [low_half, ← e0, ← e1, low] at h3 h4 h6 h7 h11
  rw [h3, h4, word_mul] at h5
  rw [h5, low] at h6
  rw [hi, h8, h6, h7, word_mul, word_sub] at h10
  refine ⟨(σ 10).toNat % 2 ^ 32, 4 * ((σ 10).toNat % 2 ^ 30), ⟨h11, by have := word_toNat (4 * ((σ 10).toNat % 2 ^ 30)); rw [h12]; word_numbers⟩, ?_, by omega⟩
  rw [h10, low, ← Int.modEq_iff_dvd]
  have a : W.sval (σ 2 >>> 32) 32 ≡ (σ 2).toNat / 2 ^ 32 [ZMOD 2 ^ 32] := by simp only [W.sval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.ModEq]; split <;> omega
  have b : W.sval (σ 2 >>> 0) 32 ≡ (σ 2).toNat % 2 ^ 32 [ZMOD 2 ^ 32] := by simp only [W.sval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.ModEq]; split <;> omega
  exact (a.sub ((((Int.mod_modEq g _).symm.mul (Int.mod_modEq i _).symm).trans (Int.mod_modEq _ _).symm).mul b)).trans (Int.mod_modEq _ _).symm

theorem sar_word {a : ℤ} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) (k : ℕ) : (word a).sshiftRight k = word (a / 2 ^ k) := by
  rw [← word_of_toInt ((word a).sshiftRight k), BitVec.toInt_sshiftRight, word_toInt h1 h2, Int.shiftRight_eq_div_pow]; push_cast; rfl
theorem rounded {f v : ℤ} (bf : |f| < 2 ^ 30) (bv : |v| ≤ 2 ^ 30) :
    (((word (f + 2 ^ 31 * v) + 1073741824#64) >>> 31 &&& ~~~(BitVec.allOnes 64 <<< 33) ||| (0 : W) <<< 33) <<< 31).sshiftRight 31 = word v := by
  have cut (x : W) : ((x >>> 31 &&& ~~~(BitVec.allOnes 64 <<< 33) ||| (0 : W) <<< 33) <<< 31).sshiftRight 31 = x.sshiftRight 31 := by word_bits
  rw [abs_lt] at bf; rw [abs_le] at bv
  rw [cut, show 1073741824#64 = word (2 ^ 30) from rfl, word_add, sar_word (by omega) (by omega)]; congr 1; omega
theorem rounded_four {g r : ℤ} (bg : |g| < 2 ^ 30) (br : |r| < 2 ^ 30) :
    (((word (4 * (g + 2 ^ 31 * r)) + 4294967296#64) >>> 33 &&& ~~~(BitVec.allOnes 64 <<< 31) ||| (0 : W) <<< 31) <<< 33).sshiftRight 33 = word r := by
  have cut (x : W) : ((x >>> 33 &&& ~~~(BitVec.allOnes 64 <<< 31) ||| (0 : W) <<< 31) <<< 33).sshiftRight 33 = x.sshiftRight 33 := by word_bits
  rw [abs_lt] at bg br
  rw [cut, show 4294967296#64 = word (2 ^ 32) from rfl, word_add, sar_word (by omega) (by omega)]; congr 1; omega
theorem raised (a : ℤ) : 0#64 >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 30) ||| (word a >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 34) ||| (0 : W) <<< 34) <<< 30 = word (2 ^ 30 * a) := by
  have := word_toNat a; have := word_toNat (2 ^ 30 * a); word_numbers
theorem raised_four (a : ℤ) : 0#64 >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 28) ||| (word (4 * a) >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 36) ||| (0 : W) <<< 36) <<< 28 = word (2 ^ 30 * a) := by
  have := word_toNat (4 * a); have := word_toNat (2 ^ 30 * a); word_numbers
theorem low_limb (a : ℤ) : word a >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 30) ||| (0 : W) <<< 30 = word (a % 2 ^ 30) := by
  have := word_toNat a; have := word_toNat (a % 2 ^ 30); word_numbers

theorem close_eq (f v g r g0 i a b : ℤ) (bf : |f| < 2 ^ 30) (bg : |g| < 2 ^ 30) (bv : |v| ≤ 2 ^ 30) (br : |r| < 2 ^ 30) :
    f384.close.eval F [word (f + 2 ^ 31 * v), word (4 * (g + 2 ^ 31 * r)), word g0, word i, word a, word b] =
      [word (i * (2 ^ 30 * (f + 2 ^ 31 * v) - g0 * v)), word v, word (i * (2 ^ 30 * (g + 2 ^ 31 * r) - g0 * r)), word r, word ((f + v * a) % 2 ^ 30), word ((4 * g + r * b) % 2 ^ 32)] := by
  open_fn f384.close
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := e
  obtain ⟨h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := s
  have low (a : ℤ) : ((word a).toNat : ℤ) % 2 ^ 32 = a % 2 ^ 32 := by have := word_toNat a; omega
  have hv : σ 9 = word v := by rw [h9, h8, h6, ← e0, rounded bf bv]
  have hr : σ 11 = word r := by rw [h11, h10, h7, ← e1, rounded_four bg br]
  have hx := h23.trans (e0 ▸ raised _)
  have hy := h26.trans (e1 ▸ raised_four _)
  simp only [low_half, hv, hr, ← e0, ← e1, ← e4, ← e5, low] at h12 h13 h15 h17 h18 h20 h31
  rw [h14, h12, h13, h15, word_mul, word_add] at h16
  rw [h19, h17, h18, h20, word_mul, word_add] at h21
  have p (x y : ℤ) : ∃ k, x % 2 ^ 32 * (y % 2 ^ 32) = x * y + 2 ^ 32 * k := by
    obtain ⟨k, e⟩ := ((Int.mod_modEq x (2 ^ 32)).mul (Int.mod_modEq y (2 ^ 32))).symm.dvd; exact ⟨k, by linear_combination e⟩
  obtain ⟨k, ek⟩ := p v a; obtain ⟨l, el⟩ := p r b
  refine ⟨by rw [h28, h24, hx, h22, hv, ← e2, ← e3, word_mul, word_sub, word_mul], hv, by rw [h29, h27, hy, h25, hr, ← e2, ← e3, word_mul, word_sub, word_mul], hr, ?_, ?_⟩
  · rw [h30, h16, low_limb, ek]; congr 1; omega
  · rw [h31, h21, low, el]; congr 1; omega

end NistP.Small.A64
