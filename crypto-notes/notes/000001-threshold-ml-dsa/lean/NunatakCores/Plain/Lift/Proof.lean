import NunatakCores.Plain.Lift.Statement
import NunatakCores.Lift.Proof
/-! # The lift of a block of the exact form lies in range, and the engines fit -/
noncomputable section
namespace NunatakCores.Plain.Lift
open Common Finset Function Classical Matrix
open MoulinCores (Engine Word index tie)
open MoulinCores.Lift
open NunatakCores.Lift (least place coins_true)

theorem rest_eq (p : Profile) (D : Fq) : rest p D = 16 * D.val - reply p.r₂ D.val * (q / 2 ^ p.r₂ : ℚ) := by
  rw [rest, round_eq, show (2 ^ p.r₂ * (16 * D.val : ℚ) / q + 1 / 2) = ((2 ^ (p.r₂ + 5) * D.val + q : ℕ) : ℚ) / (2 * q : ℕ) by
    push_cast; rw [pow_add]; field_simp; norm_num; ring, Rat.floor_natCast_div_natCast]
  rfl
theorem rest_small (p : Profile) (D : Fq) : |rest p D| ≤ q := by
  have b0 : (0 : ℚ) < 2 ^ p.r₂ := by positivity
  have q0 : (0 : ℚ) < q := by norm_num
  have := abs_sub_round (2 ^ p.r₂ * (16 * D.val : ℚ) / q)
  rw [show rest p D = (2 ^ p.r₂ * (16 * D.val : ℚ) / q - round (2 ^ p.r₂ * (16 * D.val : ℚ) / q)) * (q / 2 ^ p.r₂) by rw [rest]; field_simp,
    abs_mul, abs_of_pos (div_pos q0 b0)]
  have one : (q : ℚ) / 2 ^ p.r₂ ≤ q := div_le_self q0.le (one_le_pow₀ one_le_two)
  nlinarith [abs_nonneg (2 ^ p.r₂ * (16 * D.val : ℚ) / q - round (2 ^ p.r₂ * (16 * D.val : ℚ) / q)), div_pos q0 b0]

theorem exists_lift {e : Engine} {p : Profile} (sv : Serves e p.r₂) (B : Fin e.dealers → Word) (l) (D : Fq) :
    ∃ n : ℤ, (n : Fq) = e.residue B l + 16 * D ∧ (n : ZMod 16) = -e.arc (p.r₂ + 4) (p.r₂ + 4) B l (reply p.r₂ D.val) ∧
      rest p D - least e l ≤ n ∧ n < rest p D + q + e.above l := by
  obtain ⟨ok, hu, hc⟩ := sv
  have hb : e.b ≤ 23 := ok.sizes.2.2.2.2.1
  rw [rest_eq]
  generalize p.r₂ = u at *
  generalize reply u D.val = J'
  obtain ⟨s, hs⟩ : ∃ s, e.b = s + u := ⟨e.b - u, by omega⟩
  set I : ℤ := e.line (fun p => (index e.b (B p) : ℤ)) l with hI
  set A : ℤ := (I + J' * 2 ^ s) / 2 ^ e.b with hA
  have arc : e.arc (u + 4) (u + 4) B l J' = A := by
    have t : (e.total B l : ℤ) = I % 2 ^ (e.b + 4) := by
      have := line_map (Int.castRingHom (ZMod (2 ^ (e.b + 4)))) e (fun p => (index e.b (B p) : ℤ)) l
      simp only [eq_intCast, Int.cast_natCast] at this
      rw [Engine.total, this, ZMod.val_intCast]; push_cast; rfl
    simp only [Engine.arc, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
    rw [ripple_eq _ _ _ _ zero_le_one, hc, show e.b + 4 - (u + 4) = s by omega]
    have d := digits_add (e.total B l) J' s u
    rw [← hs] at d
    rw [d, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨I / 2 ^ (e.b + 4), ?_⟩
    push_cast
    rw [t, hA, show I + J' * 2 ^ s = I % 2 ^ (e.b + 4) + J' * 2 ^ s + 2 ^ e.b * (16 * (I / 2 ^ (e.b + 4))) by
      have := Int.emod_add_mul_ediv I (2 ^ (e.b + 4)); rw [pow_add] at this ⊢; linear_combination -this,
      Int.add_mul_ediv_left _ _ (by positivity)]
    ring
  refine ⟨∑ p, e.matrix l p * lifted (B p) + 16 * D.val - q * A, ?_, ?_, ?_⟩
  · have : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [lifted, Engine.residue, Engine.modQ, mulVec, dotProduct, map_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, this, zero_mul, zero_add, sub_zero, Int.cast_ofNat, ZMod.natCast_zmod_val]
  · have : ((q : ℕ) : ZMod 16) = 1 := by decide
    have z : (16 : ZMod 16) = 0 := by decide
    simp only [arc, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, lifted_mod, Int.cast_natCast, this, mul_zero, sum_const_zero,
      Int.cast_ofNat, z, zero_mul, zero_add, zero_sub, one_mul]
  have b0 : (0 : ℚ) < 2 ^ e.b := by positivity
  have u0 : (0 : ℚ) < 2 ^ u := by positivity
  set ρ : ℤ := (I + J' * 2 ^ s) % 2 ^ e.b with hρ
  have ρ0 : (0 : ℚ) ≤ ρ := by exact_mod_cast Int.emod_nonneg _ (by positivity)
  have ρ1 : (ρ : ℚ) + 1 ≤ 2 ^ e.b := by exact_mod_cast Int.emod_lt_of_pos _ (by positivity)
  set G : ℚ := ∑ p, e.matrix l p * ((lifted (B p) : ℚ) - q * index e.b (B p) / 2 ^ e.b) with hG
  have whole : ((∑ p, e.matrix l p * lifted (B p) + 16 * D.val - q * A : ℤ) : ℚ) =
      G + q * (ρ / 2 ^ e.b) + e.lost l * q / 2 ^ e.b + (16 * D.val - J' * (q / 2 ^ u)) := by
    have a : (ρ : ℚ) + 2 ^ e.b * A = I + J' * 2 ^ s := by exact_mod_cast Int.emod_add_mul_ediv _ _
    have i : (I : ℚ) = ∑ p, e.matrix l p * (index e.b (B p) : ℚ) - e.lost l := by rw [hI, line_eq]; push_cast; rfl
    have s' : (J' : ℚ) * 2 ^ s / 2 ^ e.b = J' / 2 ^ u := by rw [hs, pow_add]; field_simp
    have a' : (A : ℚ) = (∑ p, e.matrix l p * (index e.b (B p) : ℚ)) / 2 ^ e.b - e.lost l / 2 ^ e.b + J' / 2 ^ u - ρ / 2 ^ e.b := by
      rw [← s', ← sub_div, ← add_div, ← sub_div, ← i, eq_div_iff b0.ne']; linarith
    have g' : G = ∑ p, (e.matrix l p : ℚ) * lifted (B p) - q * ((∑ p, e.matrix l p * (index e.b (B p) : ℚ)) / 2 ^ e.b) := by
      rw [hG, sum_div, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    rw [g', a']; ring
  have k0 : (0 : ℚ) < 2 ^ (23 - e.b) := by positivity
  have up : G < e.plus l * 2 ^ (23 - e.b) + e.minus l := by
    simp only [hG, Engine.plus, Engine.minus, Int.cast_sum, sum_mul, ← sum_add_distrib]
    have one (p) : (e.matrix l p ≠ 0 → (e.matrix l p : ℚ) * ((lifted (B p) : ℚ) - q * index e.b (B p) / 2 ^ e.b) <
        (max (e.matrix l p) 0 : ℤ) * 2 ^ (23 - e.b) + (max (-e.matrix l p) 0 : ℤ)) := fun h => by
      obtain ⟨a, b⟩ := gap hb (B p)
      rcases lt_or_gt_of_ne h with n | n
      · have : (e.matrix l p : ℚ) < 0 := by exact_mod_cast n
        rw [max_eq_right n.le, max_eq_left (by omega)]; push_cast; nlinarith
      · have : (0 : ℚ) < e.matrix l p := by exact_mod_cast n
        rw [max_eq_left n.le, max_eq_right (by omega)]; push_cast; nlinarith
    obtain ⟨p, hp⟩ : ∃ p, e.matrix l p ≠ 0 := row_ne ok l
    refine sum_lt_sum (fun p _ => ?_) ⟨p, mem_univ _, one p hp⟩
    by_cases h : e.matrix l p = 0
    · simp [h]
    · exact (one p h).le
  have down : -((e.plus l : ℚ) + e.minus l * 2 ^ (23 - e.b)) ≤ G := by
    simp only [hG, Engine.plus, Engine.minus, Int.cast_sum, sum_mul, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun p _ => ?_
    obtain ⟨a, b⟩ := gap hb (B p)
    rcases le_total (e.matrix l p) 0 with n | n
    · have : (e.matrix l p : ℚ) ≤ 0 := by exact_mod_cast n
      rw [max_eq_right n, max_eq_left (by omega)]; push_cast; nlinarith
    · have : (0 : ℚ) ≤ e.matrix l p := by exact_mod_cast n
      rw [max_eq_left n, max_eq_right (by omega)]; push_cast; nlinarith
  have q0 : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  have r0 : 0 ≤ (q : ℚ) * (ρ / 2 ^ e.b) := by positivity
  have r1 : (q : ℚ) * (ρ / 2 ^ e.b) ≤ q - q / 2 ^ e.b := by
    have : (ρ : ℚ) / 2 ^ e.b ≤ 1 - 1 / 2 ^ e.b := by rw [le_sub_iff_add_le, ← add_div, div_le_one b0]; exact ρ1
    calc _ ≤ (q : ℚ) * (1 - 1 / 2 ^ e.b) := by gcongr
      _ = _ := by ring
  rw [whole]
  constructor
  · have c := Int.le_ceil (e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)
    have t : ((⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ : ℤ) : ℚ) ≤ least e l :=
      (Int.cast_le.2 (Int.self_le_toNat _)).trans_eq (Int.cast_natCast _)
    linarith
  · have c := Int.le_ceil (e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)
    have t : ((⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉ : ℤ) : ℚ) ≤ e.above l :=
      (Int.cast_le.2 (Int.self_le_toNat _)).trans_eq (Int.cast_natCast _)
    have : ((e.lost l : ℚ) - 1) * q / 2 ^ e.b = e.lost l * q / 2 ^ e.b - q / 2 ^ e.b := by ring
    linarith

theorem inRange : InRange := by
  intro e p B l D sv x n
  obtain ⟨m, a, b, c, d⟩ := exists_lift sv B l D
  suffices n = m by rw [this]; exact ⟨a, c, d⟩
  have short : e.below l ≤ q ∧ e.above l ≤ q := sv.1.short l
  have less : least e l ≤ q := (Int.toNat_le_toNat (by omega)).trans short.1
  have r := abs_le.1 (rest_small p D)
  have lo : -(2 * q : ℤ) ≤ m := by
    have : (least e l : ℚ) ≤ q := by exact_mod_cast less
    exact_mod_cast (by linarith : -(2 * q : ℚ) ≤ m)
  have hi : m < (3 * q : ℤ) := by
    have : (e.above l : ℚ) ≤ q := by exact_mod_cast short.2
    exact Int.cast_lt.1 (by rw [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]; linarith : (m : ℚ) < ((3 * q : ℤ) : ℚ))
  have v : x.val < q := ZMod.val_lt x
  obtain ⟨t, ht⟩ : (q : ℤ) ∣ m - x.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, a, sub_self])
  have one : ((q : ℕ) : ZMod 16) = 1 := by decide
  have z : -e.arc (p.r₂ + 4) (p.r₂ + 4) B l (reply p.r₂ D.val) - x.val = (t : ZMod 16) := by
    have := congrArg (Int.cast : ℤ → ZMod 16) ht
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, one, one_mul, b] at this; exact this
  have : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by
    rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at ht lo hi
    have : q = 8380417 := rfl
    omega
  have w : (t : ZMod 16).valMinAbs = t := by rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [n, Engine.liftOf, z, w]; linarith

theorem fits : Fits := by
  intro e e' b₂ slots slot w ok sv sizes rare p
  refine ⟨⟨sizes, fun v ξ ω i => ?_, fun v v' D ξ' ω i => ?_, rare⟩, fun v v' D ξ' i ω hω => ?_⟩
  · simp only [p, onto, NunatakCores.Lift.onto]; split_ifs with t
    · rw [t]; exact let h := NunatakCores.Lift.inRange e _ _ ok; ⟨h.1, h.2.2⟩
    · have := ZMod.val_lt (ξ i); exact ⟨by simp, by omega, by omega⟩
  · have same : rest (NunatakCores.Lift.onto e e' 0 b₂ slots slot) (D i) = rest p (D i) := rfl
    intro n
    by_cases t : ξ' i = e'.residues ω.2 i
    · rw [show n = _ from if_pos t, ZMod.natCast_zmod_val, t]; exact inRange e' p _ _ (D i) sv
    · rw [show n = _ from if_neg t, ZMod.natCast_zmod_val, same]
      have a := Int.le_ceil (rest p (D i))
      have b := Int.ceil_lt_add_one (rest p (D i))
      have c : ((ξ' i + 16 * D i - ⌈rest p (D i)⌉).val : ℚ) + 1 ≤ q := by exact_mod_cast ZMod.val_lt _
      have d : (0 : ℚ) ≤ (ξ' i + 16 * D i - ⌈rest p (D i)⌉).val := Nat.cast_nonneg _
      have f : (0 : ℚ) ≤ p.below' i := Nat.cast_nonneg _
      have g : (0 : ℚ) ≤ p.above' i := Nat.cast_nonneg _
      refine ⟨by simp, ?_, ?_⟩ <;> rw [Int.cast_add, Int.cast_natCast] <;> linarith
  · obtain ⟨z, hz, hω⟩ := (PMF.mem_support_bind_iff _ _ _).1 hω
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hω
    exact if_pos (coins_true (e := { e' with cuts := [] }) (v := ⟨v.2.bad, v.2.few, v.2.bits⟩) sv.1 hz i)
end NunatakCores.Plain.Lift
