import MoulinCores.Proof.Lift.Basics
import Common.Tools.RingSlots

/-! # The lift lies in range -/
noncomputable section
namespace MoulinCores
open Common Finset Function Classical Matrix
namespace Lift

/-- `X = q a + ξ`. -/
def lifted (B : Word) : ℤ := q * (upper B).val + tie B
theorem lifted_mod (B : Word) : (lifted B : ZMod 16) = 0 := by
  have : ((q : ℕ) : ZMod 16) = 1 := by decide
  simp only [lifted]; push_cast
  rw [ZMod.natCast_zmod_val, (encodes.2 B).2]
  linear_combination (-(tie B : ZMod 16)) * this
/-- `X` lies in `(-1, ϰ)` above `q/2^b` times its index. -/
theorem gap {b : ℕ} (hb : b ≤ 23) (B : Word) :
    -1 < (lifted B : ℚ) - q * index b B / 2 ^ b ∧ (lifted B : ℚ) - q * index b B / 2 ^ b < 2 ^ (23 - b) := by
  have hk : 0 < 2 ^ (23 - b) := by positivity
  have e1 : (B.val : ℚ) = 2 ^ (23 - b) * (B.val / 2 ^ (23 - b) : ℕ) + (B.val % 2 ^ (23 - b) : ℕ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  have e2 : (B.val : ℚ) = 1024 * (B.val / 2 ^ 10 : ℕ) + (B.val % 2 ^ 10 : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
  have l1 : ((B.val % 2 ^ (23 - b) : ℕ) : ℚ) + 1 ≤ 2 ^ (23 - b) := by exact_mod_cast Nat.mod_lt _ hk
  have l2 : ((B.val % 2 ^ 10 : ℕ) : ℚ) < 1024 := by exact_mod_cast Nat.mod_lt _ (by norm_num)
  have l3 : (B.val : ℚ) < 8388608 := by exact_mod_cast B.2
  have p : (2 : ℚ) ^ b * 2 ^ (23 - b) = 8388608 := by rw [← pow_add, Nat.add_sub_cancel' hb]; norm_num
  have b0 : (0 : ℚ) < 2 ^ b := by positivity
  have e : (lifted B : ℚ) - q * index b B / 2 ^ b =
      (B.val % 2 ^ 10 : ℕ) / 1024 - B.val / 8388608 + 8380417 / 8388608 * (B.val % 2 ^ (23 - b) : ℕ) := by
    simp only [lifted, tie, index]
    rw [Nat.cast_sub (Nat.div_le_self _ _)]
    have : (((B.val / 2 ^ 10 : ℕ) : ℤ) : ℚ) = (B.val / 2 ^ 10 : ℕ) := Int.cast_natCast _
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    generalize ((B.val / 2 ^ (23 - b) : ℕ) : ℚ) = h at *
    have : h / 2 ^ b = (B.val - (B.val % 2 ^ (23 - b) : ℕ)) / 8388608 := by rw [← p]; field_simp; linarith
    rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ b0.ne', this]
    linarith
  have n1 : (0 : ℚ) ≤ (B.val % 2 ^ (23 - b) : ℕ) := Nat.cast_nonneg _
  have n2 : (0 : ℚ) ≤ (B.val % 2 ^ 10 : ℕ) := Nat.cast_nonneg _
  have n3 : (0 : ℚ) ≤ B.val := Nat.cast_nonneg _
  rw [e]
  generalize ((B.val % 2 ^ (23 - b) : ℕ) : ℚ) = x at *
  generalize ((B.val % 2 ^ 10 : ℕ) : ℚ) = y at *
  generalize (B.val : ℚ) = z at *
  constructor <;> linarith

/-- The digits add as the whole numbers do. -/
theorem digits_add (I J s u : ℕ) :
    I / 2 ^ (s + u) + (I % 2 ^ (s + u) / 2 ^ s % 2 ^ u + J % 2 ^ u + 0) / 2 ^ u + J / 2 ^ u = (I + J * 2 ^ s) / 2 ^ (s + u) := by
  have hs : 0 < 2 ^ s := by positivity
  have hu : 0 < 2 ^ u := by positivity
  have m : I % 2 ^ (s + u) / 2 ^ s < 2 ^ u := (Nat.div_lt_iff_lt_mul hs).2 (by rw [← pow_add, add_comm u]; exact Nat.mod_lt _ (by positivity))
  rw [Nat.mod_eq_of_lt m]
  have a (M : ℕ) : (M + J * 2 ^ s) / 2 ^ (s + u) = (M / 2 ^ s + J % 2 ^ u) / 2 ^ u + J / 2 ^ u := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hs, ← Nat.add_mul_div_left _ _ hu, add_assoc, Nat.mod_add_div]
  conv_rhs => rw [← Nat.div_add_mod I (2 ^ (s + u)), add_assoc, Nat.mul_add_div (by positivity), a]
  rw [add_zero, add_assoc]

variable {e : Engine} {r r₂ : ℕ}
theorem row_ne (ok : e.Ok r r₂) (l) : ∃ p, e.matrix l p ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, -, u⟩ := ok.rank ∅ (Nat.zero_le _)
  exact u.ne_zero (det_eq_zero_of_row_eq_zero l fun j => by simp [Engine.modQ, h])

/-- The lift that Lemma 3 reads. -/
theorem exists_lift (ok : e.Ok r r₂) (B : Fin e.dealers → Word) (l) {J : ℕ} (hJ : J < 2 ^ r) (grid : 2 ^ (r - r₂) ∣ J) :
    ∃ n : ℤ, (n : Fq) = e.residue B l + 16 * ((q - 1) / 2 ^ r * J : ℕ) ∧ (n : ZMod 16) = -e.arc r r₂ B l J ∧
      -(e.below l : ℤ) ≤ n ∧ n < q + e.above l := by
  obtain ⟨h4, hr, h13, hb4, hb, hc⟩ := ok.sizes
  obtain ⟨J', rfl⟩ := grid
  obtain ⟨u, rfl⟩ : ∃ u, r₂ = u + 4 := ⟨r₂ - 4, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, e.b = s + u := ⟨e.b - u, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, r = g + (u + 4) := ⟨r - (u + 4), by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hJ' : J' < 2 ^ (u + 4) := by rw [pow_add] at hJ; exact lt_of_mul_lt_mul_left hJ (Nat.zero_le _)
  set I : ℤ := e.line (fun p => (index e.b (B p) : ℤ)) l with hI
  set A : ℤ := (I + J' * 2 ^ s) / 2 ^ e.b with hA
  set Γ : ℕ := (q - 1) / 2 ^ (g + (u + 4)) with hΓ
  have arc : e.arc (g + (u + 4)) (u + 4) B l (2 ^ g * J') = A := by
    have t : (e.total B l : ℤ) = I % 2 ^ (e.b + 4) := by
      have := line_map (Int.castRingHom (ZMod (2 ^ (e.b + 4)))) e (fun p => (index e.b (B p) : ℤ)) l
      simp only [eq_intCast, Int.cast_natCast] at this
      rw [Engine.total, this, ZMod.val_intCast]; push_cast; rfl
    simp only [Engine.arc, Nat.add_sub_cancel]
    rw [ripple_eq _ _ _ _ zero_le_one, hc, show e.b + 4 - (u + 4) = s by omega, show g + (u + 4) - 4 = g + u by omega,
      Nat.mul_div_cancel_left _ (by positivity), pow_add 2 g u, Nat.mul_div_mul_left _ _ (by positivity)]
    have d := digits_add (e.total B l) J' s u
    rw [← hs] at d
    rw [d, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨I / 2 ^ (e.b + 4), ?_⟩
    push_cast
    rw [t, hA, show I + J' * 2 ^ s = I % 2 ^ (e.b + 4) + J' * 2 ^ s + 2 ^ e.b * (16 * (I / 2 ^ (e.b + 4))) by
      have := Int.emod_add_mul_ediv I (2 ^ (e.b + 4)); rw [pow_add] at this ⊢; linear_combination -this,
      Int.add_mul_ediv_left _ _ (by positivity)]
    ring
  refine ⟨∑ p, e.matrix l p * lifted (B p) + 16 * (Γ * (2 ^ g * J') : ℕ) - q * A, ?_, ?_, ?_⟩
  · have : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [lifted, Engine.residue, Engine.modQ, mulVec, dotProduct, map_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, this, zero_mul, zero_add, sub_zero, Int.cast_ofNat]
  · have : ((q : ℕ) : ZMod 16) = 1 := by decide
    have z : (16 : ZMod 16) = 0 := by decide
    simp only [arc, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, lifted_mod, Int.cast_natCast, this, mul_zero, sum_const_zero,
      Int.cast_ofNat, z, zero_mul, zero_add, zero_sub, one_mul]
  have b0 : (0 : ℚ) < 2 ^ e.b := by positivity
  have u0 : (0 : ℚ) < 2 ^ u := by positivity
  have cell : (16 : ℚ) * (Γ * (2 ^ g * J') : ℕ) = (q - 1) * (J' / 2 ^ u) := by
    have d : Γ * 2 ^ (g + (u + 4)) = q - 1 := Nat.div_mul_cancel ((pow_dvd_pow 2 h13).trans (by norm_num))
    have d' : (Γ : ℚ) * (2 ^ g * (2 ^ u * 16)) = q - 1 := by
      have : ((Γ * 2 ^ (g + (u + 4)) : ℕ) : ℚ) = (q - 1 : ℕ) := by rw [d]
      push_cast at this; rw [pow_add, pow_add] at this; norm_num at this ⊢; linarith
    rw [← d']; push_cast; field_simp
  have j0 : (0 : ℚ) ≤ J' / 2 ^ u := by positivity
  have j1 : (J' : ℚ) / 2 ^ u < 16 := by
    rw [div_lt_iff₀ u0]; have : (J' : ℚ) < 2 ^ (u + 4) := by exact_mod_cast hJ'
    rw [pow_add] at this; linarith
  set ρ : ℤ := (I + J' * 2 ^ s) % 2 ^ e.b with hρ
  have ρ0 : (0 : ℚ) ≤ ρ := by exact_mod_cast Int.emod_nonneg _ (by positivity)
  have ρ1 : (ρ : ℚ) + 1 ≤ 2 ^ e.b := by exact_mod_cast Int.emod_lt_of_pos _ (by positivity)
  set G : ℚ := ∑ p, e.matrix l p * ((lifted (B p) : ℚ) - q * index e.b (B p) / 2 ^ e.b) with hG
  have whole : ((∑ p, e.matrix l p * lifted (B p) + 16 * (Γ * (2 ^ g * J') : ℕ) - q * A : ℤ) : ℚ) =
      G + q * (ρ / 2 ^ e.b) + e.lost l * q / 2 ^ e.b - J' / 2 ^ u := by
    have a : (ρ : ℚ) + 2 ^ e.b * A = I + J' * 2 ^ s := by exact_mod_cast Int.emod_add_mul_ediv _ _
    have i : (I : ℚ) = ∑ p, e.matrix l p * (index e.b (B p) : ℚ) - e.lost l := by rw [hI, line_eq]; push_cast; rfl
    have s' : (J' : ℚ) * 2 ^ s / 2 ^ e.b = J' / 2 ^ u := by rw [hs, pow_add]; field_simp
    have a' : (A : ℚ) = (∑ p, e.matrix l p * (index e.b (B p) : ℚ)) / 2 ^ e.b - e.lost l / 2 ^ e.b + J' / 2 ^ u - ρ / 2 ^ e.b := by
      rw [← s', ← sub_div, ← add_div, ← sub_div, ← i, eq_div_iff b0.ne']; linarith
    have g' : G = ∑ p, (e.matrix l p : ℚ) * lifted (B p) - q * ((∑ p, e.matrix l p * (index e.b (B p) : ℚ)) / 2 ^ e.b) := by
      rw [hG, sum_div, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    rw [cell, g', a']; ring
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
    obtain ⟨p, hp⟩ := row_ne ok l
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
  generalize ∑ p, e.matrix l p * lifted (B p) + 16 * (Γ * (2 ^ g * J') : ℕ) - q * A = n at whole
  constructor
  · have c := Int.le_ceil (e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)
    have t := Int.self_le_toNat (⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ + 16)
    have : -((⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ + 16 : ℤ) : ℚ) ≤ n := by
      rw [whole, Int.cast_add, Int.cast_ofNat]; linarith
    have : -(⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ + 16) ≤ n := by exact_mod_cast this
    unfold Engine.below; omega
  · have c := Int.le_ceil (e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)
    have t := Int.self_le_toNat ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉
    have : (n : ℚ) < ((q : ℤ) + ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉ : ℤ) := by
      rw [whole, Int.cast_add, Int.cast_natCast]
      have : ((e.lost l : ℚ) - 1) * q / 2 ^ e.b = e.lost l * q / 2 ^ e.b - q / 2 ^ e.b := by ring
      linarith
    have : n < (q : ℤ) + ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉ := by exact_mod_cast this
    unfold Engine.above; omega

/-- An integer near `[0, q)` with the right residues is the lift. -/
theorem liftOf_eq (B : Fin e.dealers → Word) (l J) {x : Fq} {n : ℤ} (h : (n : Fq) = x) (h' : (n : ZMod 16) = -e.arc r r₂ B l J)
    (lo : -(q : ℤ) ≤ n) (hi : n < 2 * q) : e.liftOf r r₂ B l J x = n := by
  have v : x.val < q := ZMod.val_lt x
  obtain ⟨t, ht⟩ : (q : ℤ) ∣ n - x.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, h, sub_self])
  have one : ((q : ℕ) : ZMod 16) = 1 := by decide
  have c : -e.arc r r₂ B l J - x.val = (t : ZMod 16) := by
    have := congrArg (Int.cast : ℤ → ZMod 16) ht
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, one, one_mul, h'] at this; exact this
  have : t = -1 ∨ t = 0 ∨ t = 1 := by
    rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at ht lo hi
    have : q = 8380417 := rfl
    omega
  have m : (t : ZMod 16).valMinAbs = t := by rcases this with rfl | rfl | rfl <;> decide
  rw [Engine.liftOf, c, m]; linarith
end Lift

theorem inRange : InRange := by
  intro e r r₂ B l J ok hJ grid x n
  obtain ⟨m, a, b, c, d⟩ := Lift.exists_lift ok B l hJ grid
  have := ok.short l
  have e' : n = m := Lift.liftOf_eq B l J a b (by omega) (by omega)
  rw [e']
  exact ⟨a, c, d, fun U => by rw [b, sub_neg_eq_add]⟩

end MoulinCores
