import NunatakCores.Lift.Statement
import MoulinCores.Proof.Lift.Block
/-! # The lift of a nonce lies in range, and the engines fit -/
noncomputable section
namespace NunatakCores.Lift
open Common Finset Function Classical Matrix
open MoulinCores MoulinCores.Lift
variable {e : Engine}

theorem exists_lift (ok : e.Ok 4 4) (B : Fin e.dealers → Word) (l) :
    ∃ n : ℤ, (n : Fq) = e.residue B l ∧ (n : ZMod 8) = -arc e B l ∧ -(least e l : ℤ) ≤ n ∧ n < q + e.above l := by
  have hb := ok.sizes.2.2.2.2.1
  set I : ℤ := e.line (fun p => (index e.b (B p) : ℤ)) l with hI
  set A : ℤ := I / 2 ^ e.b with hA
  have top : arc e B l = A := by
    have t : (e.total B l : ℤ) = I % 2 ^ (e.b + 4) := by
      have := line_map (Int.castRingHom (ZMod (2 ^ (e.b + 4)))) e (fun p => (index e.b (B p) : ℤ)) l
      simp only [eq_intCast, Int.cast_natCast] at this
      rw [Engine.total, this, ZMod.val_intCast]; push_cast; rfl
    rw [arc, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨2 * (I / 2 ^ (e.b + 4)), ?_⟩
    push_cast
    rw [t, hA]
    conv_lhs => enter [1, 1]; rw [show I = I % 2 ^ (e.b + 4) + 2 ^ e.b * (16 * (I / 2 ^ (e.b + 4))) by
      have := Int.emod_add_mul_ediv I (2 ^ (e.b + 4)); rw [pow_add] at this ⊢; linear_combination -this]
    rw [Int.add_mul_ediv_left _ _ (by positivity)]
    ring
  refine ⟨∑ p, e.matrix l p * lifted (B p) - q * A, ?_, ?_, ?_⟩
  · have : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [lifted, Engine.residue, Engine.modQ, mulVec, dotProduct, map_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, this, zero_mul, zero_add, sub_zero]
  · have : ((q : ℕ) : ZMod 8) = 1 := by decide
    have z (B : Word) : (lifted B : ZMod 8) = 0 := by
      simpa using congrArg (ZMod.castHom (show 8 ∣ 16 by norm_num) (ZMod 8)) (lifted_mod B)
    simp only [top, Int.cast_sub, Int.cast_sum, Int.cast_mul, z, Int.cast_natCast, this, mul_zero, sum_const_zero, zero_sub, one_mul]
  have b0 : (0 : ℚ) < 2 ^ e.b := by positivity
  set ρ : ℤ := I % 2 ^ e.b with hρ
  have ρ0 : (0 : ℚ) ≤ ρ := by exact_mod_cast Int.emod_nonneg _ (by positivity)
  have ρ1 : (ρ : ℚ) + 1 ≤ 2 ^ e.b := by exact_mod_cast Int.emod_lt_of_pos _ (by positivity)
  set G : ℚ := ∑ p, e.matrix l p * ((lifted (B p) : ℚ) - q * index e.b (B p) / 2 ^ e.b) with hG
  have whole : ((∑ p, e.matrix l p * lifted (B p) - q * A : ℤ) : ℚ) = G + q * (ρ / 2 ^ e.b) + e.lost l * q / 2 ^ e.b := by
    have a : (ρ : ℚ) + 2 ^ e.b * A = I := by exact_mod_cast Int.emod_add_mul_ediv _ _
    have i : (I : ℚ) = ∑ p, e.matrix l p * (index e.b (B p) : ℚ) - e.lost l := by rw [hI, line_eq]; push_cast; rfl
    have a' : (A : ℚ) = (∑ p, e.matrix l p * (index e.b (B p) : ℚ)) / 2 ^ e.b - e.lost l / 2 ^ e.b - ρ / 2 ^ e.b := by
      rw [← sub_div, ← sub_div, ← i, eq_div_iff b0.ne']; linarith
    have g' : G = ∑ p, (e.matrix l p : ℚ) * lifted (B p) - q * ((∑ p, e.matrix l p * (index e.b (B p) : ℚ)) / 2 ^ e.b) := by
      rw [hG, sum_div, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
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
  generalize ∑ p, e.matrix l p * lifted (B p) - q * A = n at whole
  constructor
  · have c := Int.le_ceil (e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)
    have t := Int.self_le_toNat ⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉
    have : -((⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ : ℤ) : ℚ) ≤ n := by rw [whole]; linarith
    have : -⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ ≤ n := by exact_mod_cast this
    unfold least; omega
  · have c := Int.le_ceil (e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)
    have t := Int.self_le_toNat ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉
    have : (n : ℚ) < ((q : ℤ) + ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉ : ℤ) := by
      rw [whole, Int.cast_add, Int.cast_natCast]
      have : ((e.lost l : ℚ) - 1) * q / 2 ^ e.b = e.lost l * q / 2 ^ e.b - q / 2 ^ e.b := by ring
      linarith
    have : n < (q : ℤ) + ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉ := by exact_mod_cast this
    unfold Engine.above; omega

theorem inRange : InRange := by
  intro e B l ok n
  obtain ⟨m, a, b, c, d⟩ := exists_lift ok B l
  have short := ok.short l
  have less : least e l ≤ e.below l := Int.toNat_le_toNat (by omega)
  suffices n = m by rw [this]; exact ⟨a, b, c, d⟩
  have v : (e.residue B l).val < q := ZMod.val_lt _
  obtain ⟨t, ht⟩ : (q : ℤ) ∣ m - (e.residue B l).val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, a, sub_self])
  have one : ((q : ℕ) : ZMod 8) = 1 := by decide
  have z : -arc e B l - (e.residue B l).val = (t : ZMod 8) := by
    have := congrArg (Int.cast : ℤ → ZMod 8) ht
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, one, one_mul, b] at this; exact this
  have : t = -1 ∨ t = 0 ∨ t = 1 := by
    rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at ht d
    have : q = 8380417 := rfl
    omega
  have w : (t : ZMod 8).valMinAbs = t := by rcases this with rfl | rfl | rfl <;> decide
  simp only [n, liftOf, z, w]; linarith

theorem place_injective : Injective place := Fin.castLE_injective (by norm_num)
theorem coins_true {r r₂} (ok : e.Ok r r₂) {v ξ' ω} (h : ω ∈ (e.coins v ξ').support) (i) : ξ' i = e.residues ω i := by
  simp only [Engine.coins, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨fill, -, z, -, rfl⟩ := h
  exact ((congrFun (allLines_toward v ok _ z) (e.seat i)).trans (e.seat.injective.extend_apply _ _ i)).symm
theorem fits : Fits := by
  intro e e' r r₂ slots slot ok ok' p
  have plain (x : Fq) (a b : ℕ) : ((x.val : ℤ) : Fq) = x ∧ -(a : ℤ) ≤ x.val ∧ (x.val : ℤ) < q + b := by
    have := ZMod.val_lt x; exact ⟨by simp, by omega, by omega⟩
  refine ⟨fun w w' => ⟨ok'.sizes.2.2.1, fun _ => w _, fun _ => w' _, fun v ξ ω i => ?_, fun v v' J ξ' ω i hJ => ?_⟩, fun v ξ i ω hω => ?_,
    fun v v' J ξ' i ω hω => ?_, fun v => ⟨?_, ?_⟩⟩
  · simp only [p, onto]; split_ifs with t
    · rw [t]; exact let h := inRange e _ _ ok; ⟨h.1, h.2.2⟩
    · exact plain ..
  · simp only [p, onto, Profile.moved, Profile.cell]; split_ifs with t
    · rw [t]; exact let h := MoulinCores.inRange e' r r₂ _ _ _ ok' (hJ i).1 (hJ i).2; ⟨h.1, h.2.1, h.2.2.1⟩
    · exact plain ..
  · obtain ⟨fill, -, hω⟩ := (PMF.mem_support_bind_iff _ _ _).1 hω
    obtain ⟨z, hz, hω⟩ := (PMF.mem_support_bind_iff _ _ _).1 hω
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hω
    exact if_pos ((place_injective.extend_apply ξ fill i).symm.trans (coins_true ok hz _))
  · obtain ⟨z, hz, hω⟩ := (PMF.mem_support_bind_iff _ _ _).1 hω
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hω
    exact if_pos (coins_true ok' hz _)
  · have swap := pair_perm (Involutive.toPerm (fun x : Vec 5 Fq × Vec 6 Fq => (x.2 ∘ place, extend place x.1 x.2)) fun x =>
      Prod.ext (extend_comp place_injective ..) (funext fun i => by
        by_cases h : ∃ a, place a = i
        · obtain ⟨a, rfl⟩ := h; exact place_injective.extend_apply (x.2 ∘ place) _ a
        · simp only [extend_apply' _ _ _ h])) fun ξ' => (e.coins v.1 ξ').bind fun ω => .pure (ξ' ∘ place, ω, (0 : e'.Words))
    rw [newBlock e 4 4 v.1 ok]
    simp only [p, onto, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    rw [← swap]
    refine congrArg _ (funext fun ξ => congrArg _ (funext fun fill => ?_))
    exact congrArg (fun z => (e.coins v.1 (extend place ξ fill)).bind fun ω => PMF.pure (z, ω, (0 : e'.Words))) (extend_comp place_injective ξ fill)
  · rw [newBlock e' r r₂ v.2 ok']
    simp only [p, onto, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
end NunatakCores.Lift
