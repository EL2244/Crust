import NunatakCores.Statement.Honest
import NunatakCores.Proof.Local.Pass
/-! # Honest values sign -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly Local

theorem releaseSigns : ReleaseSigns := fun p H a s σ ρ x msg U₀ m₀ ok hs hJ hx hU hm ⟨η, h1, h2, h3⟩ => by
  unfold Completes
  intro pk w ct c sig t hw
  have main := signs p H a s σ ρ x msg (fun i => (x.items.1.u i).val + U₀ i) (x.masks.1 + m₀) η ok hs hJ
    (fun i => by have := ZMod.val_lt (x.items.1.u i); have := hU i; omega) ((size_add_le _ _).trans (by omega)) h1 h2 h3
  have e : sig.z = modq fun i => ((x.resp s c i).val + ((σ.birth.g i).val : ℤ) - ((x.items.1.u i).val + U₀ i)) / 8 - G -
      (x.masks.1 + m₀) i := funext fun i => by
    simp only [sig, formed, modq, Draw.release, Pi.add_apply]
    exact congrArg Int.cast (by omega)
  dsimp only at main
  rw [← e] at main
  simp only [sig, formed] at hw main ⊢
  exact main t hw

/-- A term that is not void, with its cell and its place in the cell. -/
theorem cell_split {p : Profile} (h : p.r ≤ 13) {d : Vec 6 Fq} {own : Vec 6 ℕ} (e : p.cells d = some own) (i) :
    own i < 2 ^ p.r ∧ p.cell * own i ≤ (d i).val ∧ (d i).val < p.cell * own i + p.cell := by
  obtain ⟨a, b⟩ := cells_some.1 e i
  have pos := cell_pos h
  have := val_lt_of_ne a
  rw [← b]
  refine ⟨(Nat.div_lt_iff_lt_mul pos).2 (by rw [mul_comm, cell_mul h]; exact this), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ pos⟩

theorem honestError : HonestError := fun p n o A σ ρ x ok sure ⟨⟨hx, ho⟩, ⟨rest, arc⟩, entry, turn, grid, own, cells, k, N, c1, c2, hk, hN⟩ => by
  unfold SmallError
  intro y
  choose κ hκ using fun i => (hN i).1
  let D (i) : ℤ := (x.term A σ.R i).val + ∑ j, ((o.terms j i).val : ℤ)
  let M (i) : ℤ := x.masks.2 i + ∑ j, (o.masks j).2 i
  let U' (i) : ℤ := (x.dither i).val + ∑ j, ((o.dithers j i).val : ℤ)
  refine ⟨fun i => 16 * (M i - D i + p.cell * N i + κ i - 261888) + U' i, (size_lt_iff (by norm_num)).2 fun i => ?_, fun i => ?_, ?_⟩
  · have m1 : |M i| ≤ 4 + 4 * n := (abs_add_le _ _).trans (add_le_add (size_le_iff_abs.1 hx.2 i)
      ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 4 fun j _ => size_le_iff_abs.1 (ho j).2 i).trans_eq (by simp [mul_comm]))))
    have u1 : 0 ≤ U' i ∧ U' i ≤ 15 + 15 * n := ⟨by positivity, add_le_add (by have := ZMod.val_lt (x.dither i); omega)
      ((sum_le_card_nsmul _ _ 15 fun j _ => by have := ZMod.val_lt (o.dithers j i); omega).trans_eq (by simp [mul_comm]))⟩
    obtain ⟨a1, a2, a3⟩ := cell_split ok.cell c1 i
    let S : ℤ := ∑ j, (cells j i : ℤ)
    have s0 : 0 ≤ S := sum_nonneg fun j _ => Int.natCast_nonneg _
    have s1 : S ≤ n * 2 ^ p.r := (sum_le_card_nsmul _ _ (2 ^ p.r) fun j _ => by
      exact_mod_cast (cell_split ok.cell (c2 j) i).1.le).trans_eq (by simp)
    have d1 : p.cell * S ≤ ∑ j, ((o.terms j i).val : ℤ) := by
      rw [mul_sum]; exact sum_le_sum fun j _ => by exact_mod_cast (cell_split ok.cell (c2 j) i).2.1
    have d2 : ∑ j, ((o.terms j i).val : ℤ) ≤ p.cell * S + n * p.cell := by
      rw [mul_sum, show (n : ℤ) * p.cell = ∑ _j : Fin n, (p.cell : ℤ) by simp, ← sum_add_distrib]
      exact sum_le_sum fun j _ => by exact_mod_cast (cell_split ok.cell (c2 j) i).2.2.le
    have near := abs_le.1 (hN i).2
    rw [show ∑ j, (cells j i : ℚ) = S by simp [S]] at near
    have g1 := (grid i).1
    have e := hκ i
    have m2 := abs_le.1 m1
    have k0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have k1 : (k : ℚ) ≤ n + 1 := by exact_mod_cast hk
    obtain ⟨r2, ⟨r, T⟩ | ⟨r, T⟩⟩ := sure
    · have cell : p.cell = 4092 := by norm_num [Profile.cell, r]
      have w : (2 : ℚ) ^ (p.r - p.r₂) ≤ 4 := (pow_le_pow_right₀ one_le_two (show _ ≤ 2 by omega)).trans (by norm_num)
      have T' : (n : ℚ) ≤ 22 := by exact_mod_cast (by omega : n ≤ 22)
      simp only [r, cell] at a1 a2 a3 s1 d1 d2 near g1 e w
      have lo : 2 * (own i + S) + 123 + n ≤ 2 * N i := by
        have : (2 * (own i + S) + 123 + n : ℚ) ≤ 2 * N i := by push_cast at near; linarith [near.1]
        exact_mod_cast this
      have hi : 2 * N i ≤ 2 * (own i + S) + 133 + n := by
        have : (2 * N i : ℚ) ≤ 2 * (own i + S) + 133 + n := by push_cast at near; linarith [near.2]
        exact_mod_cast this
      simp only [D, cell]; omega
    · have cell : p.cell = 8184 := by norm_num [Profile.cell, r]
      have w : (2 : ℚ) ^ (p.r - p.r₂) ≤ 2 := (pow_le_pow_right₀ one_le_two (show _ ≤ 1 by omega)).trans (by norm_num)
      have T' : (n : ℚ) ≤ 11 := by exact_mod_cast (by omega : n ≤ 11)
      simp only [r, cell] at a1 a2 a3 s1 d1 d2 near g1 e w
      have lo : 2 * (own i + S) + 63 + n ≤ 2 * N i := by
        have : (2 * (own i + S) + 62 + n : ℚ) < 2 * N i := by push_cast at near; linarith [near.1]
        have : 2 * (own i + S) + 62 + n < 2 * N i := by exact_mod_cast this
        omega
      have hi : 2 * N i ≤ 2 * (own i + S) + 67 + n := by
        have : (2 * N i : ℚ) ≤ 2 * (own i + S) + 67 + n := by push_cast at near; linarith [near.2]
        exact_mod_cast this
      simp only [D, cell]; omega
  · simp only [U', turn, Finset.sum_apply]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, zero_add]
  · have hy : modq y = ((8⁻¹ : Fq) • (x.items.1.xi - up x.items.1.u) - modq x.masks.1) + ((8⁻¹ : Fq) • up σ.birth.g - fun _ => (G : Fq)) -
        ∑ j, ((8⁻¹ : Fq) • up (o.bits j) + modq (o.masks j).1) := funext fun i => by
      obtain ⟨z, hz⟩ : 8 ∣ p.lift σ.birth.named x.items.1.xi x.items.1.coins i + (σ.birth.g i).val - ((x.items.1.u i).val + o.U i) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 ?_
        have := congrFun arc i
        simp only [Nonce.arc, rest, Finset.sum_apply] at this
        simp only [Others.U]; push_cast
        simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
        linear_combination -this
      have lift := (ok.range σ.birth.named x.items.1.xi x.items.1.coins i).1
      have hz' := congrArg (Int.cast (R := Fq)) hz
      simp only [y, modq, hz, Int.mul_ediv_cancel_left _ (show (8 : ℤ) ≠ 0 by norm_num), Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, up, sum_add_distrib, ← mul_sum, Others.m]
      simp only [Others.U] at hz'
      push_cast at hz' ⊢
      rw [lift] at hz'
      linear_combination (-(8⁻¹ : Fq)) * hz' - (z : Fq) * inv8
    have xi := (term_eq σ A x _).1 rfl
    rw [Draw.point, xi, hy, residue, image_neg_mask, app_sub, app_add, app_sub A (_ • _), app_sum]
    funext i
    have cm : ((p.cell : ℕ) : Fq) * 2 ^ p.r = -1 := by
      have := congrArg (Nat.cast (R := Fq)) (cell_mul ok.cell)
      push_cast at this; rw [this]; linear_combination q_zero
    have e := congrArg (Int.cast (R := Fq)) (hκ i)
    have R := congrFun entry i
    simp only [Others.R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, modq, up] at R
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, modq, up, Profile.moved, M, D, U']
    push_cast at e ⊢
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at R ⊢
    linear_combination 16 * R + (∑ j, (ZMod.cast (o.dithers j i) : Fq)) * inv16 - 16 * (p.cell : Fq) * e - 16 * (κ i : Fq) * cm

theorem honestSigns : HonestSigns := fun p n o H a s σ ρ x msg ok sure hs h => by
  have n22 : n ≤ 22 := by obtain ⟨-, h | h⟩ := sure <;> omega
  refine releaseSigns p H a s σ ρ x msg o.U o.m ok hs h.grid h.masks.1.1 (fun i => ⟨by unfold Others.U; positivity, ?_⟩) ?_
    (honestError p n o a.2 σ ρ x ok sure h)
  · refine (sum_le_card_nsmul _ _ 7 fun j _ => by have := ZMod.val_lt (o.bits j i); omega).trans ?_
    simp; omega
  · refine (size_sum_le _ _).trans ((sum_le_card_nsmul _ _ 4 fun j _ => (h.masks.2 j).1).trans ?_)
    simp; omega
end NunatakCores
