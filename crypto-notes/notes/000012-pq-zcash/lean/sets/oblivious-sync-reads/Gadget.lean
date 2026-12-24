import KeyEquation
/-! The binary gadget meets the hypotheses that the key equation and the ladder place on a public key. -/
namespace KeyEquation
open Matrix TagTreeLabels Finset

/-- bit decomposition of the canonical representatives: row (x,i) holds bit i of the entry in row x -/
def gdec (Q L : ℕ) {K c : Type} (C : Matrix K c (ZMod Q)) : Matrix (K × Fin L) c ℤ :=
  fun y j => (((C y.1 j).val / 2 ^ (y.2 : ℕ) % 2 : ℕ) : ℤ)

/-- the gadget matrix G = Id ⊗ (1,2,…,2^(L-1)) -/
def gG (Q L : ℕ) (K : Type) [DecidableEq K] : Matrix K (K × Fin L) (ZMod Q) :=
  fun x y => if x = y.1 then 2 ^ (y.2 : ℕ) else 0

/-- V β has column c equal to vec G⁻¹(W (β,c)) -/
def gV (Q L : ℕ) {K m : Type} (W : Bool × m × (K × Fin L) → Matrix K m (ZMod Q)) (β : Bool) :
    Matrix (m × (K × Fin L)) (m × (K × Fin L)) ℤ :=
  fun y c => gdec Q L (W (β, c)) y.2 y.1

/-- embedding of n as the block μ0 of m × n, and its padding back -/
def gE {m n : Type} [DecidableEq m] [DecidableEq n] (μ0 : m) : Matrix (m × n) n ℤ :=
  fun y p => if y = (μ0, p) then 1 else 0
def gEt {m n : Type} [DecidableEq m] [DecidableEq n] (μ0 : m) : Matrix n (m × n) ℤ :=
  fun p y => if y = (μ0, p) then 1 else 0

/-- the first L binary digits of v sum to v mod 2^L -/
theorem bitsum (v : ℕ) : ∀ L : ℕ, ∑ i : Fin L, 2 ^ (i : ℕ) * (v / 2 ^ (i : ℕ) % 2) = v % 2 ^ L
  | 0 => by rw [Fin.sum_univ_zero, pow_zero, Nat.mod_one]
  | L + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      rw [bitsum v L, pow_succ]
      exact Nat.mod_mul.symm

section gadget
variable {Q L : ℕ} {K c : Type} [Fintype K] [DecidableEq K]

/-- every digit is 0 or 1 -/
theorem gdec_abs (C : Matrix K c (ZMod Q)) (y : K × Fin L) (j : c) : |gdec Q L C y j| ≤ 1 := by
  show |(((C y.1 j).val / 2 ^ (y.2 : ℕ) % 2 : ℕ) : ℤ)| ≤ 1
  generalize (C y.1 j).val / 2 ^ (y.2 : ℕ) = a
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- columns of G⁻¹(C) have l1 norm at most the number of digits -/
theorem gdec_col (C : Matrix K c (ZMod Q)) : Col (gdec Q L C) (Fintype.card (K × Fin L)) := fun j =>
  (sum_le_sum fun y _ => gdec_abs C y j).trans (by simp)

/-- G G⁻¹(C) = C when Q ≤ 2^L -/
theorem gG_mul (hQ : 2 ≤ Q) (hQL : Q ≤ 2 ^ L) (C : Matrix K c (ZMod Q)) :
    gG Q L K * up (gdec Q L C) = C := by
  haveI : NeZero Q := ⟨by omega⟩
  ext x j
  rw [mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun b _ hb => by simp [gG, Ne.symm hb]) (by simp)]
  have hv : (C x j).val < 2 ^ L := lt_of_lt_of_le (ZMod.val_lt _) hQL
  have hs := bitsum (C x j).val L
  rw [Nat.mod_eq_of_lt hv] at hs
  calc ∑ i : Fin L, gG Q L K x (x, i) * up (gdec Q L C) (x, i) j
      = ((∑ i : Fin L, 2 ^ (i : ℕ) * ((C x j).val / 2 ^ (i : ℕ) % 2) : ℕ) : ZMod Q) := by
        simp only [gG, eq_self_iff_true, if_true, up, Matrix.map_apply, gdec, Nat.cast_sum,
              Nat.cast_mul, Nat.cast_pow, Int.cast_natCast, Nat.cast_ofNat]
    _ = C x j := by rw [hs, ZMod.natCast_zmod_val]

/-- the field hV of the structure -/
theorem gV_spec {m : Type} (hQ : 2 ≤ Q) (hQL : Q ≤ 2 ^ L)
    (W : Bool × m × (K × Fin L) → Matrix K m (ZMod Q)) (β : Bool) (c : m × (K × Fin L)) (x : K)
    (μ : m) : ∑ p, gG Q L K x p * ((gV Q L W β (μ, p) c : ℤ) : ZMod Q) = W (β, c) x μ := by
  have h := congrFun (congrFun (gG_mul hQ hQL (W (β, c))) x) μ
  rw [mul_apply] at h
  exact h

/-- columns of V β have l1 norm at most v -/
theorem gV_col {m : Type} [Fintype m] (W : Bool × m × (K × Fin L) → Matrix K m (ZMod Q))
    (β : Bool) : Col (gV Q L W β) (Fintype.card (m × (K × Fin L))) := fun c =>
  (sum_le_sum fun y _ => gdec_abs (W (β, c)) y.2 y.1).trans (by simp)

/-- θ = 2vϱ is at least 2, at least v, and at least the number of digits -/
theorem gθ_bounds {L : ℕ} {K m : Type} [Fintype K] [Fintype m] [Nonempty K] (hL : 0 < L)
    (μ0 : m) {ρ : ℤ} (hρ : 1 ≤ ρ) :
    2 ≤ (Fintype.card (Bool × m × (K × Fin L)) : ℤ) * ρ ∧
    (Fintype.card (m × (K × Fin L)) : ℤ) ≤ (Fintype.card (Bool × m × (K × Fin L)) : ℤ) * ρ ∧
    (Fintype.card (K × Fin L) : ℤ) ≤ (Fintype.card (Bool × m × (K × Fin L)) : ℤ) * ρ := by
  haveI : Nonempty m := ⟨μ0⟩
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hY : 0 < Fintype.card (K × Fin L) := Fintype.card_pos
  have hm : 0 < Fintype.card m := Fintype.card_pos
  rw [Fintype.card_prod Bool, Fintype.card_bool, Fintype.card_prod m]
  push_cast
  have hY' : (1:ℤ) ≤ (Fintype.card (K × Fin L) : ℤ) := by omega
  have hm' : (1:ℤ) ≤ (Fintype.card m : ℤ) := by omega
  generalize (Fintype.card m : ℤ) = M at hm' ⊢
  generalize (Fintype.card (K × Fin L) : ℤ) = Y at hY' ⊢
  have h1 : 1 ≤ M * Y := by nlinarith
  have h2 : Y ≤ M * Y := by nlinarith
  have h3 : M * Y ≤ M * Y * ρ := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
end gadget

section emb
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- the padding undoes the embedding -/
theorem gE_spec (μ0 : m) :
    (gEt μ0 : Matrix n (m × n) ℤ) * (gE μ0 : Matrix (m × n) n ℤ) = (1 : Matrix n n ℤ) := by
  ext p q
  rw [mul_apply, Finset.sum_eq_single (μ0, p) (fun y _ hy => by simp [gEt, hy]) (by simp)]
  simp [gE, gEt, one_apply]
theorem gE_col (μ0 : m) : Col (gE (n := n) μ0) 1 := fun p => by simp [gE, apply_ite abs]
theorem gEt_col (μ0 : m) : Col (gEt (n := n) μ0) 1 := fun y => by
  obtain ⟨μ, p0⟩ := y
  by_cases hμ : μ = μ0
  · subst hμ; simp [gEt, apply_ite abs]
  · simp [gEt, hμ]
end emb

/-- the public key with the binary gadget G = Id ⊗ (1,…,2^(L-1)) over Z_Q, Q ≤ 2^L, for any W and
any R with entries bounded by ρ ≥ 1, and κ = θ = 2vρ; columns K × Fin L, E embeds them at block μ0 -/
def gadgetPK (Q L : ℕ) (hQ : 2 ≤ Q) (hQL : Q ≤ 2 ^ L) (hL : 0 < L) {K m : Type} [Fintype K]
    [DecidableEq K] [Nonempty K] [Fintype m] [DecidableEq m] (μ0 : m)
    (W : Bool × m × (K × Fin L) → Matrix K m (ZMod Q))
    (Rm : Bool × m × (K × Fin L) → Matrix m (K × Fin L) ℤ) (ρ : ℤ) (hρ : 1 ≤ ρ)
    (hRm : ∀ j μ p, |Rm j μ p| ≤ ρ) :
    PK (ZMod Q) K (K × Fin L) m where
  G := gG Q L K
  W := W
  Rm := Rm
  V := gV Q L W
  hV := fun β c x μ => gV_spec hQ hQL W β c x μ
  κ := (Fintype.card (Bool × m × (K × Fin L)) : ℤ) * ρ
  ρ := ρ
  hR := hRm
  hρ := hρ
  hκ := le_rfl
  h2 := (gθ_bounds hL μ0 hρ).1
  hVc := fun β => col_mono (gV_col W β) (gθ_bounds hL μ0 hρ).2.1
  E := gE μ0
  Et := gEt μ0
  hE := gE_spec μ0
  cE := gE_col μ0
  cEt := gEt_col μ0
  gi := gdec Q L
  hgi := fun C => gG_mul hQ hQL C
  cgi := fun C => col_mono (gdec_col C) (gθ_bounds hL μ0 hρ).2.2

end KeyEquation
#print axioms KeyEquation.gadgetPK
#print axioms KeyEquation.bitsum
#print axioms KeyEquation.gG_mul
#print axioms KeyEquation.gV_spec
#print axioms KeyEquation.gE_spec
#print axioms KeyEquation.gθ_bounds
