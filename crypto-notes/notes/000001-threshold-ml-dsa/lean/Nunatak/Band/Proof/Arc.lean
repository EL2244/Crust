import Nunatak.Band.Statement.Attempt
/-! # Cells and arcs: an accepted test puts each opened sum in the windows of the stock loop

A value of `[0, q)` lies in the cell that its top bits name. The cells of the two sent parts confine the sum of the three
parts to their arc, and an arc that is inside does not wrap, so the sum lies in the arc itself. On an accepted test each
coefficient has an arc that is inside: the fine arc on the band and the coarse arc off it. So `ψ` and `ψ'` lie in the
windows of FIPS 204's loop, and at most 55 coefficients of `ψ'` lie where a hint could fall. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- A value lies in the cell of width `2^w` that its top bits name. -/
theorem cell_mem (w : ℕ) (v : Fq) : (cellAt w (v.val / 2 ^ w)).1 ≤ v.val ∧
    (v.val : ℤ) ≤ (cellAt w (v.val / 2 ^ w)).1 + (cellAt w (v.val / 2 ^ w)).2 - 1 := by
  have hv : v.val < q := ZMod.val_lt v
  have hd := Nat.div_add_mod v.val (2 ^ w)
  have hm := Nat.mod_lt v.val (show 0 < 2 ^ w by positivity)
  unfold cellAt
  dsimp only
  have hd' : (2 : ℤ) ^ w * ((v.val / 2 ^ w : ℕ) : ℤ) + ((v.val % 2 ^ w : ℕ) : ℤ) = v.val := by exact_mod_cast hd
  have hm' : ((v.val % 2 ^ w : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast hm
  have hv' : (v.val : ℤ) < q := by exact_mod_cast hv
  have hb : (0 : ℤ) ≤ ((v.val % 2 ^ w : ℕ) : ℤ) := Int.natCast_nonneg _
  generalize (2 : ℤ) ^ w * ((v.val / 2 ^ w : ℕ) : ℤ) = M at *
  generalize ((v.val % 2 ^ w : ℕ) : ℤ) = b at *
  generalize (2 : ℤ) ^ w = P at *
  constructor <;> omega

/-- The sum of a base and two values in their cells lies in the arc, when the arc does not wrap. -/
theorem arc_mem (base vA vB : Fq) (cA cB : ℤ × ℤ) (hA0 : cA.1 ≤ vA.val) (hA1 : (vA.val : ℤ) ≤ cA.1 + cA.2 - 1)
    (hB0 : cB.1 ≤ vB.val) (hB1 : (vB.val : ℤ) ≤ cB.1 + cB.2 - 1) (hq : (arc base cA cB).2 < q) :
    (arc base cA cB).1 ≤ (base + vA + vB).val ∧ ((base + vA + vB).val : ℤ) ≤ (arc base cA cB).2 := by
  unfold arc at *
  dsimp only at *
  have hlo : ((base + (cA.1 : Fq) + (cB.1 : Fq)).val : ℤ) < q := by exact_mod_cast ZMod.val_lt _
  have e : base + vA + vB = ((((base + (cA.1 : Fq) + (cB.1 : Fq)).val : ℤ) + ((vA.val : ℤ) - cA.1) +
      ((vB.val : ℤ) - cB.1) : ℤ) : Fq) := by
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The top bits as a number. -/
theorem topZ_val (x : ModPair) (i : Fin (5 * 256)) : ((topOf x).1 i).val = (x.1 i).val / 2 ^ 18 := by
  have := ZMod.val_lt (x.1 i)
  simp only [topOf, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [q] at this; omega)
theorem topR_val (x : ModPair) (k : Fin (6 * 256)) : ((topOf x).2 k).val = (x.2 k).val / 2 ^ 17 := by
  have := ZMod.val_lt (x.2 k)
  simp only [topOf, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [q] at this; omega)
/-- On the band, the top and the fine bits together name the cell of width 64. -/
theorem fineZ_val (π : Places) (x : ModPair) {i : Fin (5 * 256)} (h : i ∈ π.1) :
    4096 * ((topOf x).1 i).val + (((fineOf π x).1 i).getD 0).val = (x.1 i).val / 2 ^ 6 := by
  rw [topZ_val]
  simp only [fineOf, if_pos h, Option.getD_some, Fin.val_ofNat]
  omega
theorem fineR_val (π : Places) (x : ModPair) {k : Fin (6 * 256)} (h : k ∈ π.2) :
    2048 * ((topOf x).2 k).val + (((fineOf π x).2 k).getD 0).val = (x.2 k).val / 2 ^ 6 := by
  rw [topR_val]
  simp only [fineOf, if_pos h, Option.getD_some, Fin.val_ofNat]
  omega

section Accepted
variable (p : Shared) (v : Signer → ModPair)

/-- The cells of `v`. -/
abbrev topsOf : Signer → Top := fun j => topOf (v j)
/-- The band of the cells of `v`. -/
abbrev bandAt : Places := bandOf p (topsOf v)
/-- The fine cells of `v` on its band. -/
abbrev finesOf : Signer → Fine := fun j => fineOf (bandAt p v) (v j)
/-- The arc of coefficient `k` of `ψ'` that the test reads: fine on the band, coarse off it. -/
def arcR (k : Fin (6 * 256)) : ℤ × ℤ :=
  if k ∈ (bandAt p v).2 then fineR p (topsOf v) (finesOf p v) k else coarseR p (topsOf v) k

theorem coarseZ_mem (i : Fin (5 * 256)) (hq : (coarseZ p (topsOf v) i).2 < q) :
    (coarseZ p (topsOf v) i).1 ≤ (p.base.1 i + (v 0).1 i + (v 1).1 i).val ∧
      ((p.base.1 i + (v 0).1 i + (v 1).1 i).val : ℤ) ≤ (coarseZ p (topsOf v) i).2 := by
  unfold coarseZ at *
  simp only [topsOf, topZ_val] at *
  exact arc_mem _ _ _ _ _ (cell_mem 18 _).1 (cell_mem 18 _).2 (cell_mem 18 _).1 (cell_mem 18 _).2 hq

theorem fineZ_mem {i : Fin (5 * 256)} (hi : i ∈ (bandAt p v).1) (hq : (fineZ p (topsOf v) (finesOf p v) i).2 < q) :
    (fineZ p (topsOf v) (finesOf p v) i).1 ≤ (p.base.1 i + (v 0).1 i + (v 1).1 i).val ∧
      ((p.base.1 i + (v 0).1 i + (v 1).1 i).val : ℤ) ≤ (fineZ p (topsOf v) (finesOf p v) i).2 := by
  unfold fineZ at *
  simp only [topsOf, finesOf, fineZ_val _ _ hi] at *
  exact arc_mem _ _ _ _ _ (cell_mem 6 _).1 (cell_mem 6 _).2 (cell_mem 6 _).1 (cell_mem 6 _).2 hq

theorem coarseR_mem (k : Fin (6 * 256)) (hq : (coarseR p (topsOf v) k).2 < q) :
    (coarseR p (topsOf v) k).1 ≤ (p.base.2 k + (v 0).2 k + (v 1).2 k).val ∧
      ((p.base.2 k + (v 0).2 k + (v 1).2 k).val : ℤ) ≤ (coarseR p (topsOf v) k).2 := by
  unfold coarseR at *
  simp only [topsOf, topR_val] at *
  exact arc_mem _ _ _ _ _ (cell_mem 17 _).1 (cell_mem 17 _).2 (cell_mem 17 _).1 (cell_mem 17 _).2 hq

theorem fineR_mem {k : Fin (6 * 256)} (hk : k ∈ (bandAt p v).2) (hq : (fineR p (topsOf v) (finesOf p v) k).2 < q) :
    (fineR p (topsOf v) (finesOf p v) k).1 ≤ (p.base.2 k + (v 0).2 k + (v 1).2 k).val ∧
      ((p.base.2 k + (v 0).2 k + (v 1).2 k).val : ℤ) ≤ (fineR p (topsOf v) (finesOf p v) k).2 := by
  unfold fineR at *
  simp only [topsOf, finesOf, fineR_val _ _ hk] at *
  exact arc_mem _ _ _ _ _ (cell_mem 6 _).1 (cell_mem 6 _).2 (cell_mem 6 _).1 (cell_mem 6 _).2 hq

variable {p v}
/-- **On an accepted test, `ψ` lies in the window of the stock loop.** -/
theorem accepts_z (h : Accepts p (topsOf v) (finesOf p v)) (i : Fin (5 * 256)) :
    1632 ≤ (p.base.1 i + (v 0).1 i + (v 1).1 i).val ∧ (p.base.1 i + (v 0).1 i + (v 1).1 i).val < q - 1632 := by
  by_cases hi : i ∈ (bandAt p v).1
  · have hin := h.2.1 i hi
    obtain ⟨l, u⟩ := fineZ_mem p v hi (by unfold InsideZ at hin; omega)
    unfold InsideZ at hin
    constructor <;> omega
  · have hin : InsideZ (coarseZ p (topsOf v) i) := by
      by_contra no
      exact hi (by simp only [bandAt, bandOf, mem_filter, mem_univ, true_and]; exact no)
    obtain ⟨l, u⟩ := coarseZ_mem p v i (by unfold InsideZ at hin; omega)
    unfold InsideZ at hin
    constructor <;> omega

/-- **On an accepted test, each coefficient of `ψ'` lies in the arc that the test reads, and that arc is inside.** -/
theorem accepts_r (h : Accepts p (topsOf v) (finesOf p v)) (k : Fin (6 * 256)) :
    InsideR (arcR p v k) ∧ (arcR p v k).1 ≤ (p.base.2 k + (v 0).2 k + (v 1).2 k).val ∧
      ((p.base.2 k + (v 0).2 k + (v 1).2 k).val : ℤ) ≤ (arcR p v k).2 := by
  unfold arcR
  split_ifs with hk
  · have hin := h.2.2.1 k hk
    refine ⟨hin, fineR_mem p v hk (by unfold InsideR at hin; omega)⟩
  · have hin : InsideR (coarseR p (topsOf v) k) := by
      by_contra no
      exact hk (by simp only [bandAt, bandOf, mem_filter, mem_univ, true_and]; exact Or.inl no)
    exact ⟨hin, coarseR_mem p v k (by unfold InsideR at hin; omega)⟩

/-- **On an accepted test, at most 55 coefficients could take a hint.** For any values `ρ` between the bounds `r⁻` and `r⁺`
of their arcs, at most 55 of `ρ + δ` lie above `γ₂` or at or below the bottom. -/
theorem accepts_hints (h : Accepts p (topsOf v) (finesOf p v)) (ρ : Vec 6 ℤ)
    (hρ : ∀ k, rLow p k (arcR p v k) ≤ ρ k ∧ ρ k ≤ rHigh p k (arcR p v k)) :
    #{k | 261888 < ρ k + p.delta k ∨ ρ k + p.delta k ≤ bottom p k} ≤ 55 := by
  refine le_trans (card_le_card fun k hk => ?_) h.2.2.2
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  have e : (if k ∈ (bandOf p (topsOf v)).2 then fineR p (topsOf v) (finesOf p v) k else coarseR p (topsOf v) k) =
      arcR p v k := rfl
  rw [e]
  unfold MayHint
  have := hρ k
  omega
end Accepted

/-- The three parts that `complete` gives sum to the given sum. -/
theorem sum_complete (J : Piece) (known : Piece → ModPair) (sum : ModPair) : ∑ K, complete J known sum K = sum := by
  unfold complete
  rw [Finset.sum_update_of_mem (mem_univ J), ← Finset.erase_eq, sub_add_cancel]

/-- What `shownOf` tests: the cells of `v_j = r_j + ζ_j` against the base `r_C - ζ_A - ζ_B`. -/
def sharedOf (t : Vec 6 Fq) (c : Fin 256 → ℤ) (r : Piece → ModPair) (ζ : Offsets) (w1 : Vec 6 (ZMod 16))
    (uC : Vec 6 ℤ) : Shared := ⟨w1, scale c (low t), r 2 - ζ 0 - ζ 1, uC⟩
/-- The values that the signers cut into cells. -/
def sentOf (r : Piece → ModPair) (ζ : Offsets) : Signer → ModPair := fun i => r (pieceOf i) + ζ i

theorem shownOf_eq (t : Vec 6 Fq) (c : Fin 256 → ℤ) (J : Piece) (r : Piece → ModPair) (ζ : Offsets)
    (w1 : Vec 6 (ZMod 16)) (uC : Vec 6 ℤ) : shownOf t c J r ζ w1 uC =
      (⟨w1, ζ, (sender J).map (topsOf (sentOf r ζ)), bandAt (sharedOf t c r ζ w1 uC) (sentOf r ζ),
        if members (bandAt (sharedOf t c r ζ w1 uC) (sentOf r ζ)) ≤ 190 then
          (sender J).map (finesOf (sharedOf t c r ζ w1 uC) (sentOf r ζ)) else none,
        decide (Accepts (sharedOf t c r ζ w1 uC) (topsOf (sentOf r ζ)) (finesOf (sharedOf t c r ζ w1 uC) (sentOf r ζ)))⟩,
      if Accepts (sharedOf t c r ζ w1 uC) (topsOf (sentOf r ζ)) (finesOf (sharedOf t c r ζ w1 uC) (sentOf r ζ)) then
        some (∑ K, r K).1 else none) := rfl

/-- The base and the two sent values sum to the three parts. -/
theorem base_add_sent (t : Vec 6 Fq) (c : Fin 256 → ℤ) (r : Piece → ModPair) (ζ : Offsets) (w1 : Vec 6 (ZMod 16))
    (uC : Vec 6 ℤ) : (sharedOf t c r ζ w1 uC).base + sentOf r ζ 0 + sentOf r ζ 1 = ∑ K, r K := by
  simp only [sharedOf, sentOf, Fin.sum_univ_three]
  show r 2 - ζ 0 - ζ 1 + (r 0 + ζ 0) + (r 1 + ζ 1) = r 0 + r 1 + r 2
  abel

/-- The parts of a view sum to its `(ψ, ψ')`. -/
theorem sum_parts (n : Named) (A : Mat) (c : Fin 256 → ℤ) (v : View) : ∑ K, n.parts A c v K = (v.2.2, v.2.1) :=
  sum_complete _ _ _

/-- An accepted test puts `ψ` and `ψ'` of the view in their windows. -/
theorem windows_of_accepts {t : Vec 6 Fq} {c : Fin 256 → ℤ} {J : Piece} {r : Piece → ModPair} {ζ : Offsets}
    {w1 : Vec 6 (ZMod 16)} {uC : Vec 6 ℤ} (h : (shownOf t c J r ζ w1 uC).2 ≠ none) :
    (∀ i, 1632 ≤ ((∑ K, r K).1 i).val ∧ ((∑ K, r K).1 i).val < q - 1632) ∧
      ∀ k, 3264 ≤ ((∑ K, r K).2 k).val ∧ ((∑ K, r K).2 k).val < q - 3264 := by
  rw [shownOf_eq] at h
  dsimp only at h
  split_ifs at h with ok
  · have hs := base_add_sent t c r ζ w1 uC
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have e : ((∑ K, r K).1 i) = (sharedOf t c r ζ w1 uC).base.1 i + (sentOf r ζ 0).1 i + (sentOf r ζ 1).1 i := by
        rw [← hs]; rfl
      rw [e]
      exact accepts_z ok i
    · have e : ((∑ K, r K).2 k) = (sharedOf t c r ζ w1 uC).base.2 k + (sentOf r ζ 0).2 k + (sentOf r ζ 1).2 k := by
        rw [← hs]; rfl
      rw [e]
      obtain ⟨hin, l, u⟩ := accepts_r ok k
      unfold InsideR at hin
      constructor <;> omega
  · exact absurd rfl h

end Nunatak.Band
