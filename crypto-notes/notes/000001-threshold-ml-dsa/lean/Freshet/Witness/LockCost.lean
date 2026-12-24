import Freshet.Proof.LockCost
/-! # A witness for LockCost: the quorum lock's rows at four parties, one corrupt

At `N = 4` and `f = 1` the secret is a polynomial `Φ(X, Y)` of degree at most 2 in `X` and at most 1 in `Y`, six
coefficients over `F = ZMod 7`, at the points `x_i = i + 1`. Party `i`'s key is `Φ(0, x_i)`, its vote the row
`Φ(x_i, Y)`, and its state the row and the column `Φ(X, x_i)`. Every value is a linear function of the coefficients,
given here by its vector of weights, so a set of values is the span of these vectors. This file checks the premises of
`LockCost` at `λ = 1`: three rows give each of their voters' keys, and one state with one further vote leaves the key of
any party outside that state undetermined, so the hiding premise is met with the vote of that very party among the
three cases. The field of seven elements and `λ = 1` are a small instance: the design's lock has `λ = 207` over a field
of `q^9` elements, with the same degrees, and the argument holds over any field with five distinct points. -/
open Finset
namespace Freshet.Bounds.Witness

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
abbrev F := ZMod 7
/-- The coefficients `φ_(l, τ)` of `X^l Y^τ`, and values as weight vectors on them. -/
abbrev V := Fin 3 × Fin 2 → F
/-- The point of party `i`. -/
def x (i : Fin 4) : F := (i : ℕ) + 1
/-- The key `Φ(0, x_i) = ∑_τ φ_(0, τ) x_i^τ`. -/
def keyV (i : Fin 4) : V := fun p => if p.1 = 0 then x i ^ (p.2 : ℕ) else 0
/-- Coefficient `τ` of the row `Φ(x_i, Y)`: `∑_l φ_(l, τ) x_i^l`. -/
def rowV (i : Fin 4) (τ : Fin 2) : V := fun p => if p.2 = τ then x i ^ (p.1 : ℕ) else 0
/-- Coefficient `l` of the column `Φ(X, x_i)`: `∑_τ φ_(l, τ) x_i^τ`. -/
def colV (i : Fin 4) (l : Fin 3) : V := fun p => if p.1 = l then x i ^ (p.2 : ℕ) else 0

def K (i : Fin 4) : Submodule F V := Submodule.span F {keyV i}
def W (i : Fin 4) : Submodule F V := Submodule.span F (Set.range (rowV i))
def S (i : Fin 4) : Submodule F V := Submodule.span F (Set.range (rowV i) ∪ Set.range (colV i))

end Freshet.Bounds.Witness

namespace Freshet.Bounds.Witness
open Finset

/-- The Lagrange weights at 0 for the three parties other than `m` (row `m`; the weight of `m` itself is 0). -/
def lag0 : Fin 4 → Fin 4 → F := ![![0, 6, 6, 3], ![2, 0, 5, 1], ![5, 5, 0, 5], ![3, 4, 1, 0]]

/-- Three rows give each of their voters' keys: the key of `i ≠ m` is a combination of the rows of the parties other
than `m`. -/
theorem key_of_rows : ∀ m i : Fin 4, i ≠ m →
    keyV i = ∑ τ : Fin 2, ∑ a : Fin 4, (x i ^ (τ : ℕ) * lag0 m a) • rowV a τ := by decide

/-- The direction that moves the key of a party outside the state `b` and the vote `a` and leaves both fixed: the
coefficients of `(X - x_a)(X - x_b)(Y - x_b)`, with a missing factor read as 1. -/
def dir (ob oa : Option (Fin 4)) : V := fun p =>
  let xc : Fin 3 → F := match ob, oa with
    | some b, some a => ![x a * x b, -(x a + x b), 1]
    | none, some a => ![-x a, 1, 0]
    | some b, none => ![-x b, 1, 0]
    | none, none => ![1, 0, 0]
  let yc : Fin 2 → F := match ob with
    | some b => ![-x b, 1]
    | none => ![1, 0]
  xc p.1 * yc p.2
/-- The pairing of a value's weights with a direction of the secret. -/
def dot (u d : V) : F := ∑ p, u p * d p

theorem dir_row_b : ∀ (b : Fin 4) (oa : Option (Fin 4)) (τ : Fin 2), dot (rowV b τ) (dir (some b) oa) = 0 := by decide
theorem dir_col_b : ∀ (b : Fin 4) (oa : Option (Fin 4)) (l : Fin 3), dot (colV b l) (dir (some b) oa) = 0 := by decide
theorem dir_row_a : ∀ (ob : Option (Fin 4)) (a : Fin 4) (τ : Fin 2), dot (rowV a τ) (dir ob (some a)) = 0 := by decide
theorem dir_key : ∀ (ob oa : Option (Fin 4)) (j : Fin 4), ob ≠ some j → dot (keyV j) (dir ob oa) ≠ 0 := by decide

theorem key_le_col : ∀ i : Fin 4, keyV i = colV i 0 := by decide
theorem lag0_diag : ∀ m : Fin 4, lag0 m m = 0 := by decide

end Freshet.Bounds.Witness

namespace Freshet.Bounds.Witness
open Finset

/-- The pairing with a direction, as a linear map. -/
def pairing (d : V) : V →ₗ[F] F where
  toFun u := dot u d
  map_add' u v := by simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem span_le_ker {s : Set V} {d : V} (h : ∀ u ∈ s, dot u d = 0) : Submodule.span F s ≤ LinearMap.ker (pairing d) :=
  Submodule.span_le.mpr fun u hu => LinearMap.mem_ker.mpr (h u hu)

/-- **The opening premise**: three votes give their voters' keys. -/
theorem opens : ∀ A : Finset (Fin 4), A.card = 2 * 1 + 1 → ∀ i ∈ A, K i ≤ ⊥ ⊔ ⨆ j ∈ A, W j := by
  intro A hA i hi
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := A) (t := univ) (by simp [hA])
  have hAm : A = univ.erase m := Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_erase.mpr ⟨fun e => hm (e ▸ ha),
    mem_univ a⟩) (by simp [hA])
  have him : i ≠ m := fun e => hm (e ▸ hi)
  rw [bot_sup_eq, K, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, key_of_rows m i him]
  refine Submodule.sum_mem _ fun τ _ => Submodule.sum_mem _ fun a _ => ?_
  by_cases ha : a = m
  · subst ha; rw [lag0_diag, mul_zero, zero_smul]; exact Submodule.zero_mem _
  · have haA : a ∈ A := by rw [hAm]; exact Finset.mem_erase.mpr ⟨ha, mem_univ a⟩
    have hmem : rowV a τ ∈ W a := Submodule.subset_span ⟨τ, rfl⟩
    exact Submodule.smul_mem _ _ ((le_iSup₂_of_le a haA le_rfl : W a ≤ ⨆ j ∈ A, W j) hmem)

/-- **The hiding premise**: one state and one further vote leave the key of any party outside that state with at
least one free dimension. -/
theorem hides : ∀ (B A : Finset (Fin 4)) (j : Fin 4), B.card ≤ 1 → A.card ≤ 1 → j ∉ B →
    1 ≤ gain (K j) (⊥ ⊔ (⨆ b ∈ B, S b) ⊔ ⨆ a ∈ A, W a) := by
  intro B A j hB hA hj
  -- the state's party and the vote's party, if any
  obtain ⟨ob, hob⟩ : ∃ ob : Option (Fin 4), ∀ b, b ∈ B ↔ ob = some b := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hB with ⟨b, hb⟩
    by_cases hbB : b ∈ B
    · exact ⟨some b, fun c => ⟨fun hc => by rw [Finset.mem_singleton.mp (hb hc)],
        fun hc => by cases hc; exact hbB⟩⟩
    · exact ⟨none, fun c => ⟨fun hc => absurd (Finset.mem_singleton.mp (hb hc) ▸ hc) hbB, fun hc => by cases hc⟩⟩
  obtain ⟨oa, hoa⟩ : ∃ oa : Option (Fin 4), ∀ a, a ∈ A ↔ oa = some a := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hA with ⟨a, ha⟩
    by_cases haA : a ∈ A
    · exact ⟨some a, fun c => ⟨fun hc => by rw [Finset.mem_singleton.mp (ha hc)],
        fun hc => by cases hc; exact haA⟩⟩
    · exact ⟨none, fun c => ⟨fun hc => absurd (Finset.mem_singleton.mp (ha hc) ▸ hc) haA, fun hc => by cases hc⟩⟩
  set d := dir ob oa
  set X := (⊥ : Submodule F V) ⊔ (⨆ b ∈ B, S b) ⊔ ⨆ a ∈ A, W a
  have hX : X ≤ LinearMap.ker (pairing d) := by
    refine sup_le (sup_le bot_le (iSup₂_le fun b hb => ?_)) (iSup₂_le fun a ha => ?_)
    · have hb' := (hob b).mp hb
      refine span_le_ker fun u hu => ?_
      rcases hu with ⟨τ, rfl⟩ | ⟨l, rfl⟩
      · simp only [d, hb']; exact dir_row_b b oa τ
      · simp only [d, hb']; exact dir_col_b b oa l
    · have ha' := (hoa a).mp ha
      refine span_le_ker fun u hu => ?_
      obtain ⟨τ, rfl⟩ := hu
      simp only [d, ha']; exact dir_row_a ob a τ
  have hkey : keyV j ∉ X := fun hin => by
    have := LinearMap.mem_ker.mp (hX hin)
    exact dir_key ob oa j (fun e => hj ((hob j).mpr e)) this
  have hlt : X < K j ⊔ X := lt_of_le_of_ne le_sup_right (fun e => hkey (by
    rw [e]; exact le_sup_left (a := K j) (Submodule.subset_span rfl)))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  unfold gain; omega

/-- **LockCost at four parties.** A vote adds two dimensions beside two other votes, as the theorem says, and no more:
the bound is tight here. -/
theorem lockCost_at_four (i : Fin 4) (Sv : Finset (Fin 4)) (hi : i ∉ Sv) (hSv : Sv.card = 2) :
    2 ≤ gain (W i) (⊥ ⊔ ⨆ j ∈ Sv, W j) ∧ gain (W i) (⊥ ⊔ ⨆ j ∈ Sv, W j) ≤ 2 := by
  have hKS : ∀ i, K i ≤ S i := by
    intro i
    show Submodule.span F {keyV i} ≤ S i
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, key_le_col]
    exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  have hWS : ∀ i, W i ≤ S i := fun i => Submodule.span_mono Set.subset_union_left
  constructor
  · have := (lockCost_core F V 1 1 ⊥ K W S hKS hWS opens hides i Sv hi (by simpa using hSv)).1
    simpa using this
  · unfold gain
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (W i) (⊥ ⊔ ⨆ j ∈ Sv, W j)
    have h2 : Module.finrank F ↥(W i) ≤ 2 := by
      exact (finrank_range_le_card (R := F) (b := rowV i)).trans (by simp)
    omega

end Freshet.Bounds.Witness
