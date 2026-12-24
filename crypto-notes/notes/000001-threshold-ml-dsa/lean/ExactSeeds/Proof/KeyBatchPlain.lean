import ExactSeeds.Proof.KeyBatchCubes
import ExactSeeds.Proof.LinesDigit
import Common.Tools.Norm
/-! # What key generation computes, as functions of the residues alone -/
noncomputable section
namespace ExactSeeds.Proof.KeyBatch
open Classical Finset ExactSeeds.Lines ExactSeeds.KeyBatch
open Common hiding shown
open scoped BigOperators
variable {c g : ℕ}

/-- The two digits of coefficient `i`. -/
def pair (cube : Fin c → Fq) (τ : Fin c → Fin 3) (i : ℕ) : Fin 3 × Fin 3 :=
  ((marked (cube · ≠ 0) τ).getD (2 * i) 0, (marked (cube · ≠ 0) τ).getD (2 * i + 1) 0)
/-- The key that the digits `τ` give. -/
def keyAt (o : Early c g) (τ : Fin c → Fin 3) : Pair := o.lay fun i => coefficient (pair o.cube τ i)
/-- Coefficient `i` as an integer. -/
def value (a : Fin c → Fq) (i : ℕ) : ℤ := coefficient (pair (a · ^ 3) (fun l => code (a l)) i)
def earlyBy (ξ : Residues c g) : Early c g := ⟨(ξ.drawn · ^ 3), fun j => packed (value ξ.drawn ·) j - ξ.wide j,
  fun i => shown 0 (((value ξ.drawn i : Fp) + 4 - ξ.small i).val + 3)⟩
def keyBy (ξ : Residues c g) : Option Pair := (earlyBy ξ).gives (keyAt (earlyBy ξ) fun l => code (ξ.drawn l))
def rhoOf (b : Fin 32 → Fin 8 → Bit) : Rho := fun i => .ofNat _ (number (b i))

theorem coef_eq {R : Type} [Ring R] (cube : Fin c → Fq) (τ : Fin c → Fin 3) (i : ℕ) :
    coef cube (fun l => ((τ l).val : R)) i = (coefficient (pair cube τ i) : R) := by
  have e (k : ℕ) := getD_marked (cube · ≠ 0) τ (fun x => (x.val : R)) Nat.cast_zero k
  simp only [coef, keptList_eq, id, e, coefficient, pair]
  push_cast
  rfl
theorem coef_congr {R : Type} [Ring R] (cube : Fin c → Fq) {τ τ' : Fin c → R} (h : ∀ l, cube l ≠ 0 → τ l = τ' l) :
    coef cube τ = coef cube τ' := funext fun i => by
  simp only [coef, keptList_eq, id, marked_congr (cube · ≠ 0) h]
theorem pair_congr (cube : Fin c → Fq) {τ τ' : Fin c → Fin 3} (h : ∀ l, cube l ≠ 0 → τ l = τ' l) :
    pair cube τ = pair cube τ' := funext fun i => by simp only [pair, marked_congr (cube · ≠ 0) h]
theorem lay_eq {R : Type} [Zero R] (o : Early c g) (v : Fin (g * 5) → R) : o.lay v =
    (fun i : Fin _ => (marked (o.top · ≠ none) v).getD i 0, fun i : Fin _ => (marked (o.top · ≠ none) v).getD (1280 + i) 0) := by
  simp only [Early.lay, keptList_eq, id]
/-- Residues of integers at the kept places give the residues of the key. -/
theorem lay_cast {R : Type} [Ring R] (o : Early c g) {v : Fin (g * 5) → R} {z : Fin (g * 5) → ℤ}
    (h : ∀ i, o.top i ≠ none → v i = z i) : o.lay v = (fun i => ((o.lay z).1 i : R), fun i => ((o.lay z).2 i : R)) := by
  have e (k : ℕ) := getD_marked (o.top · ≠ none) z (fun x => (x : R)) Int.cast_zero k
  simp only [lay_eq, marked_congr (o.top · ≠ none) h, e]
theorem keyAt_short (o : Early c g) (τ : Fin c → Fin 3) : size (keyAt o τ).1 ≤ 4 ∧ size (keyAt o τ).2 ≤ 4 := by
  have e (k : ℕ) : ((marked (o.top · ≠ none) fun i => coefficient (pair o.cube τ i)).getD k 0).natAbs ≤ 4 := by
    rcases getD_cases (o.top · ≠ none) (fun i => coefficient (pair o.cube τ i)) k with h | ⟨i, h⟩ <;> rw [h]
    · decide
    · obtain ⟨n, a, b⟩ := coefficient_range (pair o.cube τ i)
      omega
  rw [keyAt, lay_eq]
  exact ⟨size_le_iff.2 fun _ => e _, size_le_iff.2 fun _ => e _⟩

variable {x : Run c g}
theorem wire_eq (x : Run c g) : x.wire = fun i => (value x.ξ.drawn i : Fq) := by
  rw [Run.wire, coef_congr x.cube (τ' := fun l => ((code (x.ξ.drawn l)).val : Fq)) fun l h => digitOf_eq h]
  exact funext fun i => coef_eq ..
theorem wide_iff : x.True .wide ↔ ∀ j, x.T.wide j / 2 ^ 23 ≤ 126 ∧ (x.T.wide j : Fq) = packed (value x.ξ.drawn ·) j := by
  simp only [Run.True, Entries.True, Run.diff, add_sub_cancel, wire_eq]
theorem place_eq (i : Fin (g * 5)) : 5 * i.divNat.val + i.modNat.val = i.val := Nat.div_add_mod _ _
/-- The facts on the digits of the key, at one coefficient of a run. -/
theorem digits_at (h : x.True .wide) (i : Fin (g * 5)) : (x.four i : ℤ) = value x.ξ.drawn i + 4 ∧
    ∀ ξ : Fp, (x.T.small i : Fp) = -ξ → (x.T.small i + 15) / 2 ^ 10 ≤ 19 →
      shown 0 (x.ten i) = shown 0 (((value x.ξ.drawn i : Fp) + 4 - ξ).val + 3) ∧
      (shown 0 (x.ten i) ≠ none → (x.ten i : Fp) - 7 + ξ = value x.ξ.drawn i) := by
  have e := keyDigits.2 (fun e => pair (x.ξ.drawn · ^ 3) (fun l => code (x.ξ.drawn l)) (5 * i.divNat + e)) (x.T.wide i.divNat)
    i.modNat (h i.divNat).1 (wide_iff.1 h i.divNat).2
  simp only [place_eq] at e
  refine ⟨e.1, fun ξ a b => ?_⟩
  have four : x.four i < 2 ^ 4 := num_lt _ _
  obtain ⟨e₁, e₂⟩ := e.2 _ ξ a (by show (x.T.small i + x.four i) / 2 ^ 10 ≤ 19; omega)
  refine ⟨e₁, fun k => ?_⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 k
  have := e₂ v hv
  rwa [(shown_some hv).2, pow_zero, Nat.div_one] at this
theorem early_eq (h : ∀ F, x.True F) : x.early = earlyBy x.ξ := by
  rw [Run.early, earlyBy, Early.mk.injEq]
  exact ⟨rfl, funext fun j => by rw [Run.diff, wire_eq],
    funext fun i => ((digits_at (h _) i).2 _ (h .small i).2 (h .small i).1).1⟩
theorem key_eq (h : ∀ F, x.True F) : x.key = (keyBy x.ξ).map sharings := by
  rw [Run.key, keyBy, Early.gives, ← early_eq h]
  split_ifs
  · rw [lay_cast _ (z := fun i => value x.ξ.drawn i) fun i _ => congrFun (wire_eq x) i,
      lay_cast _ (z := fun i => value x.ξ.drawn i) fun i k => ((digits_at (h _) i).2 _ (h .small i).2 (h .small i).1).2 k]
    rfl
  · rfl
theorem opened_eq (h : ∀ F, x.True F) : x.opened = (earlyBy x.ξ).close x.expandA (rhoOf x.ξ.bits) (keyBy x.ξ) := by
  rw [Run.opened, early_eq h, key_eq h, Option.map_map]
  rfl
/-- The least numbers with true ties. -/
def least (expandA : Rho → Mat) (ξ : Residues c g) : Run c g :=
  ⟨expandA, ξ, fun j => (packed (value ξ.drawn ·) j).val, fun i => (-ξ.small i).val⟩
theorem least_true (expandA : Rho → Mat) (ξ : Residues c g) : ∀ F, (least expandA ξ).True F
  | .wide => wide_iff.2 fun j => ⟨by
      have : (packed (value ξ.drawn ·) j).val < 8380417 := ZMod.val_lt _
      show (packed (value ξ.drawn ·) j).val / 2 ^ 23 ≤ 126
      omega, ZMod.natCast_zmod_val (packed (value ξ.drawn ·) j)⟩
  | .small => fun i => ⟨by
      have := ZMod.val_lt (-ξ.small i)
      show ((-ξ.small i).val + 15) / 2 ^ 10 ≤ 19
      omega, ZMod.natCast_zmod_val (-ξ.small i)⟩
end ExactSeeds.Proof.KeyBatch

namespace ExactSeeds.Proof
open ExactSeeds.KeyBatch KeyBatch
theorem keyHands : Hands := fun _ _ x h k e => by
  have t : x.opened.t = (keyBy x.ξ).map (Common.image (x.expandA x.rho)) := by rw [opened_eq h]; rfl
  rw [key_eq h] at e
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [t, hs]
  rw [keyBy, Early.gives] at hs
  split_ifs at hs
  obtain rfl := Option.some.inj hs
  exact ⟨_, (keyAt_short ..).1, (keyAt_short ..).2, rfl, rfl⟩
theorem keyOpens : Opens := fun _ _ _ _ _ _ has h => by
  refine ⟨?_, fun a => ⟨(opened_eq fun F => (h F (a F)).1).trans (opened_eq fun F => (h F (a F)).2).symm,
    (key_eq fun F => (h F (a F)).1).trans (key_eq fun F => (h F (a F)).2).symm⟩⟩
  by_cases a : ∀ F, has F
  · rw [early_eq fun F => (h F (a F)).1, early_eq fun F => (h F (a F)).2]
  · simp only [Early.upTo, if_neg a]
    rfl
end ExactSeeds.Proof
