import GyreHelped.Engine.Statement.KeyCircuit
import Gyre.Circuit.Proof.Generates
/-! # Batch 1 of key generation in the clear

On one lane, batch 1 opens the squares of the bits' draws, the masked squares of the trits' draws and their cubes, and its
result is made from the bit and the trit that each nonzero draw gives. -/
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common
open Gyre.Circuit (places root small number bitVal tritVal keyFirst keyOpen KeyFits AllSquares AllCubes places_congr
  places_lt)

/-- A value on the one lane. -/
def one (x : Fq) : Fin 1 → Fq := fun _ => x

theorem run_ask {κ : ℕ} {α : Type} (v : List (Show (Fin κ → Fq))) (k : List (Fin κ → Fq) → Circ κ (Fin κ → Fq) α) :
    (Circ.ask v k).run = (v :: (k (v.map Show.value)).run.1, (k (v.map Show.value)).run.2) := rfl
theorem run_ret {κ : ℕ} {α : Type} (a : α) : (Circ.ret a : Circ κ (Fin κ → Fq) α).run = ([], a) := rfl
theorem value_one (x y z : Fq) : Show.value (⟨[(one x, one y)], one z⟩ : Show (Fin 1 → Fq)) = one (x * y + z) := by
  funext s; simp [Show.value, one]
theorem getD_range {β : Type} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (h : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem small_one (θ : ℕ → Fq) (c : ℕ) : small (fun i => one (θ i)) c = one (small θ c) := by
  funext s; simp [small, one]
theorem number_one (β : ℕ → Fq) (i len : ℕ) : number (fun i => one (β i)) i len = one (number β i len) := by
  funext s; simp [number, one, Finset.sum_apply]

theorem bits_eq {n m : ℕ} {A : ℕ → Fin 1 → Fq} {a o : ℕ → Fq} (hn : 0 < n) (hA : ∀ i < n, A i = one (a i))
    (h : ∀ i < n, o i = a i * a i) :
    bits LinearMap.id n m A o = (places n m fun i => a i * a i ≠ 0).map fun p i => one (bitVal (a (p i))) := by
  rw [bits, if_pos (show AllSquares n o from fun i hi => ⟨a i, h i hi⟩),
    places_congr (p' := fun i => a i * a i ≠ 0) fun i hi => by rw [h i hi]]
  cases e : places n m fun i => a i * a i ≠ 0 with
  | none => rfl
  | some p =>
    refine congrArg some (funext fun i => ?_)
    show (2 : Fq)⁻¹ • ((LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] Fin 1 → Fq) (fun _ => 1) + (root (o (p i)))⁻¹ • A (p i)) =
      one (bitVal (a (p i)))
    rw [h _ (places_lt e hn i), hA _ (places_lt e hn i)]
    rfl
theorem trits_eq {n m : ℕ} {T SQ : ℕ → Fin 1 → Fq} {t o : ℕ → Fq} (hn : 0 < n) (hT : ∀ i < n, T i = one (t i))
    (hs : ∀ i < n, SQ i = one (t i * t i)) (h : ∀ i < n, o i = t i * (t i * t i)) :
    trits n m T SQ o = (places n m fun i => t i * (t i * t i) ≠ 0).map fun p i => one (tritVal (t (p i))) := by
  rw [trits, if_pos (show AllCubes n o from fun i hi => ⟨t i, by rw [h i hi]; ring⟩),
    places_congr (p' := fun i => t i * (t i * t i) ≠ 0) fun i hi => by rw [h i hi]]
  cases e : places n m fun i => t i * (t i * t i) ≠ 0 with
  | none => rw [Option.map_none, Option.map_none]
  | some p =>
    refine congrArg some (funext fun i => ?_)
    show (1898495 : Fq)⁻¹ • ((o (p i) ^ 1862315)⁻¹ • T (p i) - (o (p i) ^ 1862315)⁻¹ ^ 2 • SQ (p i)) =
      one (tritVal (t (p i)))
    rw [h _ (places_lt e hn i), hT _ (places_lt e hn i), hs _ (places_lt e hn i)]
    rfl

/-- Batch 1's result on one lane, from its bits, its trits and the coin's sharings. -/
def outOf (β θ : ℕ → Fq) (coins : Fin 16 → Fin 1 → Fq) : Out1 (Fin 1 → Fq) :=
  ⟨fun c => one (small θ c), fun c => one (small θ (1280 + c)), fun b => one (number β (8 * b) 8), coins⟩

attribute [local irreducible] List.range places bits trits bitVal tritVal

variable {T : ℕ → Fin 1 → Fq} {a t l : ℕ → Fq}

theorem first_values (ha : ∀ i < 264, T (bitPlace i) = one (a i)) (ht : ∀ i < 5640, T (tritPlace i) = one (t i))
    (hl : ∀ i < 5640, T (maskPlace i) = one (l i)) :
    (((List.range 264).map fun i => (⟨[(T (bitPlace i), T (bitPlace i))], 0⟩ : Show (Fin 1 → Fq))) ++
      (List.range 5640).map fun i =>
        (⟨[(T (tritPlace i), T (tritPlace i))], -T (maskPlace i)⟩ : Show (Fin 1 → Fq))).map Show.value =
    (List.range 5904).map fun i => one (keyFirst a t l i) := by
  rw [show (5904 : ℕ) = 264 + 5640 from rfl, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    show Show.value (⟨[(T (bitPlace i), T (bitPlace i))], one 0⟩ : Show (Fin 1 → Fq)) = one (keyFirst a t l i)
    rw [ha i hi, value_one, keyFirst, if_pos hi, add_zero]
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    show Show.value (⟨[(T (tritPlace i), T (tritPlace i))], -T (maskPlace i)⟩ : Show (Fin 1 → Fq)) =
      one (keyFirst a t l (264 + i))
    rw [ht i hi, hl i hi, show -one (l i) = one (-l i) from rfl, value_one, keyFirst, if_neg (by omega),
      Nat.add_sub_cancel_left, sub_eq_add_neg]

/-- **Batch 1 in the clear.** Its openings, and its result. -/
theorem circuit_run (ha : ∀ i < 264, T (bitPlace i) = one (a i)) (ht : ∀ i < 5640, T (tritPlace i) = one (t i))
    (hl : ∀ i < 5640, T (maskPlace i) = one (l i)) :
    (circuit LinearMap.id T).opened = (keyOpen a t l).map (·.map one) ∧
    (circuit LinearMap.id T).run.2 = (places 264 256 fun i => a i * a i ≠ 0).bind fun p =>
      (places 5640 5632 fun i => t i * (t i * t i) ≠ 0).map fun p' =>
        outOf (fun i => bitVal (a (p i))) (fun i => tritVal (t (p' i))) fun i => T (coinPlace i) := by
  have e₁ := first_values ha ht hl
  have hsq (i : ℕ) (hi : i < 5640) : kept LinearMap.id (T (maskPlace i))
      (((List.range 5904).map fun i => one (keyFirst a t l i)).getD (264 + i) 0) = one (t i * t i) := by
    rw [getD_range _ _ _ (by omega), hl i hi, keyFirst, if_neg (by omega), Nat.add_sub_cancel_left]
    funext s
    show l i + (t i * t i - l i) = t i * t i
    ring
  have e₂ : ((List.range 5640).map fun i => (⟨[(T (tritPlace i), kept LinearMap.id (T (maskPlace i))
      (((List.range 5904).map fun i => one (keyFirst a t l i)).getD (264 + i) 0))], 0⟩ : Show (Fin 1 → Fq))).map Show.value =
      (List.range 5640).map fun i => one (t i * (t i * t i)) := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    show Show.value (⟨[(T (tritPlace i), kept LinearMap.id (T (maskPlace i))
      (((List.range 5904).map fun i => one (keyFirst a t l i)).getD (264 + i) 0))], one 0⟩ : Show (Fin 1 → Fq)) = _
    rw [hsq i hi, ht i hi, value_one, add_zero]
  unfold Circ.opened circuit
  rw [run_ask, e₁]
  dsimp only
  rw [run_ask, e₂]
  dsimp only
  rw [run_ret]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, List.map_cons, e₁, e₂, keyOpen]
    simp only [List.map_cons, List.map_nil, List.map_map]
    rfl
  · rw [bits_eq (a := a) (by norm_num) ha fun i hi => by
        rw [getD_range _ _ _ (by omega), keyFirst, if_pos hi]; rfl,
      trits_eq (t := t) (by norm_num) ht hsq fun i hi => by rw [getD_range _ _ _ hi]; rfl]
    cases places 264 256 fun i => a i * a i ≠ 0 with
    | none => rfl
    | some p =>
      cases places 5640 5632 fun i => t i * (t i * t i) ≠ 0 with
      | none => rfl
      | some p' =>
        show some _ = some _
        congr 1
        simp only [outOf, small_one, number_one]

theorem circuit_live {p p' : ℕ → ℕ} (ha : ∀ i < 264, T (bitPlace i) = one (a i))
    (ht : ∀ i < 5640, T (tritPlace i) = one (t i)) (hl : ∀ i < 5640, T (maskPlace i) = one (l i)) (hf : KeyFits a t p p') :
    (circuit LinearMap.id T).run.2 =
      some (outOf (fun i => bitVal (a (p i))) (fun i => tritVal (t (p' i))) fun i => T (coinPlace i)) := by
  rw [(circuit_run ha ht hl).2, hf.bits, hf.trits]; rfl

theorem circuit_void (ha : ∀ i < 264, T (bitPlace i) = one (a i)) (ht : ∀ i < 5640, T (tritPlace i) = one (t i))
    (hl : ∀ i < 5640, T (maskPlace i) = one (l i)) (hf : ¬ ∃ x : (ℕ → ℕ) × (ℕ → ℕ), KeyFits a t x.1 x.2) :
    (circuit LinearMap.id T).run.2 = none := by
  rw [(circuit_run ha ht hl).2]
  cases e : places 264 256 fun i => a i * a i ≠ 0 with
  | none => rfl
  | some p =>
    cases e' : places 5640 5632 fun i => t i * (t i * t i) ≠ 0 with
    | none => rfl
    | some p' => exact absurd ⟨(p, p'), e, e'⟩ hf
end GyreHelped.Engine.Key
