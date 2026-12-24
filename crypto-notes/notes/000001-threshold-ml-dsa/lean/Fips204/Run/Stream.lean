import Fips204.Run.Quick
/-! # The output of a sponge, block by block

Keccak.sponge computes each byte from the start. The runner keeps the states of the squeezing phase for the last input,
and makes them with fastF. Here the kept states are shown to give the bytes of Keccak.sponge. -/
namespace Fips204.Run
open Keccak

/-- The states of the squeezing phase for one input, as far as they were needed. -/
structure Kept where
  (first : State) (states : Array State)
/-- State number j is Keccak-f applied j times to the first. -/
def Kept.Ok (k : Kept) : Prop := ∀ j (h : j < k.states.size), k.states[j] = keccakF^[j] k.first
def Kept.start (r : ℕ) (d : Fin 256) (M : Bytes) : Kept :=
  let P := pad r d M
  let A := (List.range (P.length / r)).foldl (fun A i => fastF (xorBlock A (part P (r * i) r))) (Vector.replicate 25 0)
  ⟨A, #[A]⟩
/-- Adds n states. -/
def Kept.grow : ℕ → Kept → Kept
  | 0, k => k
  | n + 1, k => grow n ⟨k.first, k.states.push (if h : 0 < k.states.size then fastF k.states[k.states.size - 1] else k.first)⟩
/-- Byte i, with the states that it needs. -/
def Kept.read (r : ℕ) (k : Kept) (i : ℕ) : Fin 256 × Kept :=
  let k := k.grow (i / r + 1 - k.states.size)
  (readByte (k.states[i / r]?.getD k.first) (i % r), k)

theorem Kept.start_ok (r d M) : (start r d M).Ok ∧ (start r d M).first = absorb r (pad r d M) :=
  ⟨fun j h => by
    obtain rfl : j = 0 := by simpa [start] using h
    rfl, by simp only [start, absorb, fastF_eq]⟩
theorem Kept.grow_ok (n : ℕ) (k : Kept) (h : k.Ok) :
    (grow n k).Ok ∧ (grow n k).first = k.first ∧ (grow n k).states.size = k.states.size + n := by
  induction n generalizing k with
  | zero => exact ⟨h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih ⟨k.first, k.states.push (if h : 0 < k.states.size then fastF k.states[k.states.size - 1] else k.first)⟩
      fun j hj => by
        simp only [Array.size_push] at hj
        simp only [Array.getElem_push]
        split
        · exact h j _
        · obtain rfl : j = k.states.size := by omega
          split
          · next p => rw [fastF_eq, h _ (by omega), ← Function.iterate_succ_apply' keccakF, show (k.states.size - 1).succ = k.states.size by omega]
          · next p => rw [show k.states.size = 0 by omega]; rfl
    exact ⟨a, b, by rw [grow, c, Array.size_push]; omega⟩
/-- A read gives the byte of the sponge and keeps the invariant. -/
theorem Kept.read_ok (r d M) (k : Kept) (h : k.Ok) (e : k.first = absorb r (pad r d M)) (i : ℕ) :
    (k.read r i).1 = sponge r d M i ∧ (k.read r i).2.Ok ∧ (k.read r i).2.first = k.first := by
  obtain ⟨a, b, c⟩ := grow_ok (i / r + 1 - k.states.size) k h
  refine ⟨?_, a, b⟩
  have hi : i / r < (grow (i / r + 1 - k.states.size) k).states.size := by omega
  simp only [read, Array.getElem?_eq_getElem hi, Option.getD_some, a _ hi, b, e, sponge]

end Fips204.Run
