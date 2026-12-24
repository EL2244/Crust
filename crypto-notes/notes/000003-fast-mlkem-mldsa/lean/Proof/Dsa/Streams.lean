import Proof.Dsa.Table
import Proof.Dsa.Compose
/-! # Samplers that are called several times on one stream -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
open Spec.Keccak (little)
variable [π : Perm]

/-- Kind 0 is the matrix; kinds 2 and 4 are η. -/
def stream (kind : Nat) (msg : Bytes) : Nat → Byte := if kind = 0 then shake128 msg else shake256 msg
def found (kind : Nat) (z : Bytes) : List Int := if kind = 0 then triples z else halves kind z
def reader (kind : Nat) : Bytes → Poly := if kind = 0 then large else small

/-- What is accepted from the first n bytes. -/
def firsts (kind : Nat) (msg : Bytes) (n : Nat) : List Int := fill [] (found kind (take (stream kind msg) n))

def Begins (kind : Nat) (b : Bytes) (l : List Int) : Prop := (reader kind b).toList.take l.length = l

variable {π}

theorem found_append (kind : Nat) (s : Nat → Byte) {n : Nat} (h : n % 3 = 0 ∨ kind ≠ 0) (m : Nat) :
    found kind (take s (n + m)) = found kind (take s n) ++ found kind (bytesAt s n m) := by
  rw [← bytesAt_zero, bytesAt_add, bytesAt_zero, Nat.zero_add]
  unfold found; split
  · exact triples_append (n / 3) (by simp [take]; omega) _
  · exact halves_append ..

theorem firsts_step {kind msg n m} {i o : List Bytes} (h : n % 3 = 0 ∨ kind ≠ 0) (b : Begins kind i[0]! (firsts kind msg n))
    (c : little i[3]! = (firsts kind msg n).length) (a : Appends (reader kind) (found kind (bytesAt (stream kind msg) n m)) i o) :
    Begins kind o[0]! (firsts kind msg (n + m)) ∧ little o[1]! = (firsts kind msg (n + m)).length := by
  rw [Appends, c, b, firsts, fill_fill, ← found_append _ _ h] at a
  exact ⟨a.2, a.1⟩

theorem firsts_full {kind msg n n'} (h : n % 3 = 0 ∨ kind ≠ 0) (le : n ≤ n') (f : 256 ≤ (firsts kind msg n).length) :
    firsts kind msg n' = firsts kind msg n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [firsts, found_append _ _ h, ← fill_fill]
  exact fill_full (by have := length_fill [] (found kind (take (stream kind msg) n)); rw [firsts] at f; omega) _

theorem triples_length : ∀ z : Bytes, 3 * (triples z).length ≤ z.length
  | b0 :: b1 :: b2 :: r => by
    have := triples_length r
    have : (coeffFromThreeBytes b0.toNat b1.toNat b2.toNat).toList.length ≤ 1 := by cases coeffFromThreeBytes _ _ _ <;> simp
    simp only [triples, List.length_append, List.length_cons]; omega
  | [] | [_] | [_, _] => by simp [triples]

theorem firsts_few {msg n} (h : n < 768) : (firsts 0 msg n).length < 256 := by
  have := triples_length (take (shake128 msg) n)
  simp [firsts, length_fill, found, stream, take] at *; omega

theorem Begins.eq {kind b l} (h : Begins kind b l) (f : l.length = 256) : reader kind b = .ofList l := by
  rw [Begins, f, List.take_of_length_le (by simp)] at h
  refine poly_ext fun j hj => ?_
  rw [ofList_at _ hj, ← h, toList_eq]; simp [hj]

theorem entry_of {ρ b : Bytes} {r s n : Nat} (h : Begins 0 b (firsts 0 (ρ ++ integerToBytes s 1 ++ integerToBytes r 1) (3 * n)))
    (f : (firsts 0 (ρ ++ integerToBytes s 1 ++ integerToBytes r 1) (3 * n)).length = 256) (le : 3 * n ≤ 1008) : Entry ρ r s b := by
  have e : large b = _ := h.eq f
  refine ⟨by rw [e]; exact rejNTTPoly_eq _ n f, fun k hk => by
    rw [e]; exact ofList_fill (p := fun x => 0 ≤ x ∧ x < q) (by decide) (triples_range _) hk, ?_⟩
  rw [← firsts_full (.inl (by omega)) le (by omega), firsts, length_fill] at f
  simp only [found, stream, ite_true, List.length_nil] at f
  omega

theorem short_of {P : Params} (v : Valid P) {ρ b : Bytes} {j n : Nat} (h : Begins P.η b (firsts P.η (ρ ++ integerToBytes j 2) n))
    (f : (firsts P.η (ρ ++ integerToBytes j 2) n).length = 256) : Short P ρ j b := by
  have z : P.η ≠ 0 := by rcases v with rfl | rfl | rfl <;> decide
  have e := h.eq f
  simp only [reader, firsts, found, stream, z, ite_false] at e f
  exact ⟨by rw [e]; exact rejBoundedPoly_eq P _ n f, fun k hk => by
    rw [e]; exact Nat.lt_succ_of_le (ofList_fill (p := fun x => x.natAbs ≤ P.η) (by simp) (halves_range _ _) hk)⟩

theorem challenge_more {τ n n' : Nat} {s : Nat → Byte} {os : List Nat} (h8 : 8 ≤ n) (le : n ≤ n')
    (h : Math.Dsa.challenge τ (take s n) = some os) : Math.Dsa.challenge τ (take s n') = some os := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  have l : (take s n).length = n := by simp [take]
  have e : take s (n + m) = take s n ++ bytesAt s n m := by rw [← bytesAt_zero, bytesAt_add, bytesAt_zero, Nat.zero_add]
  simp only [Math.Dsa.challenge, Option.ite_none_right_eq_some] at h
  have w : ballWalk τ (take s (n + m)) = ballWalk τ (take s n) := by
    rw [ballWalk, e, List.drop_append_of_le_length (by omega), List.foldl_append, ← ballWalk, ← Prod.eta (ballWalk τ (take s n)), h.1, walk_done]
  rw [Math.Dsa.challenge, w, ite_eq_left h.1, e, List.take_append_of_le_length (by omega)]
  exact h.2

/-- The terms at pointers into a string whose first bytes are given by f. -/
theorem aimed_of {τ step n size : Nat} {f : Nat → Byte} {w : Bytes} {os : List Nat} (hw : w.take size = bytesAt f 0 size)
    (fit : step * 512 + n ≤ size) (c : os.length = τ) (r : ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) :
    Aimed τ step n f os (os.map fun o => part w (step * o) n) := by
  refine ⟨c, r, List.map_congr_left fun o ho => ?_⟩
  have : step * o ≤ step * 512 := Nat.mul_le_mul_left _ (r o ho).2
  have e : part w (step * o) n = part (w.take size) (step * o) n := by
    rw [part, part, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [e, hw, part, bytesAt, bytesAt, ← List.map_drop, ← List.map_take, List.drop_range', List.take_range'_of_length_ge (by omega)]
  simp

end PQ.Dsa
