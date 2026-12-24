import Proof.Twin.DsaBounds
import Spec.Real
import Proof.Twin.Fips202
import Proof.Math.DsaPack
/-!
# The rejection samplers take the first 256 accepted candidates

A routine appends the accepted candidates of some bytes to those found before, up to 256 (`fill`).
-/
namespace PQ.Math.Dsa
open PQ.Spec PQ.Spec.Dsa
variable [Perm]

def fill (a l : List Int) : List Int := (a ++ l).take 256

/-- n bytes of a stream from position pos on. -/
def bytesAt (s : Nat → Byte) (pos n : Nat) : List Byte := (List.range' pos n).map s

omit [Perm] in
theorem bytesAt_zero (s : Nat → Byte) (n : Nat) : bytesAt s 0 n = take s n := by rw [bytesAt, take, List.range_eq_range']

omit [Perm] in
theorem bytesAt_add (s : Nat → Byte) (pos m n : Nat) : bytesAt s pos (m + n) = bytesAt s pos m ++ bytesAt s (pos + m) n := by
  simp only [bytesAt, ← List.map_append, List.range'_append_1]

omit [Perm] in
theorem fill_fill (a l m : List Int) : fill (fill a l) m = fill a (l ++ m) := by
  simp only [fill, ← List.append_assoc]
  generalize a ++ l = u
  by_cases h : u.length ≤ 256
  · rw [List.take_of_length_le h]
  · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

omit [Perm] in
theorem fill_full {a : List Int} (h : a.length = 256) (l : List Int) : fill a l = a := List.take_left' h

omit [Perm] in
theorem length_fill (a l : List Int) : (fill a l).length = min 256 (a.length + l.length) := by simp [fill]

omit [Perm] in
theorem triples_append : ∀ (n : Nat) {a : List Byte}, a.length = 3 * n → ∀ b, triples (a ++ b) = triples a ++ triples b
  | 0, [], _, _ => rfl
  | n + 1, _ :: _ :: _ :: r, h, b => by
    simp only [List.cons_append, triples, List.append_assoc]
    rw [triples_append n (by simp at h; omega)]

omit [Perm] in
theorem halves_append (η : Nat) (a b : List Byte) : halves η (a ++ b) = halves η a ++ halves η b := List.flatMap_append

omit [Perm] in
theorem rejNTTLoop_eq (x : Xof) : ∀ (n pos : Nat) (a : List Int), a.length ≤ 256 →
    (fill a (triples (bytesAt x.byte pos (3 * n)))).length = 256 →
    rejNTTLoop x pos a = some (.ofList (fill a (triples (bytesAt x.byte pos (3 * n))))) := by
  intro n
  induction n with
  | zero =>
    intro pos a h l
    have : a.length = 256 := by simp [length_fill, bytesAt, triples] at l; omega
    rw [rejNTTLoop, ite_eq_right (by omega), fill_full this]
  | succ n ih =>
    intro pos a h l
    rw [rejNTTLoop]
    split
    · have e : fill a (triples (bytesAt x.byte pos (3 * (n + 1)))) =
          fill (a ++ (coeffFromThreeBytes (x.nat pos) (x.nat (pos + 1)) (x.nat (pos + 2))).toList)
            (triples (bytesAt x.byte (pos + 3) (3 * n))) := by
        rw [show 3 * (n + 1) = 3 + 3 * n by omega, bytesAt_add, fill, fill, List.append_assoc]; rfl
      rw [e] at l ⊢
      refine ih _ _ ?_ l
      rw [List.length_append]
      cases coeffFromThreeBytes (x.nat pos) (x.nat (pos + 1)) (x.nat (pos + 2)) <;> simp <;> omega
    · rw [fill_full (by omega)]

/-- Algorithm 30, from any prefix of the stream with 256 accepted candidates. -/
theorem rejNTTPoly_eq (ρ : List Byte) (n : Nat) (h : (fill [] (triples (take (shake128 ρ) (3 * n)))).length = 256) :
    rejNTTPoly ρ = some (.ofList (fill [] (triples (take (shake128 ρ) (3 * n))))) := by
  rw [← bytesAt_zero] at h ⊢
  exact rejNTTLoop_eq (.G ρ) n 0 [] (by decide) h

omit [Perm] in
theorem rejBoundedLoop_eq (η : Nat) (x : Xof) : ∀ (n pos : Nat) (a : List Int), a.length ≤ 256 →
    (fill a (halves η (bytesAt x.byte pos n))).length = 256 →
    rejBoundedLoop η x pos a = some (.ofList (fill a (halves η (bytesAt x.byte pos n)))) := by
  intro n
  induction n with
  | zero =>
    intro pos a h l
    have : a.length = 256 := by simp [length_fill, bytesAt, halves] at l; omega
    rw [rejBoundedLoop, ite_eq_right (by omega), fill_full this]
  | succ n ih =>
    intro pos a h l
    rw [rejBoundedLoop]
    split
    · have e : halves η (bytesAt x.byte pos (n + 1)) = (coeffFromHalfByte η (x.nat pos % 16)).toList ++
          ((coeffFromHalfByte η (x.nat pos / 16)).toList ++ halves η (bytesAt x.byte (pos + 1) n)) := by
        rw [Nat.add_comm n, bytesAt_add, halves_append, ← List.append_assoc]
        simp [halves, bytesAt, Xof.nat]
      have one (o : Option Int) : o.toList.length ≤ 1 := by cases o <;> simp
      have h1 := one (coeffFromHalfByte η (x.nat pos % 16))
      have h2 := one (coeffFromHalfByte η (x.nat pos / 16))
      rw [e] at l ⊢
      generalize (coeffFromHalfByte η (x.nat pos % 16)).toList = u at *
      generalize (coeffFromHalfByte η (x.nat pos / 16)).toList = v at *
      dsimp only
      split
      · have f : fill a (u ++ (v ++ halves η (bytesAt x.byte (pos + 1) n))) =
            fill (a ++ u ++ v) (halves η (bytesAt x.byte (pos + 1) n)) := by simp only [fill, List.append_assoc]
        rw [f] at l ⊢
        exact ih _ _ (by simp only [List.length_append] at *; omega) l
      · have full : (a ++ u).length = 256 := by simp only [List.length_append] at *; omega
        have f (m : List Int) : fill a (u ++ m) = a ++ u := by rw [fill, ← List.append_assoc]; exact fill_full full m
        rw [f, rejBoundedLoop, ite_eq_right (by omega)]
    · rw [fill_full (by omega)]

/-- Algorithm 31, from any prefix of the stream with 256 accepted candidates. -/
theorem rejBoundedPoly_eq (P : Params) (ρ : List Byte) (n : Nat) (h : (fill [] (halves P.η (take (shake256 ρ) n))).length = 256) :
    rejBoundedPoly P ρ = some (.ofList (fill [] (halves P.η (take (shake256 ρ) n)))) := by
  rw [← bytesAt_zero] at h ⊢
  exact rejBoundedLoop_eq P.η (.H ρ) n 0 [] (by decide) h

/-! ## Ranges -/

omit [Perm] in
theorem ofList_at (a : List Int) {j : Nat} (h : j < 256) : (Poly.ofList a).at j = a.getD j 0 := by
  rw [Poly.ofList, at_poly _ h]; simp

omit [Perm] in
theorem triples_range : ∀ (z : List Byte), ∀ x ∈ triples z, 0 ≤ x ∧ x < q
  | b0 :: b1 :: b2 :: r, x, h => by
    rcases List.mem_append.1 h with h | h
    · simp only [coeffFromThreeBytes, Option.mem_toList, Option.ite_none_right_eq_some, Option.some.injEq] at h
      omega
    · exact triples_range r x h
  | [], _, h | [_], _, h | [_, _], _, h => nomatch h

omit [Perm] in
theorem halfByte_range {η b : Nat} {x : Int} (h : coeffFromHalfByte η b = some x) : x.natAbs ≤ η := by
  unfold coeffFromHalfByte at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · cases h

omit [Perm] in
theorem halves_range (η : Nat) (z : List Byte) : ∀ x ∈ halves η z, x.natAbs ≤ η := by
  intro x h
  obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h <;> exact halfByte_range (Option.mem_toList.1 h)

omit [Perm] in
theorem ofList_fill {p : Int → Prop} (z : p 0) {l : List Int} (h : ∀ x ∈ l, p x) {j : Nat} (hj : j < 256) :
    p ((Poly.ofList (fill [] l)).at j) := by
  rw [ofList_at _ hj, List.getD_eq_getElem?_getD]
  cases e : (fill [] l)[j]? with
  | none => exact z
  | some x => exact h x (List.mem_of_mem_take (List.mem_of_getElem? e))

end PQ.Math.Dsa
