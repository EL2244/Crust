import Proof.Twin.Fips204
import Spec.Real
/-! Facts on the transcription of note 000003: bits, pieces, polynomials and the loops of the samplers. -/
namespace Bridge
open PQ.Spec PQ.Spec.Dsa PQ.Spec.Keccak

def part {α : Type} (l : List α) (o n : Nat) : List α := (l.drop o).take n
/-- The coefficients that Algorithm 30 accepts. -/
def triples : List Byte → List Int
  | b0 :: b1 :: b2 :: r => (coeffFromThreeBytes b0.toNat b1.toNat b2.toNat).toList ++ triples r
  | _ => []
/-- The coefficients that Algorithm 31 accepts. -/
def halves (η : Nat) (z : List Byte) : List Int :=
  z.flatMap fun b => (coeffFromHalfByte η (b.toNat % 16)).toList ++ (coeffFromHalfByte η (b.toNat / 16)).toList
/-- The number whose digits to the base 2^c are l. -/
def join (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ c * join c l
/-- Digit i of x to the base 2^c. -/
def digit (c x i : Nat) : Nat := x / 2 ^ (c * i) % 2 ^ c
theorem digit_lt (c x i : Nat) : digit c x i < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
def digits (c x k : Nat) : List Nat := (List.range k).map (digit c x)
theorem digit_succ (c x i : Nat) : digit c x (i + 1) = digit c (x / 2 ^ c) i := by
  rw [digit, digit, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm c]
theorem digits_succ (c x k : Nat) : digits c x (k + 1) = x % 2 ^ c :: digits c (x / 2 ^ c) k := by
  simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [digit]
  · exact List.map_congr_left fun i _ => digit_succ c x i
@[simp] theorem length_digits (c x k : Nat) : (digits c x k).length = k := by simp [digits]
theorem join_digits (c : Nat) : ∀ k x, join c (digits c x k) = x % 2 ^ (c * k)
  | 0, x => by simp [digits, join, Nat.mod_one]
  | k + 1, x => by
    rw [digits_succ, join, join_digits c k, Nat.mul_succ, Nat.add_comm (c * k), Nat.pow_add, Nat.mod_mul]
theorem join_append (c : Nat) : ∀ a b : List Nat, join c (a ++ b) = join c a + 2 ^ (c * a.length) * join c b
  | [], b => by simp [join]
  | x :: a, b => by
    rw [List.cons_append, join, join, join_append c a b, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_add,
      Nat.add_assoc, Nat.mul_comm (2 ^ (c * a.length)) (2 ^ c), Nat.mul_assoc]
theorem join_lt {c : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x < 2 ^ c) → join c l < 2 ^ (c * l.length)
  | [], _ => by simp [join]
  | x :: l, h => by
    have a := h x (List.mem_cons_self ..)
    have b : join c l + 1 ≤ _ := join_lt fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := Nat.mul_le_mul_left (2 ^ c) b
    rw [join, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2 ^ c)]
    rw [Nat.mul_add] at this; omega
theorem digit_join {c : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x < 2 ^ c) → ∀ i, digit c (join c l) i = l.getD i 0
  | [], _, i => by simp [join, digit]
  | x :: l, h, 0 => by
    simp [join, digit, Nat.mod_eq_of_lt (h x (List.mem_cons_self ..))]
  | x :: l, h, i + 1 => by
    rw [digit_succ, join, Nat.add_mul_div_left _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt (h x (List.mem_cons_self ..)),
      Nat.zero_add, digit_join fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl
theorem integerToBits_eq : ∀ α x, integerToBits x α = digits 1 x α
  | 0, _ => rfl
  | α + 1, x => by rw [integerToBits, digits_succ, integerToBits_eq α]
theorem little_eq : ∀ b : List Byte, little b = join 8 (b.map (·.toNat))
  | [] => rfl
  | x :: b => by rw [List.map_cons, join, ← little_eq b]; rfl
theorem little_lt (b : List Byte) : little b < 2 ^ (8 * b.length) := by
  rw [little_eq, ← List.length_map (f := BitVec.toNat)]
  exact join_lt fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt
theorem join_flatMap {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, join 1 (l.flatMap fun x => integerToBits (f x) c) = join c (l.map fun x => f x % 2 ^ c)
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, join_append, join_flatMap c f l, integerToBits_eq, join_digits, length_digits, Nat.one_mul]; rfl
theorem bits_flatMap {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    ∀ b ∈ l.flatMap fun x => integerToBits (f x) c, b < 2 ^ 1 := by
  intro b hb
  obtain ⟨x, _, hb⟩ := List.mem_flatMap.1 hb
  rw [integerToBits_eq] at hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
  exact digit_lt ..
theorem join_bytesToBits (z : List Byte) : join 1 (bytesToBits z) = little z := by
  rw [bytesToBits, join_flatMap, little_eq]
  exact congrArg _ (List.map_congr_left fun b _ => Nat.mod_eq_of_lt b.isLt)
/-- Bit i of a byte string. -/
theorem bytesToBits_getD (z : List Byte) (i : Nat) : (bytesToBits z).getD i 0 = little z / 2 ^ i % 2 := by
  have := digit_join (c := 1) (bits_flatMap 8 BitVec.toNat z) i
  rw [← bytesToBits, join_bytesToBits, digit, Nat.one_mul] at this
  exact this.symm
theorem at_poly (f : Nat → Int) {j : Nat} (h : j < 256) : (poly f).at j = f j := by
  simp [Poly.at, poly, h]
theorem at_eq (w : Poly) {j : Nat} (h : j < 256) : w.at j = w[j] := by simp [Poly.at, h]
theorem poly_ext {a b : Poly} (h : ∀ j < 256, a.at j = b.at j) : a = b :=
  Vector.ext fun j hj => by rw [← at_eq a hj, ← at_eq b hj, h j hj]
theorem toList_eq (w : Poly) : w.toList = (List.range 256).map w.at := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < 256 := by simpa using h1
  simp [at_eq w this]
/-- The k pieces of n elements of a list are its parts from positions n * i on. -/
theorem pieces_eq {α : Type} (n : Nat) : ∀ (k : Nat) (l : List α), pieces n k l = (List.range k).map fun i => part l (n * i) n
  | 0, _ => rfl
  | k + 1, l => by
    rw [pieces, pieces_eq n k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by simp [part, Nat.mul_succ, Nat.add_comm]
theorem pieces_drop {α : Type} (n k o : Nat) (l : List α) :
    pieces n k (l.drop o) = (List.range k).map fun i => part l (o + n * i) n := by
  rw [pieces_eq]; exact List.map_congr_left fun i _ => by simp [part]
theorem pkDecode_eq (P : Params) (pk : List Byte) :
    pkDecode P pk = (part pk 0 32, (List.range P.k).map fun i => simpleBitUnpack (part pk (32 + 320 * i) 320) 1023) := by
  rw [pkDecode, pieces_drop, List.map_map]; rfl
theorem skDecode_eq (P : Params) (sk : List Byte) {n : Nat} (hn : n = 32 * bitlen (2 * P.η)) :
    skDecode P sk =
      { ρ := part sk 0 32, K := part sk 32 32, tr := part sk 64 64
        s1 := (List.range P.l).map fun i => bitUnpack (part sk (128 + n * i) n) P.η P.η
        s2 := (List.range P.k).map fun i => bitUnpack (part sk (128 + P.l * n + n * i) n) P.η P.η
        t0 := (List.range P.k).map fun i => bitUnpack (part sk (128 + (P.l + P.k) * n + 416 * i) 416) 4095 4096 } := by
  subst hn; simp only [skDecode, pieces_drop, List.map_map]; rfl
theorem at_put (w : Poly) {i : Nat} (h : i < 256) (v : Int) (j : Nat) : (w.put i v).at j = if j = i then v else w.at j := by
  simp only [Poly.at, Poly.put, Array.getD_eq_getD_getElem?, Vector.toArray_setIfInBounds, Array.getElem?_setIfInBounds,
    Vector.size_toArray, h, ite_true]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]
theorem at_zero (j : Nat) : (0 : Poly).at j = 0 := by
  by_cases h : j < 256
  · rw [at_eq _ h]; simp
  · simp [Poly.at, h]
/-- The body of the loop of Algorithm 29. -/
def ballBody (x : Xof) (h : List Nat) (τ : Nat) (s : Poly × Nat) (i : Nat) : Option (Poly × Nat) := do
  let pos ← nextAtMost x i s.2
  pure ((s.1.put i (s.1.at (x.nat pos))).put (x.nat pos) ((-1) ^ h.getD (i + τ - 256) 0), pos + 1)
theorem sampleInBall_body (P : Params) (ρ : List Byte) : sampleInBall P ρ =
    ((List.range' (256 - P.τ) P.τ).foldlM (ballBody (.H ρ) (bytesToBits (take (Xof.H ρ).byte 8)) P.τ) (0, 8)).map (·.1) := by
  unfold sampleInBall
  rw [Option.map_eq_bind]; rfl
def fill (a l : List Int) : List Int := (a ++ l).take 256
/-- n bytes of a stream from position pos on. -/
def bytesAt (s : Nat → Byte) (pos n : Nat) : List Byte := (List.range' pos n).map s
theorem bytesAt_zero (s : Nat → Byte) (n : Nat) : bytesAt s 0 n = take s n := by rw [bytesAt, take, List.range_eq_range']
theorem bytesAt_add (s : Nat → Byte) (pos m n : Nat) : bytesAt s pos (m + n) = bytesAt s pos m ++ bytesAt s (pos + m) n := by
  simp only [bytesAt, ← List.map_append, List.range'_append_1]
theorem fill_full {a : List Int} (h : a.length = 256) (l : List Int) : fill a l = a := List.take_left' h
theorem length_fill (a l : List Int) : (fill a l).length = min 256 (a.length + l.length) := by simp [fill]
theorem halves_append (η : Nat) (a b : List Byte) : halves η (a ++ b) = halves η a ++ halves η b := List.flatMap_append
theorem rejNTTLoop_eq (x : Xof) : ∀ (n pos : Nat) (a : List Int), a.length ≤ 256 →
    (fill a (triples (bytesAt x.byte pos (3 * n)))).length = 256 →
    rejNTTLoop x pos a = some (.ofList (fill a (triples (bytesAt x.byte pos (3 * n))))) := by
  intro n
  induction n with
  | zero =>
    intro pos a h l
    have : a.length = 256 := by simp [length_fill, bytesAt, triples] at l; omega
    rw [rejNTTLoop, if_neg (by omega), fill_full this]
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
theorem rejBoundedLoop_eq (η : Nat) (x : Xof) : ∀ (n pos : Nat) (a : List Int), a.length ≤ 256 →
    (fill a (halves η (bytesAt x.byte pos n))).length = 256 →
    rejBoundedLoop η x pos a = some (.ofList (fill a (halves η (bytesAt x.byte pos n)))) := by
  intro n
  induction n with
  | zero =>
    intro pos a h l
    have : a.length = 256 := by simp [length_fill, bytesAt, halves] at l; omega
    rw [rejBoundedLoop, if_neg (by omega), fill_full this]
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
        rw [f, rejBoundedLoop, if_neg (by omega)]
    · rw [fill_full (by omega)]
/-- Algorithm 31, from any prefix of the stream with 256 accepted candidates. -/
theorem rejBoundedPoly_eq (P : Params) (ρ : List Byte) (n : Nat) (h : (fill [] (halves P.η (take (shake256 ρ) n))).length = 256) :
    rejBoundedPoly P ρ = some (.ofList (fill [] (halves P.η (take (shake256 ρ) n)))) := by
  rw [← bytesAt_zero] at h ⊢
  exact rejBoundedLoop_eq P.η (.H ρ) n 0 [] (by decide) h
theorem ofList_at (a : List Int) {j : Nat} (h : j < 256) : (Poly.ofList a).at j = a.getD j 0 := by
  rw [Poly.ofList, at_poly _ h]; simp

end Bridge
