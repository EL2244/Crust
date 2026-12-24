import Proof.Dsa.Forms
import Proof.Lanes.Use
import Proof.Routine.Sound
/-! # Pieces of inputs as variables -/
namespace PQ.Dsa
open Isa Spec Spec.Dsa Math.Dsa Lanes
open Spec.Keccak (little)

/-- Variable v is the field `place v`. -/
def named (n : Nat) (place : Nat → Field) : List Fact := (List.range n).map fun v => .is (place v) v

theorem named_values (C : Claim) {place : Nat → Field} (hp : C.pre = named C.free place) (o : ordered C.free C.lines = true) (x : List W) :
    ∃ ν, (∀ v < C.free, ν v = (place v).of x) ∧ Def C.q C.small ν C.free C.lines ∧
      (InRange x 0 C.words → (∀ w ∈ C.within, w.2.1 ≤ sumFields x w.1 ∧ sumFields x w.1 ≤ w.2.2) → C.Pre ν x) := by
  obtain ⟨ν, a, d, e⟩ := C.values o fun v => (place v).of x
  refine ⟨ν, a, e, fun r w => ⟨d, r, fun p h => ?_, w⟩⟩
  rw [hp] at h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  exact (a v (List.mem_range.1 hv)).symm

/-- A claim whose free variables are fields of the inputs. -/
def claim (free : Nat) (place : Nat → Field) (lines : List Line) (words : List Words) (post : List Fact)
    (within : List (List (Int × Field) × Int × Int) := []) (small : List (List Step) := []) : Claim :=
  ⟨q, free, small, lines, words, named free place, post, within⟩

theorem claim_values {free place lines} (o : ordered free lines = true) (small) (x : List W) :
    ∃ ν, (∀ v < free, ν v = Field.of (place v) x) ∧ Def q small ν free lines ∧ ∀ {words post within}, InRange x 0 words →
      (∀ w ∈ within, w.2.1 ≤ sumFields x w.1 ∧ sumFields x w.1 ≤ w.2.2) → (claim free place lines words post within small).Pre ν x := by
  obtain ⟨ν, a, d⟩ := exists_def q small lines free (fun v => (place v).of x) o
  refine ⟨ν, a, d, fun r w => ⟨d, r, fun p h => ?_, w⟩⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  exact (a v (List.mem_range.1 hv)).symm

theorem claim_post {free place lines words post within small ν y} :
    (claim free place lines words post within small).Post ν y ↔ ∀ p ∈ post, p.Holds q ν y := Iff.rfl

theorem ordered_block {n base : Nat} {g : Nat → Line} (h : ∀ i < n, ∀ v ∈ (g i).vars, v < base) : ordered base (block n g) = true := by
  suffices ∀ (l : List Line) b, base ≤ b → (∀ x ∈ l, ∀ v ∈ x.vars, v < base) → ordered b l = true from
    this _ _ (Nat.le_refl _) fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact h i (List.mem_range.1 hi)
  intro l
  induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro b hb hl
    simp only [ordered, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq]
    exact ⟨fun v hv => Nat.lt_of_lt_of_le (hl x (List.mem_cons_self ..) v hv) hb,
      ih _ (by omega) fun y hy => hl y (List.mem_cons_of_mem _ hy)⟩

/-- The words of the inputs hold all their bytes. -/
def fits (μ : Meaning) : Bool := decide (start μ.sig.inSizes μ.sig.inSizes.length ≤ μ.sig.size)

/-- What the command `routine` requires of a function. -/
def Done (μ : Meaning) (f : Fn) : Prop := ∀ x, μ.pre (cut μ.sig.inSizes (μ.sig.words x)) →
  f.Pre noCalls x ∧ μ.post (cut μ.sig.inSizes (μ.sig.words x)) (cut μ.sig.outSizes (f.eval noCalls x))

theorem inRange_cons {x : List W} {w n c r : Nat} {sg : Bool} {lo hi : Int} {l : List Words} (hc : c * r = 64)
    (h : ∀ i < n * r, lo ≤ (piece w c i sg).of x ∧ (piece w c i sg).of x ≤ hi) (t : InRange x (w + n) l) :
    InRange x w (⟨n, c, sg, lo, hi⟩ :: l) := by
  refine ⟨fun j t hj ht => ?_, t⟩
  dsimp only at *
  have c0 : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at hc
  have tr : t < r := by
    refine Nat.lt_of_mul_lt_mul_left (a := c) ?_
    rw [Nat.succ_mul, Nat.mul_comm t] at ht; omega
  have e : c * (j * r + t) = 64 * j + t * c := by rw [Nat.mul_add, Nat.mul_left_comm, hc, Nat.mul_comm j, Nat.mul_comm c]
  have lt : t * c < 64 := by rw [Nat.succ_mul] at ht; omega
  have := h (j * r + t) (by have := Nat.mul_le_mul_right r (show j + 1 ≤ n from hj); rw [Nat.succ_mul] at this; omega)
  rwa [piece, e, show (64 * j + t * c) / 64 = j by omega, show (64 * j + t * c) % 64 = t * c by omega] at this

theorem field_digit (c : Nat) (b : Bytes) (i : Nat) : field c false b i = digit c (little b) i := by
  simp [field, bits, digit, Nat.shiftRight_eq_div_pow]

theorem field_signed (c : Nat) (b : Bytes) (i : Nat) : field c true b i =
    if 2 ^ c ≤ 2 * digit c (little b) i then (digit c (little b) i : Int) - (2 ^ c : Nat) else digit c (little b) i := by
  simp [field, bits, digit, Nat.shiftRight_eq_div_pow]

theorem piece_field (x : List W) (w n c i : Nat) (sg : Bool) (hc : c * i % 64 + c ≤ 64) (hi : c * (i + 1) ≤ 8 * n) :
    (piece w c i sg).of x = field c sg (bytesOf (x.drop w) n) i := by
  have := digit_bytes x w n c i hc hi
  cases sg
  · rw [field_digit, this]; simp [piece, Field.of, bits]
  · rw [field_signed, this]; simp [piece, Field.of, bits]

theorem piece_full (x : List W) (w c i : Nat) : 0 ≤ (piece w c i).of x ∧ (piece w c i).of x ≤ (2 ^ c : Nat) - 1 := by
  have := Nat.mod_lt ((x.getD (w + c * i / 64) 0).toNat >>> (c * i % 64)) (Nat.two_pow_pos c)
  simp only [piece, Field.of, bits, Bool.false_and, Bool.false_eq_true, ite_false]; omega

theorem word_little (y : List W) (w : Nat) : Field.of ⟨w, 0, 64, false⟩ y = little (bytesOf (y.drop w) 8) := by
  have := piece_of y w 8 64 0 (by decide) (by decide)
  have l := little_lt (bytesOf (y.drop w) 8)
  rw [length_bytesOf] at l
  rw [digit, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt l] at this
  exact this

/-- r pieces of u bits make a field. -/
theorem join_pieces (u r N i : Nat) : join u ((List.range r).map fun t => digit u N (r * i + t)) = digit (u * r) N i := by
  rw [digit, ← join_digits, digits]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [digit, digit, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_assoc]

def joined (u r base i : Nat) : List (Int × Nat) := (List.range r).map fun t => (((2 ^ (u * t) : Nat) : Int), base + r * i + t)

/-- The variables from `base` on are the pieces of u bits from word w on. -/
theorem joined_eq {ν : Nat → Int} {x : List W} {u r base w i : Nat} (hu : ∀ j, u * j % 64 + u ≤ 64) (hi : i < 256)
    (h : ∀ j < 256 * r, ν (base + j) = (piece w u j).of x) :
    sumTerms ν (joined u r base i) = digit (u * r) (little (bytesOf (x.drop w) (32 * (u * r)))) i := by
  rw [← join_pieces, joined, sumTerms_join u (base + r * i) (fun t => digit u _ (r * i + t)) r fun t ht => ?_]
  have : r * (i + 1) ≤ r * 256 := Nat.mul_le_mul_left r hi
  rw [Nat.mul_succ] at this
  rw [Nat.add_assoc, h _ (by omega), piece_of x w _ u _ (hu _)]
  calc u * (r * i + t + 1) ≤ u * (256 * r) := Nat.mul_le_mul_left u (by omega)
    _ = _ := by rw [Nat.mul_left_comm]; omega

theorem joined_lt {u r base i : Nat} (hi : i < 256) : ∀ t ∈ joined u r base i, base ≤ t.2 ∧ t.2 < base + 256 * r := fun t ht => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  have := List.mem_range.1 hj
  have : r * (i + 1) ≤ r * 256 := Nat.mul_le_mul_left r hi
  rw [Nat.mul_succ] at this; dsimp only; omega

theorem sumFields_map {ν : Nat → Int} {x : List W} {place : Nat → Field} : ∀ {l : List (Int × Nat)}, (∀ t ∈ l, ν t.2 = (place t.2).of x) →
    sumFields x (l.map fun t => (t.1, place t.2)) = sumTerms ν l
  | [], _ => rfl
  | t :: r, h => by
    rw [List.map_cons, sumFields, sumTerms, h t (List.mem_cons_self ..), sumFields_map fun s hs => h s (List.mem_cons_of_mem _ hs)]

theorem sumTerms_each {ν : Nat → Int} (m : Int) (v : Nat → Nat) (g : Nat → Int) : ∀ n, (∀ j < n, ν (v j) = g j) →
    sumTerms ν ((List.range n).map fun j => (m, v j)) = m * ((List.range n).map g).sum
  | 0, _ => by simp [sumTerms]
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, sumTerms_append, List.sum_append,
      sumTerms_each m v g n fun j hj => h j (by omega)]
    simp [sumTerms, h n (by omega), Int.mul_add]

theorem byte_digit (b : Bytes) (t : Nat) : digit 8 (little b) t = (b.getD t 0).toNat := by
  rw [little_eq, digit_join fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases b[t]? <;> rfl

theorem bytes_ext {b : Bytes} {f : Nat → Byte} {n : Nat} (hl : b.length = n) (h : ∀ t < n, digit 8 (little b) t = (f t).toNat) :
    b = bytesAt f 0 n :=
  List.ext_getElem (by simp [bytesAt, hl]) fun t h1 h2 => BitVec.eq_of_toNat_eq <| by
    have := h t (by omega)
    rw [byte_digit] at this
    simpa [bytesAt, h1] using this

theorem digit_bytesAt (f : Nat → Byte) (a : Nat) {n t : Nat} (h : t < n) : digit 8 (little (bytesAt f a n)) t = (f (a + t)).toNat := by
  rw [byte_digit]; simp [bytesAt, h]

theorem digit_16 (N t : Nat) : digit 16 N t = digit 8 N (2 * t) + 256 * digit 8 N (2 * t + 1) := by
  simpa [List.range_succ, join] using (join_pieces 8 2 N t).symm

theorem digit_8 (N t : Nat) : digit 8 N t = digit 4 N (2 * t) + 16 * digit 4 N (2 * t + 1) := by
  simpa [List.range_succ, join] using (join_pieces 4 2 N t).symm

theorem cut_replicate (n : Nat) : ∀ (k : Nat) (x : List W),
    cut (List.replicate k n) x = (List.range k).map fun j => bytesOf (x.drop ((n + 7) / 8 * j)) n
  | 0, _ => rfl
  | k + 1, x => by
    rw [List.replicate_succ, cut, cut_replicate n k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left fun j _ => by simp [Nat.mul_succ, Nat.add_comm]

theorem aimed_at {τ step n : Nat} {f : Nat → Byte} {os : List Nat} {x : List W} (h : Aimed τ step n f os (cut (List.replicate τ n) x))
    {j : Nat} (hj : j < τ) : bytesOf (x.drop ((n + 7) / 8 * j)) n = bytesAt f (step * os.getD j 0) n ∧
      1 ≤ os.getD j 0 ∧ os.getD j 0 ≤ 512 := by
  obtain ⟨a, b, c⟩ := h
  have := congrArg (·[j]?) c
  subst a
  simp only [cut_replicate, List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact ⟨this, b _ (List.getElem_mem _)⟩

theorem windowSum_at {os : List Nat} {τ : Nat} (h : os.length = τ) (f : Poly) {k : Nat} (hk : k < 256) :
    (windowSum os f).at k = ((List.range τ).map fun j => spread f (os.getD j 0 + k)).sum := by
  rw [windowSum, at_poly _ hk]
  conv => lhs; rw [as_range h, List.map_map]
  rfl

/-- A conditional part of a contract has a claim of its own. -/
def Gives₂ (A B : Claim) (μ : Meaning) : Prop :=
  ∀ x, μ.pre (cut μ.sig.inSizes x) → ∃ ν, A.Pre ν x ∧ ∀ y, A.Post ν y → (∀ ν', B.Pre ν' x → B.Post ν' y) →
    μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes y)

theorem Gives₂.use {A B : Claim} {μ : Meaning} {f : Fn} (g : Gives₂ A B μ) (a : A.Met f) (b : B.Met f)
    (s : start μ.sig.inSizes μ.sig.inSizes.length ≤ μ.sig.size) (F : Calls) (x : List W)
    (h : μ.pre (cut μ.sig.inSizes (μ.sig.words x))) :
    f.Pre F x ∧ μ.post (cut μ.sig.inSizes (μ.sig.words x)) (cut μ.sig.outSizes (f.eval F x)) := by
  have e : cut μ.sig.inSizes (μ.sig.words x) = cut μ.sig.inSizes x := cut_congr _ _ _ fun k hk => by
    have : k < μ.sig.size := by omega
    simp [Sig.words, this]
  rw [e] at h ⊢
  obtain ⟨ν, p, k⟩ := g x h
  exact ⟨(a F ν x p).1, k _ (a F ν x p).2 fun ν' p' => (b F ν' x p').2⟩

theorem packed_bytes {q : Nat} {ν : Nat → Int} {base w d : Nat} {y : List W} {F : Nat → Nat} (hF : ∀ i < 256, ν (base + i) = F i)
    (h : ∀ p ∈ packed w d base, p.Holds q ν y) :
    bytesOf (y.drop w) (32 * d) = integerToBytes (join d ((List.range 256).map F)) (32 * d) := by
  rw [← packed_holds hF h]
  conv => lhs; rw [← integerToBytes_little (bytesOf _ _), length_bytesOf]

end PQ.Dsa
