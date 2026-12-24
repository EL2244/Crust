import ExactSeeds.Statement.Lines
/-! # The circuits on lines

The nonce, the rounding, digits modulo `p`, the wires of a slot, the gate and the key, as forms on the digits of lines.
The terms and limits are those of `Statement.Lines`. `OneRipple`, `Digit`, `SlotMask` and the line modulo `p` in `KeyDigits` take
the digits of a sum as given. `ManyOperands` says that full adders in any order give them, and no order is written out. The
tables of a slot are plain products, not the cheaper form by halves. The digits of the key from cubes, and the opening of the
seed and of `t`, are not covered. -/
noncomputable section
namespace ExactSeeds.Lines
open Classical Finset Common
open scoped BigOperators

/-- The values at the places that are kept, in order. -/
def keptList {α β : Type} {n : ℕ} (keep : α → Prop) (val : α → β) (s : Fin n → α) : List β :=
  ((List.ofFn s).filter fun x => keep x).map val
/-- The first `N` entries of a list, as far as it has them. Parts take consecutive entries. -/
def fill {β : Type} (N : ℕ) (l : List β) : Fin N → Option β := fun j => l[j.val]?
/-- The first `c` entries of `y`. -/
def cut {β : Type} {N : ℕ} (c : ℕ) (y : Fin N → β) : Fin N → Option β := fun j => if j.val < c then some (y j) else none
/-- A *payload* has nine low bits `x 0, .., x 8`, a borrow `x 9` and the *side* `x 10`. This is the number that it names. -/
def spot (x : ℕ → Bit) : ℤ := 512 * (1 - (x 10).val) + num 9 x - (x 9).val

/-! ## The nonce -/

/-- Digits 20, 21 and 22 of a sum in which the operand `r` alone has bits there. They open in turn, and a carry `r c` is
`r (1 + d)` once the digit `d = r + c` is public. So each form is linear. -/
def topDigits (r : ℕ → Bit) (d20 : Bit) : ℕ :=
  let d21 := r 21 + r 20 * (1 + d20)
  let d22 := r 22 + r 21 * (1 + d21)
  d20.val + 2 * d21.val + 4 * d22.val
/-- The payload of a place of the nonce, from its digits. -/
def noncePay (u : ℕ → Bit) (i : ℕ) : Bit := if i < 9 then u i else if i = 10 then u 19 else 0
/-- The top three digits of `s + k` on 23 digits. -/
def window (k : ℕ) (s : Fq) : ℕ := (s.val + k) / 2 ^ 20 % 8
/-- `U - γ₁ + 1`, for the low 20 digits `U` of `s + k`. -/
def nonceOf (k : ℕ) (s : Fq) : ℤ := ((s.val + k) % 2 ^ 20 : ℕ) - 524287
/-- The opened top `h` is that of `s + k`. At a kept place, where `h` is not zero, the low 20 digits of `u` are those of `s + k`, the wire `s + k - 2^20 h - γ₁ + 1` holds a
coefficient `y` in the range of the nonce, the flag is 1 exactly if `y` is near, and the payload then names its distance. -/
def NonceFits (k : ℕ) (s : Fq) (h : ℕ) (u : ℕ → Bit) : Prop := h = window k s ∧ (h ≠ 0 →
  let y := nonceOf k s
  num 20 u + 2 ^ 20 * h = s.val + k ∧ y = num 20 u - 524288 + 1 ∧ s + k - 2 ^ 20 * h - 524288 + 1 = y ∧
  -524287 ≤ y ∧ y ≤ 524288 ∧ (agree u 9 19 = 1 ↔ kindY y ≠ .far) ∧ (kindY y ≠ .far → spot (noncePay u) = distY y + 511))
/-- **An open top** (Lemma A3). For every line with `Q ≤ 126`, under either name. -/
def OpenTop : Prop := ∀ T : ℕ, T / 2 ^ 23 ≤ 126 →
  let t := bit T
  let h := topDigits t (t 20 + carry (below 23 t) (summandQ t) 0 20)
  h = fold 23 8191 T / 2 ^ 20 % 8 ∧ h = (T % q + 8191) / 2 ^ 20 ∧ NonceFits 8191 T h (foldQ t)
/-- **One ripple, for leaders.** The columns from `c₀` up of the `f + 1` operands add to `R` and `f` single carries `x` of weight
`2^23`. Then the lower columns, `R`, each carry at column 13, its complement at column 0 and a one at column 13 add to `M`. -/
def OneRipple : Prop := ∀ (f c₀ R : ℕ) (V : Fin (f + 1) → ℕ) (x : Fin f → Bit), c₀ ≤ 20 → R < 2 ^ (23 - c₀) →
  ∑ d, V d / 2 ^ c₀ = R + 2 ^ (23 - c₀) * ∑ j, (x j).val → (f + 1) * 2 ^ c₀ + 8191 * (f + 1) + (8192 + f) ≤ 2 ^ 20 →
  let M := ∑ d, V d % 2 ^ c₀ + 2 ^ c₀ * R + ∑ j, (2 ^ 13 * (x j).val + (1 + x j).val) + 2 ^ 13
  M + q * ∑ j, (x j).val = ∑ d, V d + (8192 + f) ∧
    NonceFits (8192 + f) (∑ d, V d : ℕ) (topDigits (bit (2 ^ c₀ * R)) (bit M 20)) (bit M)
/-- A uniform residue is kept with chance `7 · 2^20 / q`, and given its top the coefficient is uniform on the range of the
nonce. On many places, the kept coefficients in order are uniform and independent of each other and of all tops. -/
def NonceLaw : Prop := ∀ k : ℕ, 8191 ≤ k → k ≤ 2 ^ 20 →
  (unif Fq).toOuterMeasure {s | window k s ≠ 0} = 7 * 2 ^ 20 / q ∧
  (∀ h, 1 ≤ h → h ≤ 7 → (given (unif Fq) (window k · = h)).map (nonceOf k) = interval (-524287) 1048575) ∧
  ∀ n N : ℕ, (unif (Fin n → Fq)).map
      (fun s => (fun i => window k (s i), fill (N * 256) (keptList (window k · ≠ 0) (nonceOf k) s))) = do
    let s ← unif (Fin n → Fq)
    let y ← nonce N
    pure (fun i => window k (s i), cut #{i | window k (s i) ≠ 0} y)

/-! ## The rounding -/

/-- The bits that steps 1 and 2 of the rounding give. -/
structure Mid where (H0 eq σ t0 β : Bit) (l : ℕ → Bit)
/-- Steps 1 and 2 on the digits `t` of a line whose `Q` has `k` digits: `H + 1024 t₀ = L_hi + Q`, added on `k` digits only, and
`l - 2^13 β = L_lo - Q - t₀`, by adding the complement of `Q` with the carry `1 + t₀`. -/
def firstSteps (k : ℕ) (t : ℕ → Bit) : Mid :=
  let H := add (fun i => t (13 + i)) (fun i => t (23 + i)) 0
  let ς := carry (fun i => t (13 + i)) (fun i => t (23 + i)) 0 k
  let u (i : ℕ) := t (13 + k + i)
  let j := 9 - k
  let σ := H (k - 1)
  let t0 := ς * ∏ i ∈ range (j + 1), u i
  let Q' (i : ℕ) := if i < k then 1 + t (23 + i) else 1
  { H0 := H 0, σ, t0, l := add t Q' (1 + t0), β := 1 + carry t Q' (1 + t0) 13
    eq := agree u 1 j * agree H 1 (k - 1) * ((1 + u j + u 0) * (1 + u 0 + ς) + σ * (1 + ς + u j + u 0 + u 0 * ς)) }
/-- The same for one corrupt party, where the line is `x + 8191` modulo `q` and `t 23` is the carry out of digit 22. -/
def firstStepsOne (t : ℕ → Bit) : Mid :=
  { H0 := t 13, σ := t 22, t0 := 0, eq := agree t 14 22, l := add t 0 (1 + t 23), β := 1 + t 23 + carry t 0 (1 + t 23) 13 }
namespace Mid
variable (x : Mid)
def g : Bit := 1 + x.H0 + x.H0 * x.β + x.σ * (x.H0 + x.β) + x.t0 * (1 + x.H0 + x.β)
def j : Bit := x.σ * (x.H0 + x.β)
def flag : Bit := x.eq * x.g
def z : Bit := x.eq * x.g * x.j
/-- The borrows of `(l mod 16) - z`. -/
def borrow (z : Bit) : ℕ → Bit
  | 0 => z
  | i + 1 => borrow z i * (1 + x.l i)
/-- The digits of `w₁`, where `w₁ - 16 b₄ = (l mod 16) - z`. -/
def w1 (z : Bit) (i : ℕ) : Bit := x.l i + x.borrow z i
/-- The payload: `l₄, .., l₁₂`, `b₄` and the side. -/
def pay (z : Bit) (i : ℕ) : Bit :=
  if i < 9 then x.l (4 + i) else if i = 9 then x.borrow z 4 else if i = 10 then x.σ + x.j else 0
/-- Steps 3 and 4 with the bit `z` give the high bits of `w` (15 at the lone point), a flag that is 1 exactly if `w` is near, and there a payload
that names its distance. Side 1 has no borrow, and a borrow with nine zeros is the lone point. -/
def Fits (z : Bit) (w : Fq) : Prop := (num 4 (x.w1 z) : ZMod 16) = top w ∧ (x.flag = 1 ↔ kindW w ≠ .far) ∧
  (kindW w ≠ .far → spot (x.pay z) = distW w + 512 ∧ (x.pay z 10 = 1 → x.pay z 9 = 0) ∧
    (kindW w = .lone ↔ x.pay z 9 = 1 ∧ ∀ i < 9, x.pay z i = 0))
end Mid
/-- What the forms of the four steps compute. -/
def RoundingSteps : Prop :=
  (∀ k T : ℕ, 2 ≤ k → k ≤ 6 → T / 2 ^ 23 < 2 ^ k →
    let x := firstSteps k (bit T)
    let H := T % 2 ^ 23 / 2 ^ 13 + T / 2 ^ 23
    x.t0 = bit H 10 ∧ x.H0 = bit H 0 ∧ x.eq = agree (bit H) 1 9 ∧ (x.eq = 1 → x.σ = bit H 9) ∧
      (num 13 x.l : ℤ) - 2 ^ 13 * x.β.val = (T % 2 ^ 13 : ℕ) - (T / 2 ^ 23 : ℕ) - x.t0.val) ∧
  ∀ (x : Mid) (z : Bit), (num 4 (x.w1 z) : ℤ) - 16 * (x.borrow z 4).val = num 4 x.l - z.val
/-- **Exact rounding** (Lemma A4). For every line `T ≡ (q - 1)/2 - 16 w` whose `Q` is held on `k` digits, `k` from 2 to 6, under either name. Near values of
`x` are `[-1, 8191]` and `[q - 8193, q - 2]`. -/
def Rounding : Prop :=
  (∀ (k T : ℕ) (w : Fq), 2 ≤ k → k ≤ 6 → T / 2 ^ 23 < 2 ^ k → (T : Fq) = 4190208 - 16 * w →
    (firstSteps k (bit T)).Fits (firstSteps k (bit T)).z w) ∧
  ∀ w, kindW w ≠ .far ↔ (-1 ≤ both w ∧ both w ≤ 8191) ∨ (q - 8193 ≤ both w ∧ both w ≤ q - 2)
/-- The form for one corrupt party: a leader enters any `V` on 23 bits, and the set's summand is `r + 8191` with `r < q`. -/
def RoundingOne : Prop := ∀ (V r : ℕ) (w : Fq), V < 2 ^ 23 → r < q → (V + r : Fq) = 4190208 - 16 * w →
  (firstStepsOne (bit (V + (r + 8191)))).Fits (firstStepsOne (bit (V + (r + 8191)))).z w
/-- **Leaders open no difference.** One set of `f` leaders serves all kept places of a nonce `y`, whose lines have the residues
`∑ ξ_d + ξ₀`. At place `t` of the commitment, leader `d` ties its number to `-16 A ξ_d`, and the set's summand takes the rest, which
reads `ξ₀` and the opened tops only. The sum is then a line for the rounding of `A y`. -/
def NoDifference : Prop := ∀ (A : Mat) (f c : ℕ) (ξ : Fin f → Vec 5 Fq) (ξ₀ : Vec 5 Fq) (h : Vec 5 ℕ) (u : Vec 5 (ℕ → Bit))
    (t : Fin (6 * 256)) (V : Fin f → ℕ) (V₀ : ℕ), (∀ i, h i ≠ 0 ∧ NonceFits c (∑ d, ξ d i + ξ₀ i) (h i) (u i)) →
  (∀ d, V d < 2 ^ 23 ∧ (V d : Fq) = -16 * A.app (ξ d) t) → V₀ < 2 ^ 23 →
  (V₀ : Fq) = 4190208 - 16 * A.app (fun i => ξ₀ i + c - 2 ^ 20 * h i - 524288 + 1) t →
  let w := A.app (modq fun i => nonceOf c (∑ d, ξ d i + ξ₀ i)) t
  let T := ∑ d, V d + V₀
  T / 2 ^ 23 ≤ f ∧ (T : Fq) = 4190208 - 16 * w ∧
    ∀ k, 2 ≤ k → k ≤ 6 → f < 2 ^ k → (firstSteps k (bit T)).Fits (firstSteps k (bit T)).z w

/-! ## Digits modulo `p` -/

instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
/-- What opens of the ten digits `m` of a fold, for a digit of `b` bits. The top four digits open first. If they are zero the
line is dropped and nothing more opens. Else all digits from `b` up open. -/
def shown (b m : ℕ) : Option ℕ := if m / 64 = 0 then none else some (m / 2 ^ b)
/-- **A digit** (Lemma A6). For every line with `Q ≤ 19`, what opens is a function of the residue `s`, under either name. At a kept line
the fold is `s + 3`, and the wire `s + 3 - 2^b h` holds the number `V` on the low `b` digits. -/
def Digit : Prop := ∀ b T : ℕ, b ≤ 6 → T / 2 ^ 10 ≤ 19 →
  let m := fold 10 3 T % 2 ^ 10
  m / 64 = (T % 1021 + 3) / 64 ∧ shown b m = shown b (T % 1021 + 3) ∧
    ∀ h, shown b m = some h → fold 10 3 T = T % 1021 + 3 ∧ (T : Fp) + 3 - 2 ^ b * h = num b (bit m)
/-- A uniform residue is kept with chance `960/1021`, and the digit is uniform given what opens. On many lines, the kept
digits in order are uniform and independent of each other and of all that opens. -/
def DigitLaw : Prop := ∀ b ≤ 6,
  (unif Fp).toOuterMeasure {s | shown b (s.val + 3) ≠ none} = 960 / 1021 ∧
  (∀ h, 2 ^ (6 - b) ≤ h → h < 2 ^ (10 - b) → (given (unif Fp) fun s => shown b (s.val + 3) = some h).map
    (fun s => (s.val + 3) % 2 ^ b) = (unif (Fin (2 ^ b))).map Fin.val) ∧
  ∀ n N : ℕ, (unif (Fin n → Fp)).map (fun s => (fun i => shown b ((s i).val + 3),
      fill N (keptList (fun x : Fp => shown b (x.val + 3) ≠ none) (fun x => (x.val + 3) % 2 ^ b) s))) = do
    let s ← unif (Fin n → Fp)
    let V ← unif (Fin N → Fin (2 ^ b))
    pure (fun i => shown b ((s i).val + 3), cut #{i | shown b ((s i).val + 3) ≠ none} fun j => (V j).val)
/-- Entry `k` of the one-hot vector of `V`, as a linear form in the powers of `V`, with Lagrange's weights on `0, .., 2^b - 1`. -/
def oneHot (b : ℕ) (V : Fp) (k : ℕ) : Fp :=
  ∑ e ∈ range (2 ^ b), (Lagrange.basis (range (2 ^ b)) (fun i : ℕ => (i : Fp)) k).coeff e * V ^ e
/-- The form gives the one-hot vector. -/
def Powers : Prop := ∀ b V k : ℕ, b ≤ 6 → V < 2 ^ b → k < 2 ^ b → oneHot b V k = if V = k then 1 else 0
/-- **The link to a slot.** The sum `ϑ` of the bits of a place `ι` and of a digit `V` opens. Then `[V = k xor ϑ]` is entry `k` of the
one-hot vector of the place, and `ϑ` is uniform for a uniform digit. -/
def Link : Prop := ∀ b ι : ℕ, b ≤ 6 → ι < 2 ^ b →
  (∀ V k, V < 2 ^ b → k < 2 ^ b → let ϑ := num b fun i => bit ι i + bit V i
    oneHot b V (k ^^^ ϑ) = if k = ι then 1 else 0) ∧
  (unif (Fin (2 ^ b))).map (fun V => num b fun i => bit ι i + bit V.val i) = (unif (Fin (2 ^ b))).map Fin.val

/-! ## The wires of a slot -/

/-- The number with the bits `x 0, .., x 8, 1 + side`. -/
def payNumber (x : ℕ → Bit) : ℕ := num 10 fun i => if i < 9 then x i else 1 + x 10
/-- **The mask of a slot** (Lemma A7). A line `T₀ ≡ -ζ - 516` or `-ζ - 514` takes the payload as further summands. Its fold `n` has eleven
digits, and `n ≡ a - ζ` under either name. -/
def SlotMask : Prop := (∀ T, T / 2 ^ 10 ≤ 19 → fold 10 3 T < 1088) ∧ ∀ (T₀ : ℕ) (ζ : Fp) (x : ℕ → Bit) (a : ℤ),
  ((T₀ : Fp) = -ζ - 516 → spot x = a + 512 → (fold 10 3 (T₀ + payNumber x + (1 + x 9).val) : Fp) = a - ζ) ∧
  ((T₀ : Fp) = -ζ - 514 → spot x = a + 511 → x 9 = 0 → (fold 10 3 (T₀ + payNumber x) : Fp) = a - ζ)
/-- The product that is 1 exactly if the first `b` bits of `η` are those of `k`. -/
def hot (b : ℕ) (η : ℕ → Bit) (k : ℕ) : Bit := ∏ i ∈ range b, (1 + η i + bit k i)
/-- The table of the low five digits. -/
def tableB (η : ℕ → Bit) (l : ℕ) : Bit := hot 5 η l
/-- The table of the high part, from the one-hot vector of digits 5 to 9 and two more products. -/
def tableA (ν : Bit) (η : ℕ → Bit) (h : ℕ) : Bit :=
  let hi (k : ℕ) := ν * hot 5 (fun i => η (5 + i)) k
  let x := ν * η 10
  let y := x * η 5
  if h = 0 then hi 0 + x + y else if h = 1 then hi 1 + y else if h < 32 then hi h else if h = 32 then x + y else y
/-- For `n < 1088` the tables are the one-hot vectors of `n mod 32` and, times `ν`, of `n / 32`. -/
def Tables : Prop := ∀ (n : ℕ) (ν : Bit), n < 1088 → (∀ l < 32, tableB (bit n) l = if n % 32 = l then 1 else 0) ∧
  ∀ h < 34, tableA ν (bit n) h = ν * if n / 32 = h then 1 else 0
/-- The verdict of a slot on the opened value `v`. -/
def mark (lam : Bit) (A B : ℕ → Bit) (v : Fp) : Bit :=
  lam + ∑ h ∈ range 34, ∑ l ∈ range 32, A h * B l * if Table (32 * h + l + v) then 1 else 0
/-- The form reads the table at `n + v`. So in a slot with true wires, on a reply that is off by `δ`, the mark is a function
of the leak and `δ`, and at `δ = 0` it says whether the place is refused. At most three rows of the table are not constant. -/
def MarkForm : Prop :=
  (∀ (n : ℕ) (ν lam : Bit) (v : Fp), n < 1088 →
    mark lam (tableA ν (bit n)) (tableB (bit n)) v = lam + ν * if Table (n + v) then 1 else 0) ∧
  (∀ (n : ℕ) (ν lam : Bit) (k : Kind) (a e : ℤ) (ζ δ : Fp), n < 1088 → (lam = 1 ↔ k = .lone) → (ν = 1 ↔ k = .live) →
    (k = .live → (n : Fp) = a - ζ) → (mark lam (tableA ν (bit n)) (tableB (bit n)) (ζ + e + δ) = 1 ↔
      Refused ((leakAt k a e).1, (leakAt k a e).2 + δ))) ∧
  ∀ v : Fp, #{h ∈ range 34 | ∃ l < 32, ¬ (Table (32 * (h : ℕ) + (l : ℕ) + v) ↔ Table (32 * (h : ℕ) + v))} ≤ 3

/-! ## The gate and the key -/

/-- **A gate.** Leaders send their numbers on `b` bits, less their weighted points of `μ`, and one more party sends minus its
point. Then `μ`, the reply and the value `N` of the set add to the sum of `f + 1` numbers in `[0, 2^b)`. The reply is uniform for a
uniform `μ`, and `b` uniform bits give a uniform number. -/
def GateSum : Prop := ∀ (f b N : ℕ) (x : Fin f → ℕ → Bit), N < 2 ^ b →
  (∀ point : Option (Fin f) → Fq, let reply := ∑ d, ((num b (x d) : Fq) - point (some d)) - point none
    reply = ∑ d, (num b (x d) : Fq) - ∑ i, point i ∧ ∑ i, point i + reply + N = (N + ∑ d, num b (x d) : ℕ)) ∧
  N + ∑ d, num b (x d) ≤ (f + 1) * (2 ^ b - 1) ∧ (unif Fq).map (∑ d, (num b (x d) : Fq) - ·) = unif Fq ∧
  (unif (Fin b → Bit)).map (fun y => num b fun i => if h : i < b then y ⟨i, h⟩ else 0) = (unif (Fin (2 ^ b))).map Fin.val
/-- The number with `b` given bits. -/
def number {b : ℕ} (x : Fin b → Bit) : ℕ := num b fun i => if h : i < b then x ⟨i, h⟩ else 0
/-- **A gate has a hidden summand.** The set `L` of leaders has the bits of its own piece. Leader `d` sums the pieces of a family
of sets that lack it, and each set of `f` parties other than `L` lies in the family of some leader. The parties of `C` lack the pieces
of `C` alone, and leaders in `C` may use any bits. Then one summand `o`, of the set or of a leader outside `C`, holds such a piece.
Given all other pieces, the gate is a uniform number on `b` bits plus a fixed sum of `f` such numbers, at all places `γ`
independently, and the reply is uniform and independent of it. -/
def GateHidden : Prop := ∀ (b f : ℕ) (P γ : Type) [Fintype γ] (L : γ → Finset P) (C : Finset P)
    (family : γ → P → Finset (Finset P)), (∀ g, #(L g) = f) → #C = f → (∀ g d, ∀ T ∈ family g d, d ∉ T) →
  (∀ g T, #T = f → T ≠ L g → ∃ d ∈ L g, T ∈ family g d) →
  ∃ o : γ → Option P, (∀ g, o g = none → C = L g) ∧ (∀ g d, o g = some d → d ∈ L g ∧ d ∉ C) ∧
    ∀ (known : γ → Option P → Finset P → Fin b → Bit) (used : γ → P → Fin b → Bit),
      let piece (x : γ → Fin b → Bit) g i T := known g i T + if i = o g ∧ T = C then x g else 0
      let sent x g := ∑ d ∈ L g, number (if d ∈ C then used g d else ∑ T ∈ family g d, piece x g (some d) T)
      ∃ named : γ → ℕ, (∀ g, named g ≤ f * (2 ^ b - 1)) ∧
        (do let x ← unif (γ → Fin b → Bit)
            let μ ← unif (γ → Fq)
            pure (fun g => number (piece x g none (L g)) + sent x g, fun g => (sent x g : Fq) - μ g)) = do
          let m ← unif (γ → Fin (2 ^ b))
          let D ← unif (γ → Fq)
          pure (fun g => (m g).val + named g, D)
/-- A coefficient of the key from two digits in `{0, 1, 2}`. -/
def coefficient (τ : Fin 3 × Fin 3) : ℤ := 3 * τ.1.val + τ.2.val - 4
/-- **The digits of the key**, steps 2 and 3 of key generation. From uniform digits a coefficient is uniform on `[-4, 4]`. A line `T ≡ W + 2^20 - 8191`, for `W = ∑ 16^i (sᵢ + 4)`,
folds to the bits of five coefficients. A line `T₀ ≡ -ξ` modulo `p` takes four of them as a further summand. What opens of its
fold reads `s + 4 - ξ` only, and at a kept line `h - 7 + ξ` is the same `s` modulo `p`. -/
def KeyDigits : Prop := (unif (Fin 3 × Fin 3)).map coefficient = interval (-4) 8 ∧
  ∀ (τ : Fin 5 → Fin 3 × Fin 3) (T : ℕ) (i : Fin 5), T / 2 ^ 23 ≤ 126 →
    (T : Fq) = ∑ i : Fin 5, 16 ^ i.val * ((coefficient (τ i) : Fq) + 4) + 2 ^ 20 - 8191 →
    let four := num 4 fun j => foldQ (bit T) (4 * i + j)
    four = coefficient (τ i) + 4 ∧ ∀ (T₀ : ℕ) (ξ : Fp), (T₀ : Fp) = -ξ → (T₀ + four) / 2 ^ 10 ≤ 19 →
      shown 0 (fold 10 3 (T₀ + four) % 2 ^ 10) = shown 0 (((coefficient (τ i) : Fp) + 4 - ξ).val + 3) ∧
      ∀ h, shown 0 (fold 10 3 (T₀ + four) % 2 ^ 10) = some h → (h : Fp) - 7 + ξ = coefficient (τ i)
/-- Kept coefficients fill `s₁` and `s₂` in order, if they suffice. -/
def keyOf (l : List ℤ) : Option Pair :=
  if 2816 ≤ l.length then some (fun i => l.getD i 0, fun i => l.getD (1280 + i) 0) else none
/-- Steps 2 and 3 on uniform digits. Whatever values `W` of the coefficients the lines modulo `q` hide, the opened differences are
uniform, the opened digits modulo `p` are those of uniform residues, and a drop reads only these. If enough lines are kept, the
key has the standard's distribution, independent of what these steps open. -/
def KeyLaw : Prop := ∀ (n n' : ℕ) (W : (Fin n → ℤ) → Fin n' → Fq),
  (do let τ ← unif (Fin n → Fin 3 × Fin 3)
      let ξ ← unif (Fin n' → Fq)
      let ξ' ← unif (Fin n → Fp)
      let r (i : Fin n) := shown 0 (((coefficient (τ i) : Fp) + 4 - ξ' i).val + 3)
      pure (W (fun i => coefficient (τ i)) - ξ, r, keyOf (keptList (r · ≠ none) (fun i => coefficient (τ i)) id))) = do
    let D ← unif (Fin n' → Fq)
    let s ← unif (Fin n → Fp)
    let key ← Stock.key
    pure (D, fun i => shown 0 ((s i).val + 3), if 2816 ≤ #{i | shown 0 ((s i).val + 3) ≠ none} then some key else none)
/-- **Enough lines are kept.** With chance over `1 - 2^-70`, 1,620 lines fill a nonce, 1,010 its kept part and 700 its fresh part.
So do 3,150 lines for the key, and 120, 56 and 42 lines for the 75, 26 and 15 digits of five, six and four bits in an attempt.
These counts are for one unit alone. The costs of the design use mean counts, which a large batch comes near. -/
def Shortfall : Prop :=
  (∀ k, 8191 ≤ k → k ≤ 2 ^ 20 → ∀ x ∈ [((1620, 1280) : ℕ × ℕ), (1010, 768), (700, 512)],
    (unif (Fin x.1 → Fq)).toOuterMeasure {s | #{i | window k (s i) ≠ 0} < x.2} ≤ 1 / 2 ^ 70) ∧
  ∀ b, ∀ x ∈ [((3150, 2816) : ℕ × ℕ), (120, 75), (56, 26), (42, 15)],
    (unif (Fin x.1 → Fp)).toOuterMeasure {s | #{i | shown b ((s i).val + 3) ≠ none} < x.2} ≤ 1 / 2 ^ 70
end ExactSeeds.Lines
