import ExactSeeds.Statement.Values
/-! # The sorting of near places into slots, as a circuit on bits

Each place of a part has a *flag*, which is 1 if its value is near the cut, and a *payload* of eleven bits. The circuit moves
the flagged places, in order, into a fixed number of slots. It uses sums and products of bits only, so it runs on secret bits.

A count `N` is held as the row of bits `[N = k]` for `k` up to a *cap*, and the row is zero if `N` or a count under it passes
its cap. The steps are these.

1. *Counts.* An adder gives the digits of the count of a block of eight flags. Products of digits are the symmetric forms of
   the flags, and the row of the count is linear in them.
2. *Prefixes.* Blocks join in a tree. Each node holds the counts of its first 1, 2, … children.
3. *Offsets.* From the root down, each block gets the count of the flags before it.
4. *A slot.* Slot `j` selects the block and then the place of the flag of rank `j`, and fetches its payload.
5. *Trim.* The slot is live if its value lies in the zone, and marked if it is the lone point. At an overflow no slot is
   live and the first one is marked.

The claims are on values. They do not count products or rounds. -/
noncomputable section
namespace ExactSeeds.Sorter
open Finset Common
open scoped BigOperators

/-- A bit: `+` is exclusive or, and `*` is and. -/
abbrev Bit := ZMod 2
/-- A row of bits, numbered from 0. -/
abbrev Row := ℕ → Bit

/-! ## Rows -/

/-- The row of the count 0. -/
def unit : Row := fun k => if k = 0 then 1 else 0
/-- The convolution up to a cap. It adds two counts, and it joins the symmetric forms of two lists. -/
def conv (cap : ℕ) (a b : Row) : Row := fun s => if s ≤ cap then ∑ i ∈ range (s + 1), a i * b (s - i) else 0
/-- `[N ≤ r]` from the row of `N`. -/
def upto (a : Row) (r : ℕ) : Bit := ∑ k ∈ range (r + 1), a k
/-- `[N > r]` from the row of `N`, which has this cap. -/
def above (cap : ℕ) (a : Row) (r : ℕ) : Bit := ∑ k ∈ Ioc r cap, a k
/-- The entries 1 to `n - 1` of `x`, with an entry 0 that makes the sum `ν`. This entry costs no product. -/
def fill (ν : Bit) (n : ℕ) (x : Row) : Row := fun r =>
  if r = 0 then ν + ∑ s ∈ Ico 1 n, x s else if r < n then x r else 0
/-- The joins of the first 0, 1, 2, … children, where `cap k` caps the first `k + 1`. -/
def prefixes (cap : ℕ → ℕ) (child : ℕ → Row) : ℕ → Row
  | 0 => unit
  | k + 1 => conv (cap k) (prefixes cap child k) (child k)
/-- The symmetric forms of the first `n` flags, one flag after the other. One flag `x` has the forms `1, x`. -/
def syms (f : Row) : ℕ → Row := prefixes (· + 1) fun t r => if r = 0 then 1 else if r = 1 then f t else 0
/-- `[N = k] = ∑ᵣ C(r, k) eᵣ` from the forms of degree up to `d`. `C(r, k)` is odd if `r` has all binary digits of `k`. -/
def hot (d : ℕ) (e : Row) : Row := fun k => ∑ r ∈ range (d + 1) with r &&& k = k, e r

/-! ## Step 1: the count of a block -/

/-- The carry of a full adder, with one product. -/
def carry (a b c : Bit) : Bit := (a + c) * (b + c) + c
/-- The four digits of the count of eight flags, with seven products. -/
def digits (f : Row) : Row :=
  let s₁ := f 0 + f 1 + f 2; let s₂ := f 3 + f 4 + f 5; let s₃ := f 6 + f 7 + s₁
  let c₁ := carry (f 0) (f 1) (f 2); let c₂ := carry (f 3) (f 4) (f 5); let c₃ := carry (f 6) (f 7) s₁; let c₄ := s₂ * s₃
  let m₁ := carry c₁ c₂ c₃; let m₂ := c₄ * (c₁ + c₂ + c₃)
  fun | 0 => s₂ + s₃ | 1 => c₁ + c₂ + c₃ + c₄ | 2 => m₁ + m₂ | 3 => m₁ * m₂ | _ => 0
/-- `eᵣ` is the product of the digits of the count at the places where `r` has a 1. -/
def forms (d : Row) : Row := fun r => ∏ i ∈ range 4 with r.testBit i, d i
/-- The row of the count of eight flags, up to a cap. -/
def count (cap : ℕ) (f : Row) : Row := fun k => if k ≤ cap then hot 8 (forms (digits f)) k else 0

/-! ## Steps 2 and 3 below the root

A list of pairs `(fan, cap)` gives the levels of a subtree, from its top down to the level above the blocks. -/

/-- The number of blocks under a node. -/
def blocks (L : List (ℕ × ℕ)) : ℕ := (L.map Prod.fst).prod
/-- The count of node `u` among the nodes of its level, from the counts `leaf` of the blocks. -/
def node (leaf : ℕ → Row) : List (ℕ × ℕ) → ℕ → Row
  | [], u => leaf u
  | (m, c) :: L, u => prefixes (fun _ => c) (fun k => node leaf L (m * u + k)) m
/-- The offset of block `b`, from the offset `o` of the node above it. At each level, `v` is the child that holds `b`, and the
prefix of the children before `v` is added. -/
def offset (leaf : ℕ → Row) (cap b : ℕ) : List (ℕ × ℕ) → Row → Row
  | [], o => o
  | (m, c) :: L, o =>
    let v := b / blocks L
    offset leaf cap b L (if v % m = 0 then o else
      conv cap o (prefixes (fun _ => c) (fun k => node leaf L (m * (v / m) + k)) (v % m)))

/-! ## The place inside a block, and the trim -/

/-- The one-hot row of the flag of rank `ρ` among eight flags `f`. The rank comes as a row with `m` entries and sum `ν`. The
circuit selects one of two groups of four, takes the rank inside the group, and selects the place there. -/
def pick (m : ℕ) (f ρ : Row) (ν : Bit) : Row :=
  let pre := hot 4 (conv 4 (syms f 2) (syms (fun t => f (2 + t)) 2))
  let s₀ := ∑ r ∈ range 8, ρ r * (1 + upto pre r)
  let s₁ := ν + s₀
  let star := fill ν (min m 5) fun s => s₁ * pre s
  let res := fill ν 4 fun r => ∑ s ∈ range 5, star s * ρ (s + r)
  let g : Row := fun t => s₀ * f t + s₁ * f (4 + t)
  let at' : Row := fun t => ∑ r ∈ range 4, res r * (upto (hot t (syms g t)) r + upto (hot (t + 1) (syms g (t + 1))) r)
  let last : Row := fun t => if t < 3 then at' t else ν + at' 0 + at' 1 + at' 2
  fun t => if t < 4 then fill s₀ 4 (fun i => last i + s₁ * last i) t else fill s₁ 4 (fun i => s₁ * last i) (t - 4)
/-- A payload `x` has the low bits `a₀, …, a₈` at 0 to 8, the borrow `b₄` at 9 (0 for a nonce) and the side at 10. The trim
gives `ν'` and `λ`. -/
def trim (ok ν : Bit) (x : Row) : Bit × Bit :=
  let Z := ok * ∏ i ∈ Ico 2 9, (1 + x i)
  let lone := Z * x 9 * (1 + x 0) * (1 + x 1)
  (ν + lone + Z * x 10 * (1 + x 0 * x 1), lone)

/-! ## The whole circuit -/

/-- The shape of a sorting: the number `J` of slots, the cap of a block, the levels between the root and the blocks from the
top down, and the caps on the first 1, 2, … children of the root. The root has one child more than this list has entries,
and `J` caps the whole. -/
structure Layout where
  (slots : ℕ) (pos : 0 < slots) (block : ℕ) (inner : List (ℕ × ℕ)) (starts : List ℕ)

namespace Layout
variable (T : Layout) (φ : Row) (pay : ℕ → Row)
/-- The number of blocks. The part has eight times as many places. -/
def size : ℕ := (T.starts.length + 1) * blocks T.inner
/-- The cap on the first `k + 1` children of the root. -/
def late (k : ℕ) : ℕ := T.starts.getD k T.slots
/-- Step 1: the count of block `b` of the flags `φ`. -/
def leaf (b : ℕ) : Row := count T.block fun t => φ (8 * b + t)
/-- Step 2: the prefixes of the root. -/
def root : ℕ → Row := prefixes T.late (node (T.leaf φ) T.inner)
/-- The count of all flags. -/
def total : Row := T.root φ (T.starts.length + 1)
/-- The sum of the entries of the total. -/
def ok : Bit := upto (T.total φ) T.slots
/-- Step 3: the count of the flags before block `b`, and the total after the last block. Under child `k` of the root the cap
is `J - 1`, or the cap on the first `k + 1` children if that is less. -/
def before (b : ℕ) : Row :=
  let k := b / blocks T.inner
  let cap := min (T.slots - 1) (T.late k)
  if b < T.size then offset (T.leaf φ) cap b T.inner (if k = 0 then unit else conv cap unit (T.root φ k)) else T.total φ
/-- Step 4: slot `j` is in use. -/
def nu (j : ℕ) : Bit := above T.slots (T.total φ) j
/-- Slot `j` reads block `b`. -/
def sel (j b : ℕ) : Bit := upto (T.before φ b) j + upto (T.before φ (b + 1)) j
/-- The rank inside the block. -/
def rank (j : ℕ) : Row := fill (T.nu φ j) (min T.block (j + 1)) fun r =>
  ∑ b ∈ range T.size, T.before φ b (j - r) * above T.block (T.leaf φ b) r
/-- The eight bits of `x` in the block of slot `j`. -/
def fetch (j : ℕ) (x : Row) : Row := fun t => ∑ b ∈ range T.size, T.sel φ j b * x (8 * b + t)
/-- The place inside the block. -/
def one (j : ℕ) : Row := pick (min T.block (j + 1)) (T.fetch φ j φ) (T.rank φ j) (T.nu φ j)
/-- The bits of the place of slot `j`. -/
def place (j : ℕ) : Row := fun i =>
  if i < 3 then ∑ t ∈ range 8 with t.testBit i, T.one φ j t else ∑ b ∈ range T.size with b.testBit (i - 3), T.sel φ j b
/-- The payload of slot `j`, where `pay p` is the payload of place `p`. -/
def got (j : ℕ) : Row := fun i => ∑ t ∈ range 8, T.one φ j t * T.fetch φ j (pay · i) t
/-- Step 5: `ν'`. -/
def live (j : ℕ) : Bit := (trim (T.ok φ) (T.nu φ j) (T.got φ pay j)).1
/-- `λ`, with `1 + ok` added in the first slot. -/
def mark (j : ℕ) : Bit := (trim (T.ok φ) (T.nu φ j) (T.got φ pay j)).2 + if j = 0 then 1 + T.ok φ else 0
end Layout

/-! ## What the rows stand for -/

/-- The binary digits of a number. -/
def bits (x : ℕ) : Row := fun i => if x.testBit i then 1 else 0
/-- The number of flags among the first `n` places. -/
def ones (φ : Row) (n : ℕ) : ℕ := #{i ∈ range n | φ i = 1}
/-- The flagged places of a part of `n` polynomials. -/
def flagged (n : ℕ) (φ : Row) : Finset (Fin (n * 256)) := {i | φ i = 1}
/-- The size in places and the cap of the nodes of each level, from the blocks up. -/
def levels (block : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(8, block)]
  | (m, c) :: L => levels block L ++ [(8 * (m * blocks L), c)]
/-- The sorting of `Statement.Values` with the caps of the layout. -/
def Layout.sorting (T : Layout) (n : ℕ) : Sorting n := tree n T.slots T.pos (levels T.block T.inner)
  ((List.range T.starts.length).map fun k => (8 * ((k + 1) * blocks T.inner), T.late k))
/-- `A = 512 (1 - side) + ∑ 2^i aᵢ - b₄`. It is the distance from the cut plus 512 (low part) or 511 (nonce). -/
def value (x : Row) : ℤ := 512 * (1 - (x 10).val) + ∑ i ∈ range 9, 2 ^ i * ((x i).val : ℤ) - (x 9).val
/-- The payload of the lone point: a borrow with nine zeros. -/
def Lone (x : Row) : Prop := x 9 = 1 ∧ ∀ i < 9, x i = 0
/-- The payload describes a near value of kind `k`: it has no borrow on side 1, and the zone is `3 ≤ A ≤ 1023` off the lone
point. -/
def Fits (x : Row) (k : Kind) : Prop :=
  (x 10 = 1 → x 9 = 0) ∧ (k = .lone ↔ Lone x) ∧ (k = .live ↔ ¬ Lone x ∧ 3 ≤ value x ∧ value x ≤ 1023)
/-- The design's layouts: blocks join by 2, 2, 2, 4 and 6 in the low part, by 2, 2, 2, 4 and 3 in the kept part, and by 2, 2,
4 and 4 in the fresh part. -/
def lowLayout : Layout := ⟨26, by decide, 8, [(4, 17), (2, 12), (2, 11), (2, 9)], [17, 20, 23, 25, 26]⟩
def keptLayout : Layout := ⟨17, by decide, 7, [(4, 14), (2, 11), (2, 10), (2, 8)], [14, 17]⟩
def freshLayout : Layout := ⟨15, by decide, 7, [(4, 12), (2, 9), (2, 8)], [12, 14, 15]⟩

/-! ## The claims -/

/-- **Symmetric forms.** For any `n` flags with count `N`, the joined forms are the elementary symmetric forms. The form of
degree `r` is the product of the digits of `N` at the places where `r` has a 1 (Lucas's theorem), and `hot` gives the row of
`N`. -/
def Symmetric : Prop := ∀ (f : Row) (n : ℕ),
  (∀ r, syms f n r = ∑ A ∈ powersetCard r (range n), ∏ t ∈ A, f t) ∧
  (∀ r w, r < 2 ^ w → syms f n r = ∏ i ∈ range w with r.testBit i, bits (ones f n) i) ∧
  ∀ d k, n ≤ d → hot d (syms f n) k = if ones f n = k then 1 else 0
/-- **A block.** The adder gives the digits of the count, and the row is that of the count, or zero above the cap. -/
def Block : Prop := ∀ f : Row, digits f = bits (ones f 8) ∧
  ∀ cap k, count cap f k = if ones f 8 = k ∧ k ≤ cap then 1 else 0
/-- **Caps.** For any fans and caps, `ok` is 1 exactly if the flagged places pass no cap. -/
def Capped : Prop := ∀ (n : ℕ) (T : Layout) (φ : Row), n * 256 = 8 * T.size →
  (T.ok φ = 1 ↔ ¬ (T.sorting n).Over (flagged n φ))
/-- **Slots.** If `ok` is 1, the count `N` is at most `J`, slot `j < N` has the place and payload of the flag of rank `j`, and
the other slots have zeros. `Nat.nth p j` is the number with `p` that has `j` such numbers below it. -/
def Sorted : Prop := ∀ (T : Layout) (φ : Row) (pay : ℕ → Row), T.ok φ = 1 → ones φ (8 * T.size) ≤ T.slots ∧
  ∀ j < T.slots, (j < ones φ (8 * T.size) →
      T.nu φ j = 1 ∧ T.place φ j = bits (Nat.nth (φ · = 1) j) ∧ T.got φ pay j = pay (Nat.nth (φ · = 1) j)) ∧
    (ones φ (8 * T.size) ≤ j → T.nu φ j = 0 ∧ T.place φ j = 0 ∧ T.got φ pay j = 0)
/-- **Overflow.** If `ok` is 0, no slot is in use or live, and the first slot alone is marked, for all payloads.
Places and payloads of slots are left open here. A slot may then fetch a sum of payloads, also of far places. -/
def Overflow : Prop := ∀ (T : Layout) (φ : Row) (pay : ℕ → Row), T.ok φ = 0 →
  ∀ j, T.nu φ j = 0 ∧ T.live φ pay j = 0 ∧ T.mark φ pay j = if j = 0 then 1 else 0
/-- **The trim.** In a slot in use, `λ` marks the lone point and `ν' = 1` exactly on the zone. An empty slot stays empty. -/
def Trim : Prop := (∀ x : Row, (x 10 = 1 → x 9 = 0) →
    ((trim 1 1 x).2 = 1 ↔ Lone x) ∧ ((trim 1 1 x).1 = 1 ↔ ¬ Lone x ∧ 3 ≤ value x ∧ value x ≤ 1023)) ∧
  trim 1 0 0 = (0, 0)
/-- **Kinds.** A payload whose `A` is the distance plus 512 or 511 fits the kind of a near value. For the low part it must
also have no borrow on side 1 and show the lone point. -/
def Kinds : Prop :=
  (∀ (w : Fq) (x : Row), kindW w ≠ .far → value x = distW w + 512 → (x 10 = 1 → x 9 = 0) → (kindW w = .lone ↔ Lone x) →
    Fits x (kindW w)) ∧
  ∀ (y : ℤ) (x : Row), kindY y ≠ .far → value x = distY y + 511 → x 9 = 0 → Fits x (kindY y)
/-- **The slots of a part.** Let the layout cover the part, let the flags be 1 exactly on the near places and let their payloads fit. If the part overflows, no slot
is live and the first alone is marked. Else the near place of rank `j` lies in slot `j` with its payload, the slot is live if
the value lies in the zone and marked if it is the lone point, and the other slots have zeros. -/
def Filled : Prop := ∀ (n : ℕ) (T : Layout) (l : Leak n) (φ : Row) (pay : ℕ → Row), n * 256 = 8 * T.size →
  (∀ i : Fin (n * 256), φ i = 1 ↔ i ∈ near l) → (∀ i ∈ near l, Fits (pay i) (l i).1) →
  ((T.sorting n).Over (near l) → ∀ j, T.live φ pay j = 0 ∧ T.mark φ pay j = if j = 0 then 1 else 0) ∧
  (¬ (T.sorting n).Over (near l) →
    (∀ i ∈ near l, let j := #{i' ∈ near l | i' < i}
      j < T.slots ∧ T.place φ j = bits i ∧ T.got φ pay j = pay i ∧
        (T.live φ pay j = 1 ↔ (l i).1 = .live) ∧ (T.mark φ pay j = 1 ↔ (l i).1 = .lone)) ∧
    ∀ j < T.slots, #(near l) ≤ j → T.place φ j = 0 ∧ T.got φ pay j = 0 ∧ T.live φ pay j = 0 ∧ T.mark φ pay j = 0)
open Classical in
/-- **Marks.** Slot `j` shows `λ + ν' [the table refuses x j]`, where `x j` is the shifted distance of its place if that is live,
and anything else if not. Under the premises of `Filled`, all slots show 0 exactly if the part does not overflow and no place is refused. -/
def SlotMarks : Prop := ∀ (n : ℕ) (T : Layout) (l : Leak n) (φ : Row) (pay : ℕ → Row) (x : ℕ → Fp), n * 256 = 8 * T.size →
  (∀ i : Fin (n * 256), φ i = 1 ↔ i ∈ near l) → (∀ i ∈ near l, Fits (pay i) (l i).1) →
  (∀ i, (l i).1 = .live → x #{i' ∈ near l | i' < i} = (l i).2) →
  ((∀ j < T.slots, T.mark φ pay j + T.live φ pay j * (if Table (x j) then 1 else 0) = 0) ↔ (T.sorting n).Clear l)
/-- **The design.** The three layouts cover their parts and have the caps of `design`. -/
def Design : Prop := (6 * 256 = 8 * lowLayout.size ∧ lowLayout.sorting 6 = design.low) ∧
  (3 * 256 = 8 * keptLayout.size ∧ keptLayout.sorting 3 = design.kept) ∧
  (2 * 256 = 8 * freshLayout.size ∧ freshLayout.sorting 2 = design.fresh)
end ExactSeeds.Sorter
