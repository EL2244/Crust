import Aggregate.Flat.Statement.DigestRing
import Aggregate.Registered.Statement.Trees

/-!
# The registered flat Moraine: the rounds over the two primes

The verifier holds no key. It holds the root of a tree whose rows are the values of the keys' columns at public points.
The prover claims the sums over the signers' keys, commits to a fold of the columns, and the verifier checks the fold at
random points of the tree. The second table also carries a record for each link row of the slots.
-/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Flat
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

/-! ## The statement -/

/-- The digits of the digest: log2 of the ciphertexts, the places of a digit, the error digits in a slot, the slots that
hold them, and the half and the weight of each group of 16 error digits. -/
structure Cut where
  (lc bd fr es : ℕ)
  weights : List (Fin 2 × ℕ)
/-- The digits for `2^n` slots. -/
def cutOf (n : ℕ) : Cut :=
  if n ≤ 10 then ⟨0, 7, 14, 10, [(0, 1), (0, 2 ^ 7), (0, 4000), (1, 1), (1, 2 ^ 7), (1, 2 ^ 14), (1, 2 ^ 21), (1, 65523616)]⟩
  else if n ≤ 12 then ⟨0, 7, 14, 10, [(0, 1), (0, 2 ^ 7), (0, 904), (1, 1), (1, 2 ^ 7), (1, 2 ^ 14), (1, 2 ^ 21), (1, 6340996)]⟩
  else ⟨1, 4, 25, 17, [(0, 1), (0, 2 ^ 4), (0, 2 ^ 8), (0, 2 ^ 12), (0, 30584)] ++ (List.range 8).map fun i => (1, 2 ^ (4 * i))⟩
namespace Cut
variable (c : Cut)
/-- Digit `g` of coefficient `u`. -/
def digit (L : ℕ → W) (g u : ℕ) : ℤ :=
  ∑ e ∈ range c.bd, if c.bd * g + e < 108 then 2 ^ e * Decode.plane L (planeAt (c.bd * g + e)) u else 0
/-- The count of error digits, and the ciphertext, the half and the weight of error digit `f`. -/
def errors : ℕ := 16 * 2 ^ c.lc * c.weights.length
@[inherit_doc errors]
def cipher (f : ℕ) : ℕ := f / 16 / c.weights.length
@[inherit_doc errors]
def dropped (f : ℕ) : Fin 2 × ℕ := c.weights.getD (f / 16 % c.weights.length) (0, 0)
end Cut

/-- What the verifier reads: log2 of the slots and of the long rows, the bits of a long sum, the queries to the list, the
count of signers, whether the digest is rounded, the index of each signer, and the shown polynomial of each ciphertext and half. -/
structure Pub where
  (n r top tq s : ℕ)
  rounded : Bool
  index : ℕ → ℕ
  shown : ℕ → Fin 2 → ℕ → ZMod p
/-- The registered list: for index `i` the 37 rows of 256 places, and the two polynomials of its digest matrix. -/
structure Keys where
  row : ℕ → ℕ → ℕ → ZMod 8380417
  mat : Fin 2 → ℕ → ℕ → ZMod p

namespace Pub
variable (P : Pub) (L : Keys)
/-- The digits, the slots in use, and the bits of an entry's place in its long row. -/
def cut : Cut := cutOf P.n
@[inherit_doc cut]
def slots : ℕ := P.s + if P.rounded then P.cut.es else 0
@[inherit_doc cut]
def e : ℕ := P.n + 6 - P.r
/-- The signers' keys, laid out for `2^(n+2)` link rows. -/
def flat : Flat.Pub where
  n := P.n
  r := P.n + 2
  s := P.s
  A j k m i := L.row (P.index j) (5 * k + m) i
  t j k i := -L.row (P.index j) (30 + k) i
  mu := 0
/-- The slot of signer `j` holds the nibbles whose transform is the last row of its key. -/
def Tr (j : ℕ) (z : ℕ → W) : Prop :=
  ∀ i < 256, L.row (P.index j) 36 i = transform (fun u => Decode.bits (Decode.blk z) 252 4 u) i
/-- The shown polynomials, with the weighted error digits, are the sums of the products of keys and digits. -/
def Opens (z : ℕ → ℕ → W) : Prop := ∀ ci < 2 ^ P.cut.lc, ∀ (h : Fin 2), ∀ v < 4096,
  P.shown ci h v + (∑ f ∈ range P.cut.errors,
    if P.rounded ∧ P.cut.cipher f = ci ∧ (P.cut.dropped f).1 = h ∧ f % 16 = v % 16 then
      (P.cut.dropped f).2 * P.cut.digit (Decode.blk (z (P.s + f / P.cut.fr))) (f % P.cut.fr) (v / 16) else 0 : ℤ) =
  ∑ j ∈ range P.s, ∑ t ∈ range 4096, L.mat h (P.index j) t *
    let d (a : ℕ) := P.cut.digit (Decode.blk (z j)) (a % 16 + 16 * ci) (a / 16)
    (if t ≤ v then d (v - t) else -d (v + 4096 - t) : ℤ)
/-- What these rounds enforce of the slots. -/
def Holds (z : ℕ → ℕ → W) : Prop := (∀ j < P.s, (P.flat L).Ring j (z j) ∧ P.Tr L j (z j)) ∧ P.Opens L z
/-- The sizes that occur. -/
def Ok : Prop := (P.n, P.r, P.top) ∈ [(6, 4, 68), (8, 5, 70), (10, 6, 70), (12, 7, 71), (14, 9, 71)] ∧ 1 ≤ P.s ∧
  P.slots ≤ 2 ^ P.n ∧ ∀ j < P.s, P.index j < 2 ^ P.n
end Pub

/-! ## The tree of the list -/

/-- The `len` bits from bit `start` on, of the integer with the words `w`. -/
def field (w : ℕ → ℕ) (start len : ℕ) : ℕ := ∑ a ∈ range len, if (w ((start + a) / 64)).testBit ((start + a) % 64) then 2 ^ a else 0
/-- The position that a word names, the reversal of 13 bits, and the points of a position. -/
def position (w : ℕ) : ℕ := 8192 * (w / 8192 % 1023) + w % 8192
@[inherit_doc position]
def turned (y : ℕ) : ℕ := ∑ i ∈ range 13, if y.testBit i then 2 ^ (12 - i) else 0
@[inherit_doc position]
def pointQ (x : ℕ) : ZMod 8380417 := 10 ^ (x / 8192 + 1023 * turned (x % 8192))
@[inherit_doc position]
def pointP (x : ℕ) : ZMod p := 3 ^ (x / 8192 + turned (x % 8192) * ((p - 1) / 8192))
/-- The rows of the tree hold the columns of the list at the points of their positions: 148 fields of 23 bits, then 128
fields of 41 bits. -/
def Keys.Tree (L : Keys) (n : ℕ) (leaf : ℕ → ℕ → ℕ) : Prop := ∀ x < 8192 * 1023,
  (∀ c < 148, (field (leaf x) (23 * c) 23 : ZMod 8380417) =
    ∑ z ∈ range (2 ^ (n + 6)), L.row (z / 64) (c / 4) (64 * (c % 4) + z % 64) * pointQ x ^ z) ∧
  ∀ (h : Fin 2), ∀ c < 64, (field (leaf x) (3404 + 41 * (64 * h + c)) 41 : ZMod p) =
    ∑ z ∈ range (2 ^ (n + 6)), L.mat h (z / 64) (64 * c + z % 64) * pointP x ^ z

/-! ## The rounds -/

variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G)

/-- The weight of place `i` of the transform, and the weight of coefficient `t` of a digest matrix. -/
def onPlace (ρ xu : ℕ → F) (i : ℕ) : F := eqR 8 ρ i * ∏ b ∈ range 8, (1 - xu b + xu b * algebraMap _ F (zeta i ^ 2 ^ b))
@[inherit_doc onPlace]
def onShift (ρ : G) (yu yg : ℕ → G) (t : ℕ) : G :=
  ∑ v ∈ range 4096, eqR 12 (cat 4 yg yu) v * if v + t < 4096 then ρ ^ (v + t) else -ρ ^ (v + t - 4096)

/-- The state before the second table: first draws, points, claimed values with their batching coins, the weights of the
13 segments, the two claims on the keys, the two targets of the records, and the factor of the digest. -/
structure Mid (F G : Type) where
  (ρ xs xu φ ph weight : ℕ → F)
  (ρ' : G)
  (ys yu yg ph' : ℕ → G)
  (cr cv : F)
  (cr' cv' S : G)
/-- What the rounds leave: the long sums, and the weights and points that fix the leaves of the product trees. -/
structure Out (F G : Type) extends Mid F G where
  V : ℕ → ℕ → ℕ
  (be₀ be₁ : F)
  (be₀' be₁' : G)
  xz : ℕ → F
  yz : ℕ → G

namespace Pub
variable (P : Pub)
/-- The rounds up to the second table. `g` is the nonce of the first draws. -/
def first (g : Option ℕ) : Prot (Mid F G) :=
  drawn g ((Fin P.n → Fin A.draws → Word) × (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word)) fun d =>
  let tf := point (A.draw ∘ d.1)
  let ρ := point (A.draw ∘ d.2.1)
  let ρ' := B.draw d.2.2
  (bothRounds A B none (fun k c m₁ m₂ x => c - tf k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range P.n).reverse ((0, 0),
    ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) * ∑ v ∈ range 4096,
      ρ' ^ v * (algebraMap _ G (P.shown ci 0 v) + B.x * algebraMap _ G (P.shown ci 1 v)), 0)).bind fun a =>
  (bothRounds A B none (fun _ => after) (List.range 8).reverse ((a.1.1, 0), a.2.1, 0)).bind fun b =>
  (digitRounds B (List.range (4 + P.cut.lc)).reverse (b.2.1, 0)).bind fun c =>
  send ((Fin 7 → Fin A.reads → Word) × (Fin B.reads → Word)) fun m => draw (Fin 7 → Fin A.draws → Word) fun f =>
  let key := point (A.read ∘ m.1)
  let φ := point (A.draw ∘ f)
  let all := ∑ i ∈ range 256, onPlace ρ b.1.2 i
  let w (k : ℕ) : F := if k < 6 then key k else if k < 12 then -all * algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ (k - 6)
    else -all * A.x ^ 6
  let set := ∑ j ∈ range P.s, eqR P.n a.1.2 j
  (digitRounds B (List.range' 2 4).reverse (B.read m.2, 0)).bind fun o =>
  (bothRounds A B none (fun _ => after) (List.range 2).reverse ((∑ k ∈ range 7, φ k * key k, 0), o)).map fun t =>
  ⟨ρ, a.1.2, b.1.2, φ, t.1.2, w, ρ', a.2.2, b.2.2, c.2, t.2.2, t.1.1,
    b.1.1 + 524091 * set * ∑ k ∈ range 5, key k - set * ∑ k ∈ range 6, w (6 + k) - A.x ^ 6 * eqR 8 b.1.2 0 * key 6,
    t.2.1, c.1, (∑ ci ∈ range (2 ^ P.cut.lc), eqR P.cut.lc (fun k => c.2 (4 + k)) ci * B.x ^ (2 * ci)) * B.read m.2 -
      (∑ u ∈ range 256, eqR 8 b.2.2 u * ρ' ^ (16 * u)) * ∑ f ∈ range P.cut.errors, if P.rounded then
        eqR P.n a.2.2 (P.s + f / P.cut.fr) * eqR (4 + P.cut.lc) c.2 (f % P.cut.fr) * (P.cut.dropped f).2 *
          B.x ^ ((P.cut.dropped f).1.val + 2 * P.cut.cipher f) * ρ' ^ (f % 16) else 0⟩
@[inherit_doc first]
def firstSteps (g : Option ℕ) : List Step :=
  let w (n : ℕ) := Decode.pi n Decode.word
  let both (k : ℕ) := (List.range k).flatMap fun _ =>
    [Step.msg (((w A.reads).pair (w A.reads)).pair ((w B.reads).pair (w B.reads))), .draw ((w A.draws).pair (w B.draws))]
  let one (k : ℕ) := (List.range k).flatMap fun _ => [Step.msg ((w B.reads).pair (w B.reads)), .draw (w B.draws)]
  drawnStep g ((Decode.pi P.n (w A.draws)).pair ((Decode.pi 8 (w A.draws)).pair (w B.draws))) :: (both P.n ++ (both 8 ++
    (one (4 + P.cut.lc) ++ .msg ((Decode.pi 7 (w A.reads)).pair (w B.reads)) :: .draw (Decode.pi 7 (w A.draws)) :: (one 4 ++ both 2))))

/-- The draws that name the queries to the list and weigh them. -/
abbrev Query : Type := (Fin P.tq → Word) × (Fin A.draws → Word) × (Fin B.draws → Word)
@[inherit_doc Query]
def queryDec : Decode (P.Query A B) := (Decode.pi P.tq Decode.word).pair ((Decode.pi A.draws Decode.word).pair (Decode.pi B.draws Decode.word))
/-- The weight of column `c` of the list in the fold. -/
def foldWeight (o : Mid F G) (c : ℕ) : F :=
  (if c / 4 < 30 then o.φ (c / 4 % 5) * A.x ^ (c / 4 / 5) else if c / 4 < 36 then o.φ 5 * A.x ^ (c / 4 - 30) else o.φ 6) *
    eqR 2 o.ph (c % 4)
/-- The rounds after the queries, on the opened rows. -/
def second (o : Mid F G) (d : P.Query A B) (rows : Fin P.tq → ℕ → ℕ) : Prot (Out F G) :=
  let γ := A.draw d.2.1
  let γ' := B.draw d.2.2
  (bothRounds A B none (fun _ => after) (List.range (P.n + 6)).reverse
    ((o.cr + ∑ i, γ ^ (i.val + 1) * ∑ c ∈ range 148, foldWeight A o c * (field (rows i) (23 * c) 23 : F) +
      γ ^ (P.tq + 1) * o.cv, 0),
    o.cr' + ∑ i, γ' ^ (i.val + 1) * ∑ c ∈ range 64, eqR 6 o.ph' c *
      ((field (rows i) (3404 + 41 * c) 41 : G) + B.x * (field (rows i) (3404 + 41 * (64 + c)) 41 : G)) +
      γ' ^ (P.tq + 1) * o.cv', 0)).bind fun t =>
  send ((Fin (2 ^ P.r) → Fin 14 → Word) × (Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word)) fun v =>
  let V (y k : ℕ) : ℕ := (point (point v.1 y) k).val + if 9 ≤ k then
    2 ^ 64 * field (fun i => (point v.2 i).val) ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0
  let xz := t.1.2
  let yz := t.2.2
  check (∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => xz (P.e + k)) y * A.of (V y) = t.1.1) <|
  check (∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => yz (P.e + k)) y * B.of (fun k => V y (9 + k)) = t.2.1) <|
  ret { o with
    V := V, xz := xz, yz := yz
    be₀ := (∑ i ∈ range 256, eqR 8 (cat 6 xz o.ph) i * onPlace o.ρ o.xu i) *
      (∑ j ∈ range P.s, eqR P.n o.xs j * eqR P.n (fun k => xz (6 + k)) (P.index j)) + ∑ i, γ ^ (i.val + 1) *
      ∏ b ∈ range (P.n + 6), (1 - xz b + xz b * algebraMap _ F (pointQ (position (d.1 i)) ^ 2 ^ b))
    be₀' := (∑ i ∈ range 4096, eqR 12 (cat 6 yz o.ph') i * onShift o.ρ' o.yu o.yg i) *
      (∑ j ∈ range P.s, eqR P.n o.ys j * eqR P.n (fun k => yz (6 + k)) (P.index j)) + ∑ i, γ' ^ (i.val + 1) *
      ∏ b ∈ range (P.n + 6), (1 - yz b + yz b * algebraMap _ G (pointP (position (d.1 i)) ^ 2 ^ b))
    be₁ := γ ^ (P.tq + 1) * ∑ y ∈ range (2 ^ (P.n + 2)),
      eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) y * eqR (P.n + 6) xz (16 * y)
    be₁' := γ' ^ (P.tq + 1) * o.S * ∑ y ∈ range (2 ^ (P.n + 2)),
      eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) y * eqR (P.n + 6) yz (16 * y) }
@[inherit_doc second]
def secondSteps : List Step :=
  let w (n : ℕ) := Decode.pi n Decode.word
  ((List.range (P.n + 6)).flatMap fun _ =>
    [Step.msg (((w A.reads).pair (w A.reads)).pair ((w B.reads).pair (w B.reads))), .draw ((w A.draws).pair (w B.draws))]) ++
  [.msg ((Decode.pi (2 ^ P.r) (w 14)).pair (w ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64)))]

/-! ## What the sums should be -/

/-- The integer that a set bit at leaf `l` of a slot row adds to coordinate `t` of the row's sums. -/
def onSlots (o : Mid F G) (l t : ℕ) : ℕ :=
  let x := l / 4 % 64
  let π := l % 4 + 4 * (l / 256)
  if x < 16 * ((P.slots + 2 ^ (P.n - 2) - 1) / 2 ^ (P.n - 2)) then
    if t < 9 then (if π < 252 then part π else some (12, 2 ^ (π - 252))).elim 0 fun a =>
      a.2 * A.coord (o.weight a.1 * eqR 6 (cat 4 o.xu fun k => o.xs (P.n - 2 + k)) x) t
    else ((List.range 108).find? fun i => planeAt i = π).elim 0 fun i => 2 ^ (i % P.cut.bd) *
      B.coord (eqR (4 + P.cut.lc) o.yg (i / P.cut.bd) * eqR 6 (cat 4 o.yu fun k => o.ys (P.n - 2 + k)) x) (t - 9)
  else 0
/-- What the product trees read. A place below `2^e` serves an entry, and a later one a record. -/
def rows (u : Out F G) : Rows where
  r := P.r
  hx := P.e - 4
  V := u.V
  planes := P.onSlots A B u.toMid
  block x β t :=
    if β = 0 then A.coord (if x < 2 ^ P.e then u.be₀ * eqR P.e u.xz x
      else u.be₁ * eqR (P.e - 4) (fun k => u.xz (4 + k)) (x - 2 ^ P.e)) t
    else B.coord (2 ^ (14 * (β - 1)) * if x < 2 ^ P.e then u.be₀' * eqR P.e u.yz x
      else u.be₁' * eqR (P.e - 4) (fun k => u.yz (4 + k)) (x - 2 ^ P.e)) t

/-- The claims before the second table are those of the list and the slots. -/
def True (L : Keys) (z : ℕ → ℕ → W) (o : Mid F G) : Prop :=
  let sums (y t : ℕ) := ∑ j ∈ range 256, ∑ l ∈ range 64, if (P.flat L).data z j y l then P.onSlots A B o (64 * j + l) t else 0
  (o.cr = ∑ j ∈ range P.s, eqR P.n o.xs j * ∑ l ∈ range 64, (∑ h ∈ range 4, eqR 2 o.ph h * onPlace o.ρ o.xu (l + 64 * h)) *
      ∑ c ∈ range 148, foldWeight A o c * algebraMap _ F (L.row (P.index j) (c / 4) (64 * (c % 4) + l)) ∧
    o.cv = ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) y * A.of (sums y)) ∧
  o.cr' = ∑ j ∈ range P.s, eqR P.n o.ys j * ∑ l ∈ range 64,
      (∑ h ∈ range 64, eqR 6 o.ph' h * onShift o.ρ' o.yu o.yg (l + 64 * h)) * ∑ c ∈ range 64, eqR 6 o.ph' c *
        (algebraMap _ G (L.mat 0 (P.index j) (64 * c + l)) + B.x * algebraMap _ G (L.mat 1 (P.index j) (64 * c + l))) ∧
    o.cv' = o.S * ∑ y ∈ range (2 ^ (P.n + 2)),
      eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) y * B.of fun t => sums y (9 + t)
end Pub

/-- The chance that one query misses a false fold. -/
def miss (n : ℕ) : ℚ := (2 ^ (n + 6) - 1) * ((2 ^ 51 / 1023 + 1 : ℕ) : ℚ) / 2 ^ 64

/-- If the slots break the relation on the registered keys, the first rounds leave a false claim. From a false claim,
and on the true tree of the list, the later rounds leave a false record or a false long sum in each second table. -/
def RoundsSound : Prop := ∀ {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G]
  (A : Flat.Ext F) (B : Flat.Ext G) (P : Pub) (L : Keys) (z : ℕ → ℕ → W) (κ : ℚ), A.Ok 8380417 7 → B.Ok p 4 → A.d = 9 → B.d = 5 →
  A.x ^ 9 = 2 → B.x ^ 5 = 2 → P.Ok → 2 * A.ε ≤ κ → 2 * B.ε ≤ κ →
  (∀ g, (∀ a ∈ g, a ≤ 56) → (P.n + 8) * A.ε * passing g ≤ κ → 4095 * B.ε * passing g ≤ κ → ¬ P.Holds L z →
    Doomed (ENNReal.ofReal κ) (P.True A B L z) (P.first A B g)) ∧
  ∀ g leaf c o, g ≤ 56 → (miss P.n ^ P.tq + (P.tq + 1) * max A.ε B.ε) * Iop.pass g ≤ κ → L.Tree P.n leaf →
    ¬ P.True A B L z o → Doomed (ENNReal.ofReal κ)
      (fun u => (∀ y t, u.V y t < 2 ^ P.top) → (P.rows A B u).Summed z c)
      (ground g (P.Query A B) fun d => P.second A B o d fun i => leaf (position (d.1 i)))

end Aggregate.Registered
