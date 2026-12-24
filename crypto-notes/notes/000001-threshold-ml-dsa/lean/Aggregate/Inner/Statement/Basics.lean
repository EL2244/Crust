import Aggregate.Outer.Statement.Layout
/-! # The inner proof's rounds after the commitment to O1, cut into parts

This module defines the two primes of the ring check, the fields `F`, and the elements that `readF` and `chalF` make
from words, as `ReadF` and `ChalF` do in section 1 of specs/aggregate-inner-proof.md. It then defines the groups,
lists, claims, samples and links of sections 4 to 11 there, and a structure `Parts` that cuts the rounds after the
commitment to `O1` into the ring check, the arithmetic table with the link, link 1, the Boolean half and the opening.
Five claims leave and none is on a message table, as for inner proofs on one message. For each part the module states the soundness that the part owes and, as a control, that some prover
passes it on the honest table. The closing statements claim soundness of all the rounds over the pairs of lists, give
its control, and bound by the Johnson bound the list of tables near a received word. -/

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner

/-- The prime of each half: `prime 0` is q = 8,380,417 and `prime 1` is q' = 8,257,537. -/
def prime : Fin 2 → ℕ := ![8380417, 8257537]

/-- The field `F π` of polynomials over the integers modulo `prime π`, reduced by X^9 - 2. It is the field F_hf of section
1 of specs/aggregate-inner-proof.md. -/
abbrev F (π : Fin 2) : Type := AdjoinRoot (X ^ 9 - C 2 : (ZMod (prime π))[X])

/-- The bound e_hf on the largest mass of a `ChalF` value in half `π`. It equals (ceil(2^46 / q_hf) / 2^46)^9, since each
of the nine coordinates reduces a 46-bit integer modulo q_hf. -/
def eps (π : Fin 2) : ℚ := ((⌈(2 : ℚ) ^ 46 / prime π⌉ : ℤ) / 2 ^ 46) ^ 9

section Words
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The word `w` read as an integer below 2^64. Bit z of the integer is bit z of `w` in the basis `β`. -/
noncomputable def wordNat (w : K) : ℕ := ∑ z : Fin 64, 2 ^ (z : ℕ) * (bit β w z).val

/-- The limb of half-word `h` of the word `w`. It is the low 23 bits of the 32-bit half-word that starts at bit 32 h. -/
noncomputable def limb (w : K) (h : ℕ) : ℕ := wordNat β w / 2 ^ (32 * h) % 2 ^ 23

/-- The element of `F π` that `ReadF` reads from the words `ws`. Coordinate t is the limb of half-word t mod 2 of word t
div 2, taken modulo the prime of the half. -/
noncomputable def readF (π : Fin 2) (ws : ℕ → K) : F π :=
  ∑ t ∈ range 9, (limb β (ws (t / 2)) (t % 2) : F π) * AdjoinRoot.root _ ^ t

/-- The element of `F π` that `ChalF` makes from nine drawn words `ws`. Coordinate t is lo + 2^23 hi modulo the prime of
the half, where lo and hi are the limbs of the two half-words of word t. -/
noncomputable def chalF (π : Fin 2) (ws : ℕ → K) : F π :=
  ∑ t ∈ range 9, ((limb β (ws t) 0 + 2 ^ 23 * limb β (ws t) 1 : ℕ) : F π) * AdjoinRoot.root _ ^ t

end Words

/-- The clear items of the ring check as words: word w of item i in half π. The bits of `s` are left out, since the check
writes them itself, so item 0 is the draw `wr`. -/
abbrev Items (K : Type) : Type := Fin 2 → ℕ → ℕ → K

/-- A table of a group, where `T c k` is word k of column c. The same type holds a committed word, where `f x c` is column
c of row x. -/
abbrev Tab (K : Type) : Type := ℕ → ℕ → K

/-- The shape of a group of the opening. `kappa` counts column bits, `logMsg` row bits, and `rate` fixes the rate 2^-rate.
`agree` is the agreement that the analysis uses for lists, and no check reads it. -/
structure Group where
  (kappa logMsg rate agree : ℕ)

/-- The table `T` lies on the columns `ids` of the group `g`. Every word outside these columns, or at a row from 2^logMsg
on, is zero. -/
def On {K : Type} [Zero K] (g : Group) (ids : Finset ℕ) (T : Tab K) : Prop :=
  ∀ c k, c ∉ ids ∨ 2 ^ g.logMsg ≤ k → T c k = 0

/-- The list of the committed word `f`: all tables on the columns `ids` whose encoding agrees with `f` on at least `agree`
rows. A row agrees if `Enc` of each column in `ids` at `cm x` equals the word's entry in that column. -/
def listAt {K : Type} [Field K] (cm : ℕ → K) (g : Group) (ids : Finset ℕ) (f : Tab K) :
    Set (Tab K) :=
  {T | On g ids T ∧ g.agree ≤
    Set.ncard {x : Fin (2 ^ (g.logMsg + g.rate)) | ∀ c ∈ ids, enc g.logMsg (T c) (cm x) = f x c}}

/-- The word `f` commits the table `T`. For each row x below 2^(logMsg + rate) and each column c in `ids`, entry c of row
x is `Enc` of column c at `cm x`. -/
def Commits {K : Type} [Field K] (cm : ℕ → K) (g : Group) (ids : Finset ℕ) (T f : Tab K) : Prop :=
  ∀ x < 2 ^ (g.logMsg + g.rate), ∀ c ∈ ids, f x c = enc g.logMsg (T c) (cm x)

/-- The part of the table `T` on the columns `ids`. Every other column is zero. -/
def only {K : Type} [Zero K] (ids : Finset ℕ) (T : Tab K) : Tab K :=
  fun c k => if c ∈ ids then T c k else 0

/-- The committed word of group 1, joined from the words of `O2` and `O3`. Columns in `ids` come from `f₂`, and all other
columns from `f₃`. -/
def joinWords {K : Type} (ids : Finset ℕ) (f₂ f₃ : Tab K) : Tab K :=
  fun x c => if c ∈ ids then f₂ x c else f₃ x c

/-- Word `j` of slot `i` in the table `a` of `O1`. It sits in column j div 2^lr0, at row i + 2^n (j mod 2^lr0). -/
def slot {K : Type} (n lr0 : ℕ) (a : Tab K) (i j : ℕ) : K :=
  a (j / 2 ^ lr0) (i + 2 ^ n * (j % 2 ^ lr0))

/-- A claim on a group's table. `wcol` weighs columns, `wbit` weighs bits, `prow` is the row point, and `val` is the
stated value. -/
structure Claim (E : Type) where
  (wcol wbit prow : ℕ → E)
  val : E

/-- The one claim on group 0, whose weights are points. `pcol` is the column point, `pbit` the bit point, `prow` the row
point, and `val` the value. -/
structure PointClaim (E : Type) where
  (pcol pbit prow : ℕ → E)
  val : E

/-- A claim of a link on the plane blocks of the slots. `pl` is the slot point, `wt b j` weighs bit b of word 7168 + j,
and `val` is the value. -/
structure Link (E : Type) where
  pl : ℕ → E
  wt : ℕ → ℕ → E
  val : E

/-- A claim that leaves the inner proof, on a fixed table. `ty` names the table: 0 for `T` with `Kc` (tables 8 and 9), and
1 to 4 for `gamma`, `beta`, `alpha` and `omega`. `pr` and `pc` are the row and column points, and `val` is the value. -/
structure Leaving (E : Type) where
  ty : Fin 5
  (pr pc : ℕ → E)
  val : E

/-- The five fixed tables that claims leave on. `rb` and `cb` give each table's counts of row bits and column bits, and
`tab` gives its entries. -/
structure Data (E : Type) where
  (rb cb : Fin 5 → ℕ)
  tab : Fin 5 → ℕ → ℕ → E

/-- The claims that the arithmetic table's rounds and the link hand on (sections 6 and 7 of specs/aggregate-inner-proof.md). `link0` is link 0 on the plane
block, `onC2` the link's claim on `O2`, `onC3` the six claims on `O3`,
and `wires` the claims on `gamma`, `beta`, `alpha` and `omega`. -/
structure Machine (E : Type) where
  link0 : Link E
  onC2 : Claim E
  onC3 : Fin 6 → Claim E
  wires : Fin 4 → Leaving E

section Holds
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Bit `b` of the word `w`, as 0 or 1 in `E`. -/
noncomputable def bitE (w : K) (b : Fin 64) : E := if bit β w b = 1 then 1 else 0

/-- The claim `c` is true of the table `T`. The sum over columns below 2^kappa, bits b and rows k below 2^logMsg of
wcol(col) wbit(b) eq(prow, k) bit_b(word k of column col) equals `val`. -/
def Claim.Holds (g : Group) (c : Claim E) (T : Tab K) : Prop :=
  ∑ col ∈ range (2 ^ g.kappa), ∑ b : Fin 64, ∑ k ∈ range (2 ^ g.logMsg),
    c.wcol col * c.wbit b * eqv g.logMsg c.prow k * bitE β (T col k) b = c.val

/-- `PointClaim.Holds β g c T` says that the claim `c` is true of the table `T` of group `g`. It is `Claim.Holds` with the
column weight eq at `c.pcol` over `g.kappa` coordinates, the bit weight eq at `c.pbit` over 6 coordinates, the row
point `c.prow` and the value `c.val`. -/
def PointClaim.Holds (g : Group) (c : PointClaim E) (T : Tab K) : Prop :=
  Claim.Holds β g ⟨eqv g.kappa c.pcol, eqv 6 c.pbit, c.prow, c.val⟩ T

/-- The link `l` is true of the table `a` of `O1`. The sum over slots i below 2^n, words j below 2^logLen and bits b of
eq(pl, i) wt(b, j) bit_b(word 7168 + j of slot i) equals `val`. -/
def Link.Holds (n lr0 logLen : ℕ) (l : Link E) (a : Tab K) : Prop :=
  ∑ i ∈ range (2 ^ n), ∑ j ∈ range (2 ^ logLen), ∑ b : Fin 64,
    eqv n l.pl i * l.wt b j * bitE β (slot n lr0 a i (7168 + j)) b = l.val

/-- The leaving claim `c` is true of the fixed tables `D`. The extension of table `ty` at the row point `pr` and the
column point `pc` equals `val`. -/
def Leaving.Holds (D : Data E) (c : Leaving E) : Prop :=
  ∑ x ∈ range (2 ^ D.rb c.ty), ∑ y ∈ range (2 ^ D.cb c.ty),
    eqv (D.rb c.ty) c.pr x * eqv (D.cb c.ty) c.pc y * D.tab c.ty x y = c.val

/-- The sample of `O1` from section 4 of specs/aggregate-inner-proof.md. It states that the sum over slots i below 2^`n`
and words j below 2^13 of eq(`p` on its first `n` coordinates, i) times eq(`p` from coordinate `n` on, j) times word j
of slot i of the table `a`, mapped into `E`, equals `v`. -/
def Sample1 [Algebra K E] (n lr0 : ℕ) (p : ℕ → E) (v : E) (a : Tab K) : Prop :=
  ∑ i ∈ range (2 ^ n), ∑ j ∈ range (2 ^ 13),
    eqv n p i * eqv 13 (fun k => p (n + k)) j * algebraMap K E (slot n lr0 a i j) = v

/-- The claim of `Sample` on group 1, at the drawn point `pt` with value `v`. The column weight is eq at the kappa - 1
column coordinates of `pt`, followed by the top coordinate `o` (0 for `O2`, 1 for `O3`). The bit weight is eq at the
six bit coordinates after the row coordinates, and the row point is `pt`. -/
def sample (g : Group) (o : E) (pt : ℕ → E) (v : E) : Claim E :=
  ⟨eqv g.kappa fun k => if k < g.kappa - 1 then pt (g.logMsg + 6 + k) else o,
    eqv 6 fun k => pt (g.logMsg + k), pt, v⟩

end Holds

/-- A run of `m` draws as a point, coordinate 0 first. Coordinates from `m` on are zero. -/
def point {E : Type} [Zero E] {m : ℕ} (d : Fin m → E) : ℕ → E :=
  fun k => if h : k < m then d ⟨k, h⟩ else 0

/-- For one size class and one statement, `Parts` holds the basis `β` that gives the bits of a word, the map `cm` from row
indices to the points of the code, the count `n` of slot bits, the number `lr0` (each column of O1 holds 2^lr0 words
of each slot), the groups `g₀` and `g₁`, the columns `ids₁`, `ids₂` and `ids₃` of O1, O2 and O3, and the fixed tables
`data`. Its protocols are `frontA` (the ring check up to phi), `frontB` (the ring check after the sample of O2),
`machine` (section 6 of specs/aggregate-inner-proof.md after the sample of O3, with the link of section 7), `link1`
(the draw of link 1, which ties the digest words to O1), `boolean` (section 8) and `opening` (section 9). Its
predicates are free fields that `Parts.Sound` constrains, and they stand for a true count s (`Count`), a good table of
O1 (`Good`), the ring and digest equations (`Ring`), the match of the digest words with O1 (`Tie`), the slot circuit (`Circuit`),
check 1 with a true value batched by phi (`Middle`), the four checks of section 5 (`Checks`) and true rows of the
arithmetic table (`Rows`). -/
structure Parts (K E : Type) [Field K] [Algebra (ZMod 2) K] where
  β : Module.Basis (Fin 64) (ZMod 2) K
  cm : ℕ → K
  (n lr0 : ℕ)
  (g₀ g₁ : Group)
  (ids₁ ids₂ ids₃ : Finset ℕ)
  data : Data E
  frontA : Prot (Items K)
  frontB : Items K → Prot (Items K)
  machine : Items K → Prot (Machine E)
  link1 : Prot (Link E)
  boolean : Link E → Link E → (ℕ → E) → E → Prot (PointClaim E × Leaving E)
  opening : Tab K → Tab K → PointClaim E → (Fin 9 → Claim E) → Prot Unit
  Count : Prop
  (Good Ring Tie Circuit : Tab K → Prop)
  Middle : Items K → Tab K → Prop
  (Checks Rows : Items K → Tab K → Tab K → Prop)

namespace Parts
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
  (P : Parts K E)

/-- The nine claims of group 1 in order. They are the sample of `O2`, the sample of `O3`, the link's claim on `O2`, and
the six claims on `O3`. -/
def nine (s₂ s₃ : Claim E) (m : Machine E) : Fin 9 → Claim E :=
  Fin.cons s₂ (Fin.cons s₃ (Fin.cons m.onC2 m.onC3))

/-- The rounds that follow the commitment `f₁` to `O1` draw and answer the sample of `O1`, run `frontA`, take the word of
`O2` and its sample, run `frontB`, and take the word of `O3` and its sample. They then run `machine`, `link1`,
`boolean` and `opening`, which takes `f₁` with the Boolean half's claim on group 0, and the joined word of `O2` and
`O3` with the nine claims of group 1. The output is the Boolean half's leaving claim followed by the four claims in
`wires` (on the three wirings and on omega). -/
noncomputable def tree (f₁ : Tab K) : Prot (List (Leaving E)) :=
  draw (Fin (P.n + 13) → E) fun p₁ => send E fun v₁ =>
  P.frontA.bind fun t₀ =>
  send (Tab K) fun f₂ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₂ =>
  send E fun v₂ =>
  (P.frontB t₀).bind fun t =>
  send (Tab K) fun f₃ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₃ =>
  send E fun v₃ =>
  (P.machine t).bind fun m =>
  P.link1.bind fun l₁ =>
  (P.boolean m.link0 l₁ (point p₁) v₁).bind fun o =>
  (P.opening f₁ (joinWords P.ids₂ f₂ f₃) o.1
    (nine (sample P.g₁ 0 (point p₂) v₂) (sample P.g₁ 1 (point p₃) v₃) m)).bind fun _ =>
  ret (o.2 :: List.ofFn m.wires)

/-- All claims that the machine hands on are true. Link 0 holds on the table `a` of `O1` over 2^10 words, and the claims
on `O2` and `O3` hold on group 1's table `b`. The four claims in `wires` (on the three wirings and on omega) hold on
the fixed tables. -/
def MachineTrue (m : Machine E) (a b : Tab K) : Prop :=
  m.link0.Holds P.β P.n P.lr0 10 a ∧ m.onC2.Holds P.β P.g₁ b ∧
    (∀ i, (m.onC3 i).Holds P.β P.g₁ b) ∧ ∀ i, (m.wires i).Holds P.data

/-- The claim owed by the ring check up to the draw of phi (section 5 of specs/aggregate-inner-proof.md). If `Count`
holds, then for every table `a` of `O1` on which `Ring` fails, `frontA` is `Doomed` with error `κ` against items `t`
on which `Middle t a` holds. -/
def FrontAOk (κ : ℚ) : Prop :=
  P.Count → ∀ a, ¬ P.Ring a → Doomed (ENNReal.ofReal κ) (fun t => P.Middle t a) P.frontA

/-- The claim owed by the rest of the ring check: the queries to the key table, `mq` and the rounds on keys. If `Count`
holds, then for all items `t`, every table `a` of `O1` and every table `c` on the columns `ids₂`, if `Middle t a`
fails then `frontB t` is `Doomed` with error `κ` against items on which `Checks` holds for `a` and `c`. -/
def FrontBOk (κ : ℚ) : Prop :=
  P.Count → ∀ t a c, On P.g₁ P.ids₂ c → ¬ P.Middle t a →
    Doomed (ENNReal.ofReal κ) (fun t' => P.Checks t' a c) (P.frontB t)

/-- The claim that a true arithmetic table gives the four checks of section 5 of specs/aggregate-inner-proof.md. If
`Count` holds and `Rows t a b` holds, then `Checks t a` holds on the part of `b` on the columns `ids₂`. -/
def StepOk : Prop := P.Count → ∀ t a b, P.Rows t a b → P.Checks t a (only P.ids₂ b)

/-- The soundness owed by the arithmetic table's rounds and the link. Assume `Count`, and take items `t`, a table `a` of
`O1` and a table `b` of group 1 on the columns of `O2` and `O3`. If `Rows` fails on them, `machine t` is doomed at
error `κ` against `MachineTrue`. So each round leaves doom with chance at most `κ`, and a doomed end refuses or hands
on some false claim. -/
def MachineOk (κ : ℚ) : Prop :=
  P.Count → ∀ t a b, On P.g₁ (P.ids₂ ∪ P.ids₃) b → ¬ P.Rows t a b →
    Doomed (ENNReal.ofReal κ) (fun m => P.MachineTrue m a b) (P.machine t)

/-- The machine refuses a false count, as the product check of step R7 in section 6 of specs/aggregate-inner-proof.md
does. If `Count` fails, then for all items `t` the protocol `machine t` is doomed at error `κ`, whatever its output.
So each round leaves doom with chance at most `κ`, and a doomed end refuses. -/
def CountOk (κ : ℚ) : Prop :=
  ¬ P.Count → ∀ t, Doomed (ENNReal.ofReal κ) (fun _ => True) (P.machine t)

/-- The claim owed by link 1 of section 7 of specs/aggregate-inner-proof.md. For every table `a` of `O1` on which `Tie`
fails, `link1` is `Doomed` with error `κ` against links that hold on `a` with 9 word coordinates. -/
def LinkOneOk (κ : ℚ) : Prop :=
  ∀ a, ¬ P.Tie a → Doomed (ENNReal.ofReal κ) (fun l => l.Holds P.β P.n P.lr0 9 a) P.link1

/-- The claim owed by the Boolean half of section 8 of specs/aggregate-inner-proof.md, at the error `κ₀` of one table.
For links `l₀`, `l₁`, a point `p`, a value `v` and a table `a` of `O1`, it assumes that `Circuit a`, link 0 with 10
word coordinates, link 1 with 9, or the sample `Sample1` fails. Then `boolean l₀ l₁ p v` is `Doomed` with error `κ₀`
against outputs whose group 0 claim holds on `a` and whose leaving claim holds on `data`. -/
def BooleanOk (κ₀ : ℚ) : Prop :=
  ∀ l₀ l₁ p v a, ¬ (P.Circuit a ∧ l₀.Holds P.β P.n P.lr0 10 a ∧ l₁.Holds P.β P.n P.lr0 9 a ∧
      Sample1 P.n P.lr0 p v a) →
    Doomed (ENNReal.ofReal κ₀) (fun o => o.1.Holds P.β P.g₀ a ∧ o.2.Holds P.data)
      (P.boolean l₀ l₁ p v)

/-- The claim owed by the opening of section 9 of specs/aggregate-inner-proof.md. Take committed words `f₁` of group 0
and `f` of group 1, a claim `c` and nine claims `cs`. If every pair of a table in the list of `f₁` and a table in the
list of `f` makes `c` or some claim of `cs` false, then the opening is `Doomed` with error `κ`, so it refuses. -/
def OpeningOk (κ : ℚ) : Prop :=
  ∀ f₁ f c cs, (∀ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, ∀ b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) f,
      ¬ (c.Holds P.β P.g₀ a ∧ ∀ i, (cs i).Holds P.β P.g₁ b)) →
    Doomed (ENNReal.ofReal κ) (fun _ => True) (P.opening f₁ f c cs)

/-- The claim that the three conditions make a table good. If `Count` holds and a table `a` of `O1` satisfies `Ring`,
`Tie` and `Circuit`, then `Good a` holds. -/
def GoodOk : Prop := P.Count → ∀ a, P.Ring a → P.Tie a → P.Circuit a → P.Good a

/-- The layout of the two groups of section 9 of specs/aggregate-inner-proof.md. It requires `lr0` <= 13, and group 0 has
`13 - lr0` column bits and `n + lr0` row bits, with its columns `ids₁` in range. Group 1 has at least one column bit,
the columns `ids₂` of `O2` lie in its lower half, and the columns `ids₃` of `O3` lie in its upper half. -/
def Layout : Prop :=
  P.lr0 ≤ 13 ∧ P.g₀.kappa = 13 - P.lr0 ∧ P.g₀.logMsg = P.n + P.lr0 ∧
    P.ids₁ ⊆ range (2 ^ P.g₀.kappa) ∧ 1 ≤ P.g₁.kappa ∧ P.ids₂ ⊆ range (2 ^ (P.g₁.kappa - 1)) ∧
    P.ids₃ ⊆ Ico (2 ^ (P.g₁.kappa - 1)) (2 ^ P.g₁.kappa)

/-- The bounds on lists and their errors. `L₀` bounds every list of group 0 on `ids₁`, and `L₁` bounds every list of group
1 on `ids₂` and on `ids₃`. For each group, C(L, 2) times (row bits + column bits + 6) over the size of `E` is at most
`κ`; also `κ₀` is not negative and `L₀` times `κ₀` is at most `κ`. -/
def Lists (L₀ L₁ : ℕ) (κ₀ κ : ℚ) : Prop :=
  (∀ f, (listAt P.cm P.g₀ P.ids₁ f).encard ≤ L₀) ∧ (∀ f, (listAt P.cm P.g₁ P.ids₂ f).encard ≤ L₁) ∧
    (∀ f, (listAt P.cm P.g₁ P.ids₃ f).encard ≤ L₁) ∧
    (L₀.choose 2 : ℚ) * (P.g₀.logMsg + P.g₀.kappa + 6 : ℕ) / Fintype.card E ≤ κ ∧
    (L₁.choose 2 : ℚ) * (P.g₁.logMsg + P.g₁.kappa + 6 : ℕ) / Fintype.card E ≤ κ ∧
    0 ≤ κ₀ ∧ L₀ * κ₀ ≤ κ

/-- What the parts owe: the conjunction of `FrontAOk`, `FrontBOk`, `MachineOk`, `CountOk`, `LinkOneOk` and `OpeningOk` at
the error `κ`, `BooleanOk` at `κ₀`, and `StepOk` and `GoodOk`, which take no error. -/
def Sound (κ₀ κ : ℚ) : Prop :=
  P.FrontAOk κ ∧ P.FrontBOk κ ∧ P.StepOk ∧ P.MachineOk κ ∧ P.CountOk κ ∧ P.LinkOneOk κ ∧
    P.BooleanOk κ₀ ∧ P.OpeningOk κ ∧ P.GoodOk

/-- The control for `Sound`, since a listing that refuses all proofs is sound. For the honest table `a` of `O1`, each part
is not `Doomed` at error `δ`: the front, the rest of the ring check for some table of `O2`, the arithmetic part for
some table `b` that extends it with `O3`, link 1, the Boolean half on true inputs, and the opening on words that
commit `a` and `b` with true claims. The prover picks the table of `O2` after phi and that of `O3` after the ring
check. -/
def Live (δ : ℚ) (a : Tab K) : Prop :=
  let ε := ENNReal.ofReal δ
  ¬ Doomed ε (fun t => P.Middle t a) P.frontA ∧
  (∀ t, P.Middle t a →
    ∃ c, On P.g₁ P.ids₂ c ∧ ¬ Doomed ε (fun t' => P.Checks t' a c) (P.frontB t)) ∧
  (∀ t c, On P.g₁ P.ids₂ c → P.Checks t a c → ∃ b, On P.g₁ (P.ids₂ ∪ P.ids₃) b ∧
    only P.ids₂ b = c ∧ ¬ Doomed ε (fun m => P.MachineTrue m a b) (P.machine t)) ∧
  ¬ Doomed ε (fun l => l.Holds P.β P.n P.lr0 9 a) P.link1 ∧
  (∀ l₀ l₁ p v, l₀.Holds P.β P.n P.lr0 10 a → l₁.Holds P.β P.n P.lr0 9 a →
    Sample1 P.n P.lr0 p v a →
    ¬ Doomed ε (fun o => o.1.Holds P.β P.g₀ a ∧ o.2.Holds P.data) (P.boolean l₀ l₁ p v)) ∧
  ∀ b f₁ f c cs, On P.g₁ (P.ids₂ ∪ P.ids₃) b → Commits P.cm P.g₀ P.ids₁ a f₁ →
    Commits P.cm P.g₁ (P.ids₂ ∪ P.ids₃) b f → c.Holds P.β P.g₀ a →
    (∀ i, (cs i).Holds P.β P.g₁ b) → ¬ Doomed ε (fun _ => True) (P.opening f₁ f c cs)

end Parts

/-- The lemma on pairs of lists, which joins the parts into the inner verifier's rounds after `O1` is sent. It assumes
`Layout`, `Lists L₀ L₁ κ₀ κ` and `Sound κ₀ κ`, and that no table in the list of the committed words `f₁` is `Good`.
Then `tree f₁` is `Doomed` with error `κ` against outputs whose leaving claims all hold on `data`. Each sample pins
one element of its oracle's list, so each round needs to spare only the pinned pair of tables. -/
def PairsStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (L₀ L₁ : ℕ) (κ₀ κ : ℚ) (f₁ : Tab K),
    P.Layout → P.Lists L₀ L₁ κ₀ κ → P.Sound κ₀ κ →
    (∀ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, ¬ P.Good a) →
    Doomed (ENNReal.ofReal κ) (fun out => ∀ c ∈ out, c.Holds P.data) (P.tree f₁)

/-- The control for `PairsStmt`. If `Layout` holds, 0 <= `δ` < 1, `Live δ a` holds and `f₁` commits the table `a`, then
`tree f₁` is not `Doomed` at error `δ` against outputs whose leaving claims all hold. -/
def PairsLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (δ : ℚ) (a f₁ : Tab K),
    P.Layout → 0 ≤ δ → δ < 1 → P.Live δ a → Commits P.cm P.g₀ P.ids₁ a f₁ →
    ¬ Doomed (ENNReal.ofReal δ) (fun out => ∀ c ∈ out, c.Holds P.data) (P.tree f₁)

/-- The Johnson bound for lists of tables. Over a field of characteristic 2, let `cm` be injective on the N = 2^(`logMsg`
+ `rate`) rows, and let d = 2^`logMsg` - 1 with N d < `agree`^2. Then the list of any word `f` has at most `listBound`
N d (`agree` + 1) tables. -/
def ListAtStmt : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (cm : ℕ → K) (g : Group) (ids : Finset ℕ) (f : Tab K),
    Set.InjOn cm (Set.Iio (2 ^ (g.logMsg + g.rate))) →
    2 ^ (g.logMsg + g.rate) * (2 ^ g.logMsg - 1) < g.agree ^ 2 →
    (listAt cm g ids f).encard ≤
      listBound (2 ^ (g.logMsg + g.rate)) (2 ^ g.logMsg - 1) (g.agree + 1)

end Aggregate.Iop.Inner
