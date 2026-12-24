import ExactSeeds.Robust.Statement.Protocol
import ExactSeeds.Shares.Statement.Forms
import RobustTools.Statement.Tallies
import RobustTools.Statement.Accounts
/-! # The robust form on points: rings, slots, places, elements and streams

After the message the parties compute on *points* of degree `f`. Rings, places, products and wires are those of `ExactSeeds/Shares`, and
layouts on slots follow `ExactSeeds/SlotRuns`. Words, tallies and accounts are those of `RobustTools`. The protocol is that of `proofs/exact-robust.md`.

| here | in that file |
|-|-|
| `Rg`: `two`, `short`, `long` | the rings of bits, of residues modulo `p` and of residues modulo `q` |
| `Seat`, `Γ.σ`, `PerSlot`; `Sl`, `0` | test slots; the `f + 1` slots of the engine, and slot 1 |
| `Place`, `Spot`, `au` | a place of Table 2; a place of any kind, those of checks and audits among them; the flag for an audit |
| `Elem`, `Packet`, `zone`, `wide` | what one point of a message carries; a message; the set `σ` of a bundle; the bits `w` in a point |
| `One`, `Msg` | values at the places of one attempt; a reply |
| `Tag`, `Lay` | an attempt or gate as labels name it; a layout that the profile admits |
| `Store`, `Cell` | the points of one holder on all wires that runs read; a mask of an account |
| `Seen`, `Sight`, `Test`, `Mode` | a party's view of one attempt and of a run or audit; a check or an audit, and its kind |
| `most`; `deep`, `levels` | the cap on attempts and gates of a run; a bound on levels, and the rounds that they take |
| `room`; `lay` | a bound on bundles in a round; the order of products in a slot |
| `cap`, `inputs`, `span`, `depth`, `cuts` | caps on rows, inputs, products and levels of an account, and its block counts |
| `RobustTools.room` | the number `D` of Lemma W | -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common
open SeedEngine (Points Sets Nodes)
open RobustTools (Coeffs Committing Accounting word wordPoint holding)
open Shares (Rg Seat Place Product Wire)

/-- The slots in which a run reads the bits of `w₁` and, for each test slot, its vectors modulo `p`, its mask `ζ`, its two vectors of bits and
its bit `λ`. All residues modulo `q` are read in the slot that the request names for the attempt. -/
structure Layout (S : Type) where
  top : Fin (6 * 256) → Fin 4 → S
  (short zeta table lam : PerSlot S)
/-- A product of a check stands in the slot. The rows of Fetch join within a part and a slot. -/
def Layout.Has {S : Type} {σ : Slots} (L : Layout S) : (c : Rg) → Product σ c → S → Prop
  | .two, (x, _), t => L.table x.1 x.2 = t
  | .short, .inl ⟨P, _⟩, t => ∃ j : Fin (σ.count P), L.short P j = t
  | .short, .inr ⟨x, _⟩, t => L.short x.1 x.2 = t
/-- A check in a run of one attempt, a check in a run of several, or an audit. -/
inductive Mode | one | several | audit
  deriving DecidableEq

/-- The rings, slots, sizes and public rules of runs under the profile `Γ`, with the corrupt set `C` and the set `C⁺` of the proof. Messages,
entries and answers are functions of the own store and read neither set. The game reads `C` to refuse asks to corrupt parties and for its
marks, and `C⁺` to fix points by (P3). The claims hold for all rules. -/
structure Engine (Γ : Profile) where
  corrupt : Finset (Fin Γ.N)
  plus : Sets (Fin Γ.N) Γ.f
  /-- Points of bits, and the bits among them. -/
  E : Type
  [ringE : CommRing E] [finE : Fintype E]
  bit : ZMod 2 →+* E
  (ptsE : Points (Fin Γ.N) E) (ptsP : Points (Fin Γ.N) Fp) (ptsQ : Points (Fin Γ.N) Fq)
  /-- The slots, apart from each other and from the points of all holders. -/
  (slotsE : SeedEngine.Slots ptsE (Fin (Γ.f + 1))) (slotsP : SeedEngine.Slots ptsP (Fin (Γ.f + 1)))
  slotsQ : SeedEngine.Slots ptsQ (Fin (Γ.f + 1))
  /-- The check fields, with their embeddings and nodes. -/
  K : Rg → Type
  [field : ∀ c, Field (K c)] [finite : ∀ c, Fintype (K c)]
  (embE : E →+* K .two) (embP : Fp →+* K .short) (embQ : Fq →+* K .long)
  node : ∀ c, ℕ → K c
  /-- Digests and salts. -/
  (Dg Salt : Type)
  [dg : Fintype Dg] [dg' : Nonempty Dg] [salt : Fintype Salt] [salt' : Nonempty Salt]
  (most deep room : ℕ)
  /-- The coins for weights, and the weight of each row, by the number of its attempt in the check and by its place, and not by the places in doubt. Where checks fold, the weight of a row
  of Fetch is `left` times `right`. -/
  Wt : Rg → Type
  [wt : ∀ c, Fintype (Wt c)] [wt' : ∀ c, Nonempty (Wt c)]
  weight : ∀ c, Wt c → Fin 5 → Place Γ.σ c → K c
  left : Wt .short → Fin 5 → Seat Γ.σ → K .short
  right : Wt .short → Fin 5 → (P : Part) → Fin P.height → K .short
  /-- The rule for layouts. -/
  admits : Layout (Fin (Γ.f + 1)) → Prop
  [laid : Nonempty (Subtype admits)]
  /-- For each number of online parties and each mode: the block counts of a check that folds, its rounds of levels, and the positions
  of products and of `x₀` in each slot. -/
  (blocks : ℕ → Mode → Rg → List ℕ) (levels : ℕ → Mode → ℕ)
  lay : ℕ → Mode → (Fin 5 → Layout (Fin (Γ.f + 1))) → ∀ c, Fin (Γ.f + 1) → Option (Fin 5 × Product Γ.σ c) → ℕ
  /-- A point of `E` carries `wide` bits, on elements `θ` with coordinates `coordE`. -/
  wide : ℕ
  (θ : ℕ → E) (coordE : ℕ → E →+ ZMod 2)
  /-- The bundle and the coordinate of a packed place, and the slots of a bundle, from the number of slots that a bundle may have, the
  packed places of the ring in the round and the home slots of all places. -/
  pos : ∀ c, ℕ → Finset (Fin most × Place Γ.σ c) → (Fin most × Place Γ.σ c → Fin (Γ.f + 1)) → Fin most × Place Γ.σ c → Fin room × ℕ
  zone : ∀ c, ℕ → Finset (Fin most × Place Γ.σ c) → (Fin most × Place Γ.σ c → Fin (Γ.f + 1)) → Fin room → Finset (Fin (Γ.f + 1))
  /-- The bundle and the coordinate of an unpacked place. -/
  line : ∀ c, Finset (Fin most × Place Γ.σ c) → Fin most × Place Γ.σ c → Fin room × ℕ
  /-- Accounts: the pair of weights of each row, the caps, and the block counts for a number of products. -/
  (Al Ar : Rg → Type)
  [al : ∀ c, Fintype (Al c)] [ar : ∀ c, Fintype (Ar c)]
  pair : ∀ c, ℕ → Al c × Ar c
  (cap inputs span depth : ℕ)
  cuts : ℕ → List ℕ

attribute [instance] Engine.ringE Engine.finE Engine.field Engine.finite Engine.dg Engine.dg' Engine.salt Engine.salt' Engine.wt
  Engine.wt' Engine.laid Engine.al Engine.ar

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- The holders and the slots. -/
abbrev H (_ : Engine Γ) := Fin Γ.N
abbrev Sl (_ : Engine Γ) := Fin (Γ.f + 1)
/-- The ring of points. -/
@[reducible] def P : Rg → Type | .two => G.E | .short => Fp | .long => Fq
instance : (c : Rg) → CommRing (G.P c) | .two | .short | .long => inferInstance
instance : (c : Rg) → Fintype (G.P c) | .two | .short | .long => inferInstance
def pts : (c : Rg) → Points G.H (G.P c) | .two => G.ptsE | .short => G.ptsP | .long => G.ptsQ
def slots : (c : Rg) → SeedEngine.Slots (G.pts c) G.Sl | .two => G.slotsE | .short => G.slotsP | .long => G.slotsQ
def up : (c : Rg) → c.V →+* G.P c | .two => G.bit | .short => .id _ | .long => .id _
def emb : (c : Rg) → G.P c →+* G.K c | .two => G.embE | .short => G.embP | .long => G.embQ
/-- The points of holders in a check field, and the slots there. -/
def ptsK (c : Rg) : Points G.H (G.K c) where
  x j := G.emb c ((G.pts c).x j)
  apart j l h := by simpa using ((G.pts c).apart j l h).map (G.emb c)
def slotsK (c : Rg) : SeedEngine.Slots (G.ptsK c) G.Sl where
  a t := G.emb c ((G.slots c).a t)
  slot t j := by simpa [ptsK] using ((G.slots c).slot t j).map (G.emb c)
  apart s t h := by simpa using ((G.slots c).apart s t h).map (G.emb c)
/-- The coordinates of a point, with their elements and the maps that read them. A residue has the one coordinate 0. -/
def width : Rg → ℕ | .two => G.wide | _ => 1
def theta : (c : Rg) → ℕ → G.P c | .two => G.θ | .short | .long => 1
def coord : (c : Rg) → ℕ → G.P c →+ c.V | .two => G.coordE | .short | .long => fun _ => .id _
/-- The layouts that the profile admits. -/
abbrev Lay := Subtype G.admits
/-- The entries that a check may have in a slot: products, and `x₀` beside them. Only an audit has several attempts. -/
def Entry (mode : Mode) (L : Fin 5 → Layout G.Sl) (c : Rg) (t : G.Sl) : Option (Fin 5 × Product Γ.σ c) → Prop
  | none => True
  | some p => (mode ≠ .audit → p.1 = 0) ∧ (L p.1).Has c p.2 t
/-- The rules that the engine meets. -/
structure Valid : Prop where
  nodes : ∀ c, Nodes (G.node c)
  /-- Rows that are not all zero have the weighted sum zero with chance at most `2/k`, whatever their slots. -/
  weights : ∀ c (d : Fin 5 → Place Γ.σ c → c.V), d ≠ 0 →
    mean (unif (G.Wt c)) (fun w => ind (∑ i, ∑ x, G.weight c w i x * G.emb c (G.up c (d i x)) = 0)) ≤ 2 / Fintype.card (G.K c)
  joined : ∀ w i s h, G.weight .short w i (.fetch s h) = G.left w i s * G.right w i s.1 h
  /-- A check that folds has one or more levels of at most 8 blocks, which fit in its rounds and, in each slot, hold each entry at a
  position of its own. Only in a run of one attempt, and only modulo `p`, may the first level stand beside the last Mark. -/
  folds : ∀ T mode c, c ≠ .long → G.blocks T mode c ≠ [] ∧ (∀ b ∈ G.blocks T mode c, 1 ≤ b ∧ b ≤ 8) ∧
    (G.blocks T mode c).length ≤ G.deep ∧ (G.blocks T mode c).length ≤ G.levels T mode + (if mode = .one ∧ c = .short then 1 else 0) ∧
    ∀ (L : Fin 5 → G.Lay) t, Set.InjOn (G.lay T mode (L ·) c t) {p | G.Entry mode (L ·) c t p} ∧
      ∀ p, G.Entry mode (L ·) c t p → G.lay T mode (L ·) c t p < (G.blocks T mode c).prod
  coords : ∀ b < G.wide, ∀ b' < G.wide, ∀ v, G.coordE b (G.θ b' * G.bit v) = if b = b' then v else 0
  /-- A bundle has at most the given number of slots, among them the homes of its places, and two places of one slot have two
  positions. The order serves each set of places, so `room` is a loose bound. -/
  pos : ∀ c k D h, 0 < k → (∀ n, #(G.zone c k D h n) ≤ k) ∧ ∀ y ∈ D, h y ∈ G.zone c k D h (G.pos c k D h y).1 ∧
    (G.pos c k D h y).2 < G.width c ∧ ∀ y' ∈ D, h y = h y' → G.pos c k D h y = G.pos c k D h y' → y = y'
  line : ∀ c D, Set.InjOn (G.line c D) D ∧ ∀ y ∈ D, (G.line c D y).2 < G.width c
  /-- Each row of an account has a pair of weights of its own. -/
  pairs : ∀ c, Set.InjOn (G.pair c) (Set.Iio G.cap)
  /-- The block counts of an account fold up to `span` products to one wire. -/
  cuts : ∀ n ≤ G.span, (∀ b ∈ G.cuts n, 1 ≤ b ∧ b ≤ 8) ∧ n < (G.cuts n).prod ∧ (G.cuts n).length ≤ G.depth
  /-- Points of bits embed into their check field, so a row of an account is zero only if the point that was sent is the true one. -/
  embeds : Injective G.embE

/-! ## Replies and messages -/

/-- All places of an attempt: those of Table 2, the kept values of level `t` at node `m + 1`, and Open in each slot, for check 1 and for the
audit (`au`). -/
inductive Spot
  | plain (c : Rg) (x : Place Γ.σ c) | level (au : Bool) (c : Rg) (t : Fin G.deep) (m : Fin 14) | opened (au : Bool) (c : Rg) (s : G.Sl)
instance : Fintype G.Spot := Fintype.ofEquiv _ (proxy_equiv% G.Spot)
/-- What one point of a message carries: a packed bundle, an unpacked bundle, a bare place, a kept value of a level, or Open. -/
inductive Elem (c : Rg)
  | packed (n : Fin G.room) | summed (n : Fin G.room) | bare (x : Place Γ.σ c) | level (t : Fin G.deep) (m : Fin 14) | opened (s : G.Sl)
instance (c : Rg) : Fintype (G.Elem c) := Fintype.ofEquiv _ (proxy_equiv% G.Elem c)
variable {G}
/-- The reply at a place, and where the points of its mask lie. -/
@[reducible] def Spot.V : G.Spot → Type | .plain c _ => c.V | .level _ c .. | .opened _ c _ => G.K c
@[reducible] def Spot.P : G.Spot → Type | .plain c _ => G.P c | .level _ c .. | .opened _ c _ => G.K c
instance : (x : G.Spot) → CommRing x.V | .plain .. | .level .. | .opened .. => inferInstance
instance : (x : G.Spot) → Fintype x.V | .plain .. | .level .. | .opened .. => inferInstance
instance : (x : G.Spot) → CommRing x.P | .plain .. | .level .. | .opened .. => inferInstance
def Spot.pts : (x : G.Spot) → Points G.H x.P | .plain c _ => G.pts c | .level _ c .. | .opened _ c _ => G.ptsK c
def Spot.slot : (x : G.Spot) → G.Sl → x.P | .plain c _ => (G.slots c).a | .level _ c .. | .opened _ c _ => (G.slotsK c).a
def Spot.up : (x : G.Spot) → x.V →+* x.P | .plain c _ => G.up c | .level .. | .opened .. => .id _
/-- The ring of an element, with its points, its slots and its embedding into the check field. -/
@[reducible] def Elem.P {c : Rg} : G.Elem c → Type | .level .. | .opened _ => G.K c | _ => G.P c
instance {c : Rg} : (e : G.Elem c) → CommRing e.P | .packed _ | .summed _ | .bare _ | .level .. | .opened _ => inferInstance
instance {c : Rg} : (e : G.Elem c) → Fintype e.P | .packed _ | .summed _ | .bare _ | .level .. | .opened _ => inferInstance
def Elem.pts {c : Rg} : (e : G.Elem c) → Points G.H e.P | .level .. | .opened _ => G.ptsK c | .packed _ | .summed _ | .bare _ => G.pts c
def Elem.slots {c : Rg} : (e : G.Elem c) → SeedEngine.Slots e.pts G.Sl
  | .level .. | .opened _ => G.slotsK c | .packed _ | .summed _ | .bare _ => G.slots c
def Elem.emb {c : Rg} : (e : G.Elem c) → e.P →+* G.K c | .level .. | .opened _ => .id _ | .packed _ | .summed _ | .bare _ => G.emb c
variable (G)
/-- A value for each place of one attempt, and a reply, by the position of the attempt in the request. -/
abbrev One := (x : G.Spot) → x.V
abbrev Msg := Fin G.most → G.One
/-- A point for each element. -/
abbrev Packet := (c : Rg) → (e : G.Elem c) → e.P
/-- The coins of a round: weights, and the coin of a level. -/
abbrev Coins := (c : Rg) → G.Wt c × G.K c
/-- An attempt or a gate as labels and names hold it: the digest of its batch and its index there. -/
abbrev Tag := G.Dg × ZMod (2 ^ 16)
instance : Fintype G.One := inferInstance
instance : Fintype G.Msg := inferInstance
instance : Fintype G.Packet := inferInstance
instance : Fintype G.Coins := inferInstance
/-- The least size of a check field. -/
def least : ℕ := univ.inf' ⟨.two, mem_univ _⟩ fun c => Fintype.card (G.K c)
/-- Tallies. A digest names a tally, and its blinds lie under an attempt and one of four positions: checks 1 to 3 and the audit. -/
abbrev tallies : Committing G.H :=
  { Key := G.Dg, Blind := G.Tag × Fin 4, Rg := Rg, Salt := G.Salt, Dg := G.Dg, V := G.K, corrupt := G.corrupt, least := G.least
    large := fun c => inf'_le _ (mem_univ c) }

/-! ## The points of one holder -/

/-- An element for each sharing of a carried or lasting wire. -/
abbrev Wires := (c : Rg) → Wire c → G.Sl → G.P c
/-- The points of one holder: on carried and lasting wires; on masks, each `x₀` (at its place of Open) and blinds, in each slot; and on the
words of each sender, read at this sender, by round, digest, element, senders and slots, and for tallies by digest and senders. -/
structure Store where
  wire : G.Wires
  mask : G.Tag → (x : G.Spot) → G.Sl → x.P
  blind : G.Tag × Fin 4 → (c : Rg) → Option G.Sl → G.Sl → G.K c
  word : ZMod (2 ^ 16) → G.Dg → (c : Rg) → (e : G.Elem c) → Finset G.H → Finset G.Sl → G.H → e.P
  tally : G.Dg → (c : Rg) → Finset G.H → G.H → G.K c
/-- The constant 1 and the points of one ring, read in its check field, where `ok` admits wires and `ok'` the digests in labels. -/
inductive Reads (ok : (c : Rg) → Wire c → Prop) (ok' : G.Dg → Prop) (c : Rg) : (G.Store → G.K c) → Prop
  | one : Reads ok ok' c 1
  | wire w s : ok c w → Reads ok ok' c fun h => G.emb c (h.wire c w s)
  | mask x y s : ok' x.1 → Reads ok ok' c fun h => G.emb c (h.mask x (.plain c y) s)
  | level x au t m s : ok' x.1 → Reads ok ok' c fun h => h.mask x (.level au c t m) s
  | opened x au t s : ok' x.1 → Reads ok ok' c fun h => h.mask x (.opened au c t) s
  | blind x i s : ok' x.1.1 → Reads ok ok' c fun h => h.blind x c i s
  | word r g (e : G.Elem c) P σ j : Reads ok ok' c fun h => e.emb (h.word r g c e P σ j)
  | tally g P j : Reads ok ok' c fun h => h.tally g c P j
/-- The forms of degree one on these points. -/
def forms (ok : (c : Rg) → Wire c → Prop) (ok' : G.Dg → Prop) (c : Rg) : Submodule (G.K c) (G.Store → G.K c) := .span _ {F | G.Reads ok ok' c F}
/-- Accounts, on stores. -/
abbrev accounts : Accounting G.H Γ.f :=
  { Rg := Rg, K := G.K, η := fun _ => G.Store, A := G.Al, B := G.Ar, forms := G.forms (fun _ _ => True) ⊤, node := G.node, pair := G.pair, cap := G.cap
    Dg := G.Dg, Sm := G.Dg, P := G.P, emb := G.emb, ptsP := G.pts, pts := G.ptsK, slot := fun c => (G.slots c).a 0, wide := G.inputs
    deep := G.depth, corrupt := G.corrupt, hidden := holding Γ.f G.corrupt }

/-- All streams of runs. Masks and blinds lie under labels that name batch and attempt, and do not read the request. Words read the
round and the digest of the view, masks of accounts the prover and `st`, and veils the prover and `sm`. -/
structure Streams where
  mask : G.Tag → Sets G.H Γ.f → G.One
  blind : G.Tag × Fin 4 → (c : Rg) → Option G.Sl → Sets G.H Γ.f → G.K c
  word : ZMod (2 ^ 16) → G.Dg → (c : Rg) → (e : G.Elem c) → Sets G.H Γ.f → Coeffs G.H e.P
  tally : G.Dg → (c : Rg) → Sets G.H Γ.f → Coeffs G.H (G.K c)
  acct : G.accounts.Masks
  veil : G.accounts.veils.Table
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Fintype G.Streams := Fintype.ofEquiv _ (proxy_equiv% G.Streams)
instance : Nonempty G.Streams := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
variable {G}
/-- The streams that honest parties read. Under the old labels the stream of `C⁺` comes from `hid`, and under the new ones those of all sets
that hold `C`. All others come from `known`. -/
def Streams.mix (hid known : G.Streams) : G.Streams :=
  let pick {A : Type} (U : Sets G.H Γ.f) (x y : A) : A := if G.corrupt ⊆ U.1 then x else y
  { mask x U := if U = G.plus then hid.mask x U else known.mask x U
    blind x c i U := if U = G.plus then hid.blind x c i U else known.blind x c i U
    word r g c e U := pick U (hid.word r g c e U) (known.word r g c e U)
    tally g c U := pick U (hid.tally g c U) (known.tally g c U)
    acct j g c := (fun i U => pick U ((hid.acct j g c).1 i U) ((known.acct j g c).1 i U),
      fun i U => pick U ((hid.acct j g c).2 i U) ((known.acct j g c).2 i U))
    veil j g c U := pick U (hid.veil j g c U) (known.veil j g c U) }
/-- The points of holder `j` on the polynomials of degree `f` that the values `v` and the points `named` of `C⁺` fix, slot by slot. All sharings
of a wire hold one value. -/
def wires (v : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires) (j : G.H) : G.Wires :=
  fun c w t => (G.pts c).fill ((G.slots c).a t) G.plus.1 (G.up c (v c w)) (named · c w t) j
/-- The store of holder `l`, from its points `w` on wires and the streams. A mask and a blind have the same pieces in all slots. -/
def store (w : G.Wires) (t : G.Streams) (l : G.H) : G.Store where
  wire := w
  mask x y s := y.pts.point (y.slot s) (fun U => y.up (t.mask x U y)) l
  blind x c i s := (G.ptsK c).point ((G.slotsK c).a s) (t.blind x c i) l
  word r g c e P σ j := wordPoint e.slots P σ (t.word r g c e) j l
  tally g c P j := wordPoint (G.slotsK c) P {0} (t.tally g c) j l
variable (G) in
/-- The masks of accounts, by prover, `st` and position: for an input in the ring of points, for a whole input, for a level, and `x₀`. -/
abbrev Cell := G.H × G.Dg × (Fin G.inputs ⊕ Fin G.inputs ⊕ Option (Fin G.depth × Fin 15))
/-- The points of holder `l` on these masks. -/
def cells (t : G.Streams) (l : G.H) (c : Rg) : G.Cell → G.K c
  | (j, g, .inl i) => G.emb c ((G.pts c).point ((G.slots c).a 0) ((t.acct j g c).1 i) l)
  | (j, g, .inr i) => (G.ptsK c).point ((G.slotsK c).a 0) ((t.acct j g c).2 i) l
end Engine
end ExactSeeds.Robust
