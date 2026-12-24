import SeedEngine.Statement.Tree
import SeedEngine.Statement.Moduli
import SeedEngine.Statement.Spare

/-! # The engine on seeds: programs

A *program* lists places in rounds, claims, ties and outputs. This file defines the data of one key and one set-up (`Setting`),
wires, forms and programs, and the values that a run on true replies takes. The rules for programs are in `Statement.Rules`.

**Model.** Places, claims, ties, carried wires and outputs have names in fixed finite types, and a program uses some of them.
The stream of a seed under one name is an element of a finite type, and pieces are functions of it. A wire is written in a
normal form: a value from seeds, public maps of carried and lasting wires, and a constant. Drawn values, values known to a
party, values of a set, masks, the wires `μ + e` of inputs and kept places, lifted wires, second forms from the same pieces,
and all sums with public coefficients have this form. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

/-- A ring in which a check runs: a finite local ring with points, slots and nodes. -/
structure CheckRing (H σ : Type) where
  Λ : Type
  [ring : CommRing Λ] [isLocal : IsLocalRing Λ] [fin : Fintype Λ]
  pts : Points H Λ
  slot : σ → Λ
  isSlot : ∀ s, pts.Slot (slot s)
  node : ℕ → Λ
  nodes : Nodes node

attribute [instance] CheckRing.ring CheckRing.isLocal CheckRing.fin

/-- The way from a kind into a check ring: an embedding that keeps points and slots, and a factor such as `2⁴⁻ⁿ`. -/
structure Kind.Into {H σ : Type} (k : Kind H σ) (c : CheckRing H σ) where
  emb : k.P →+* c.Λ
  point : ∀ j, emb (k.pts.x j) = c.pts.x j
  slot : ∀ s, emb (k.slot s) = c.slot s
  factor : c.Λ
  zero : ∀ w ∈ k.W, factor * emb w = 0 ↔ k.pr w = 0

/-- The ring in which the messages of a bundle lie, with points and slots of unit differences: the points of a kind, or these
points modulo `2ⁿ`. -/
structure Carrier (H σ : Type) where
  T : Type
  [ring : CommRing T] [fin : Fintype T]
  pts : Points H T
  slots : Slots pts σ

attribute [instance] Carrier.ring Carrier.fin

/-- The way from a kind into the messages of a bundle, such as a basis element times the reduction modulo `2ⁿ`. It is additive,
it commutes with points and slots, and it drops what a message does not read of a value. It need not be one to one, and the zero map
is such a way. Only the claims on honest batches ask that joined values read back (`Plan.Fits`). -/
structure Kind.Pack {H σ : Type} (k : Kind H σ) (c : Carrier H σ) where
  map : k.P →+ c.T
  point : ∀ j y, map (k.pts.x j * y) = c.pts.x j * map y
  slot : ∀ s y, map (k.slot s * y) = c.slots.a s * map y
  zero : ∀ w ∈ k.W, k.pr w = 0 → map w = 0

instance {H σ : Type} (k : Kind H σ) (c : Carrier H σ) : Inhabited (k.Pack c) := ⟨⟨0, by simp, by simp, by simp⟩⟩

/-- The point of holder `j`, or at `none` the value, for the pieces `p`. -/
def Points.at {H R : Type} [Fintype H] [CommRing R] (π : Points H R) {f : ℕ} (a : R) : Option H → (Sets H f → R) → R
  | none, p => ∑ U, p U
  | some j, p => π.point a p j

/-- A *joined product* of the check. It has one coefficient for the left factor and one for the right factor of each product of a
list, by the number of this product. -/
structure JoinedProduct (Λ : Type) where
  left : ℕ → Λ
  right : ℕ → Λ

/-- The two factors of a joined product on the list `L`. Each is the sum of these factors of `L` times their coefficients. The sum
runs over all of `L`, where a party adds the terms with coefficients other than zero, and no claim counts this work. -/
def JoinedProduct.on {Λ : Type} [CommRing Λ] (j : JoinedProduct Λ) (L : List (Λ × Λ)) : Λ × Λ :=
  (∑ i ∈ range L.length, j.left i * (L.getD i 0).1, ∑ i ∈ range L.length, j.right i * (L.getD i 0).2)

/-- The check rings: `K` for bits, one ring `F m` for the residues of each modulus, and further ones. -/
inductive Ring3 (M R : Type)
  | two
  | odd (m : M)
  | more (r : R)

instance {M R : Type} [Fintype M] [Fintype R] : Fintype (Ring3 M R) := Fintype.ofEquiv _ (proxy_equiv% Ring3 M R)

/-- The types, sizes and public maps under one key and one set-up, with the corrupt set `C`. -/
structure Setting where
  H : Type
  [holders : Fintype H] [order : LinearOrder H]
  f : ℕ
  corrupt : Finset H
  /-- Slots, and the first slot. -/
  σ : Type
  [slots : Fintype σ]
  base : σ
  /-- Kinds of values. -/
  S : Type
  [sorts : Fintype S]
  kind : S → Kind H σ
  /-- The moduli of ties. -/
  Mod : Type
  [mods : Fintype Mod]
  modulus : Mod → Modulus
  /-- Further check rings. -/
  R : Type
  [rings : Fintype R]
  K : CheckRing H σ
  F : Mod → CheckRing H σ
  more : R → CheckRing H σ
  /-- Points of bits, for the link. -/
  E : Type
  [ringE : CommRing E] [charE : CharP E 2]
  ptsE : Points H E
  slotE : σ → E
  isSlotE : ∀ s, ptsE.Slot (slotE s)
  prE : E →+ ZMod 2
  prE_one : prE 1 = 1
  /-- Points of residues, for the link. -/
  ptsQ : ∀ m, Points H (ZMod (modulus m).p)
  slotQ : ∀ m, σ → ZMod (modulus m).p
  isSlotQ : ∀ m s, (ptsQ m).Slot (slotQ m s)
  embE : E →+* K.Λ
  embQ : ∀ m, ZMod (modulus m).p →+* (F m).Λ
  /-- Elements of `F m` on which the sums of a modulus join, a generator `w` and its order `n_*`. -/
  θ : ∀ m, Fin (modulus m).sums → (F m).Λ
  w : K.Λ
  star : ℕ
  [starPos : NeZero star]
  /-- Bounds on the depth of a tree and on the number of levels. -/
  deep : ℕ
  top : ℕ
  /-- Names of places, claims, numbers, bits of numbers, of ties of each modulus, and of carried wires, lasting wires and outputs
  of each kind. -/
  (Place Claim Num Digit : Type)
  Tie : Mod → Type
  [places : Fintype Place] [claims : Fintype Claim] [ties : ∀ m, Fintype (Tie m)] [nums : Fintype Num] [digits : Fintype Digit]
  sort : Place → S
  claimSort : Claim → S
  (Car Las Out : S → Type)
  [cars : ∀ s, Fintype (Car s)] [lass : ∀ s, Fintype (Las s)] [outs : ∀ s, Fintype (Out s)]
  lasSlot : ∀ s, Las s → σ
  /-- The stream of one seed under one name, for the sources and masks of the program. -/
  Stream : Type
  [stream : Fintype Stream] [stream' : Nonempty Stream]
  /-- Private values, entries, what a party reads out for other steps, the local part of an address, and what a spoil shows. -/
  (Priv Entry Read Tag Rest : Type)
  /-- Salts, names and digests (64 bytes), and MACs (32 bytes). -/
  (Dg Mac : Type)
  [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac]
  /-- Inputs of the hash for names, strings that a coordinator may return, and the indices of the weights `α` and `α'`. -/
  (Name Str A B : Type)
  [left : Fintype A] [right : Fintype B]
  /-- Names of bundles with their rings, and the sets of holders that have a key for covers. -/
  Bundle : Type := Empty
  [bundles : Fintype Bundle]
  carrier : Bundle → Carrier H σ := by exact nofun
  family : Finset (Finset H) := ∅
  /-- The stream in an answer of the hash, from which a program may read its coins. -/
  Tail : Type := Unit
  [tail : Fintype Tail] [tail' : Nonempty Tail]

attribute [instance] Setting.holders Setting.order Setting.slots Setting.sorts Setting.mods Setting.rings Setting.ringE Setting.charE
  Setting.starPos Setting.places Setting.claims Setting.ties Setting.nums Setting.digits Setting.cars Setting.lass Setting.outs
  Setting.stream Setting.stream' Setting.dg Setting.dg' Setting.mac Setting.mac' Setting.left Setting.right Setting.bundles
  Setting.tail Setting.tail'

/-- The set `C⁺` of `f` holders that the proof picks. It stands beside the setting, so that one environment can be run under two such
sets. -/
class Setting.Chosen (G : Setting) where
  plus : Sets G.H G.f

/-- The set `C⁺`. -/
abbrev Setting.plus (G : Setting) [c : G.Chosen] : Sets G.H G.f := c.plus

namespace Setting
variable (G : Setting) [G.Chosen]

abbrev Rg := Ring3 G.Mod G.R
abbrev Sets := SeedEngine.Sets G.H G.f
/-- The residues of a modulus. -/
abbrev Res (m : G.Mod) := ZMod (G.modulus m).p
/-- All sums of the link, each with its modulus. -/
abbrev Sums := (m : G.Mod) × Fin (G.modulus m).sums
/-- All ties, each with its modulus. -/
abbrev Ties := (m : G.Mod) × G.Tie m
/-- A residue for each tie. -/
abbrev PerTie := (ι : G.Ties) → G.Res ι.1

/-- The check rings. -/
@[reducible] def ring : G.Rg → CheckRing G.H G.σ
  | .two => G.K
  | .odd m => G.F m
  | .more r => G.more r

/-- The coins of a round: for each ring `α`, `α'` and `ζ`. -/
abbrev Coins := (c : G.Rg) → ((G.A → (G.ring c).Λ) × (G.B → (G.ring c).Λ)) × (G.ring c).Λ
/-- The expansion of an opened coin: weights `λ` and exponents `χ`. The first coin serves `λ`, and the second `χ`. -/
abbrev Expansion := ((t : G.Sums) → G.Tie t.1 → G.Res t.1) × (G.Sums → ZMod G.star)

/-- Bits, with points in `E`. -/
@[reducible] def bits : Kind G.H G.σ where
  V := ZMod 2
  P := G.E
  pts := G.ptsE
  slot := G.slotE
  isSlot := G.isSlotE
  W := (ZMod.castHom (dvd_refl 2) G.E).range
  pr := G.prE
  up := ZMod.castHom (dvd_refl 2) G.E
  up_mem v := ⟨v, rfl⟩
  pr_up v := by
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl
    exacts [by simp, by simpa using G.prE_one]

/-- The residues of a modulus, as a kind. -/
@[reducible] def residue (m : G.Mod) : Kind G.H G.σ where
  V := G.Res m
  P := G.Res m
  pts := G.ptsQ m
  slot := G.slotQ m
  isSlot := G.isSlotQ m
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- A value for each place. -/
abbrev Replies := (p : G.Place) → (G.kind (G.sort p)).V
/-- An element for each carried wire: the points of one holder, or the values. -/
abbrev Cars := (s : G.S) → G.Car s → (G.kind s).P
/-- An element for each lasting wire. -/
abbrev Lass := (s : G.S) → G.Las s → (G.kind s).P
/-- The values of carried wires that are known. -/
abbrev Vals := (s : G.S) → G.Car s → Option (G.kind s).P

/-- A wire of the kind `k`. The piece of `U` reads the stream of `U`, carried values that all holders of this seed know, and
replies. -/
structure Wire (k : Kind G.H G.σ) where
  slot : G.σ
  piece : G.Sets → G.Stream → G.Vals → G.Replies → k.P
  carried : (s : G.S) → G.Car s → G.Replies → Option ((G.kind s).Map k)
  lasting : (s : G.S) → G.Las s → G.Replies → Option ((G.kind s).Map k)
  const : G.Replies → k.P
  piece_mem : ∀ U t x e, piece U t x e ∈ k.W
  const_mem : ∀ e, const e ∈ k.W

/-- A *form*: a sum of products of two wires, and of wires. -/
structure Form (k : Kind G.H G.σ) where
  prods : List (G.Wire k × G.Wire k)
  lin : List (G.Wire k)

/-- What a party knows: the streams of the sets without it, the carried values that it knew, and its private values. -/
structure Own where
  t : G.Sets → Option G.Stream
  vals : G.Vals
  priv : G.Priv

/-- How an open place gets its value in a simulation. -/
inductive Openness
  | fixed
  | covered
  | bare

/-- The rows of the table of places. Code of a sender reads the view through public values only. A note also reads the padded
terms of its sender at the sum places of its round. -/
inductive Role (k : Kind G.H G.σ)
  | idle
  | input (owner : G.H) (value : G.Own → G.Replies → k.V)
  | note (owner : G.H) (value : G.Own → G.Replies → G.Replies → k.V)
  | kept (panel : Finset G.H) (φ : G.Form k)
  | opened (panel : Finset G.H) (φ : G.Form k) (how : Openness)
  | loose (panel : Finset G.H) (φ : G.Form k) (target : Option G.H)
  | sum (senders : Finset G.H) (term : G.H → G.Own → G.Replies → G.Entry → k.V) (wire : List (G.Wire k)) (cut : k.V → k.V)
      (fixed : Bool)

/-- The address of a wire: the name of the batch that made it and a local part, with its slot and the holders that know its
value. -/
structure Address where
  rid : G.Dg
  tag : G.Tag
  slot : G.σ
  knows : Finset G.H

/-- An output: its wire, the local part of its address if it has one, and the holders that know its value. -/
structure Output (k : Kind G.H G.σ) where
  wire : G.Wire k
  tag : Option G.Tag
  knows : Finset G.H

/-- A leaf of the tree of a dealer: a bit of a number, of some `N_t` or of some `k_t`. -/
inductive Leaf
  | num (l : G.Num) (i : G.Digit)
  | nu (t : G.Sums) (i : Fin (G.modulus t.1).nbits)
  | quot (t : G.Sums) (i : Fin (G.modulus t.1).kbits)

/-- The rows of the check: places, own claims, the two opened coins, and the own claims of the link of a dealer. -/
inductive Line
  | place (p : G.Place)
  | claim (c : G.Claim)
  | coin (second : Bool)
  | layer (dealer : G.H) (i : Fin (parts G.deep))
  | leaves (dealer : G.H)

instance : Fintype G.Line := Fintype.ofEquiv _ (proxy_equiv% G.Line)

/-- A program, with the layout of its link and its check. -/
structure Program where
  preparers : Finset G.H
  targets : Finset G.H
  /-- The round of a place. -/
  round : G.Place → ℕ
  role : (p : G.Place) → G.Role (G.kind (G.sort p))
  /-- The piece of the mask of an input, a kept place or a loose place, and its slot. In the check the reply of a kept or open
  place stands in this slot. An open place has no mask, and the program names the slot for its reply. -/
  mask : (p : G.Place) → G.Stream → (G.kind (G.sort p)).V
  maskSlot : G.Place → G.σ
  /-- The last round `r₀` of the program and its link, loose places aside. -/
  depth : ℕ
  /-- The public test after each round up to `r₀`, on public values. -/
  test : ℕ → G.Replies → Prop
  /-- The private values that honest code may hand in. -/
  allowed : G.H → G.Priv → Prop
  claim : (c : G.Claim) → Option (G.H × G.Form (G.kind (G.claimSort c)))
  /-- The address of each carried wire that the program reads. -/
  reads : (s : G.S) → G.Car s → Option G.Address
  /-- The lasting wires that the program reads. -/
  needs : (s : G.S) → G.Las s → Prop
  out : (s : G.S) → G.Out s → Option (G.Output (G.kind s))
  /-- What other steps read of the values known to a party: once it has passed Join, and after a first pass. -/
  early : G.H → (G.Sets → Option G.Stream) → G.Read
  late : G.H → (G.Sets → Option G.Stream) → G.Read
  /-- The dealers, their numbers with weights and bits, the factors and sides of ties, and the last round `r₁` that a tie reads. -/
  dealers : Finset G.H
  numbers : G.H → Finset G.Num
  weight : G.H → G.Num → G.Digit → ℕ
  bit : G.H → G.Num → G.Digit → G.Wire G.bits
  factor : G.H → G.Num → (ι : G.Ties) → G.Replies → G.Res ι.1
  side : (ι : G.Ties) → G.Wire (G.residue ι.1)
  tied : ℕ
  /-- The depth of the tree of a dealer, and the leaf at each position, or none for fill. -/
  layers : G.H → ℕ
  leafAt : G.H → List Bool → Option G.Leaf
  /-- The order of the variables in the tree of a dealer (`putAt`). A program that names none puts each new variable last. -/
  order : G.H → ℕ → ℕ := fun _ k => k
  /-- The panels for levels, and for coins and Open. -/
  wide : Finset G.H
  narrow : Finset G.H
  /-- The way of each kind into each ring that checks it. -/
  into : (s : G.S) → (c : G.Rg) → Option ((G.kind s).Into (G.ring c))
  /-- The rows in order. A row has the weight `α_a α'_b`, or `α_a` alone, times a fixed factor. Rows with one pair form a group. -/
  lines : List G.Line
  pair : G.Line → G.A × Option G.B
  scale : (c : G.Rg) → G.Line → (G.ring c).Λ
  /-- The block counts of each ring, and the number of the listed product at each position of the vectors, or none for fill. A ring
  with no block count does not fold. -/
  blocks : G.Rg → List ℕ
  layout : G.Rg → G.σ → ℕ → Option ℕ
  /-- The bundle of a kept or open place, if it is packed, and its way into the messages. Its slot is `maskSlot`, and its panel is
  not read. The default way is zero and carries nothing. -/
  bundle : G.Place → Option G.Bundle := fun _ => none
  pack : (p : G.Place) → (b : G.Bundle) → (G.kind (G.sort p)).Pack (G.carrier b) := fun _ _ => default
  /-- The number of rounds after `r₀` in which loose places may stand. -/
  tail : ℕ := 0
  /-- The rings that Verdict tests. A program that names none takes those of its profile. -/
  rings : Option (Finset G.Rg) := none
  /-- How the coins of a round and the expansion of an opened coin are read from an answer of the hash, which holds a tuple and a
  stream. The tuple may serve for entries that the program does not use, and when a stream runs out of strings that fit. -/
  coins : ℕ → G.Coins × G.Tail → G.Coins := fun _ => Prod.fst
  expand : Bool → G.Expansion × G.Tail → G.Expansion := fun _ => Prod.fst
  /-- The moduli whose sums a dealer runs. By default each dealer runs all. -/
  under : G.H → G.Mod → Prop := fun _ _ => True
  /-- The joined products that the check of a ring lists in a slot, as for dots. The list replaces all products of the slot. By
  default each product stands alone, so a copy of a program field by field must name this field. -/
  joins : (c : G.Rg) → G.σ → Option (List (JoinedProduct (G.ring c).Λ)) := fun _ _ => none

/-- What an evaluation reads beside the replies: streams, known carried values, and the points or values of carried and
lasting wires. -/
structure Hand where
  t : G.Sets → G.Stream
  vals : G.Vals
  car : G.Cars
  las : G.Lass

variable {G}

namespace Program
variable (P : G.Program)

/-- The last round in which a place of the program may stand. -/
def span : ℕ := P.depth + P.tail

/-- The holders that know a carried value. -/
def knows (s : G.S) (c : G.Car s) : Finset G.H := ((P.reads s c).map (·.knows)).getD ∅

/-- The carried values that all holders outside `U` know. -/
def within (U : Finset G.H) (x : G.Vals) : G.Vals := fun s c => if ∀ j ∉ U, j ∈ P.knows s c then x s c else none

/-- The point of a holder on a wire, or at `none` its value. -/
def wire {k : Kind G.H G.σ} (w : G.Wire k) (o : Option G.H) (h : G.Hand) (e : G.Replies) : k.P :=
  k.pts.at (k.slot w.slot) o (fun U => w.piece U (h.t U) (P.within U.1 h.vals) e) +
    ∑ s, ∑ c, ((w.carried s c e).map fun m => m.map (h.car s c)).getD 0 +
    ∑ s, ∑ l, ((w.lasting s l e).map fun m => m.map (h.las s l)).getD 0 + w.const e

/-- A sum of wires, with the factor `c s` in slot `s`. -/
def linear {k : Kind G.H G.σ} (ws : List (G.Wire k)) (c : G.σ → k.P) (o : Option G.H) (h : G.Hand) (e : G.Replies) : k.P :=
  (ws.map fun w => c w.slot * P.wire w o h e).sum

/-- A form, with the factor `c s` in slot `s`. A sender takes its weights `L_{j,s}`, and the value takes 1. -/
def form {k : Kind G.H G.σ} (φ : G.Form k) (c : G.σ → k.P) (o : Option G.H) (h : G.Hand) (e : G.Replies) : k.P :=
  (φ.prods.map fun t => c t.1.slot * (P.wire t.1 o h e * P.wire t.2 o h e)).sum + P.linear φ.lin c o h e

/-- The mask of a place. That of an input is known to its owner, and open places, notes and sums have none. -/
def masked (p : G.Place) (o : Option G.H) (h : G.Hand) : (G.kind (G.sort p)).P :=
  let k := G.kind (G.sort p)
  match P.role p with
  | .input j _ => k.pts.at (k.slot (P.maskSlot p)) o (without j fun U => k.up (P.mask p (h.t U)))
  | .kept .. | .loose .. => k.pts.at (k.slot (P.maskSlot p)) o fun U => k.up (P.mask p (h.t U))
  | _ => 0

/-- The replies of the rounds before `r`. -/
def before (r : ℕ) (e : G.Replies) : G.Replies := fun p => if P.round p < r then e p else 0

/-- The *public values*: replies of open and sum places, and notes. -/
def pub (e : G.Replies) : G.Replies := fun p =>
  match P.role p with
  | .opened .. | .sum .. | .note .. => e p
  | _ => 0

/-- The streams of the sets without `j`. -/
def held (j : G.H) (t : G.Sets → G.Stream) : G.Sets → Option G.Stream := fun U => if j ∈ U.1 then none else some (t U)

/-- The hand in which `j` computes the values that it knows. -/
def mine (j : G.H) (h : G.Hand) : G.Hand :=
  let x : G.Vals := fun s c => if j ∈ P.knows s c then h.vals s c else none
  ⟨h.t, x, fun s c => (x s c).getD 0, 0⟩

/-- What `j` knows. -/
def own (j : G.H) (h : G.Hand) (x : G.Priv) : G.Own := ⟨held j h.t, (P.mine j h).vals, x⟩

/-- The *true reply* of a kept, open or loose place, and of an input, on the replies `e` of earlier rounds. Here `h` holds values,
and `x` the private values. -/
def truth (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) (p : G.Place) : (G.kind (G.sort p)).V :=
  match P.role p with
  | .input j value => value (P.own j h (x j)) (P.pub (P.before (P.round p) e)) - (G.kind _).pr (P.masked p none h)
  | .kept _ φ | .opened _ φ _ | .loose _ φ _ => (G.kind _).pr (P.form φ 1 none h (P.before (P.round p) e) - P.masked p none h)
  | _ => 0

/-- The form of a kept or open place less its mask, as the point of a holder or as the value. -/
def net (p : G.Place) (o : Option G.H) (h : G.Hand) (e : G.Replies) : (G.kind (G.sort p)).P :=
  match P.role p with
  | .kept _ φ | .opened _ φ _ => P.form φ 1 o h (P.before (P.round p) e) - P.masked p o h
  | _ => 0

/-- The elements `y` of the places of a bundle that stand in slot `s`, joined into one element. -/
def joined (b : G.Bundle) (y : (p : G.Place) → (G.kind (G.sort p)).P) (s : G.σ) : (G.carrier b).T :=
  ∑ p with P.bundle p = some b ∧ P.maskSlot p = s, (P.pack p b).map (y p)

/-- The value of the wire of a sum place. -/
def summed (h : G.Hand) (e : G.Replies) (p : G.Place) : (G.kind (G.sort p)).V :=
  match P.role p with
  | .sum _ _ ws _ _ => (G.kind _).pr (P.linear ws 1 none h (P.before (P.round p) e))
  | _ => 0

/-- The claim holds on values. -/
def Holds (h : G.Hand) (e : G.Replies) (c : G.Claim) : Prop :=
  ∀ j φ, P.claim c = some (j, φ) → (G.kind _).pr (P.form φ 1 none h (P.before (P.depth + 1) e)) = 0

/-- The number `V_{p,l}`. -/
def num (h : G.Hand) (e : G.Replies) (p : G.H) (l : G.Num) : ℕ :=
  number (P.weight p l) fun i => P.wire (P.bit p l i) none h (P.before (P.tied + 1) e) ≠ 0

/-- The *gap* of a tie. -/
def gap (h : G.Hand) (e : G.Replies) (ι : G.Ties) : G.Res ι.1 :=
  ∑ p ∈ P.dealers, ∑ l ∈ P.numbers p, P.factor p l ι (P.pub (P.before (P.tied + 1) e)) * P.num h e p l -
    P.wire (P.side ι) none h (P.before (P.tied + 1) e)

/-- The functionality forms the reply of this place itself: kept and open places, and inputs of parties outside `C⁺`. -/
def Formed (p : G.Place) : Prop :=
  match P.role p with
  | .input j _ => j ∉ G.plus.1
  | .kept .. | .opened .. => True
  | _ => False

/-- The run on values through round `r`: true replies where they are formed, and the named values elsewhere. -/
def run (h : G.Hand) (x : G.H → G.Priv) (named : G.Replies) : ℕ → G.Replies
  | 0 => 0
  | r + 1 => fun p => if P.round p = r + 1 then (if P.Formed p then P.truth h x (run h x named r) p else named p)
      else run h x named r p

/-- No place is bare. -/
def Sealed : Prop := ∀ p,
  match P.role p with
  | .opened _ _ .bare | .sum _ _ _ _ false => False
  | _ => True

end Program
end Setting
end SeedEngine
