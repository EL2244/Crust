import Pingo.Engine.Statement.Circuit
import Pingo.Engine.Statement.Check

/-! # Pingo's engine: one pool at one signer

What a signer computes in a run of the engine: its points of the drawn values, the *term* that it adds to each sum, its pads,
the claim of the check from round to round, and its messages of Verdict. Each is a function of the streams and of the
signer's *view*, the name of the pool with the replies that it has got. The games are in `Statement.Game`.

**Model.**
* One field holds all points. The protocol keeps points of bits in the subfield `GF(2^8)`, which only shortens them
  (`Subfield` in `Statement.Lemmas`).
* A stream is a table with one named position for each value, in place of an offset in a string of bytes. The fair bits, the
  masks and the last mask lie in one stream under the name of the pool, and the blinds in one stream under the last digest,
  as in the specification.
* A message has one bit for each place and name of an attempt, and fourteen elements. A round uses some of these positions,
  and the others are zero (`keep`). A reply is a string of any type, and `read` says how a signer reads it.
* The input of the hash that gives the name of a pool has any type, and `parse` says which inputs name this key, with their
  layout and list of bytes. So names and chains under other keys share the oracles with this key. -/
noncomputable section
namespace Pingo.Engine
open Finset Function Classical

/-- The layout of a pool: the signers by place, the names of the attempts in order, and the places of the active signers of
each attempt by slot. -/
structure Layout (Party Att : Type) (T T' : ℕ) where
  S : Fin T ↪ Party
  atts : List Att
  nodup : atts.Nodup
  act : Att → Fin T' ↪ Fin T

/-- A message or a reply: a bit for each place and attempt, and fourteen elements. -/
abbrev Message (P Att F : Type) := (P → Att → Bit) × (Fin 14 → F)

/-- The types, sizes and public maps of the engine under one key. -/
structure Setting where
  /-- The parties of the key. -/
  Party : Type
  /-- Names of attempts, such as pairs of a block and a number. -/
  Att : Type
  /-- The bytes of step 1. -/
  Nonce : Type
  /-- Names of pools and digests. -/
  Dg : Type
  /-- Inputs of the hash that gives names. -/
  Name : Type
  /-- Strings that a coordinator may return. -/
  Str : Type
  /-- Positions of the coins in an answer of the chain. -/
  Pos : Type
  F : Type
  [party : Fintype Party] [att : Fintype Att] [nonce : Fintype Nonce] [dg : Fintype Dg] [pos : Fintype Pos]
  [nonce' : Nonempty Nonce] [dg' : Nonempty Dg]
  [field : Field F] [fin : Fintype F] [char : CharP F 2]
  (T f T' : ℕ)
  place : Places T F
  /-- The nodes `ν₀, ν₁, …` of the check, of which fifteen are read. -/
  node : ℕ → F
  /-- The map `bit`, which is linear over `GF(2)`. -/
  bit : F →+ Bit
  circ : Circuit T'
  corrupt : Finset Party
  /-- The layout and the list of bytes that an input holds, if it names this key and passes the tests of form in step 1. -/
  parse : Name → Option (Layout Party Att T T' × (Fin T → Nonce))
  /-- The reply to a round that a string holds, if it has the right length and fill. -/
  read : Layout Party Att T T' → ℕ → Str → Option (Message circ.P Att F)
  /-- The position of the weight of a place and attempt among the coins of the last round of the circuit. -/
  spot : Layout Party Att T T' → circ.P → Att → Pos
  /-- The position of the coin of a later round. -/
  first : Pos

attribute [instance] Setting.party Setting.att Setting.nonce Setting.dg Setting.pos Setting.nonce' Setting.dg'
  Setting.field Setting.fin Setting.char

/-- Entry `i` of a finite table, and zero past its end. -/
def entry {β : Type} [Zero β] {n : ℕ} (t : Fin n → β) (i : ℕ) : β := if h : i < n then t ⟨i, h⟩ else 0

namespace Setting
variable (G : Setting)

/-- The premises on sizes and public maps: `1 ≤ f`, an honest majority among the signers, an honest member in each active set, at most
`f` corrupt parties, a map `bit` that fixes 1, fifteen distinct nodes, and a position of its own for each weight. -/
structure Ok : Prop where
  one : 1 ≤ G.f
  majority : 2 * G.f + 1 ≤ G.T
  active : G.f + 1 ≤ G.T'
  few : #G.corrupt ≤ G.f
  bit : G.bit 1 = 1
  node : Set.InjOn G.node (Set.Iio 15)
  spot : ∀ L p a p' a', a ∈ L.atts → a' ∈ L.atts → G.spot L p a = G.spot L p' a' → p = p' ∧ a = a'

abbrev Lay := Layout G.Party G.Att G.T G.T'
abbrev Msg := Message G.circ.P G.Att G.F
abbrev Group := Finset G.Party
/-- The coins in an answer of the chain. -/
abbrev Coins := G.Pos → G.F

/-! ## Streams -/

/-- The number of levels of a pool that holds all names of attempts. No pool has more. -/
def top : ℕ := levels (G.circ.products.length * Fintype.card G.Att + 1)

/-- The stream coin-draw of one group under one name: pieces of the fair bits, of the masks of the circuit, of the masks of
the levels, and of the last mask `x₀`. -/
structure Draw where
  fair : G.Att → G.circ.Fair → Bit
  mask : G.Att → G.circ.P → Bit
  level : Fin G.top → Fin 14 → G.F
  last : G.F

/-- The stream bit of one group under one name: the bit `b_U` for each attempt, slot and place `l` of a mask. -/
abbrev Bits := G.Att → Fin G.T' → Fin 13 → Bool

/-- All streams of all groups under the labels of the engine. -/
structure Table where
  draw : G.Dg → G.Group → G.Draw
  bits : G.Dg → G.Group → G.Bits
  /-- The piece of the blind `λ_v` for each target, under a last digest. -/
  blind : G.Dg → G.Group → Fin G.T → G.F
  /-- The pad of a round, under the digest before it. -/
  pad : Fin (G.circ.depth + G.top + 2) → G.Dg → G.Group → G.Msg
  /-- The pad of Verdict toward each target, under a last digest. -/
  verdict : G.Dg → G.Group → Fin G.T → G.F

instance : Fintype G.Draw := Fintype.ofEquiv _ (proxy_equiv% G.Draw)
instance : Nonempty G.Draw := ⟨⟨0, 0, 0, 0⟩⟩
instance : Fintype G.Msg := inferInstance
instance : Fintype G.Bits := inferInstance
set_option synthInstance.maxSize 4096 in
instance : Fintype G.Table := Fintype.ofEquiv _ (proxy_equiv% G.Table)
instance : Nonempty G.Table := ⟨⟨fun _ _ => ⟨0, 0, 0, 0⟩, fun _ _ _ _ _ => false, 0, 0, 0⟩⟩

/-- A group is *hidden* if it has no corrupt member. -/
def Secret (A : G.Group) : Prop := Disjoint A G.corrupt

variable {G}

/-- The streams of hidden groups from the first argument, and those of all other groups from the second. -/
def pick {β : Type} (hid known : G.Group → β) : G.Group → β := fun A => if G.Secret A then hid A else known A

/-- The streams that honest signers read: `hid` at hidden groups, and `known` at groups with a corrupt member. -/
def Table.mix (hid known : G.Table) : G.Table where
  draw n := pick (hid.draw n) (known.draw n)
  bits n := pick (hid.bits n) (known.bits n)
  blind g := pick (hid.blind g) (known.blind g)
  pad r g := pick (hid.pad r g) (known.pad r g)
  verdict g := pick (hid.verdict g) (known.verdict g)

/-- The group `S ∖ U` that holds the seed of a set `U` of places. -/
def group (L : G.Lay) (U : Sets G.T G.f) : G.Group := (univ \ U.1).map L.S

/-- The group of two signers. -/
def pair (L : G.Lay) (j l : Fin G.T) : G.Group := {L.S j, L.S l}

/-- The signer at a place is honest. -/
def Honest (L : G.Lay) (j : Fin G.T) : Prop := L.S j ∉ G.corrupt

/-! ## Drawn values -/

variable (G) in
/-- An element for each drawn value of a pool: the points of one signer, or the values. -/
structure Inputs where
  x : G.Att → In G.circ.Fair G.T' → G.F
  μ : G.Att → G.circ.P → G.F
  /-- The mask at level `i` and node `m`, both counted from 1. -/
  level : ℕ → ℕ → G.F
  last : G.F

/-- The drawn values under the name `pid`, each read from its pieces by `how`. The bit `β_{a,l}` is drawn over the sets without
the signer in slot `a`, and all other values over all sets. -/
def inputs (how : (Sets G.T G.f → G.F) → G.F) (L : G.Lay) (t : G.Table) (pid : G.Dg) : G.Inputs where
  x a
    | .inl i => how fun U => up G.F ((t.draw pid (group L U)).fair a i)
    | .inr (s, l) => how (without (L.act a s) fun U => ((t.bits pid (group L U) a s l).toNat : G.F))
  μ a p := how fun U => up G.F ((t.draw pid (group L U)).mask a p)
  level i m := how fun U => entry (entry (t.draw pid (group L U)).level (i - 1)) (m - 1)
  last := how fun U => (t.draw pid (group L U)).last

/-- The points of the signer at place `j`. -/
def points (L : G.Lay) (j : Fin G.T) (t : G.Table) (pid : G.Dg) : G.Inputs := inputs (G.place.point · j) L t pid

/-- The values. -/
def values (L : G.Lay) (t : G.Table) (pid : G.Dg) : G.Inputs := inputs value L t pid

/-! ## Rounds -/

variable (G) in
/-- The replies so far, each with the coins of its round. -/
abbrev Seen := List (G.Msg × G.Coins)

/-- The reply to round `r`, counted from 1. -/
def reply (v : G.Seen) (r : ℕ) : G.Msg := (v[r - 1]?.map Prod.fst).getD 0

/-- The coins of round `r`. -/
def coins (v : G.Seen) (r : ℕ) : G.Coins := (v[r - 1]?.map Prod.snd).getD 0

/-- The replies at the places of one attempt. -/
def replies (v : G.Seen) (a : G.Att) : G.circ.P → Bit := fun p => (reply v (G.circ.round p)).1 p a

/-- All products of a pool: by place in the order of sending, then by product, then by attempt. -/
def pairs (L : G.Lay) := G.circ.products.flatMap fun q => L.atts.map fun a => (q, a)

/-- The number of entries of the batch: the products, and one for the last mask. -/
def count (L : G.Lay) : ℕ := (pairs L).length + 1

/-- The round of Open, which follows the circuit and the levels. -/
def last (L : G.Lay) : ℕ := G.circ.depth + levels (count L) + 1

/-- The weight `ω` of a place and attempt, a coin of the last round of the circuit. -/
def weight (L : G.Lay) (v : G.Seen) (p : G.circ.P) (a : G.Att) : G.F := coins v G.circ.depth (G.spot L p a)

/-- *Batch.* `X` lists the weighted left factors and then `x₀`, `Y` lists the right factors and then zero, and `Z` sums the
weighted linear parts, masks and replies of all places, open ones included. -/
def batch (L : G.Lay) (v : G.Seen) (I : G.Inputs) : Triple G.F where
  X i := match (pairs L)[i]? with
    | some (q, a) => weight L v q.1 a * G.circ.wire (I.x a) (I.μ a) (replies v a) q.2.1
    | none => if i = (pairs L).length then I.last else 0
  Y i := match (pairs L)[i]? with
    | some (q, a) => G.circ.wire (I.x a) (I.μ a) (replies v a) q.2.2
    | none => 0
  Z := ∑ p, ∑ a ∈ L.atts.toFinset, weight L v p a *
    (G.circ.linear (I.x a) (I.μ a) (replies v a) p + G.circ.mask (I.μ a) p + up G.F (replies v a p))

/-- The claim after `i` levels. The shown value at node `m` is entry `m - 1` of the reply plus its mask. -/
def claim (L : G.Lay) (v : G.Seen) (I : G.Inputs) : ℕ → Triple G.F
  | 0 => batch L v I
  | i + 1 => (claim L v I i).next G.node (blocks (count L) (i + 1)) (span (count L) (i + 1))
      (fun m => entry (reply v (G.circ.depth + i + 1)).2 (m - 1) + I.level (i + 1) m)
      (coins v (G.circ.depth + i + 1) G.first)

/-- Round `r` is a level. -/
def IsLevel (L : G.Lay) (r : ℕ) : Prop := G.circ.depth < r ∧ r < last L

/-- The positions that round `r` uses, with zeros elsewhere: the places of the round for each attempt of the pool, `2b - 2`
elements at a level with `b` blocks, and one element at Open. -/
def keep (L : G.Lay) (r : ℕ) (m : G.Msg) : G.Msg :=
  (fun p a => if G.circ.round p = r ∧ a ∈ L.atts then m.1 p a else 0,
    fun k => if (IsLevel L r ∧ k.val < 2 * blocks (count L) (r - G.circ.depth) - 2) ∨ (r = last L ∧ k = 0) then m.2 k else 0)

/-- The form plus the mask at element `k` of round `r`: `Ψ(ν_{k+1})` plus its mask at a level, and `X` at Open. -/
def element (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) (k : Fin 14) : G.F :=
  if r = last L then (claim L v I (levels (count L))).X 0 else
    let i := r - G.circ.depth
    (claim L v I (i - 1)).psi G.node (blocks (count L) i) (span (count L) i) (G.node (k + 1)) + I.level i (k + 1)

/-- The terms of round `r` with the factor `c`: `c (φ_p + μ_p)` at each place, and `bit` of that for a bit. A signer takes its
weight `L_j` for `c` and its points for `I`. -/
def term (c : G.F) (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) : G.Msg :=
  keep L r (fun p a => G.bit (c * G.circ.opened (I.x a) (I.μ a) (replies v a) p), fun k => c * element L r v I k)

/-- The *true reply* `τ` of round `r`, for the values `I`. -/
def truth (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) : G.Msg := term 1 L r v I

/-- `Δ`, after the reply to Open. -/
def delta (L : G.Lay) (v : G.Seen) (I : G.Inputs) : G.F :=
  (claim L v I (levels (count L))).delta ((reply v (last L)).2 0) (coins v (last L) G.first)

/-- Each reply is the true one. -/
def IsTrue (L : G.Lay) (v : G.Seen) (I : G.Inputs) : Prop := ∀ r, 1 ≤ r → r ≤ v.length → reply v r = truth L r v I

/-- The *error* of a view that holds the replies to the whole circuit: `⟨X, Y⟩ + Z` after the circuit and after each level,
and `Δ` after Open. -/
def error (L : G.Lay) (v : G.Seen) (I : G.Inputs) : G.F :=
  if v.length < last L then
    let i := v.length - G.circ.depth
    inner (size (count L) i) (claim L v I i).X (claim L v I i).Y + (claim L v I i).Z
  else delta L v I

/-- The masked coins that the replies at the open places hold, and zero outside the pool. -/
def shownCoins (v : G.Seen) : G.Att → Coin.Score := fun a => number fun l => replies v a (G.circ.out l)

/-! ## Views and messages -/

variable (G) in
/-- The view of a signer: the name, and for each round so far the reply, the coins and the digest. -/
structure View where
  pid : G.Dg
  steps : List (G.Msg × G.Coins × G.Dg)

namespace View
variable (v : G.View)
/-- The replies and the coins. -/
def seen : G.Seen := v.steps.map fun s => (s.1, s.2.1)
/-- The number of replies. -/
def len : ℕ := v.steps.length
/-- The digest `g_r`, with `g₀ = pid`. -/
def digest : ℕ → G.Dg
  | 0 => v.pid
  | r + 1 => (v.steps[r]?.map fun s => s.2.2).getD v.pid
/-- The newest digest. -/
def now : G.Dg := v.digest v.len
/-- The view after one more reply. -/
def snoc (m : G.Msg) (c : G.Coins) (g : G.Dg) : G.View := ⟨v.pid, v.steps ++ [(m, c, g)]⟩
end View

/-- The pad of two signers for the next round of the view. -/
def padOf (L : G.Lay) (v : G.View) (t : G.Table) (j l : Fin G.T) : G.Msg :=
  keep L (v.len + 1) (entry (fun r => t.pad r v.now (pair L j l)) (v.len + 1))

/-- The terms `a(j)` of the signer at place `j` for the next round of the view. -/
def termOf (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) : G.Msg :=
  term (G.place.weight j) L (v.len + 1) v.seen (points L j t v.pid)

/-- The message of the signer at place `j` for the next round: its terms plus its pads with all other signers. -/
def message (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) : G.Msg :=
  termOf L v t j + ∑ l ∈ univ.erase j, padOf L v t j l

/-- `a^w(j) = L_j λ_w(j) Δ(j)`, the term of the signer at place `j` toward the target `w`. -/
def blinded (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) : G.F :=
  G.place.weight j * G.place.point (fun U => t.blind v.now (group L U) w) j * delta L v.seen (points L j t v.pid)

/-- `m^w_j`, the message of Verdict from place `j` toward the target `w`. At `w = j` it is the value that the signer keeps. -/
def toward (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) : G.F :=
  blinded L v t w j + ∑ l ∈ univ.erase j, t.verdict v.now (pair L j l) w

/-- `κ` for the next round: the terms of the corrupt signers and their pads with the honest ones. -/
def kappa (L : G.Lay) (v : G.View) (t : G.Table) : G.Msg :=
  ∑ l with ¬ Honest L l, (termOf L v t l + ∑ j with Honest L j, padOf L v t j l)

/-- `κ^w`, the like sum for Verdict toward `w`. -/
def kappaTo (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) : G.F :=
  ∑ l with ¬ Honest L l, (blinded L v t w l + ∑ j with Honest L j, t.verdict v.now (pair L j l) w)

end Setting
end Pingo.Engine
