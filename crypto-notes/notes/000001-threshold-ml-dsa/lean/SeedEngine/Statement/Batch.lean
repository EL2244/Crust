import SeedEngine.Statement.Program

/-! # The engine on seeds: one batch at one party

The engine adds places of its own to a program: the inputs, coins, notes and lists of the link, the levels of the check, and
Open. This file defines what a party computes from its streams, its points and its view: lists, terms, rows, the claim of the
check and the tested wires. Each function takes a *position*. At a holder it gives the point or term of this holder, and at
`none` it gives the value or the true reply.

**Model.** Whole values have points in their check ring. A message has an entry for each place, and is zero outside the places
of its round and sender. A *bundle* carries packed places: all preparers send one element for it and none for its places, and
the reply has an entry for each of its places (`proofs/seed-engine-packed.md`). `Program.joins` names joined products of the check.
It has no part in the step Join or in `Program.joined`, which joins the places of a bundle. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- The part of the stream of one seed that serves the link and the check: pieces of `ν_t`, of the two coins, of the masks of
the link and of the levels, and of `x₀`. -/
structure Side where
  nu : G.H → (t : G.Sums) → G.Res t.1
  coin : Bool → G.K.Λ
  nbit : G.H → (t : G.Sums) → Fin (G.modulus t.1).nbits → ZMod 2
  kbit : G.H → (t : G.Sums) → Fin (G.modulus t.1).kbits → ZMod 2
  part : G.H → Fin (parts G.deep) → G.K.Λ × G.K.Λ
  level : (c : G.Rg) → Fin G.top → Fin 14 → (G.ring c).Λ
  last : (c : G.Rg) → G.σ → (G.ring c).Λ

set_option synthInstance.maxSize 4096 in
instance : Fintype G.Side := Fintype.ofEquiv _ (proxy_equiv% G.Side)
instance : Nonempty G.Side := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- All places of a batch. -/
inductive Spot
  | prog (p : G.Place)
  | nbit (j : G.H) (t : G.Sums) (i : Fin (G.modulus t.1).nbits)
  | coin (second : Bool)
  | note (j : G.H) (t : G.Sums)
  | kbit (j : G.H) (t : G.Sums) (i : Fin (G.modulus t.1).kbits)
  | part (j : G.H) (i : Fin (parts G.deep))
  | level (c : G.Rg) (i : Fin G.top) (m : Fin 14)
  | opened (c : G.Rg) (s : G.σ)
  | bundle (b : G.Bundle)

instance : Fintype G.Spot := Fintype.ofEquiv _ (proxy_equiv% G.Spot)

/-- The values of a place. -/
@[reducible] def Spot.V : G.Spot → Type
  | .prog p => (G.kind (G.sort p)).V
  | .nbit .. | .kbit .. => ZMod 2
  | .coin _ => G.K.Λ
  | .note _ t => G.Res t.1
  | .part .. => G.K.Λ × G.K.Λ
  | .level c .. | .opened c _ => (G.ring c).Λ
  | .bundle b => (G.carrier b).T

@[reducible] instance Spot.group : (x : G.Spot) → AddCommGroup (Spot.V G x)
  | .prog _ | .nbit .. | .kbit .. | .coin _ | .note .. | .part .. | .level .. | .opened .. | .bundle _ => inferInstance

@[reducible] instance Spot.fin : (x : G.Spot) → Fintype (Spot.V G x)
  | .prog _ | .nbit .. | .kbit .. | .coin _ | .note .. | .part .. | .level .. | .opened .. | .bundle _ => inferInstance

/-- A message or a reply. -/
abbrev Msg := (x : G.Spot) → Spot.V G x
/-- An element of each check ring. -/
abbrev Ver := (c : G.Rg) → (G.ring c).Λ
/-- The tested wires of a ring: `Δ_tie` in the ring of a modulus, and those of `Triple.tested`. -/
abbrev Tested := Option (Option G.σ)

/-- What a party takes in a round: the reply, the coins of the chain, the expansion of a coin, and the coins of each tree. -/
structure Step where
  e : G.Msg
  coins : G.Coins
  opened : G.Expansion
  z : G.H → ℕ → G.K.Λ

/-- The steps so far. -/
abbrev Seen := List G.Step

/-- A hand with the streams for the link and the check. -/
structure World extends G.Hand where
  side : G.Sets → G.Side

/-- A row in a check ring: products, each in a slot, and a linear part in each slot. -/
structure Row (Λ : Type) where
  prods : List (G.σ × Λ × Λ)
  lin : G.σ → Λ

variable {G}

/-- The place is a bundle. -/
def Spot.IsBundle (x : G.Spot) : Prop := ∃ b, x = .bundle b

/-- The step of round `r`, counted from 1. -/
def Seen.step (v : G.Seen) (r : ℕ) : G.Step := if r = 0 then ⟨0, 0, 0, 0⟩ else v[r - 1]?.getD ⟨0, 0, 0, 0⟩

/-- The weights of a sender over a panel, by slot, and 1 for the value. -/
def weights {R : Type} [CommRing R] (π : Points G.H R) (a : G.σ → R) (panel : Finset G.H) : Option G.H → G.σ → R
  | none => 1
  | some j => fun s => π.weight (a s) panel j

/-- `x` in the slot `t`, and zero in the others. -/
def only {R : Type} [Zero R] (t : G.σ) (x : R) : G.σ → R := fun s => if s = t then x else 0

namespace Program
variable (P : G.Program)

/-- The program has a link. -/
def Linked : Prop := P.dealers.Nonempty
/-- The dealers that run the sums of a modulus. -/
def dealing (m : G.Mod) : Finset G.H := {j ∈ P.dealers | P.under j m}
/-- The ring folds. -/
def Folds (c : G.Rg) : Prop := P.blocks c ≠ []
/-- The largest number of levels. -/
def height : ℕ := univ.sup fun c => (P.blocks c).length
/-- The last round of the check, which holds Open if a ring folds. -/
def closing : ℕ := P.depth + P.height + if P.height = 0 then 0 else 1
/-- The last round before Verdict. -/
def last : ℕ := max P.closing P.span

/-- The round of a place, or zero if the batch does not use it. A bundle has the round of its places. -/
def when : G.Spot → ℕ
  | .prog p => match P.role p with | .idle => 0 | _ => P.round p
  | .nbit j t _ => if j ∈ P.dealing t.1 then 1 else 0
  | .coin b => if P.Linked then P.tied + (if b then 3 else 1) else 0
  | .note j t | .kbit j t _ => if j ∈ P.dealing t.1 then P.tied + 2 else 0
  | .part j i => if j ∈ P.dealers ∧ i.val < parts (P.layers j) then P.tied + 4 else 0
  | .level c i m =>
    if i.val < (P.blocks c).length ∧ m.val < 2 * (P.blocks c).getD i 0 - 2 then P.depth + i + 1 else 0
  | .opened c _ => if P.Folds c then P.closing else 0
  | .bundle b => ({p | P.bundle p = some b} : Finset G.Place).sup P.round

/-- The sender of an input or a note. -/
def owner : G.Spot → Option G.H
  | .prog p => match P.role p with | .input j _ | .note j _ => some j | _ => none
  | .nbit j .. | .note j _ | .kbit j .. | .part j _ => some j
  | _ => none

/-- The senders of a place with pads or covers. -/
def senders : G.Spot → Finset G.H
  | .prog p =>
    match P.role p with
    | .kept S _ | .opened S .. => if (P.bundle p).isSome then ∅ else S
    | .loose S .. | .sum S .. => S
    | _ => ∅
  | .coin _ | .opened .. => P.narrow
  | .level .. => P.wide
  | .bundle _ => P.preparers
  | _ => ∅

/-- The one target of a private reply. -/
def target (p : G.Place) : Option G.H := match P.role p with | .loose _ _ o => o | _ => none

/-- The entries of a reply to round `r`: all lists and all public replies. -/
def keep (r : ℕ) (m : G.Msg) : G.Msg := fun x =>
  if P.when x = r ∧ r ≠ 0 ∧ ¬ x.IsBundle ∧ ∀ p, x = .prog p → P.target p = none then m x else 0

/-- The reply at a place. -/
def reply (v : G.Seen) (x : G.Spot) : Spot.V G x := (v.step (P.when x)).e x
/-- The replies at the places of the program. -/
def replies (v : G.Seen) : G.Replies := fun p => P.reply v (.prog p)

/-! ## The link -/

/-- The weights `λ`. -/
def lam (v : G.Seen) := (v.step (P.tied + 1)).opened.1
/-- The exponents `χ`. -/
def chi (v : G.Seen) := (v.step (P.tied + 3)).opened.2

/-- A residue known to `j`. -/
def nu (j : G.H) (t : G.Sums) (o : Option G.H) (W : G.World) : G.Res t.1 :=
  (G.ptsQ t.1).at (G.slotQ t.1 G.base) o (without j fun U => (W.side U).nu j t)

/-- The mask of an input bit of `j` with the pieces `m`. -/
def bitMask (j : G.H) (m : G.Sets → ZMod 2) (o : Option G.H) : G.E :=
  G.ptsE.at (G.slotE G.base) o (without j fun U => G.bits.up (m U))

/-- The factor `â_{t,l}`. -/
def hatted (v : G.Seen) (j : G.H) (t : G.Sums) (l : G.Num) : ℕ :=
  hat (P.lam v t) fun ι => P.factor j l ⟨t.1, ι⟩ (P.pub (P.before (P.tied + 1) (P.replies v)))

/-- The slot of the bit of a leaf. -/
def leafSlot (j : G.H) : G.Leaf → G.σ
  | .num l i => (P.bit j l i).slot
  | _ => G.base

/-- The bit of a leaf. -/
def leafBit (j : G.H) (o : Option G.H) (W : G.World) (v : G.Seen) : G.Leaf → G.E
  | .num l i => P.wire (P.bit j l i) o W.toHand (P.before (P.tied + 1) (P.replies v))
  | .nu t i => bitMask j (fun U => (W.side U).nbit j t i) o + G.bits.up (P.reply v (.nbit j t i))
  | .quot t i => bitMask j (fun U => (W.side U).kbit j t i) o + G.bits.up (P.reply v (.kbit j t i))

/-- The exponent `η` of a leaf, so that `Σ_t χ_t ε_t = Σ η β - y`, over the sums `t` that the dealer runs. Its factors in
other sums are zero (`Shape.factors`). -/
def eta (j : G.H) (v : G.Seen) : G.Leaf → ZMod G.star
  | .num l i => P.weight j l i * ∑ t, P.chi v t * P.hatted v j t l
  | .nu t i => -((G.modulus t.1).weight i * P.chi v t)
  | .quot t i => -((G.modulus t.1).p * 2 ^ i.val * P.chi v t)

/-- `w^y`, for `y = Σ_t χ_t (e_t - p)` over the sums that the dealer runs, where `p` is the modulus of the sum `t`. -/
def goal (j : G.H) (v : G.Seen) : G.K.Λ :=
  G.w ^ (∑ t with P.under j t.1, P.chi v t * (((P.reply v (.note j t) : G.Res t.1).val : ZMod G.star) - (G.modulus t.1).p)).val

/-- The leaves of a dealer, with ones as fill. -/
def leaves (j : G.H) (o : Option G.H) (W : G.World) (v : G.Seen) (x : List Bool) : G.K.Λ :=
  ((P.leafAt j x).map fun l => leaf G.w (P.eta j v l) (G.embE (P.leafBit j o W v l))).getD 1

/-- The masks of a part. -/
def partMask (j : G.H) (i : Fin (parts G.deep)) (o : Option G.H) (W : G.World) : G.K.Λ × G.K.Λ :=
  (G.K.pts.at (G.K.slot G.base) o (without j fun U => ((W.side U).part j i).1),
    G.K.pts.at (G.K.slot G.base) o (without j fun U => ((W.side U).part j i).2))

/-- The wires of part `i`, counted from 0. -/
def partWire (j : G.H) (o : Option G.H) (W : G.World) (v : G.Seen) (i : ℕ) : G.K.Λ × G.K.Λ :=
  if h : i < parts G.deep then partMask j ⟨i, h⟩ o W + P.reply v (.part j ⟨i, h⟩) else 0

/-- The state of the tree of a dealer after `i` parts. -/
def stage (j : G.H) (o : Option G.H) (W : G.World) (v : G.Seen) (i : ℕ) : Stage G.K.Λ :=
  Stage.afterAt (P.order j) (P.goal j v) (P.partWire j o W v) ((v.step (P.tied + 4)).z j) i

/-- The world in which `j` computes the values that it knows. -/
def inside (j : G.H) (W : G.World) : G.World := ⟨P.mine j W.toHand, W.side⟩

/-- `Z_t`, as the dealer computes it. -/
def total (j : G.H) (W : G.World) (v : G.Seen) (t : G.Sums) : ℕ :=
  ∑ l ∈ P.numbers j, P.hatted v j t l * P.num (P.mine j W.toHand) (P.replies v) j l

/-- The quotient `k_t = (Z_t - e_t - N_t) / p + 1`. -/
def quotient (j : G.H) (W : G.World) (v : G.Seen) (t : G.Sums) : ℕ :=
  (((P.total j W v t : ℤ) - ((P.total j W v t : G.Res t.1) - nu j t none W).val -
    number (G.modulus t.1).weight ((G.modulus t.1).preimage (nu j t none W))) / (G.modulus t.1).p + 1).toNat

/-- What the owner sends at an input or note, on the view `v`. Here `x` holds its private values, `d` its padded terms of the
round, and `z` the coins of its tree so far. -/
def listed (W : G.World) (x : G.Priv) (v : G.Seen) (d : G.Replies) (z : ℕ → G.K.Λ) : G.Msg
  | .prog p =>
    let e := P.pub (P.before (P.round p) (P.replies v))
    match P.role p with
    | .input j value => value (P.own j W.toHand x) e - (G.kind _).pr (P.masked p none W.toHand)
    | .note j value => value (P.own j W.toHand x) e d
    | _ => 0
  | .nbit j t i =>
    (((G.modulus t.1).preimage (nu j t none W) i).toNat : ZMod 2) - G.prE (bitMask j (fun U => (W.side U).nbit j t i) none)
  | .note j t => (P.total j W v t : G.Res t.1) - nu j t none W
  | .kbit j t i =>
    (((P.quotient j W v t).testBit i).toNat : ZMod 2) - G.prE (bitMask j (fun U => (W.side U).kbit j t i) none)
  | .part j i => (Stage.afterAt (P.order j) 0 0 z i).partAt (P.order j) (P.leaves j none (P.inside j W) v) (P.layers j) -
      partMask j i none W
  | _ => 0

/-! ## The check -/

/-- The row of a form less the value `y` by slot, in a check ring. -/
def formRow {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) (φ : G.Form k) (y : G.σ → k.P) (o : Option G.H)
    (h : G.Hand) (e : G.Replies) : G.Row c.Λ where
  prods := φ.prods.map fun t => (t.1.slot, ι.factor * ι.emb (P.wire t.1 o h e), ι.emb (P.wire t.2 o h e))
  lin s := ι.factor * ι.emb (P.linear φ.lin (only s 1) o h e - y s)

/-- An opened coin. -/
def coin (b : Bool) (o : Option G.H) (W : G.World) : G.K.Λ := G.K.pts.at (G.K.slot G.base) o fun U => (W.side U).coin b

/-- The rows of the link, which lie in `K`. -/
def linkRow (o : Option G.H) (W : G.World) (v : G.Seen) : G.Line → G.Row G.K.Λ
  | .coin b => ⟨[], if P.Linked then only G.base (coin b o W - P.reply v (.coin b)) else 0⟩
  | .layer j i =>
    if j ∈ P.dealers ∧ i.val < parts (P.layers j) ∧ (P.stage j o W v i).Ends then
      ⟨[(G.base, P.partWire j o W v i)], only G.base (-(P.stage j o W v i).c)⟩
    else ⟨[], 0⟩
  | .leaves j =>
    let t := P.stage j o W v (parts (P.layers j))
    ⟨[], if j ∈ P.dealers then fun s => only G.base (t.c - 1) s - extend t.u fun x => ((P.leafAt j x).map fun l =>
      only (P.leafSlot j l) ((G.w ^ (P.eta j v l).val + 1) * G.embE (P.leafBit j o W v l)) s).getD 0 else 0⟩
  | _ => ⟨[], 0⟩

/-- The row of a line in a ring, which is empty if the ring does not check it. The reply of a place stands in the slot
`maskSlot`. -/
def row (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) : G.Line → G.Row (G.ring c).Λ
  | .place p =>
    match P.role p, P.into (G.sort p) c with
    | .kept _ φ, some ι | .opened _ φ _, some ι =>
      P.formRow ι φ (only (P.maskSlot p) (P.masked p o W.toHand) + only (P.maskSlot p) ((G.kind _).up (P.replies v p))) o
        W.toHand (P.before (P.round p) (P.replies v))
    | _, _ => ⟨[], 0⟩
  | .claim n =>
    match P.claim n, P.into (G.claimSort n) c with
    | some (_, φ), some ι => P.formRow ι φ 0 o W.toHand (P.before (P.depth + 1) (P.replies v))
    | _, _ => ⟨[], 0⟩
  | l => match c with
    | .two => P.linkRow o W v l
    | _ => ⟨[], 0⟩

/-- The value of a row. -/
def _root_.SeedEngine.Setting.Row.value {Λ : Type} [CommRing Λ] (r : G.Row Λ) : Λ :=
  (r.prods.map fun a => a.2.1 * a.2.2).sum + ∑ s, r.lin s

/-- The weight of a line, from the coins of round `r₀`. -/
def omega (c : G.Rg) (v : G.Seen) (l : G.Line) : (G.ring c).Λ :=
  ((v.step P.depth).coins c).1.1 (P.pair l).1 * (((P.pair l).2.map ((v.step P.depth).coins c).1.2).getD 1 * P.scale c l)

/-- The products in a slot, with the weights on their left factors. -/
def entries (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (s : G.σ) : List ((G.ring c).Λ × (G.ring c).Λ) :=
  P.lines.flatMap fun l => ((P.row c o W v l).prods.filter fun t => t.1 = s).map fun t => (P.omega c v l * t.2.1, t.2.2)

/-- The products that the check lists in a slot: the joined ones if the program names them, and else each product alone. -/
def products (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (s : G.σ) : List ((G.ring c).Λ × (G.ring c).Λ) :=
  ((P.joins c s).map fun J => J.map (·.on (P.entries c o W v s))).getD (P.entries c o W v s)

/-- *Batch.* `X_s` holds the left factors of the listed products and then `x₀`, and `Y_s` holds their right factors and then zero,
at the positions of the layout. `Z_s` is minus the weighted sum of the linear parts. -/
def batch (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) : Triple G.σ (G.ring c).Λ where
  X s n := ((P.layout c s n).map fun i => ((P.products c o W v s)[i]?.map Prod.fst).getD
    (if i = (P.products c o W v s).length then (G.ring c).pts.at ((G.ring c).slot s) o fun U => (W.side U).last c s else 0)).getD 0
  Y s n := ((P.layout c s n).bind fun i => (P.products c o W v s)[i]?.map Prod.snd).getD 0
  Z s := -(P.lines.map fun l => P.omega c v l * (P.row c o W v l).lin s).sum

/-- The mask of a kept value of a level. -/
def levelMask (c : G.Rg) (i : Fin G.top) (m : Fin 14) (o : Option G.H) (W : G.World) : (G.ring c).Λ :=
  (G.ring c).pts.at ((G.ring c).slot G.base) o fun U => (W.side U).level c i m

/-- The wire `G'(ν m)` of level `i`, counted from 0, for `m ≥ 1`. -/
def levelWire (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (i m : ℕ) : (G.ring c).Λ :=
  if h : i < G.top ∧ m - 1 < 14 then levelMask c ⟨i, h.1⟩ ⟨m - 1, h.2⟩ o W + P.reply v (.level c ⟨i, h.1⟩ ⟨m - 1, h.2⟩) else 0

/-- The claim after `i` levels. -/
def folded (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) : ℕ → Triple G.σ (G.ring c).Λ
  | 0 => P.batch c o W v
  | i + 1 => (folded c o W v i).next (G.ring c).node ((P.blocks c).getD i 0) ((P.blocks c).drop (i + 1)).prod G.base
      (P.levelWire c o W v i) ((v.step (P.depth + i + 1)).coins c).2

/-- The part in slot `s` of `Δ_t = Σ_p (ν_{t,p} + e_{t,p}) - Σ_ι λ_{t,ι} B_ι`, over the dealers `p` and the ties `ι`
of the modulus of `t`. -/
def delta (o : Option G.H) (W : G.World) (v : G.Seen) (t : G.Sums) (s : G.σ) : G.Res t.1 :=
  only G.base (∑ j ∈ P.dealing t.1, (nu j t o W + P.reply v (.note j t))) s -
    ∑ ι, P.lam v t ι *
      only (P.side ⟨t.1, ι⟩).slot (P.wire (P.side ⟨t.1, ι⟩) o W.toHand (P.before (P.tied + 1) (P.replies v))) s

/-- The part in slot `s` of a tested wire. A ring that does not fold tests its error at once. Joined products have the same
sum there (`Shape.joins`). -/
def tested (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) : G.Tested → G.σ → (G.ring c).Λ
  | none, s => match c with
    | .odd m => if P.Linked then ∑ t, G.θ m t * G.embQ m (P.delta o W v ⟨m, t⟩ s) else 0
    | _ => 0
  | some i, s =>
    if P.Folds c then (P.folded c o W v (P.blocks c).length).tested (fun s => P.reply v (.opened c s)) i s
    else if i = none then ((P.entries c o W v s).map fun a => a.1 * a.2).sum - (P.batch c o W v).Z s else 0

/-- The *term* of a sender at a place with pads, without its private term. At `none` it is the true reply, or the value of the
wire of a sum place. At a bundle it is `Σ_s I_s(x_j) y_s(j)`, where `y_s` joins the forms less the masks of slot `s`. -/
def term (o : Option G.H) (W : G.World) (v : G.Seen) : G.Msg
  | .prog p =>
    let k := G.kind (G.sort p)
    let e := P.before (P.round p) (P.replies v)
    match P.role p with
    | .kept S φ | .opened S φ _ | .loose S φ _ =>
      k.pr (P.form φ (weights k.pts k.slot S o) o W.toHand e -
        weights k.pts k.slot S o (P.maskSlot p) * P.masked p o W.toHand)
    | .sum S _ ws _ _ => k.pr (P.linear ws (weights k.pts k.slot S o) o W.toHand e)
    | _ => 0
  | .coin b => weights G.K.pts G.K.slot P.narrow o G.base * coin b o W
  | .level c i m =>
    let L := weights (G.ring c).pts (G.ring c).slot P.wide o
    ∑ s, L s * (P.folded c o W v i).part (G.ring c).node ((P.blocks c).getD i 0) ((P.blocks c).drop (i + 1)).prod
      ((G.ring c).node (m + 1)) s - L G.base * levelMask c i m o W
  | .opened c s => weights (G.ring c).pts (G.ring c).slot P.narrow o s * (P.folded c o W v (P.blocks c).length).X s 0
  | .bundle b => (o.map fun j => ∑ s, (G.carrier b).slots.basis s ((G.carrier b).pts.x j) *
      P.joined b (P.net · o W.toHand (P.replies v)) s).getD 0
  | _ => 0

/-- The private term of `j` at a sum place, and zero elsewhere. -/
def privately (j : G.H) (x : G.Own) (e : G.Replies) (y : G.Entry) (p : G.Place) : (G.kind (G.sort p)).V :=
  match P.role p with
  | .sum _ term .. => term j x (P.pub (P.before (P.round p) e)) y
  | _ => 0

/-- The cut of a padded term at a sum place, and the term itself elsewhere. -/
def cut : (x : G.Spot) → Spot.V G x → Spot.V G x
  | .prog p, d => match P.role p with | .sum _ _ _ cut _ => cut d | _ => d
  | _, d => d

/-- `Σ_s L_{j,s} Σ_i b_i(j) Δ_i(j)`, for the pieces `b` of the blinds toward one target. At `none` it is `Σ_i b_i Δ_i`. -/
def blinded (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (b : G.Sets → G.Tested → (G.ring c).Λ) : (G.ring c).Λ :=
  ∑ s, weights (G.ring c).pts (G.ring c).slot P.preparers o s *
    ∑ i, (G.ring c).pts.at ((G.ring c).slot s) o (fun U => b U i) * P.tested c o W v i s

end Program
end Setting
end SeedEngine
