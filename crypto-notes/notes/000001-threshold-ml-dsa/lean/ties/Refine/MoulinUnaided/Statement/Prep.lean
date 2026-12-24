import Refine.MoulinUnaided.Statement.Tools
import Moulin.Statement.Sampler
/-! # Preprocessing on bytes

The three sessions that run a program share their first rounds and the final check (section 4 and Table 4). The engine
and the programs enter as two interfaces: the steps of an engine as functions of replies, and a program as a tree of
rounds. This file says what the sessions feed them and where their outputs go. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical Finset

/-- A program at one holder. A round sends the shares x and reads any values in return. -/
inductive Steps (β : Type) | done (b : Except Abort β) | round (x : List Fp) (next : List Fp → Steps β)
inductive EngineStep | upload | jointKey | multiply | commit | respond
/-- The steps of an engine on its states ε, for one layout. The final check reads ω of the program. A step that draws
takes a stream, and the key step takes the streams of its pad, each with the flag that it is taken away. -/
structure Engine (ε ω : Type) where
  fields : EngineStep → ℕ → List Field
  upload : Option Bytes → List ℕ → ℕ → Stream → ε × List Bytes × List Fp
  jointKey : ε → Landed → ℕ → Stream → List (Stream × Bool) → ε × List Bytes
  multiply : ε → Landed → ℕ → Coin → Stream → Except Abort (ε × List Bytes × List Fp)
  projected : ε → Landed → ℕ → Except Abort ε
  commit : ε → Coin → ω → Stream → Except Abort (ε × List Bytes)
  respond : ε → Landed → ℕ → Coin → Except Abort (ε × List Bytes)
  check : ε → Landed → ℕ → Except Abort Unit
  /-- The coordinator decodes the products, opens those at the places shown and hands place i of n those at held i n. -/
  slots : ℕ → List ℕ → List Fp
  shown : List ℕ
  held : ℕ → ℕ → List ℕ

/-! ## Fields of fixed form -/
def plain (r : Route) (entry : List Form) (src dst : Side) : Field := ⟨r, entry, entry, src, dst⟩
def nonces (src : Side) : List Field := [plain .listed [.bytes 64] src .all]
def commitments (n : ℕ) (src dst : Side) : Field := plain .listed (List.replicate n (.bytes 128)) src dst
def tossing' (ι : ℕ) (src dst : Side) : Field := plain (.echo (tossName ι)) [.bytes 64] src dst
def toAll (n : ℕ) : Field := plain .summed [.mod P n] .signers .all
/-- A round with entries for its first fields. -/
def withFirst (fs : List Field) (d : List Bytes) : Round := ⟨fs, d ++ List.replicate (fs.length - d.length) []⟩

/-- The openings of this party's tosses, the reply that lists the commitments in its field at, the engine, the shares of
fresh values and of products, the reply to the final check's first message, and the next CRS seed. -/
structure Prep (ε : Type) where
  (rnds : List Bytes) (listed : Option (Landed × ℕ)) (engine : Option ε) (fresh products : List Fp) (first : Option Landed)
  seed : Bytes
variable {ε ω : Type} (O : Calls) (E : Engine ε ω) (ch : Chan) (c : Coins)
def Prep.start : Prep ε := ⟨[], none, none, [], [], none, List.replicate 64 0⟩
namespace Prep
variable (p : Prep ε) (l : Landed)
def draws : Except Abort Stream := c.stream O .early "engine" ch.next []
/-- Toss ι, one of the tosses from 1 on, from the echo in field 0 of the reply l. -/
def coin (ι : ℕ) : Except Abort Coin := do let (k, i) ← due p.listed; toss O ch.sid k i (ι - 1) l 0 ι
/-- Round 1 at a signer: the commitments to the tosses 1 to n, and the upload. -/
def upload (n : ℕ) : Except Abort (Prep ε × List Bytes) := do
  let (y, rnds) ← tossing O ch c (List.range' 1 n)
  let (e, d, fresh) := E.upload ch.crs ch.parties.signers ch.place (← draws O ch c)
  pure ({ p with rnds := rnds, engine := some e, fresh := fresh }, y :: d)
/-- Round 2: the opening of toss 1 and the key step, on the upload that starts at field i. -/
def key (i : ℕ) : Except Abort (Prep ε × List Bytes) := do
  let pad := (ch.parties.others .signers ch.place).map fun j => (ch.shared O "prep" [le 2 ch.next, ch.dg] j, decide (j < ch.place))
  let (e, d) := E.jointKey (← due p.engine) l i (← draws O ch c) pad
  pure ({ p with engine := some e }, p.rnds.getD 0 [] :: d)
/-- Round 3: the products. -/
def multiply : Except Abort (Prep ε × List Bytes) := do
  let t ← p.coin O ch l 1
  let (e, d, x) ← E.multiply (← due p.engine) l 1 t (← draws O ch c)
  pure ({ p with engine := some e, products := x }, d)
/-- A signer adds the values that field i hands it to its shares of the products. -/
def takeProducts (i : ℕ) : Except Abort (Prep ε) :=
  if ch.party then do
    let e ← E.projected (← due p.engine) l i
    let handed := (E.held ch.place ch.parties.signers.length).zip (readMod P (l.own.getD i []))
    pure { p with engine := some e, products := handed.foldl (fun v (n, x) => v.set n (v.getD n 0 + x)) p.products }
  else pure p
/-- The shares x of a round of the program, padded. -/
def pending (x : List Fp) : List Fp := ch.pad O "prep" [le 2 ch.next, ch.dg] x
def opening (x : List Fp) : Round := ⟨[.values x.length], [packMod (pending O ch x)]⟩
def checkFields (n : ℕ) : ℕ → List Field
  | 0 => [tossing' 2 .signers .signers] | 1 => E.fields .commit n | 2 => [tossing' 3 .signers .signers]
  | 3 => E.fields .respond n | _ => [echo "final" [] .all .signers]
/-- Round r of the final check, on the reply l to the round before, where w is what the program opened. The total of toss 2
is the next CRS seed, and the early key goes with the engine's last draw. -/
def finalCheck (w : ω) (r : ℕ) : Except Abort (Prep ε × Coins × Round) := do
  let round := withFirst (checkFields E ch.parties.signers.length r)
  if r = 1 then
    let t ← p.coin O ch l 2
    let p := { p with seed := t.total }
    if ch.party then
      let (e, d) ← E.commit (← due p.engine) t w (← draws O ch c)
      pure ({ p with engine := some e }, c.erase .early, round d)
    else pure (p, c.erase .early, round [])
  else if ¬ ch.party then pure (p, c, round [])
  else if r = 0 then pure (p, c, round [p.rnds.getD 1 []])
  else if r = 2 then pure ({ p with first := some l }, c, round [p.rnds.getD 2 []])
  else if r = 3 then
    let t ← p.coin O ch l 3
    let (e, d) ← E.respond (← due p.engine) (← due p.first) 0 t
    pure ({ p with engine := some e, first := none }, c, round d)
  else do
    E.check (← due p.engine) l 0
    pure ({ p with engine := none }, c, round [])
end Prep
/-- What the products decode to: the opened values, and then the values for each of n signers. -/
def Engine.handOut (n : ℕ) (sums : List ℕ) : List (List Fp) :=
  if sums = [] then [] else let x := E.slots n sums
    E.shown.map (x.getD · 0) :: (List.range n).map fun i => (E.held i n).map (x.getD · 0)

/-! ## Weights and wide draws -/
/-- The Lagrange weight at 0 of place j among the signers. -/
def Parties.weight (ps : Parties) (K : Type) [_root_.Field K] (j : ℕ) : K :=
  ((ps.others .signers j).map fun i => (ps.signers.getD i 0 : K) / ((ps.signers.getD i 0 : K) - ps.signers.getD j 0)).prod
/-- lw, the hash of the weights modulo P and modulo q. -/
def Parties.lw (ps : Parties) : Bytes :=
  O.digest "lagrange" [packMod ((ps.places .signers).map (ps.weight Fp)), packMod ((ps.places .signers).map (ps.weight Fq))]
/-- Draw t from the table of deviation 13.2, on 16 bytes of the stream f. -/
def tableDraw (f : Stream) (t : ℕ) : ℤ :=
  let x := ∑ i : Fin 16, (f (16 * t + i)).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 155 | x / 2 < Sampler.c 13.2 155 16 k}
  if x % 2 = 1 then -size else size
/-- Value i of a wide Gaussian with the widths d, from four streams side by side. -/
def wideDraw (d : ℕ × ℕ) (f : ℕ → Stream) (i : ℕ) : ℤ :=
  let ws := Sampler.weights d.1 d.2
  ∑ t : Fin ws.length, ws[t] * tableDraw (f (i % 4)) (ws.length * (i / 4) + t)
end Refine.MoulinUnaided.Wire
