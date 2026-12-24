import Refine.Seed.Statement.Hash
import Refine.Seed.Statement.Session
/-!
# Each use of a hash in varve reads a cell of its own

The games draw one table for each hash and one value for each coin of a process. The first claim says that different calls of varve's hashes read cSHAKE256 at different pairs of customization
string and input. The three forms of a draw count as one call. The second says that the draws which the machine takes
from a process's seed are made at different triples of context, purpose and index. So one random function on such pairs
gives independent tables and coins. The game on this function is not played.
-/
noncomputable section
namespace Refine.Seed.Cells
open Aeneas Aeneas.Std varve_hash Refine.Seed.Hash
open Common (Bytes)
open Rust (bytes)
open Fips204.Keccak (cshake256)

/-- A call of a hash, with its arguments but the number of values. -/
inductive Use
  | draw (s : B32) (j : U8) (c : B48) (a : U8) (i : U16)
  | sid (a : B32) (b : Slice U8)
  | kem (a : B64)
  | own (a : B64)
  | process (j : U8) (a : B64) (b : B32) (c : B48)
  | run (c : B48) (b : Slice U8)
  | part (b : Slice U8)
  | post (r : B48) (j : U8) (b : Slice U8)
  | stream (r : B48) (a i j : U8) (k : B32)
  | weigh (r : B48) (a i : U8) (d : Slice B48)
  | counted (r : B48) (b : Slice U8)
  | listed (r : B48) (b : Slice U8)
  | key (r : B48) (u : U32) (j h : U8) (k : B32)
  | pad (r : B48) (u : U32) (j h : U8) (k : B32)
  | seed (r : B48) (u : U64) (b : Slice U8)
  | capsules (b : Slice U8)
  | leaf (r : B48) (u : U32) (b : Slice U8)
  | node (a b : B48)
  | root (b : Slice U8) (a : B48)
/-- The code answers the call from the output f. -/
def Use.Reads (f : ℕ → Fin 256) : Use → Prop
  | .draw s j c a i => GivesBytes (hash.draw_key s j c a i) f ∧ GivesBytes (hash.draw_wide s j c a i) f ∧
      ∀ n, GivesValues (hash.draw_values s j c a i n) f n.val
  | .sid a b => GivesBytes (hash.sid a b) f
  | .kem a => GivesBytes (hash.kem_seed a) f
  | .own a => GivesBytes (hash.own a) f
  | .process j a b c => GivesBytes (hash.process j a b c) f
  | .run c b => GivesBytes (hash.run c b) f
  | .part b => GivesBytes (hash.part b) f
  | .post r j b => GivesBytes (hash.post r j b) f
  | .stream r a i j k => ∀ n, GivesValues (hash.stream r a i j k n) f n.val
  | .weigh r a i d => ∀ n, GivesValues (hash.weigh r a i d n) f n.val
  | .counted r b => GivesBytes (hash.counted r b) f
  | .listed r b => GivesBytes (hash.listed r b) f
  | .key r u j h k => GivesBytes (hash.key r u j h k) f
  | .pad r u j h k => ∀ n, GivesValues (hash.pad r u j h k n) f n.val
  | .seed r u b => GivesBytes (hash.seed r u b) f
  | .capsules b => GivesBytes (hash.capsules b) f
  | .leaf r u b => GivesBytes (hash.leaf r u b) f
  | .node a b => GivesBytes (hash.node a b) f
  | .root b a => GivesBytes (hash.root b a) f
/-- The label and the input of a call. -/
def Use.name : Use → String
  | .draw .. => "draw"
  | .sid .. => "session"
  | .kem .. => "kem"
  | .own .. => "own"
  | .process .. => "process"
  | .run .. => "run"
  | .part .. => "part"
  | .post .. => "post"
  | .stream .. => "stream"
  | .weigh .. => "weigh"
  | .counted .. => "counted"
  | .listed .. => "listed"
  | .key .. => "key"
  | .pad .. => "pad"
  | .seed .. => "seed"
  | .capsules .. => "capsules"
  | .leaf .. => "leaf"
  | .node .. => "node"
  | .root .. => "table"
def Use.input : Use → Bytes
  | .draw s j c a i => drawIn s j c a i
  | .sid a b => bytes a.val ++ bytes b.val
  | .kem a => bytes a.val
  | .own a => bytes a.val
  | .process j a b c => processIn j a b c
  | .run c b => bytes c.val ++ bytes b.val
  | .part b => bytes b.val
  | .post r j b => postIn r j b
  | .stream r a i j k => streamIn r a i j k
  | .weigh r a i d => weighIn r a i d
  | .counted r b => bytes r.val ++ bytes b.val
  | .listed r b => bytes r.val ++ bytes b.val
  | .key r u j h k => addressIn r u j h k
  | .pad r u j h k => addressIn r u j h k
  | .seed r u b => seedIn r u b
  | .capsules b => bytes b.val
  | .leaf r u b => leafIn r u b
  | .node a b => bytes a.val ++ bytes b.val
  | .root b a => bytes b.val ++ bytes a.val
def Hashes : Prop := (fun u : Use => (label u.name, u.input)).Injective ∧
  ∀ u : Use, label u.name ≠ [] ∧ u.Reads (cshake256 (label u.name) u.input)

/-- A draw from the seed of a process, under the run r and for the party j where these count. -/
inductive Coin
  | kem | sign | phase | hedge | deal (r : Dig) (j : F) | file (r : Dig) (j : F) | part (r : Dig) | blind (r : Dig)
open Session in
def Coins : Prop := ∀ st : varve.setup.Setup, ∃ cell : Coin → Dig × ℕ × ℕ, cell.Injective ∧ ∀ (H : Calls) (π : Process),
  let key c := H.drawKey π.seed π.me (cell c).1 (cell c).2.1 (cell c).2.2
  let values c := H.drawValues π.seed π.me (cell c).1 (cell c).2.1 (cell c).2.2
  (env H st π).seed = H.drawWide π.seed π.me (cell .kem).1 (cell .kem).2.1 (cell .kem).2.2 ∧
  (phaseKeys H st π).map (·.1) ∈ [none, (H.phasePair (key .sign)).map (·.1)] ∧
  (st.plan.count.val = 0 → phaseKeys H st π = H.phasePair (key .sign)) ∧
  phaseSeed H st π = key .phase ∧ hedgeSeed H st π = key .hedge ∧
  ∀ r, (∀ j, (env H st π).dealCoins r j = key (.deal r.1 j) ∧ (env H st π).fileCoins r j = key (.file r.1 j)) ∧
    (∀ i, (env H st π).part r i = (values (.part r.1) 246).getD i.val 0) ∧
    ∀ i, (env H st π).blind r i = (values (.blind r.1) 36).getD i.val 0

def Claim : Prop := Hashes ∧ Coins
end Refine.Seed.Cells
