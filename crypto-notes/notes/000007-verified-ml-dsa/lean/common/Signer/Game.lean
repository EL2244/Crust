import Game.Answers
import Fips.Verify
import Lang.Sem
/-! The game: keys, and an adversary that asks for signatures and sees all that a call shows. -/
namespace MlDsa.Signer
open Skel
open Problems (bytesOf unifT)

/-- sign quick ext: quick shows more of a rejected attempt; with ext the message is μ itself. -/
inductive Entry where
  | keygen
  | sign (quick ext : Bool)
  deriving DecidableEq
abbrev Seed := Fin 32 → Fin 256
inductive Cmd where
  | xof (p : XQ)
  /-- a new key, on a fresh secret seed -/
  | make
  /-- key number g signs; rnd is chosen by the adversary -/
  | sign (g : Nat) (quick ext : Bool) (msg : Octets) (rnd : Seed)
  /-- the seed of key g is expanded again -/
  | again (g : Nat)
  /-- the seed and the private key of key g are given away -/
  | expose (g : Nat)
abbrev Events := List Ev
/-- The events of a call of an entry on its four strings. -/
abbrev Exec := Entry → List Bytes → Orc Events
/-- The seeds, the keys (pk, sk), the signing calls (key, ext, message, reply), the keys given away, and whether a call has faulted. -/
structure World where
  seeds : List Bytes := []
  keys : List (Bytes × Bytes) := []
  log : List (Nat × Bool × Bytes × Bytes) := []
  exposed : List Nat := []
  fault : Bool := false

/-- The first reply. -/
def reply (l : Events) : Bytes × Bytes := (l.findSome? fun | .reply a b => some (a, b) | _ => none).getD ([], [])
noncomputable def step (run : Exec) (w : World) : Cmd → Orc (Ans × World)
  | .xof p => .ask p fun y => .ret (.y y, w)
  | .make => .coin (unifT Seed) fun ξ => (run .keygen [[], [], [], bytesOf ξ]).map fun l =>
      (.seen (l.map outside), { w with seeds := w.seeds ++ [bytesOf ξ], keys := w.keys ++ [reply l], fault := w.fault || l.any (·.isFault) })
  | .sign g quick ext msg rnd => match w.keys[g]? with
    | some (_ :: _, sk) => (run (.sign quick ext) [[], msg.nat, sk, bytesOf rnd]).map fun l =>
      (.seen (l.map outside), { w with log := (g, ext, msg.nat, (reply l).1) :: w.log, fault := w.fault || l.any (·.isFault) })
    | _ => .ret (.seen [], w)
  | .again g => match w.seeds[g]? with
    | some ξ => (run .keygen [[], [], [], ξ]).map fun l => (.seen (l.map outside), { w with fault := w.fault || l.any (·.isFault) })
    | none => .ret (.seen [], w)
  | .expose g => .ret (.seen [.reveal (w.seeds.getD g [] ++ (w.keys.getD g ([], [])).2)], { w with exposed := g :: w.exposed })

/-- Key, M' and signature. -/
abbrev Forgery := Nat × Octets × Octets
/-- A call has faulted, or the verifier accepts or runs out of its bounded streams, the key was not given away, and no call under
it was on M' or on its μ (strong: with this signature as the reply). -/
def won (strong : Bool) (o : Forgery) (w : World) : Orc Bool := do
  let (g, M, σ) := (o.1, o.2.1.nat, o.2.2.nat)
  let pk := (w.keys.getD g ([], [])).1
  let μ ← hash .shake256 ((← hash .shake256 pk 64) ++ M) 64
  if w.fault then return true
  if g ∈ w.exposed ∨ w.log.any fun (g', ext, m, σ') => g' = g ∧ m = (if ext then μ else M) ∧ (strong → σ' = σ) then return false
  return (← Fips.verify pk M σ) != some false

/-- Budgets: queries to the oracles, keys, and further calls. -/
def Cmd.isXof : Cmd → Nat | .xof _ => 1 | _ => 0
def Cmd.isMake : Cmd → Nat | .make => 1 | _ => 0
def Cmd.isSign : Cmd → Nat | .sign .. | .again _ => 1 | _ => 0
end MlDsa.Signer
