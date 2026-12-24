import Shamir.Protocol.Defs
import Shamir.Spec.Completeness
/-! The steps of the proof of Finishes. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
variable {n : Nat}

def Full.AllHonest {G : Committee n} (F : Full G) : Prop := ∀ i, F.corrupt i = false

/-- The randomness of honest members is well formed. -/
structure HonestMaterial {G : Committee n} (F : Full G) : Prop where
  double : ∀ r t e, (F.op r).draws[t]? = some e →
    let x : Sharing n G.ν := fun i => (F.me r i).shamirShare (F.op r) (F.inbox r i) e.2 t
    G.scheme.valid x = true ∧ value x = sum fun i => (F.me r i).additiveShare (F.op r) e.2 t
  zero : ∀ r A t, (sum fun i => (F.source r i).zero A t) = 0
  input : ∀ bits u a b, F.op 0 = .input bits u → (a, b) ∈ bits →
    G.scheme.valid (fun i => (F.source 0 i).inputShare (F.inbox 0 i) a b) = true

def MaterialStep : Prop := ∀ n (G : Committee n) (F : Full G) C P D, F.Good C P D → F.AllHonest → HonestMaterial F

/-- All sharings are valid, and all members hold the same public values. -/
structure HonestState {G : Committee n} (F : Full G) (r : Nat) : Prop where
  valid : ∀ it, G.scheme.valid (F.sharing r it) = true
  pub : ∀ i j, (F.state r i).pub = (F.state r j).pub
  tosses : ∀ i j, (F.state r i).tosses = (F.state r j).tosses
  gamma : ∀ i j, (F.state r i).gamma = (F.state r j).gamma
  published : ∀ i j, (F.state r i).published = (F.state r j).published
  /-- all tests pass but those of steps V1 and V5 -/
  passes : ∀ i, F.passes r i = match F.op r with
    | .toss q p 0 _ => !p.stops ((F.state (r + 1) i).tosses q 0)
    | .verify q p ps _ => decide (p.defect ((F.state r i).tosses q) (F.memory r q ps) = 0)
    | _ => true

def StateStep : Prop := ∀ n (G : Committee n) (F : Full G) C P D, F.Good C P D → F.AllHonest → ∀ r, HonestState F r

/-- No product and no reshare has an error. -/
def ExactStep : Prop := ∀ n (G : Committee n) (F : Full G) C P D, F.Good C P D → F.AllHonest → ∀ r q p ps b i, F.op r = .verify q p ps b →
  p.HasErrors ps ((F.state r i).tosses q) (F.memory r q ps) fun _ => 0

end Faest.Shamir
