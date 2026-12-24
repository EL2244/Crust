import Shamir.Protocol.Defs
/-! The change of the hidden streams that realises an offset. -/
namespace Faest.Shamir.Off
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat}

/-- The data of one step. -/
structure Step (G : Committee n) where
  H : Members n
  lead : Fin n
  Hv : BitVec n
  inv : Nat → Table n G.ν
  op : Op n
  o : Nat → Fin n → K
  z : Nat → Fin n → K
  x : Party → Nat → Bool
  /-- the offset for output a of batch b -/
  target : (b a : Nat) → Fin n → K

namespace Step
variable {G : Committee n} (A : Step G)

/-- The change of member i's additive share of element k that j deals in batch b. -/
def alpha (b : Nat) (j : Fin n) (k : Nat) (i : Fin n) : K :=
  if h : k < G.ν ∧ G.seeded = false then total (range G.scheme.batch) fun a => times (A.inv a j ⟨k, h.1⟩) (A.target b a i) else 0

/-- The change of the value that j deals at the address t, k. -/
def beta (t k : Nat) (j : Fin n) : K := match A.op with
  | .input .. => if h : k < 3 then times (G.roles.owner ⟨k, h⟩ t = j) (.ofBool (A.x ⟨k, h⟩ t)) else 0
  | _ => sum (A.alpha t j k)

def spread (u : Fin n → K) (a b : Fin n) : K := if a < b then (if a = A.lead then u b else if b = A.lead then u a else 0) else 0

def seededZero (t : Nat) (i : Fin n) : K := if G.seeded then A.o t i + sum ((G.scheme.one A.H).scale (sum (A.o t)) i) else 0

def delta : StreamId n → Nat → Nat → Nat → K
  | .own j, t, k, p => if p = 0 then sum (A.alpha t j k) else 0
  | .share j i, t, k, p => if h : p < G.ν ∧ G.scheme.court j i = false then (G.scheme.one A.H).scale (A.beta t k j) i ⟨p, h.1⟩ else 0
  | .pad j i, t, k, p => if p = 0 ∧ j ≠ i then
      (if k = G.ν then A.spread (A.seededZero t) j i else if k = G.ν + 1 then A.spread (A.z t) j i else A.alpha t j k i) else 0
  | .group Q, t, k, p => if G.seeded ∧ Q = A.Hv ∧ k = 0 ∧ p = 0 then sum (A.o t) else 0

structure Good (corrupt : Members n) (inputs : Party → Nat) : Prop where
  laws : G.scheme.Laws
  size : A.H.size = n - G.scheme.d
  honest : ∀ i, A.H i = true → corrupt i = false
  lead : A.H A.lead = true
  Hv : setOf A.Hv = A.H
  invOut : ∀ a j k, a < G.scheme.batch → A.H j = false → A.inv a j k = false
  inv : ∀ a a' v, a < G.scheme.batch → a' < G.scheme.batch → (G.scheme.mix a').eval ((A.inv a).scale v) = if a' = a then v else 0
  o : ∀ t i, A.o t i = if A.H i then A.op.draws[t]?.elim 0 (·.2.proj (A.o t i)) else 0
  z : ∀ t i, A.z t i = if A.H i then A.op.products[t]?.elim 0 (fun p => if p.masked then p.field.proj (A.z t i) else 0) else 0
  sum : ∀ t, sum (A.z t) = 0
  x : ∀ a b, A.x a b = true → b < inputs a ∧ corrupt (G.roles.owner a b) = false
  target : ∀ b a i, A.H i = false → A.target b a i = 0

end Step

end Faest.Shamir.Off
