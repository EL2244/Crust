import NistP.Cert.Inv.FrontDefs
/-!
# Divsteps in 32-bit vector lanes (definitions)

An inversion takes four lanes of each register: `A = (64 f, U, 0, V)`, `G = (128 g, 2 Q, 0, 2 R)`, and the counter
`z = 2 y + 1` in every lane.  Two lanes make a 64-bit word.
-/
namespace NistP.Inversion

abbrev Lane := BitVec 32

def lane (a : Int) : Lane := BitVec.ofInt 32 a
def loL (x : Word) : Lane := x.setWidth 32
def hiL (x : Word) : Lane := (x >>> 32).setWidth 32
def pack (lo hi : Lane) : Word := lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)

/-- `vpsignd` in one lane. -/
def psign (a b : Lane) : Lane := if b.msb then -a else if b = 0 then 0 else a

/-- `vpmaxud` in one lane. -/
def umax (a b : Lane) : Lane := if a.toNat < b.toNat then b else a

/-- The low byte of `g` as the top byte of a lane. -/
def topByte (g : Word) : Lane := (loL g &&& 0xff) <<< 24

def laneA (m a g z : Lane) : Lane := if (psign z m).msb then g.sshiftRight 1 else a
def laneG (m a g z : Lane) : Lane := g.sshiftRight 1 + psign a (psign z m)
def laneZ (m z : Lane) : Lane := umax z (psign z m) + 2

structure DualRegs where
  a0 : Word
  a1 : Word
  g0 : Word
  g1 : Word
  z0 : Word
  z1 : Word
  deriving Repr, DecidableEq

def wordA (m : Lane) (a g z : Word) : Word := pack (laneA m (loL a) (loL g) (loL z)) (laneA m (hiL a) (hiL g) (hiL z))
def wordG (m : Lane) (a g z : Word) : Word := pack (laneG m (loL a) (loL g) (loL z)) (laneG m (hiL a) (hiL g) (hiL z))
def wordZ (m : Lane) (z : Word) : Word := pack (laneZ m (loL z)) (laneZ m (hiL z))

/-- One step of one inversion. -/
def dualStep (w : DualRegs) : DualRegs :=
  let m := topByte w.g0
  ⟨wordA m w.a0 w.g0 w.z0, wordA m w.a1 w.g1 w.z1, wordG m w.a0 w.g0 w.z0, wordG m w.a1 w.g1 w.z1,
    wordZ m w.z0, wordZ m w.z1⟩

/-- The residue modulo `2^25` in `[-2^24, 2^24)`, and the part above it. -/
def centre (x : Int) : Int := (x + 2 ^ 24) % 2 ^ 25 - 2 ^ 24
def above (x : Int) : Int := (x + 2 ^ 24) / 2 ^ 25

def State.centred (s : State) : State := ⟨s.y, centre s.f, centre s.g⟩

/-- The registers after `i` steps of a group from the state `s`; if `ex`, the first lanes are exact. -/
structure DualRep (ex : Prop) (i : Nat) (w : DualRegs) (s : State) : Prop where
  u : hiL w.a0 = lane (2 ^ (25 - i) * (mat halfDelta s i).u)
  v : hiL w.a1 = lane (2 ^ (25 - i) * (mat halfDelta s i).v)
  q : hiL w.g0 = lane (2 * (2 ^ (25 - i) * (mat halfDelta s i).q))
  r : hiL w.g1 = lane (2 * (2 ^ (25 - i) * (mat halfDelta s i).r))
  a1 : loL w.a1 = lane 0
  g1 : loL w.g1 = lane 0
  z : loL w.z0 = lane (2 * (run halfDelta s i).y + 1) ∧ hiL w.z0 = loL w.z0 ∧ loL w.z1 = loL w.z0 ∧ hiL w.z1 = loL w.z0
  f : (2 : Int) ^ (32 - i) ∣ (loL w.a0).toNat - 64 * (run halfDelta s i).f
  g : (2 : Int) ^ (32 - i) ∣ (loL w.g0).toNat - 128 * (run halfDelta s i).g
  exact : ex → loL w.a0 = lane (64 * (run halfDelta s i).f) ∧ loL w.g0 = lane (128 * (run halfDelta s i).g)

end NistP.Inversion
