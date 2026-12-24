import Gyre.Async.Statement.Model.Parameters
/-! # Outputs, resharing and key generation as functions

This module defines, as functions, the steps of the specification that build a new output in resharing and key
generation. It covers the encryption of rule S1, the FIX test of rule S2, the output of rule S4, and the share test of
rule S8.

Each function reads wires `x`. A member's own points give its point of each value, and the values at 0 of the dealt
polynomials give the value itself. A chunk is one value of `A`. Chunk 0 is s1 in each output. The specification fills
a blank output's s2 and ω into the other two chunks, so the steps rho and pub read them through the forms `circ.omega`
and `circ.tee`.

The model replaces the bitwise sum of rule S1 with a sum in `A`. It also defines the flags that switch off single
rules of these steps. -/

namespace Gyre.Async

namespace Flag
/-- Rule S2 requires that FIX hold acknowledgements from n' - a' or more positions of the target. The flag accepts one
fewer. -/
def fixShort : Flag := ⟨10⟩
/-- Rule S8 passes a share and its openings only if the openings are binary. The flag drops this part of the test. -/
def openingNotBinary : Flag := ⟨22⟩
/-- Rules S2 and R9 count only distinct positions of one named committee. The flag drops the test that the positions in
FIX are distinct positions of the target. -/
def fixRepeats : Flag := ⟨2321⟩
/-- Rule R6 counts an acknowledgement only if its signature holds under the key at its signer's position in the target.
The flag drops the test of the signatures in FIX. -/
def fixUnsigned : Flag := ⟨2323⟩
/-- Rule S3 lets a member open a share or opening only for a position with no acknowledgement in FIX. The flag opens those
of the acknowledged positions as well. -/
def revealAcked : Flag := ⟨3700⟩
/-- Key generation runs steps 1 to 3 of the specification toward a blank output, so no value of the key opens. The flag
opens the blank output's values in step 3. -/
def keygenOpensKey : Flag := ⟨3701⟩
/-- In step 4 of the specification, the new output keeps the old output's key. The flag adds 1 to the first part of the
old key. -/
def keyNotKept : Flag := ⟨3702⟩
/-- In step 4 of the specification, rho is the first 32 bytes of H on ω alone. The flag puts the session's number before
the opened values of ω wherever the model reads rho. This affects the key and the step pub, which opens t under the
matrix A that rho fixes. -/
def rhoNotAlone : Flag := ⟨3703⟩
/-- Rule S4 builds the output with the target of OPEN as its committee. The flag takes the session's committee instead. -/
def endorseOldCommittee : Flag := ⟨3704⟩
/-- Step 1 of the specification draws uniform v_1 to v_d'. The flag draws only v_1 to v_f', so the new shares have degree
f'. -/
def shareDegreeF : Flag := ⟨3879⟩
/-- Rule S2 accepts FIX only in resharing and key generation. The flag drops the test of the kind. -/
def fixInSign : Flag := ⟨3889⟩
/-- Rule S2 requires acknowledgements from n' - a' or more positions of the target. The flag requires n - a instead, the
counts of the session's committee. -/
def fixSessionCount : Flag := ⟨3894⟩
/-- Rule R6 counts an acknowledgement only for the sid that it names. The flag lets FIX also count one that names the sid
of the session's output. -/
def fixOldSid : Flag := ⟨3895⟩
/-- Rule R6 checks an acknowledgement under the key at its signer's position in the target. The flag makes FIX read the
key at that position of the session's committee instead. -/
def fixSessionKeys : Flag := ⟨3899⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- The entries of a list of pairs in turn, as one vector. -/
def flat (xs : List (A × A)) : List A := xs.flatMap fun y => [y.1, y.2]

/-- The `m` pairs that the vector `cs` holds in turn from place `k` on. A place beyond the end of `cs` reads 0. -/
def pairsAt (cs : List A) (k m : ℕ) : List (A × A) :=
  (List.range m).map fun g => (cs.getD (k + 2 * g) 0, cs.getD (k + 2 * g + 1) 0)

/-- This tests that each opening of the share has coefficients in {0, 1}, as the specification requires. The test reads a
coefficient y as binary when y * y = y. -/
def binaryOpenings (x : Share A) : Bool := x.all fun y => decide (y.2 * y.2 = y.2)

/-- The positions of the target with no acknowledgement in FIX (rule S3). -/
def unacked (s : Sid P A) (acks : Acks A) : List ℕ := s.positions'.filter fun j => (acks.lookup j).isNone

namespace Ctx

variable (c : Ctx K A P) (F : Faults)

/-- Chunk `k` of the new output's values.

In key generation, the circuit forms them from trits and uniform values of DEAL 1 (rule X3). Otherwise the function
reads the wire `.key k`, which is chunk `k` of the session's output. -/
def newVal (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (x : Wire → A) (k : ℕ) : A :=
  if s.hd.kind = .keygen then (c.circ.secret s η vals k).ev (onFirst x) else x (.key k)

/-- Step 1 of the specification for chunk `k` and position `j` of the target.

The share is the chunk's value plus the sum of j^g v_g for g from 1 to d', where the v_g are uniform. The opening is
the 3,584 bits that the circuit draws for this chunk and position. -/
def newChunk (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (x : Wire → A) (k j : ℕ) : A × A :=
  (c.newVal s η vals x k + ((List.range' 1 s.d').map fun g => (j : A) ^ g * x (c.coefWire s η k g)).sum,
    (c.circ.bits s η vals k j).ev (onFirst x))

/-- Step 2 of the specification: the share and openings of position `j` of the target, one pair for each chunk of the new
output. -/
def newShare (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (x : Wire → A) (j : ℕ) : Share A :=
  (List.range s.chunks').map fun k => c.newChunk s η vals x k j

/-- The wires that the new shares of step 1 read. They are `x`, except under the flag `shareDegreeF`, where they read 0
for each v_g with g above f'. -/
def shareWires (s : Sid P A) (η : Shape) (x : Wire → A) : Wire → A :=
  if F .shareDegreeF then fun w => if (List.range s.chunks').any fun k => (List.range' (s.f' + 1) s.a').any fun g =>
    decide (w = c.coefWire s η k g) then 0 else x w
  else x

theorem shareWires_none (s : Sid P A) (η : Shape) (x : Wire → A) : c.shareWires Faults.none s η x = x := rfl

/-- The values that step 3 of the specification opens after FIX. Rule S3 says the same of a member.

The values come in this order:
- the commitments of the share and openings of each position of the target;
- the share and openings of each position with no acknowledgement in FIX.

Under the flag `revealAcked`, the list also opens those of the acknowledged positions. Under `keygenOpensKey`, it also
opens the new values in key generation. -/
def comsVals (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (acks : Acks A) (x : Wire → A) : List A :=
  (s.positions'.flatMap fun j => flat ((c.newShare s η vals (c.shareWires F s η x) j).map c.com)) ++
    ((unacked s acks ++ if F .revealAcked then acks.map (·.1) else []).flatMap fun j =>
      flat (c.newShare s η vals (c.shareWires F s η x) j)) ++
    if F .keygenOpensKey && decide (s.hd.kind = .keygen) then (List.range s.chunks').map (c.newVal s η vals x) else []

/-- The opened values of ω from a blank output, which step 4 of the specification adds to step 3. `ys` gives the blank
output's chunks. -/
def omegaOn (ys : ℕ → A) : List A := c.circ.omega.map fun φ => φ.ev ys

/-- The opened values of t = A s1 + s2, which the last step opens by step 4 of the specification. The opened values `rho`
of ω fix A, and `ys` gives the blank output's chunks. -/
def teeOn (rho : List A) (ys : ℕ → A) : List A := (c.circ.tee rho).map fun φ => φ.ev ys

/-- The key that ω and t give on the blank output's chunks `ys` (step 4 of the specification). Each of ω and t opens by
rule O1 among members with the count `f`. -/
def keyOn (f : ℕ) (ys : ℕ → A) : A × A :=
  c.circ.key (padded f (c.omegaOn ys)) (padded f (c.teeOn (padded f (c.omegaOn ys)) ys))

/-- The values that the steps coms, rho and pub open (steps 3 and 4 of the specification).

The game opens ω in a step of its own, rho, which reads the same FIX as coms. The step pub reads rho as the opened
values of ω. Under the flag `rhoNotAlone`, pub also reads the session's number, as `newKey` does. Other steps have no
values here. -/
def reshareVals (s : Sid P A) (η : Shape) (pub : Pub P A) (st : Step) (x : Wire → A) : List A :=
  match st with
  | .coms => c.comsVals F s η pub.vals (pub.acks.getD []) x
  | .rho => c.omegaOn fun k => x (.key k)
  | .pub =>
    c.teeOn (if F .rhoNotAlone then (s.hd.num : A) :: valsAt pub.vals .rho else valsAt pub.vals .rho)
      fun k => x (.key k)
  | _ => []

/-- The new output's key (step 4 of the specification).

From a blank output, the key comes from rho and t: rho is the first 32 bytes of H on ω alone, and `pb` holds t = A s1
+ s2. Otherwise the new output keeps the old output's key. Key generation has no output, so its output is blank. `rho`
and `pb` are the opened values of the steps rho and pub. -/
def newKey (s : Sid P A) (rho pb : List A) : Option (A × A) :=
  if s.fromBlank then some (c.circ.key (if F .rhoNotAlone then (s.hd.num : A) :: rho else rho) pb)
  else if F .keyNotKept then s.key.map fun y => (y.1 + 1, y.2) else s.key

/-- The output that a member builds on FIX by rule S4.

It takes the fresh bytes and encrypted shares of FIX, the revealed shares and openings of the positions with no
acknowledgement in FIX (rule S3), and the target of OPEN as its committee. `cs`, `rho` and `pb` are the opened values
of the steps coms, rho and pub. The slot of an acknowledged position holds the encrypted share from its
acknowledgement. Each other slot holds the opened pairs read from `cs`. -/
def mkOut (s : Sid P A) (acks : Acks A) (cs rho pb : List A) : Out P A :=
  ⟨s, ⟨if F .endorseOldCommittee then s.committee else s.hd.target, c.newKey F s rho pb,
    s.positions'.map fun j => pairsAt cs (2 * s.chunks' * (j - 1)) s.chunks',
    s.positions'.map fun j => match acks.lookup j with
      | some y => .encrypted y.1 y.2
      | none => .shown (pairsAt cs (2 * s.chunks' * s.n' + 2 * s.chunks' * (unacked s acks).idxOf j) s.chunks')⟩⟩

/-- Rule S1: party `p` adds to its share, item by item, a pad from H on its storage seed, the sid, the target position `j`
and 32 fresh bytes `r`. The sum in `A` stands for the bitwise sum of the specification. The rule's pad also names ns and
the two committees of the session, which the model's sid holds. -/
def encryptShare (p : P) (s : Sid P A) (j r : ℕ) (x : Share A) : Share A :=
  x.zipIdx.map fun y => y.1 + c.pad p s j r y.2

/-- Rule S8: party `p` subtracts its pad from an encrypted share. -/
def decryptShare (p : P) (s : Sid P A) (j r : ℕ) (x : Share A) : Share A :=
  x.zipIdx.map fun y => y.1 - c.pad p s j r y.2

/-- Rule S8: what party `p` reads at position `j` of an output, encrypted or revealed. It decrypts an encrypted slot. The
caller gives `p`'s position in the output's committee and tests that the process holds the output. -/
def readShare (p : P) (o : Out P A) (j : ℕ) : Option (Share A) :=
  (o.body.slots[j - 1]?).map fun y => match y with
    | .encrypted r z => c.decryptShare p o.sid j r z
    | .shown z => z

/-- Rule S8: a share and its openings pass if the openings are binary and, with the share, give the commitments of that
position. Rule R3 adds a test of the length: one pair for each chunk of the output. -/
def sharePass (o : Out P A) (j : ℕ) (x : Share A) : Bool :=
  decide (x.length = o.body.chunks) && (F .openingNotBinary || binaryOpenings x) &&
    decide (o.body.coms[j - 1]? = some (x.map c.com))

/-- Rule S2: FIX is valid in resharing and key generation when it holds acknowledgements from n' - a' or more positions of
the target. Each acknowledgement counts under the key at its position in the target (rule R6). `auth` says whether a
party's signature passes.

The test leaves out the order of the positions and the length of the encrypted shares (rule R3), so it allows more
runs than the specification. The wait of rule S2 decides only when a FIX forms. -/
def fixOk (auth : P → Signed P A → Bool) (s : Sid P A) (acks : Acks A) : Bool :=
  (F .fixInSign || decide (s.hd.kind ≠ .sign)) && (F .fixRepeats || positionSet s.n' (acks.map (·.1))) &&
    decide ((if F .fixShort then s.n' - s.a' - 1 else if F .fixSessionCount then s.n - s.a else s.n' - s.a') ≤
      acks.length) &&
    acks.all fun y => (if F .fixSessionKeys then s.party y.1 else s.party' y.1).any fun p =>
      F .fixUnsigned || auth p (.ack s y.2.1 y.2.2) ||
        (F .fixOldSid && s.out.any fun o => auth p (.ack o.sid y.2.1 y.2.2))

end Ctx

end Gyre.Async
