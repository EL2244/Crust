import Rime.BoundSessions.Model.ExpandA
import Rime.Model.Game
/-! # Bound sessions: messages of key generation and faces of the oracles -/
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting noTests)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Whole
export Rime.Whole (Hash Hash.Ans Hash.a Hash.law Hash.o stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Spot Stream With byte of shake)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}

/-- What a run sends: the entry of round 1, the entry of round 2 with its signature, the entry of round 3 with the private
messages to parties of higher number, the entry of round 4 (the locked opening if the party deals, then the locks that
it lists), and at the end the certification with the view and the public values. -/
inductive Message (ρ : Row) (W : World ρ.n)
  | one (e : FirstEntry) | two (e : SecondEntry (setting ρ W) × W.identity.Sig) | three (e : ThirdEntry (setting ρ W)) (parcels : List (Parcel (setting ρ W)))
  | four (e : List Seed) | certification (vw : Dig) (pub : Public (setting ρ W)) (s : Box × W.identity.Sig)

/-- How the game realizes its random oracles. Z and V are the oracles' points and answers, with the laws ν. O and Rep are
the calls that the adversary makes and their answers, shown reads a call from the oracles, and text says how honest
code reads its uses of the hash from the oracles. -/
structure Face {G : Setting} (T : Signer G) where
  (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (O : Type) (Rep : O → Type)
  (shown : (o : O) → Prog Z V (Rep o)) (text : (z : Ora T) → Prog Z V z.Ans)
section
variable {G : Setting} {T : Signer G}
/-- A face with one random oracle for each use of the hash, as the proof's typed oracles. -/
def typed (T : Signer G) : Face T := ⟨Ora T, Ora.Ans, Ora.law, Ora T, Ora.Ans, fun z => call z, fun z => call z⟩
/-- SHAKE256 as one random function on byte strings, read with the specification's heads, lengths and encodings, and
ExpandA as one random function of ρ. If whole holds, a call shows the whole stream; otherwise it shows the bytes that
the model's answer at that input holds, then zeros. -/
def bytes (C : Whole.Coding T) (whole : Bool) : Face T :=
  ⟨Whole.Hash, Whole.Hash.Ans C.L, Whole.Hash.law C.L, Whole.Hash, Whole.Hash.Ans C.L,
    fun | .o y => Whole.shown C whole y <$> call (Whole.Hash.o y) | .a rho => call (Whole.Hash.a rho), C.text⟩
/-- SHAKE256 as one random function on byte strings, and SHAKE128 at the 34-byte inputs of ExpandA as one random function
with 8 blocks of output. A call of SHAKE256 shows the bytes of the model's answer at that input, then zeros. Honest code computes the matrix by ExpandA as FIPS
204 writes it, but with zeros where a stream runs out. This is the face closest to
the specification. -/
def both (C : Whole.Coding T) : Face T :=
  ⟨Wide.Spot ⊕ Whole.Hash, Wide.With (Whole.Hash.Ans C.L), laws (fun _ => unif Wide.Stream) (Whole.Hash.law C.L),
    Wide.Spot ⊕ Bytes, Two (fun _ => Wide.Stream) fun _ => B C.L,
    fun | .inl y => Wide.shake y | .inr y => Whole.shown C false y <$> Wide.bytes C (.o y), fun z => (C.text z).via (Wide.bytes C)⟩
end
end Rime.BoundSessions.Model
