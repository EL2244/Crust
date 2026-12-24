import Refine.ChainRelay.Spec.Runs
/-!
# An honest answer is taken

Given says where a delivery comes from, and a relay that delivers nothing has that property. The claim here is the converse
for the last step of a pull.
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf)

/-- The state s has an open ask to p for the announcement of k, and for each part that the bitmap leaves out it remembers
the vote that k holds. -/
def Awaits (s : State) (p : ℕ) (k : Kept) (bits : List Bool) : Prop :=
  ¬(s.peer p).blocked ∧ C.me ≠ some p ∧ bits.length = k.digests.length ∧
  ∃ x ∈ openAsk s p k.digest, let o := (s.want x.1).offer x.2
    Message.decode k.announce C.size C.payload = some (.announce o.subject o.frame o.digest) ∧
    C.layout.shape o.frame = some o.shape ∧
    ∀ y ∈ (o.shape.signers.zip (pieces k.parts k.digests.length k.part)).zip bits, y.2 = false →
      part s o.subject y.1.1 = some (y.1.2, C.partDigest y.1.2)

/-- **An honest answer is taken.** Let a relay that reads bytes alike have cut the certificate m. In each state that
awaits it, the answer that rule 7 forms gives the engine m itself, under p, and nothing else. -/
def Taken : Prop := ∀ D t m x heard k, Alike C D → readSubject m D.payload = some x → cut D t x m heard = some k →
  ∀ (s : State) now p bits, Awaits C (s.admit p) p k bits →
    (receive C s now p (Message.fill k.digest (k.fill bits)).encode).actions = s.actions ++ [.deliver p m]

end Refine.ChainRelay.Spec
