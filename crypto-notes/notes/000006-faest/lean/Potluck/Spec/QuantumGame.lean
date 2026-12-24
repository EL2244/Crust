import Potluck.Spec.PreGame
import Faest.Spec.QProb
/-! # Unforgeability with presignatures against quantum forgers

The game of `PreGame.lean`, for a forger that may also query the hash functions in superposition. Its calls
to the signer are classical. Quantum programs are those of `Faest/Spec/QProb.lean`. -/
namespace Faest.Ctx
variable (C : Ctx)

structure QPreForger (C : Ctx) where
  /-- the dimension of its register -/
  d : Nat
  run : PK C.P → QProg C.PreSig C.P.M d (Bits × Bits)

def qPreGame (strong : Bool) (A : C.QPreForger) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) =>
  ((A.run pk).simulate (C.preOracles k pk) (fun _ _ => none) {}).bind fun ((msg, σ), s) => .ofProg do
    let ok ← C.verifyBits' pk msg σ
    pure (ok && C.isFresh strong s.signed msg σ)

/-- At most `q` queries to each hash function, classical or in superposition, `qs` ordinary signatures and
`qp` presignatures. -/
def QPreBounded (A : C.QPreForger) (q qs qp : Nat) : Prop :=
  ∀ pk, (∀ t, (A.run pk).AtMost (PreQ.isRO t) (·.tag = t) q) ∧
    (A.run pk).AtMost PreQ.isSign (fun _ => false) qs ∧ (A.run pk).AtMost PreQ.isPre (fun _ => false) qp

end Faest.Ctx
