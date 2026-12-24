import Faest.Spec.OwPrp
/-!
# An inverter that tests few keys

The inverter for A0 pairs each `H₅` query with the first seven transcripts that have the same IV
(the forgery and six signatures), so it evaluates the one-way function at most `1 + q̂₃ + 7 q̂₅` times,
with the counts `q̂` of `qhat`.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- `candidates`, with at most seven masks per `H₅` query. -/
def candidatesCapped (log : List Query) (ms : List (Masks C)) : List C.Key :=
  log.flatMap fun q => C.candidates [q] ((ms.filter (·.iv == ofBits 128 q.inp)).take 7)

/-- The keys that `inverterCapped` tests. -/
def testedCapped (A : C.Forger) (pk : PK C.P) : Prog C.O (List C.Key) := do
  let ((msg, σ, _), st) ← C.simGame A pk
  let (_, iv, lv) ← C.reopen pk msg σ
  let d : C.Key := σ.d.setWidth _
  let labels := C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c (C.streams iv lv))
  let ms := ⟨iv, labels.map (· ^^^ d)⟩ :: st.recs.map (·.masks)
  pure (d :: C.candidatesCapped st.log ms)

/-- The inverter for A0. It simulates the random oracle itself. If no tested key is valid, it outputs an invalid key. -/
def inverterCapped (A : C.Forger) (pk : PK C.P) : Prog Sig.empty C.Key :=
  ((C.testedCapped A pk).simulate lazyRO []).bind fun r =>
    .pure ((r.1.find? (C.validKey pk)).getD (.allOnes _))

/-- Seven simulated signatures share an IV. -/
def epsMult (qs : Nat) : Rat :=
  (qs : Rat) ^ 7 * (C.P.lam / 2 ^ 128) ^ 6 + 2 ^ (2 * C.P.lam + 128) / (fact (C.P.lam + 1) : Rat)

/-- Everything except the seed tree and one-wayness. -/
noncomputable def restBound (A : C.Forger) (q : Tag → Nat) (qs : Nat) : Rat :=
  let h := C.qhat q qs
  C.epsMult qs + C.epsAmb A h + C.epsSnd h + C.epsSim h qs

noncomputable def eufBoundCapped (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  C.advTree η (C.treeAdv A) + (1 + η) * (C.advOW (C.inverterCapped A) + C.restBound A q qs)

noncomputable def eufBoundMUCapped (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  (1 + η) ^ C.nh * (C.advOW (C.inverterCapped A) + C.restBound A q qs
    + sumTo C.nh fun h => C.advMU η (C.muAdv (C.treeAdv A) h))

/-- The single-key bound, with `ow` in the place of the inverter's advantage. -/
noncomputable def eufBoundPRPWith (ow : Rat) (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh * (ow + C.restBound A q qs +
    sumTo C.nh fun h => sumTo (C.P.tau * qs) fun J =>
      C.advPRP η (C.prpAdv (C.muAdv (C.treeAdv A) h) J))

noncomputable def eufBoundPRPCapped (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  C.eufBoundPRPWith (C.advOW (C.inverterCapped A)) A q qs η

/-- FAEST (not FAEST-EM): every computational term is a PRP advantage against AES. -/
noncomputable def eufBoundAES (β : Nat) (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η η' : Rat) : Rat :=
  C.eufBoundPRPWith (C.owBoundPRP β (C.inverterCapped A) η') A q qs η

end Ctx
end Faest
