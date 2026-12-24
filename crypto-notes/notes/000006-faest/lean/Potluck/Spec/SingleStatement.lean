import Potluck.Spec.SingleReductions
import Faest.Spec.Statement
/-!
# FAEST′ is unforgeable with presignatures, in the random oracle model

The propositions are proved in `Potluck/Single/Main.lean` and `Numbers.lean`. The assumption games `advOW`, `advTree`, `advMU`,
`advPRP`, `advInj` and `advSPR` are the ones used for FAEST v3, and so are the terms `epsSnd`, `epsMult` and
`epsCol`. The header of `Faest/Spec/Statement.lean` says how to read them, which `η` to take, and what is
out of scope. Below, `n = qs + qp` counts signatures and presignatures together.
-/
namespace Faest
namespace Single
variable (C : Ctx)

/-- Hash queries of a reduction: those of the forger, of `n` simulated signatures and of the verifier. -/
def counts (q : Tag → Nat) (n : Nat) : Tag → Nat
  | .Hlbl => q .Hlbl + n + 2
  | t => C.qhatS q n t

/-- The secret input of `H₇` is guessed or repeats. -/
def epsIv (q : Tag → Nat) (qs : Nat) : Rat := (qs : Rat) * (q .H7 + qs) / 2 ^ (2 * C.P.lam)

/-- The value `a` of a presignature is guessed before it is released. -/
def epsProg (h : Tag → Nat) (n : Nat) : Rat := (n : Rat) * (h .H23 + n) / 2 ^ (6 * C.P.lam)

/-- Two presignatures share a hidden gate label. -/
def epsClash (n : Nat) : Rat :=
  (n : Rat) * n * C.P.nmult * C.P.lam / 2 ^ (C.P.lam + 128) + 2 ^ (2 * C.P.lam + 128) / (Ctx.fact (C.P.lam + 1) : Rat)

/-- The forgery is accepted by chance: soundness error, an ambiguous leaf commitment (FAEST only), collisions. -/
def epsForge (strong : Bool) (h : Tag → Nat) : Rat :=
  C.epsSnd h
  + (if C.P.em then (0 : Rat) else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / (2 : Rat) ^ (C.P.lam + 1))
  + (if strong then C.epsCol h else (h .H20 : Rat) * h .H20 / 2 ^ (2 * C.P.lam))

/-- All the terms that are not assumptions. -/
def stat (strong : Bool) (q : Tag → Nat) (qs qp : Nat) : Rat :=
  let n := qs + qp
  epsForge C strong (counts C q n) + epsProg C (counts C q n) n + epsClash C n + C.epsMult n + epsIv C q qs

/-- Almost-injectivity is assumed for FAEST-EM only, second-preimage resistance for strong unforgeability only. -/
noncomputable def binding (strong : Bool) (A : C.PreForger) : Rat :=
  (if C.P.em then C.advInj (injAdv C strong A) else 0) + (if strong then C.advSPR (sprAdv C A) else 0)

end Single

namespace Ctx
variable (C : Ctx) (strong : Bool) (A : C.PreForger) (q : Tag → Nat) (qs qp : Nat) (η : Rat)

/-- From hiding of the seed tree and one-wayness. -/
noncomputable def preBound : Rat :=
  C.advTree η (Single.treeAdv C strong A)
    + (1 + η) * (C.advOW (Single.inverter C strong A) + Single.binding C strong A + Single.stat C strong q qs qp)

/-- With multi-user security of AES, once per level of the tree, in the place of hiding. -/
noncomputable def preBoundMU : Rat :=
  (1 + η) ^ C.nh * (C.advOW (Single.inverter C strong A) + Single.binding C strong A + Single.stat C strong q qs qp
    + sumTo C.nh fun l => C.advMU η (C.muAdv (Single.treeAdv C strong A) l))

/-- With single-key PRP security of AES in the place of hiding, and `ow` for the one-wayness term. -/
noncomputable def preBoundPRP (ow : Rat) : Rat :=
  ((1 + η) ^ (C.P.tau * (qs + qp)) * C.renyi (qs + qp)) ^ C.nh *
    (ow + Single.binding C strong A + Single.stat C strong q qs qp
      + sumTo C.nh fun l => sumTo (C.P.tau * (qs + qp)) fun J =>
          C.advPRP η (C.prpAdv (C.muAdv (Single.treeAdv C strong A) l) J))

end Ctx

/-- Quantify over the twelve parameter sets, tables, both readings of `sk` in `H₃`, existential or strong
unforgeability, forgers with the given query bounds, and `η`. -/
def ForAllPre (P : ParamSet → (C : Ctx) → Bool → C.PreForger → (Tag → Nat) → Nat → Nat → Rat → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX strong : Bool), (faest s T skWithX).TablesOK →
    ∀ (A : (faest s T skWithX).PreForger) (q : Tag → Nat) (qs qp : Nat), (faest s T skWithX).PreBounded A q qs qp →
    ∀ η : Rat, 0 ≤ η → P s (faest s T skWithX) strong A q qs qp η

/-- The main theorem about a single signer. -/
def PreUnforgeable : Prop := ForAllPre fun _ C strong A q qs qp η =>
  probROM (C.preGame strong A) ≤ C.preBound strong A q qs qp η

def PreUnforgeableMU : Prop := ForAllPre fun _ C strong A q qs qp η =>
  probROM (C.preGame strong A) ≤ C.preBoundMU strong A q qs qp η

/-- The loss is linear in `qs + qp`. Take `η = 0`, here and in the next statement. -/
def PreUnforgeablePRP : Prop := ForAllPre fun _ C strong A q qs qp η =>
  C.P.tau * (qs + qp) * C.muBlocks ^ 2 < 2 ^ 128 →
    probROM (C.preGame strong A) ≤ C.preBoundPRP strong A q qs qp η (C.advOW (Single.inverter C strong A))

/-- For FAEST (not FAEST-EM) one-wayness also follows from PRP security, so existential unforgeability
needs nothing else. -/
def PreUnforgeableAES : Prop := ForAllPre fun s C strong A q qs qp η =>
  C.P.em = false → C.P.tau * (qs + qp) * C.muBlocks ^ 2 < 2 ^ 128 → ∀ η' : Rat, 0 ≤ η' →
    probROM (C.preGame strong A) ≤
      C.preBoundPRP strong A q qs qp η (C.owBoundPRP s.owf.beta (Single.inverter C strong A) η')

/-- Oracle calls of every reduction, and the number of keys that the inverter tests. -/
def PreResources : Prop := ForAllPre fun s C strong A q qs qp _ =>
  let n := qs + qp
  let h := Single.counts C q n
  let tag (t : Tag) (x : Query) : Bool := x.tag = t
  let B := Single.treeAdv C strong A
  B.AtMost C.isTree n ∧ B.AtMost C.isWideTree 0 ∧ (∀ t, B.AtMost (Ctx.isTreeRO t) (h t)) ∧
  (∀ l, C.MuBounded (C.muAdv B l) n C.muBlocks ∧ (∀ t, (C.muAdv B l).AtMost (Ctx.isMuRO t) (h t + n)) ∧
    ∀ J, (C.prpAdv (C.muAdv B l) J).AtMost (fun _ => true) C.muBlocks) ∧
  (∀ pk, (∀ t, (Single.tested C strong A pk).AtMost (tag t) (h t)) ∧
    (Single.tested C strong A pk).Always (·.length ≤ 1 + h .H3 + 7 * h .H5)) ∧
  (∀ t, (Single.injAdv C strong A).AtMost (tag t) (h t)) ∧
  (Single.sprAdv C A).AtMost C.isSprNew n ∧ (∀ t, (Single.sprAdv C A).AtMost (Ctx.sprTag t) (h t)) ∧
  (C.owPrp1 s.owf.beta (Single.inverter C strong A)).AtMost (fun _ => true) s.owf.beta ∧
  (C.owPrp2 s.owf.beta (Single.inverter C strong A)).AtMost (fun _ => true) (2 * s.owf.beta)

/-- The statistical terms at `2^64` signatures, or `2^64` presignatures, and `q` queries to each oracle.
The three sample points and the three bounds are those of `StatNumbers` for v3. -/
def PreStatNumbers : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX strong : Bool), ∀ qs ∈ [0, 2 ^ 64],
    let C := faest s T skWithX
    let stat (q : Nat) := Single.stat C strong (fun _ => q) qs (2 ^ 64 - qs)
    stat (2 ^ (C.P.lam - 8)) ≤ (if s = .f128s ∨ s = .f128f then 17 else 9) / 2 ^ 8 ∧
    stat (2 ^ 100) ≤ 25 * 2 ^ 100 / 2 ^ C.P.lam ∧
    stat 0 ≤ 2 ^ 69 / 2 ^ C.P.lam

end Faest
