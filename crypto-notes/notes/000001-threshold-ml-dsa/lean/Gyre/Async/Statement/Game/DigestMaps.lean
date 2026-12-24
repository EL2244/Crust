import Gyre.Async.Statement.Model.Types
/-! # A map on leaves, applied to the roots in headers

This module lifts a map `g` on leaves to every object in the model that holds roots. A root stands for its digest. So
`g` acts on each root of a header, wherever the header appears: in a statement, in a DEAL, in a digest of rule K4, in
a check or proof, and in the frames and signed objects that carry these. The maps leave all other data unchanged. In
particular, they do not touch the keys, items and leaves that a frame carries as content. -/
namespace Gyre.Async.Rename
variable {P A : Type} (g : Leaf P A → Leaf P A)
/-- Applies `g` to every root in `H.roots` and keeps the other fields of the header `H`. -/
def onHd (H : Header P A) : Header P A := { H with roots := H.roots.map (·.map g) }
/-- Applies `onHd g` to the header of the say `y` and keeps its other fields. -/
def onSay (y : Say P A) : Say P A := { y with hd := onHd g y.hd }
/-- Applies `onSay g` to every say that the statement `st` holds in its field `about`, and keeps its other fields. -/
def onStmt (st : Stmt P A) : Stmt P A := { st with about := st.about.map (·.map (onSay g)) }
/-- Applies `onStmt g` to the statement in each pair of `D`, and keeps the first component of each pair. -/
def onSts (D : Stmts P A) : Stmts P A := D.map fun y => (y.1, onStmt g y.2)
/-- Applies `onSts g` to the dealt statements in the field `deal` of the digest `dg`, and keeps its other fields. -/
def onDigest (dg : Digest P A) : Digest P A := { dg with deal := onSts g dg.deal }
/-- Applies `onDigest g` to the digests in the field `dg` of the proof `pf`, and keeps its other fields. -/
def onProof (pf : Proof P A) : Proof P A := { pf with dg := pf.dg.map (onDigest g) }
/-- Applies `onSts g` to the statements of a `deal` entry and returns every other entry unchanged. -/
def onEntry : Entry P A → Entry P A | .deal s b D => .deal s b (onSts g D) | e => e
/-- Applies `onStmt g` to a signed statement and returns every other signed object unchanged. -/
def onSigned : Signed P A → Signed P A | .stmt st => .stmt (onStmt g st) | b => b
/-- Applies `g` to the roots inside a payload. It maps the header of a `deal`, `ask` or `forward` payload, the statement
of a `stmt` payload, the statements of an `answer`, the entry of an `echo`, the digest of a `digest` payload, and the
proof of a `check`, `proof` or `proofEcho` payload. It keeps the keys, items, leaves, indices and the statement `st`
of checks and proofs, and it returns every other payload unchanged. -/
def onPay : Pay P A → Pay P A
  | .deal H k it => .deal (onHd g H) k it | .stmt st => .stmt (onStmt g st) | .ask H hs => .ask (onHd g H) hs
  | .answer b D lvs => .answer b (onSts g D) lvs | .forward i H lf => .forward i (onHd g H) lf
  | .echo e => .echo (onEntry g e) | .digest dg => .digest (onDigest g dg) | .check st pf => .check st (onProof g pf)
  | .proof st pf => .proof st (onProof g pf) | .proofEcho st run j pf => .proofEcho st run j (onProof g pf) | p => p
/-- Applies `onPay g` to the payload of a frame and `onSigned g` to a signed object, and returns every other message
unchanged. -/
def onMsg : Msg P A → Msg P A
  | .frame fr => .frame { fr with pay := onPay g fr.pay } | .obj q b => .obj q (onSigned g b) | m => m
end Gyre.Async.Rename
