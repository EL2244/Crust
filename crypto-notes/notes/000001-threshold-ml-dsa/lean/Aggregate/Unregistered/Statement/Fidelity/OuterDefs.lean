import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Circuit.Statement.Fidelity.Outer
import Aggregate.Circuit.Statement.Fidelity.Transcript
/-! # The outer circuit for unregistered keys

This module defines the outer circuit of the form for unregistered keys, as a program that records its constraints. It
follows section 6 of specs/unregistered-keys.md. The inner verifier and the fold of claims are
parameters, which act on the linear forms that the circuit gives them. Of `Dims` the module reads only `k`, `coms`,
`payload` and `pre`. The list `ts` holds the seven constant words of the salt under which the pair table's descriptor
is hashed. -/

namespace Aggregate.Iop.Fidelity.Any

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- Word `l` of the pair table's salt, as a constant linear form. It is entry `l` of `ts`, or zero past the end of the
list. -/
def tableSalt (ts : List Nat) (l : Nat) : Lc R := const O (ts.getD l 0)

/-- What the outer circuit holds of one inner proof. `hashed` lists the input words of the descriptor's hash and `root`
gives its output words, while `count` is the count s of used slots, `digest` is md of the list of records and `own` is
the salt of that list. `left` is what the inner verifier leaves: its claims for the fold, and the point and value of
the claim on the record table. -/
structure InnerRows (R β : Type) where
  hashed : List (Lc R)
  count : Lc R
  (digest own : List (Lc R))
  root : Nat → Lc R
  left : Left R β

variable {α β : Type}

/-- The words of one inner proof that the statement shows, in order: the count s, the digest md of the list and the salt
of the list. -/
def InnerRows.shown (l : InnerRows R β) : List (Lc R) := l.count :: l.digest ++ l.own
/-- The two elements of the claim on the record table that the statement shows. The first is entry 0 of `left.row`, the
draw u' that gives the point. The second is `left.value`, the value Pv. -/
def InnerRows.claimed (l : InnerRows R β) : List (Lc R) := [l.left.row.getD 0 [], l.left.value]

/-- The part of the outer circuit for inner proof `j`. It hashes the constants `D.pre` and then `D.coms` witness words,
which form com, under the pair table's salt in the domain of descriptors. It then takes seven salt words, the count s
and seven words of md as hints, and runs `verify` on `j`, the salt, md, com and s. -/
def innerRows (ts : List Nat) (D : Dims) (verify : Nat → (own digest com : List (Lc R)) → Lc R → M R (Left R β))
    (j : Nat) : M R (InnerRows R β) := do
  let h ← hashIn O (tableSalt O ts) 0x1d (D.pre.map (fun x => some (const O x)) ++ List.replicate D.coms none)
  let own ← seq (fun _ => hintK O) (List.range 7)
  let s ← hintK O
  let dg ← seq (fun _ => hintK O) (List.range 7)
  let o ← verify j own dg (h.1.drop D.pre.length) s
  pure ⟨h.1, s, dg, own, h.2, o⟩

/-- The system's key, as the statement's words 2 to 8. The fold absorbs these words after the count of claims, and absorbs
no digest md in this form. -/
def foldKey : List (Lc R) := (List.range 7).map fun i => var O (stmt (2 + i))

/-- The claims that enter the fold. They are the claims that each inner verifier leaves, listed proof by proof. -/
def foldClaims (ls : List (InnerRows R β)) : List (Claim R) := ls.flatMap (·.left.claims)

/-- The outer circuit requires statement word 1 to be 65535, runs `innerRows` for each of the `D.k` inner proofs, and
requires the seven words of each descriptor's hash to equal statement words 9 to 15, the top of the size class. For
proof c, it ties the 23 statement words from `D.payload` + 23 c on: the first 15 equal `InnerRows.shown`, and the last
eight, joined four at a time into elements, equal `InnerRows.claimed`. It then runs `fold` on the constant 65535,
`foldKey` and `foldClaims`, ends with `flush`, and returns the data of the inner proofs with the fold's result. -/
def outerRows (ts : List Nat) (D : Dims) (verify : Nat → (own digest com : List (Lc R)) → Lc R → M R (Left R β))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α) : M R (List (InnerRows R β) × α) := do
  eqK O (var O (stmt 1)) (const O 65535)
  let outs ← each O (List.range D.k) (innerRows O ts D verify)
  let _ ← each O outs fun l => seq (fun i => eqK O (var O (stmt (9 + i))) (l.root i)) (List.range 7)
  let _ ← each O (List.range (D.k * 15)) fun x =>
    eqK O (var O (stmt (D.payload + 23 * (x / 15) + x % 15))) (((outs.map InnerRows.shown).getD (x / 15) []).getD (x % 15) [])
  let _ ← each O (List.range (2 * D.k)) fun x =>
    assertZero (add O (Transcript.joined O ((List.range 4).map fun i =>
      var O (stmt (D.payload + 23 * (x / 2) + 15 + 4 * (x % 2) + i)))) (((outs.map InnerRows.claimed).getD (x / 2) []).getD (x % 2) []))
  let a ← fold (const O 65535) (foldKey O) (foldClaims outs)
  flush O
  pure (outs, a)

end Aggregate.Iop.Fidelity.Any
