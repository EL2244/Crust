import Aggregate.Circuit.Statement.Fidelity.Fold
import Aggregate.Kernel.Proof.Fast.Paths

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Fold

open Aggregate.Iop.Fidelity.Fast.Transcript

variable {R : Type} [Add R] [Mul R] [Kernel.Ck R] (O : Ops R)

export Aggregate.Iop.Fidelity.Fold (vars)

export Aggregate.Iop.Fidelity.Fold (fixedAt)

export Aggregate.Iop.Fidelity.Fold (down)

export Aggregate.Iop.Fidelity.Fold (orderFixed)

def held (S : Stack) (cz : Nat) (claims : List (Claim R)) : Bool :=
  (List.range (vars S)).all fun k => (fixedAt S cz k).all fun x =>
    claims.all fun p => (add O (p.1.getD k []) (const O x)).isEmpty

export Aggregate.Iop.Fidelity.Fold (asList)

def tied (x : Lc R) : T R (Lc R) := do
  let w ← readKs O 4
  lift (assertEq O (joined O w) x)
  pure (joined O w)

def piece (xs : List (Lc R)) : T R (List (Lc R)) := do
  let l ← seqT (tied O) xs
  boundary O
  pure l

def powers (g : Lc R) (xs : List (Lc R)) : M R (Lc R) :=
  turns (fun a x => do
    let t ← mul O a g
    pure (add O t x)) xs.reverse.tail (xs.getLastD [])

def rounds : Nat → Lc R → T R (Lc R × List (Lc R))
  | 0, t => do
    lift (flush O)
    pure (t, [])
  | n + 1, t => do
    lift (flush O)
    let u ← Paths.round O t
    let x ← rounds n u.1
    pure (x.1, u.2 :: x.2)

def accAt (i : Nat) : Lc R := joined O ((List.range 4).map fun l => var O (stmt (32 + 4 * i + l)))

def tieAcc (xs : List (Lc R)) : M R Unit := do
  let _ ← each O xs.zipIdx fun x => assertEq O (accAt O x.2) x.1
  scope O (do
    let _ ← seq (fun i => zeroK O (var O (stmt i))) (List.range' 23 9)
    pure ())

def factors (l : List (Lc R)) (ks : List Nat) (e : Lc R) : M R (Lc R) :=
  turns (fun e k => mul O e (eq1 O (l.getD k []) (accAt O k))) ks e

def eqOf (free : List Nat) (l : List (Lc R)) : M R (Lc R) :=
  turns (fun e ks => do flush O; factors O l ks e) (chunks 4 free.length free) (one O)

def point (S : Stack) (cz : Nat) (rs : List (Lc R)) (k : Nat) : Lc R :=
  match fixedAt S cz k with
  | some x => const O x
  | none => (((orderFixed S cz).zip rs).lookup k).getD []

def body (S : Stack) (cz : Nat) (key : List (Lc R)) (claims : List (Claim R)) : T R Unit := do
  let a := vars S
  absorb O (const O claims.length)
  let _ ← seqT (absorb O) key
  boundary O
  let lists ← seqT (fun c => do
    let got ← seqT (fun xs => do lift (flush O); piece O xs) (chunks 4 (a + 1) (asList c))
    pure got.flatten) claims
  lift (flush O)
  let g ← chal O
  let t ← lift (powers O g (lists.map fun l => l.getD a []))
  let x ← rounds O (orderFixed S cz).length t
  let v ← readE O
  boundary O
  lift do
    tieAcc O ((down 0 a).map (point O S cz x.2) ++ [v])
    let ws ← seq (eqOf O ((List.range a).filter fun k => (fixedAt S cz (a - 1 - k)).isNone)) lists
    flush O
    let w ← powers O g ws
    assertMul w (accAt O a) x.1

def fold (S : Stack) (cz : Nat) (level : Lc R) (key : List (Lc R)) (claims : List (Claim R)) :
    M R (Tr R) := do
  need (!claims.isEmpty && claims.all fun c => c.1.length == vars S)
  need (decide (claims.length < 2 ^ 16))
  need (held O S cz claims)
  needK O [level]
  scope O (do
    let r ← body O S cz key claims (new O (salt O) (add O level (one O)))
    pure r.2)

end Aggregate.Iop.Fidelity.Fast.Fold
