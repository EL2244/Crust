import Rep3.Spec.Program
import Potluck.Spec.StaticSketch
/-!
# Presigning and key generation at 2-of-3, as programs of the box

These are steps P2 to P4 of `fig:protocol` for a batch, in the order of `app:mpc-listing` and with the options of `lem:variants`, and
the key generation of `app:threshold-model`. They are meant for `λ = 128`. The paper leaves the order of the bits open. Inputs and
coins are read as sequences of field elements, and a listing need not draw the coins that its options do not use.
-/
namespace Faest.Rep3
open List (range)

/-- The value of a program that tosses no coin, when the hash is the fixed function `H`. -/
def withHash {m : Nat} {α : Type} (H : Query → BitVec m) : Prog (RO m) α → α
  | .pure a => a
  | .unif _ k => withHash H (k 0)
  | .query q k => withHash H (k (H q))

/-- Two of three parties sign. Any record of Round 1 is the caller's business. -/
abbrev trio (C : Ctx) : Group := ⟨C, 3, 2, 1, false⟩

def element (C : Ctx) {n : Nat} (x : BitVec n) (j : Nat) : C.K := ⟨x.extractLsb' (C.P.lam * j) C.P.lam⟩

/-- What the identifier of a batch says about its program. -/
structure Batch where
  /-- the member of the committee that is not in `S`, if any -/
  absent : Option Party
  size : Nat
  /-- the options O1, O2 and O3 -/
  (normal early compact : Bool)
  deriving DecidableEq

namespace Batch
variable (b : Batch) (C : Ctx)

def signers : List Party := (List.finRange 3).filter (b.absent ≠ some ·)
/-- The two signers that input their key shares. -/
def first : Vector Party 2 := #v[b.signers.getD 0 0, b.signers.getD 1 0]

def code : Static.Code (trio C) := if b.compact then .sketch (trio C) else .table (trio C)
def treeWidth : Nat := if b.compact then Static.Sketch.width C.P else 2 * C.P.L - 2
/-- The number of elements that a session shares: the ticket, then the tree or its sketch. -/
def width : Nat := 7 + 3 * b.signers.length + b.treeWidth C

/-- A signer inputs its key shares, if it is among the first two, and then for each session `δ`, `β`, `s` and `pad`.
This is where session `j` starts. -/
def inputAt (i : Party) (j : Nat) : Nat := (if i ∈ b.first.toList then 3 else 0) + (10 + b.width C) * j
/-- The coins are `ω`, and then for each session `r`, `iv_pre`, `p` and the slopes of the sharings. -/
def coinAt (j : Nat) : Nat := 1 + (9 + b.width C) * j

end Batch

/-- One run of presigning. -/
structure Presigning (C : Ctx) where
  H : Query → C.Ans
  pk : PK C.P
  batch : Batch
  input : Party → Nat → C.K
  coin : Nat → C.K

def commitmentBits {C : Ctx} (p : C.Pub) : Bits := bitsL p.coms.flatten ++ bitsL p.c.toList ++ bitsL p.cmult.toList ++ toBits p.d
def voleHashBits {C : Ctx} (p : C.Pub) : Bits := bitsK p.ut.toList ++ bitsK p.vt.toList

namespace Presigning
variable {C : Ctx} (R : Presigning C)

/-- `(k, ξ, θ)` -/
def triple : Vector C.K 3 := (trio C).interpolate R.batch.first fun p => Vector.ofFn fun c => R.input R.batch.first[p] c
def keyCheck : C.K := R.coin 0 * (R.triple[2] + R.triple[1] ^ 3 + R.triple[1] * R.triple[0])

/-! In session `j`: -/
variable (j : Nat)

def δ (i : Party) (c : Nat) : C.K := R.input i (R.batch.inputAt C i j + c)
def β (i : Party) : C.K := R.input i (R.batch.inputAt C i j + 9)
/-- `s_i`, followed by the pads of the tree. -/
def pad (i : Party) (c : Nat) : C.K := R.input i (R.batch.inputAt C i j + (10 + c))

def root : C.Key := (R.coin (R.batch.coinAt C j)).val
def ivpre : BitVec 128 := (R.coin (R.batch.coinAt C j + 1)).val.setWidth 128
def p : Vector C.K 7 := Vector.ofFn fun c => R.coin (R.batch.coinAt C j + (2 + c))

def presig : C.Presig := withHash R.H (C.preSign R.triple[0].val R.pk (R.root j) (R.ivpre j))

def ticket : List C.K := (R.presig j).a.toList ++ R.batch.signers.flatMap fun i =>
  [R.β j i + GF.sumOver fun c : Fin 7 => R.δ j i c * (R.presig j).a[c], R.δ j i 7, R.δ j i 8]

def tree : List C.K := ((R.batch.code C).encode ((trio C).nodesOf (R.presig j))).toList.take (R.batch.treeWidth C)

def secret (c : Nat) : C.K := (R.ticket j ++ R.tree j).getD c 0

def slope (c : Nat) : C.K :=
  if R.batch.normal then (R.secret j c + R.pad j R.batch.first[0] c) * ((trio C).point R.batch.first[0]).inverse
  else R.coin (R.batch.coinAt C j + (9 + c))

/-- `ŝ_i` and `k̂_i` for each signer. With O1 those of the first are zero, and are left out. -/
def maskedShares : List C.K := (if R.batch.normal then R.batch.signers.tail else R.batch.signers).flatMap fun i =>
  (range (R.batch.width C)).map fun c => R.secret j c + R.slope j c * (trio C).point i + R.pad j i c

def opened : Bits :=
  let each (f : Nat → Bits) : Bits := (range R.batch.size).flatMap f
  each (fun j => toBits (R.ivpre j)) ++ (toBits R.keyCheck.val ++
    if R.keyCheck ≠ 0 then [] else
    each (fun j => commitmentBits (R.presig j).pub) ++ (each (fun j => voleHashBits (R.presig j).pub) ++
    ((if R.batch.early then each fun j => bitsK ((trio C).plus (R.presig j).a (R.p j)).toList else []) ++
    each fun j => bitsK (R.maskedShares j))))

end Presigning

def presignProgram (C : Ctx) (H : Query → C.Ans) (pk : PK C.P) (b : Batch) : Program where
  inputs i := if i ∈ b.signers then C.P.lam * b.inputAt C i b.size else 0
  coins := C.P.lam * b.coinAt C b.size
  run input coins := ⟨Presigning.opened ⟨H, pk, b, fun i => element C (input i), element C coins⟩, fun _ => []⟩

/-! ## Key generation -/

/-- Open the product of the first two bits of each candidate until it is 0, then open `pk` and deal that key.
The coins 0 to 4 are `ξ`, the three slopes and `x`. -/
def generate (C : Ctx) (coin : Nat → C.K) : List C.K → Output
  | [] => ⟨[], fun _ => []⟩
  | k :: others =>
    if k.val.getLsbD 0 && k.val.getLsbD 1 then ⟨true :: (generate C coin others).opened, (generate C coin others).given⟩ else
    let x := (coin 4).val.setWidth C.P.nx
    ⟨false :: (toBits x ++ toBits (C.owf x k.val)), fun i =>
      bitsK ((trio C).shareOf #v[k, coin 0, coin 0 ^ 3 + coin 0 * k] #v[#v[coin 1, coin 2, coin 3]] i).toList⟩

/-- It gives up after `retries + 1` candidates. The paper and the code have 64. -/
def keyGenProgram (C : Ctx) (retries : Nat) : Program where
  inputs _ := 0
  coins := C.P.lam * (5 + (retries + 1))
  run _ coins := generate C (element C coins) ((range (retries + 1)).map fun n => element C coins (5 + n))

end Faest.Rep3
