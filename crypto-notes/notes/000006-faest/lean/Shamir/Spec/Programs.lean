import Shamir.Spec.Worlds
import Rep3.Spec.Programs
/-!
# Presigning and key generation at t-of-n, as programs of the box

These follow Rep3/Spec/Programs.lean. All inputs lie in slot 0, one block for each signer, and so do the
private outputs of key generation, one block for each member.
-/
namespace Faest.Shamir
open Rep3 (Program Output withHash element commitmentBits voleHashBits)
open List (range finRange)

/-- What the identifier of a batch says about its program. -/
structure Batch (G : Group) where
  signers : List G.Party
  /-- the signers that input their key shares -/
  first : Vector G.Party G.t
  size : Nat
  /-- the options O2, O3 and O1 -/
  (early compact normal : Bool)
  deriving DecidableEq

variable {G : Group}

namespace Batch
variable (b : Batch G)

def proper : Bool := 1 ≤ b.size ∧ b.first.toList.Nodup ∧ b.signers.Nodup ∧ G.t ≤ b.signers.length ∧ b.first.toList.all (· ∈ b.signers)

def code : Static.Code G := if b.compact then .sketch G else .table G
def treeWidth : Nat := if b.compact then Static.Sketch.width G.C.P else 2 * G.C.P.L - 2
/-- The number of elements that a session shares: the ticket, then the tree or its sketch. -/
def width : Nat := 7 + 3 * b.signers.length + b.treeWidth

/-- A signer's block holds its key shares, which count only for first, and then for each session δ, β, s and pad.
This is where session j starts. -/
def inputAt (j : Nat) : Nat := 3 + (10 + b.width) * j
/-- Where the block of signer i starts. -/
def blockAt (i : G.Party) : Nat := b.signers.idxOf i * b.inputAt b.size
/-- The coins are ω, and then for each session r, iv_pre, p and the coefficients of the sharings. -/
def coinAt (j : Nat) : Nat := 1 + (9 + (G.t - 1) * b.width) * j

/-- The first t - 1 signers. -/
def head (p : Fin (G.t - 1)) : G.Party := b.signers.getD p (b.first[p.val]'(Nat.lt_of_lt_of_le p.isLt (Nat.sub_le _ _)))

/-- The value at member i of the polynomial of degree below t that vanishes at 0 and equals y on head. -/
def spread (y : G.Party → G.K) (i : G.Party) : G.K :=
  GF.sumOver fun p => y (b.head p) * GF.prodOver fun o =>
    ((if o = p then 0 else G.point (b.head o)) + G.point i) * ((if o = p then 0 else G.point (b.head o)) + G.point (b.head p)).inverse

/-- With O1 the masked shares of head are zero, and are left out. -/
def receivers : List G.Party := if b.normal then b.signers.drop (G.t - 1) else b.signers

/-- z is any member. -/
def roles (z : G.Party) : Roles G.n := ⟨fun _ k => b.signers.getD (k / (G.C.P.lam * b.inputAt b.size)) z, fun _ _ => z⟩

end Batch

/-- One run of presigning. -/
structure Presigning (G : Group) where
  H : Query → G.C.Ans
  pk : PK G.C.P
  batch : Batch G
  input : G.Party → Nat → G.K
  coin : Nat → G.K

namespace Presigning
variable (R : Presigning G)

/-- (k, ξ, θ) -/
def triple : Vector G.K 3 := G.interpolate R.batch.first fun p => Vector.ofFn fun c => R.input R.batch.first[p] c
def keyCheck : G.K := R.coin 0 * (R.triple[2] + R.triple[1] ^ 3 + R.triple[1] * R.triple[0])

/-! In session j: -/
variable (j : Nat)

def δ (i : G.Party) (c : Nat) : G.K := R.input i (R.batch.inputAt j + c)
def β (i : G.Party) : G.K := R.input i (R.batch.inputAt j + 9)
/-- s_i, followed by the pads of the tree. -/
def pad (i : G.Party) (c : Nat) : G.K := R.input i (R.batch.inputAt j + (10 + c))

def root : G.C.Key := (R.coin (R.batch.coinAt j)).val
def ivpre : BitVec 128 := (R.coin (R.batch.coinAt j + 1)).val.setWidth 128
def p : Vector G.K 7 := Vector.ofFn fun c => R.coin (R.batch.coinAt j + (2 + c))

def presig : G.C.Presig := withHash R.H (G.C.preSign R.triple[0].val R.pk (R.root j) (R.ivpre j))

def ticket : List G.K := (R.presig j).a.toList ++ R.batch.signers.flatMap fun i =>
  [R.β j i + GF.sumOver fun c : Fin 7 => R.δ j i c * (R.presig j).a[c], R.δ j i 7, R.δ j i 8]

def tree : List G.K := (R.batch.code.encode (G.nodesOf (R.presig j))).toList.take R.batch.treeWidth

def secret (c : Nat) : G.K := (R.ticket j ++ R.tree j).getD c 0

/-- The coefficient of degree d + 1 in the sharing of entry c. -/
def slope (d c : Nat) : G.K := R.coin (R.batch.coinAt j + (9 + (R.batch.width * d + c)))

/-- Member i's share of entry c, less the entry x. -/
def offset (x : G.K) (i : G.Party) (c : Nat) : G.K :=
  if R.batch.normal then R.batch.spread (fun h => x + R.pad j h c) i
  else GF.sumOver fun d : Fin (G.t - 1) => R.slope j d c * G.point i ^ (d.val + 1)

/-- ŝ_i and k̂_i -/
def maskedShares : List G.K := R.batch.receivers.flatMap fun i => (range R.batch.width).map fun c =>
  R.secret j c + R.offset j (R.secret j c) i c + R.pad j i c

def opened : Bits :=
  let each (f : Nat → Bits) : Bits := (range R.batch.size).flatMap f
  each (fun j => toBits (R.ivpre j)) ++ (toBits R.keyCheck.val ++
    if R.keyCheck ≠ 0 then [] else
    each (fun j => commitmentBits (R.presig j).pub) ++ (each (fun j => voleHashBits (R.presig j).pub) ++
    ((if R.batch.early then each fun j => bitsK (G.plus (R.presig j).a (R.p j)).toList else []) ++
    each fun j => bitsK (R.maskedShares j))))

end Presigning

def presignProgram (H : Query → G.C.Ans) (pk : PK G.C.P) (b : Batch G) : Program where
  inputs a := if a = 0 then G.C.P.lam * (b.signers.length * b.inputAt b.size) else 0
  coins := G.C.P.lam * b.coinAt b.size
  run input coins := ⟨Presigning.opened ⟨H, pk, b, fun i c => element G.C (input 0) (b.blockAt i + c), element G.C coins⟩, fun _ => []⟩

/-! ## Key generation -/

/-- The key shares of all members, in slot 0. -/
def allShares (share : G.Party → G.Triple) : Rep3.Party → Bits := fun a =>
  if a = 0 then (finRange G.n).flatMap fun i => bitsK (share i).toList else []

/-- Open the product of the first two bits of each candidate until it is 0, then open pk and deal that key.
The coins are ξ, x and the 3 (t - 1) coefficients. -/
def generate (G : Group) (coin : Nat → G.K) : List G.K → Output
  | [] => ⟨[], fun _ => []⟩
  | k :: others =>
    if k.val.getLsbD 0 && k.val.getLsbD 1 then ⟨true :: (generate G coin others).opened, (generate G coin others).given⟩ else
    let x := (coin 1).val.setWidth G.C.P.nx
    ⟨false :: (toBits x ++ toBits (G.C.owf x k.val)),
      allShares (G.shareOf #v[k, coin 0, coin 0 ^ 3 + coin 0 * k] (Vector.ofFn fun d => Vector.ofFn fun c => coin (2 + (3 * d + c))))⟩

/-- It gives up after retries + 1 candidates. The paper and the code have 64. -/
def keyGenProgram (G : Group) (retries : Nat) : Program where
  inputs _ := 0
  coins := G.C.P.lam * (2 + 3 * (G.t - 1) + (retries + 1))
  run _ coins := generate G (element G.C coins) ((range (retries + 1)).map fun k => element G.C coins (2 + 3 * (G.t - 1) + k))

def keyGenRoles (z : G.Party) : Roles G.n := ⟨fun _ _ => z, fun _ k => (finRange G.n).getD (k / (3 * G.C.P.lam)) z⟩

end Faest.Shamir
