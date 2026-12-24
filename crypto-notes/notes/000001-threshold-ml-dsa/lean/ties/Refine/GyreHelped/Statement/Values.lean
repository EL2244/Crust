import Rust.GyreHelped.Funs
import Rust.Std.Bytes
import Refine.Mldsa.Abs
import Refine.GyreHelped.Lock
import Fips204.Statement.Model
/-! # Values of the crate as values of the model

Words below `q` hold elements of `ℤ/q`, and eleven words hold an element of the lock field. A message holds lists of values
in 23 bits each. The random oracles of `hash.rs` are any functions `O` that the outside calls `X` play. The hash `H` of FIPS 204
is SHAKE256 itself, since the crate calls the translated `mldsa` for it. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped (Ext)
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Words and messages -/

/-- The words `l` hold the values `x`, each as its residue in `[0, q)`. -/
def Holds (l : List U32) (x : List Fq) : Prop := nats l = x.map ZMod.val
/-- The arrays `l` hold the elements `y` of the lock field, each by its coordinates. -/
def HoldsF (l : List (Array U32 11#usize)) (y : List F11) : Prop :=
  List.Forall₂ (fun a y => Holds a.val (ofFn (coords y))) l y
/-- The arrays `l` hold the strings `x`. -/
def Strings {n : Usize} (l : List (Array U8 n)) (x : List Bytes) : Prop := l.map (fun a => bytes a.val) = x
/-- A list of values in a message: its length in four bytes, then 23 bits for each value, low bits first, in whole bytes. -/
def wire (v : List Fq) : Bytes :=
  le 4 v.length ++ le ((23 * v.length + 7) / 8) (Nat.ofDigits (2 ^ 23) (v.map ZMod.val))
/-- Three bytes for each value, as digests read them. -/
def three (v : List Fq) : Bytes := v.flatMap fun x => le 3 x.val
/-- The value whose encoding is `b`, if there is one. Each encoding below is injective. -/
def read {α : Type} (enc : α → Bytes) (b : Bytes) : Option α := if h : ∃ x, enc x = b then some h.choose else none
/-- A result of the crate against one of the specification: both refuse for one reason, or both give related values. -/
def Gives {α β : Type} (R : α → β → Prop) : core.result.Result α Abort → Except Abort β → Prop
  | .Ok a, .ok b => R a b
  | .Err e, .error e' => e = e'
  | _, _ => False
/-- A vector of bytes holds a string. -/
def Sent (v : alloc.vec.Vec U8) (x : Bytes) : Prop := bytes v.val = x
/-- The machine has words of 64 bits. -/
class Wide : Prop where
  max : Usize.max = 2 ^ 64 - 1
/-- Lengths of messages and of lists stay below `2^32`. -/
def Small {α : Type} (l : List α) : Prop := l.length < 2 ^ 32

/-! ## Oracles -/

/-- The oracles of `hash.rs`, on a label and parts: 64 bytes, 32 bytes, and a stream of elements of `ℤ/q`. -/
structure Oracles where
  digest : Bytes → List Bytes → Fin 64 → Fin 256
  short : Bytes → List Bytes → Fin 32 → Fin 256
  values : Bytes → List Bytes → ℕ → Fq
/-- A label that is not empty, and lengths below `2^32`. -/
def Input (l : Slice U8) (p : Slice (Slice U8)) : Prop := (l.val ≠ [] ∧ Small l.val) ∧ ∀ s ∈ p.val, Small s.val
/-- The outside calls `X` compute `O`. -/
structure Plays (X : Ext) (O : Oracles) : Prop where
  digest : ∀ l p, Input l p → X.hash_digest l p ⦃ r => bytes r.val = ofFn (O.digest (bytes l.val) (parts p.val)) ⦄
  short : ∀ l p, Input l p → X.hash_short l p ⦃ r => bytes r.val = ofFn (O.short (bytes l.val) (parts p.val)) ⦄
  values : ∀ l p (n : Usize), Input l p → n.val < 2 ^ 32 →
    X.hash_values l p n ⦃ r => Holds r.val ((List.range n.val).map (O.values (bytes l.val) (parts p.val))) ⦄
/-- The label `gyre-helped/s`. -/
def label (s : String) : Bytes := ("gyre-helped/" ++ s).toList.map fun c => .ofNat 256 c.toNat
/-- The first 256 bytes of SHAKE256. -/
def H : Bytes → Out := Fips204.real.out

/-! ## The public key and the shape of the committees -/

/-- What all parties know: `ρ`, `A` and all of `t`, the digest `kid` of key generation, `N` holders of whom `T` sign, `m` helpers of
whom at most `h` are corrupt, `k` lanes in a group, and the level of the helpers' points of each `Kᵢ`. Here `kid` is any string of 64
bytes. The last bound says that all `m` helpers together, corrupt ones among them, are enough senders for a hand-off
(`Witness.rules_met`). At its edge a hand-off needs all of them (`Witness.all_needed`), so one silent helper stops it. -/
structure Setting where
  (a : Rho × Mat) (t : Vec 6 Fq) (kid : Bytes) (N T m h k level : ℕ)
  (kid_length : kid.length = 64)
  (signers : 1 ≤ T ∧ T ≤ N ∧ N ≤ 1024)
  (helpers : 1 ≤ k ∧ k ≤ h + 1 ∧ 2 * (h + k - 1) < m ∧ m ≤ 128 ∧ k ≤ level ∧ level ≤ 1024 ∧
    2 * h + k + level - 2 < m)
/-- The stock public key. -/
def Setting.pk (P : Setting) : PK := PK.of P.a P.t
/-- `μ` of a formatted message. -/
def Setting.mu (P : Setting) (msg : Bytes) : Bytes := take 64 (H (take 64 (H P.pk.encode) ++ msg))
/-- The rows `l` hold the transforms of the elements of `v`. -/
def Transforms {n : ℕ} (l : List Mldsa.Poly) (v : Vec n Fq) : Prop :=
  List.Forall₂ (fun a j => Holds a.val (ofFn (Fips204.Ntt.ntt (Fips204.Ntt.elt v j)))) l (List.finRange n)
/-- The value `p` holds the setting `P`, and `A` is the matrix that ExpandA gives on `ρ` within the crate's bound. -/
structure IsPublic (p : gyre_helped.key.Public) (P : Setting) : Prop where
  rho : bytes p.rho.val = ofFn P.a.1
  t : Holds p.t.val (ofFn P.t)
  t1 : nats (p.t1.val.flatMap (·.val)) = ofFn fun i => (high P.t i).val
  pk : bytes p.pk.val = P.pk.encode
  set : p.stock.set = .MlDsa65
  stock : Mldsa.IsPublic p.stock P.pk.encode
  matrix : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn P.a.1),
    Mldsa.IsMatrix p.stock.a A ∧ Fips204.toMat A = P.a.2
  kid : bytes p.kid.val = P.kid
  shape : nats [p.holders, p.threshold, p.helpers, p.corrupt, p.lanes, p.level] = [P.N, P.T, P.m, P.h, P.k, P.level]
  tHat : Transforms p.t_hat.val P.t
  t0Hat : Transforms p.t0_hat.val (modq (low P.t))
/-- The pin of a key holds `ρ`, `t` and the shape of the setting. -/
structure IsPin (x : gyre_helped.key.Pin) (P : Setting) : Prop where
  rho : bytes x.rho.val = ofFn P.a.1
  t : Holds x.t.val (ofFn P.t)
  shape : nats x.shape.val = [P.N, P.T, P.m, P.h, P.k, P.level]
/-- The pin that a key takes from a public value. -/
def pinOf (p : gyre_helped.key.Public) : gyre_helped.key.Pin :=
  ⟨p.rho, p.t, .make 6#usize [p.holders, p.threshold, p.helpers, p.corrupt, p.lanes, p.level]⟩
/-- The public value has this `kid`, and the `ρ`, `t` and shape of this pin. -/
def Pinned (kid : Array U8 64#usize) (x : gyre_helped.key.Pin) (p : gyre_helped.key.Public) : Prop := kid = p.kid ∧ x = pinOf p

/-! ## Shares as lists of values -/

export Layer (packMask)
/-- A party's shares of one attempt: `ξ`, `x`, `Ē`, the packed mask and the tags. -/
abbrev Share (N : ℕ) := Layer.Share lock N
/-- What round 3 sends: the share of the packed mask under `G`, and the locks. -/
abbrev Third (N : ℕ) := Layer.Third lock N
variable {N : ℕ}
/-- One element for each signer, in the order of the list `S`, as coordinates. -/
def flatF (S : List (Fin N)) (y : Fin N → F11) : List Fq := S.flatMap fun i => ofFn (coords (y i))
/-- The elements that the values from place `a` on give to the signers `S`, and zero for other holders. -/
def elemsAt (S : List (Fin N)) (v : ℕ → Fq) (a : ℕ) : Fin N → F11 := fun i =>
  if i ∈ S then elem fun b => v (a + 11 * S.idxOf i + b) else 0
/-- A share as the crate lists it, with the tags of the signers alone. -/
def Share.flat (S : List (Fin N)) (s : Share N) : List Fq :=
  ofFn s.1 ++ ofFn s.2.1 ++ ofFn s.2.2.1 ++ ofFn s.2.2.2.1 ++ flatF S s.2.2.2.2
/-- The share that the values `v 0, v 1, …` list. -/
def Share.of (S : List (Fin N)) (v : ℕ → Fq) : Share N :=
  (fun i => v i, fun i => v (1280 + i), fun i => v (2816 + i), fun i => v (3124 + i), elemsAt S v 3764)
/-- The message of round 3 as the crate lists it. -/
def Third.flat (S : List (Fin N)) (x : Third N) : List Fq := ofFn x.1 ++ flatF S x.2
/-- The message of round 3 that the values `v 0, v 1, …` list. -/
def Third.of (S : List (Fin N)) (v : ℕ → Fq) : Third N := (fun i => v i, elemsAt S v 640)

/-! ## Names, requests and the chain of digests -/

/-- The name of an attempt: the label of its hand-off, its group and its lane. -/
abbrev Name := Dig × Fin (2 ^ 32) × Fin (2 ^ 32)
def Name.bytes (n : Name) : Bytes := ofFn n.1 ++ le 4 n.2.1 ++ le 4 n.2.2
/-- The coordinator's requests: the formatted message, then `Ē*`, then `ψ*` and `ψ'*`. -/
def request1 (x : Name × Bytes) : Bytes := x.1.bytes ++ le 4 x.2.length ++ x.2
def request2 (x : Name × (Fin 308 → Fq)) : Bytes := x.1.bytes ++ wire (ofFn x.2)
def request3 (x : Name × Vec 5 Fq × Vec 6 Fq) : Bytes := x.1.bytes ++ wire (ofFn x.2.1) ++ wire (ofFn x.2.2)
variable (O : Oracles)
/-- The digest `d₁` of round 1. -/
def firstLink (n : Name) (msg : Bytes) : Bytes := ofFn (O.digest (label "attempt") [ofFn n.1, le 4 n.2.1, le 4 n.2.2, msg])
/-- The digest after `d` and a reply. -/
def nextLink (d : Bytes) (reply : List Fq) : Bytes := ofFn (O.digest (label "reply") [d, three reply])
/-- `G(d₃, j, g)`. -/
def unlocking (d : Bytes) (j : ℕ) (g : F11) : Fin 640 → Fq := fun c =>
  O.values (label "lock") [d, le 4 j, three (ofFn (coords g))] c

/-- What `μ`, `D` and a claimed `Ē*` fix, as a party keeps it: `w₁*`, the commitment hash in 64 bytes, and the transform of `c*`. -/
structure Fixed (mu : Bytes) (d : Vec 6 Fq) (e : Fin 308 → Fq) (xe w1 : List U32) (ct : List U8) (cHat : List U32) : Prop where
  claim : Holds xe (ofFn e)
  high : nats w1 = ofFn fun k => (Layer.highOfPacked d e k).val
  hash : bytes ct = take 48 (H (mu ++ w1Encode (Layer.highOfPacked d e))) ++ List.replicate 16 0
  challenge : Holds cHat (ofFn (Fips204.Ntt.ntt fun k => (Wrapped.chal H mu (Layer.highOfPacked d e) k : Fq)))
end Refine.GyreHelped
