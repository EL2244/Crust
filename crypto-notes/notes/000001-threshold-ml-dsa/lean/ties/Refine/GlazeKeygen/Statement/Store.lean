import Refine.GlazeKeygen.Statement.Rounds
/-! # The record, Load and Keys, on bytes (section 4 of specs/glaze-keygen.md) -/
noncomputable section
namespace Refine.GlazeKeygen
open Rust Classical Finset
open Common (Bytes Fq q)
open Fips204 (R power2Round pkEncode)
open glaze (params.Row params.Derived)
open Refine.Glaze (cshake two digest)
open Refine.Pingo (P Crypto take num done need orElse within hashed slice)

/-- A record as all read it. -/
structure Record where
  s : Setup
  bytes : Bytes
  (u t : ℕ → Fq)
namespace Record
variable (x : Record)
def sid : Bytes := slice x.bytes 64 1
def salt : Bytes := slice x.bytes 64 3
def rho : Bytes := slice x.bytes 32 8
def kid : Bytes := kidOf x.bytes
def pk : Bytes := pkEncode x.s.c.par x.rho (.ofFn fun j => .ofFn fun i => (power2Round (x.t (256 * j + i))).1)
def t0 : List R := polysOf x.s.c.par.k fun e => (power2Round (x.t e)).2
/-- u_0, read centred. -/
def centre : Option (List R) := if x.s.c.Recentred then some (polysOf x.s.c.polys fun e => (x.u e).valMinAbs) else none
/-- The name g of the public key. -/
def «name» : Bytes := digest cshake "glaze/pool-group" [x.pk]
end Record
def Setup.read (s : Setup) (b : Bytes) : P Record := do
  need (b.length = 256 + s.opening) .Malformed
  let y ← within (b.drop 288) do pure (← unpack s.c.centred, ← unpack s.c.par.k)
  need (b.take 64 = s.did) .Refused
  pure ⟨s, b, y.1, y.2⟩
variable (C : Crypto)
/-- (G8). -/
def Setup.certified (s : Setup) (kid b cert : Bytes) : P Record := do
  let x ← s.read b
  need (x.kid = kid) .Refused
  need (cert.length = 4627 * s.c.N) .Malformed
  need (∀ j < s.c.N, C.verify (s.identity j) context (kid ++ two j) (slice cert 4627 j)) .Refused
  pure x
def verified (desc kid b cert : Bytes) : P Record := do (← setup C desc).certified C kid b cert
def named (desc b : Bytes) : P Bytes := do (·.«name») <$> (← setup C desc).read b

/-- What a party holds of a certified key. -/
structure Store where
  x : Record
  i : ℕ
  body : Bytes
/-- The listed sets that hold party i, and the length of its secrets. -/
def Class.mine (c : Class) (i : ℕ) : List ℕ := c.sets.filter (·.testBit i)
def Class.body (c : Class) (i : ℕ) : ℕ :=
  32 * (c.N - 1) + if c.sets = [] then 32 * ((c.N - 1).choose (c.m - 1) + 1) else 2 * 736 * c.polys * (c.mine i).length
/-- Load, on the string that is filed under kid and a party. -/
def loaded (desc kid : Bytes) (filed : ℕ) (cert : Bytes) : P Store := do
  let s ← setup C desc
  let i ← num
  let b ← take (256 + s.opening)
  need (i < s.c.N ∧ i = filed) .Refused
  let rest ← take (s.c.body i + 32)
  done
  let x ← s.certified C kid b cert
  need (rest.drop (s.c.body i) = tagOf kid i (rest.take (s.c.body i))) .Test
  pure ⟨x, i, rest.take (s.c.body i)⟩

/-- The values of a key. -/
structure Key where
  row : params.Row × params.Derived
  set : List ℕ
  (share rest : V)
  kappa : R
namespace Store
variable (st : Store)
abbrev c : Class := st.x.s.c
/-- The key of the pair with j. The own place holds the own key, a hash of all pair keys. -/
def pair (j : ℕ) : Bytes := if j = st.i then hashed "glaze/key-own" (st.x.kid ++ two st.i ++ st.body.take (32 * (st.c.N - 1))) 32
  else slice st.body 32 (if j < st.i then j else j - 1)
def tail : Bytes := st.body.drop (32 * (st.c.N - 1))
/-- The seeds of the body, under the names of the record. -/
def held : Held := let k : Held := ⟨st.c, st.x.sid, st.x.salt, st.i, fun _ => []⟩
  { k with seed := fun H => slice st.tail 32 (k.held.idxOf H) }
/-- Vector number n of the entries, read centred. -/
def entry (n : ℕ) : V := fun e => ((number (slice st.tail (736 * st.c.polys) n) / 2 ^ (23 * e) % 2 ^ 23 : ℕ) : Fq).valMinAbs
/-- (G10). -/
def admit (a : ℕ × List ℕ) : P (params.Row × params.Derived) := do
  let r ← orElse .Refused (st.c.rows.find? (·.1.number.val = a.1))
  need (a.2.Pairwise (· < ·) ∧ st.i ∈ a.2 ∧ a.2.length = r.1.signers.val ∧ st.c.Serves a.2.toFinset) .Refused
  pure r
/-- Step 14, for one row and set. -/
def key (r : params.Row × params.Derived) (set : List ℕ) : P Key := do
  let S := set.toFinset; let n := (st.c.mine st.i).idxOf (word S)
  let (share, rest) : V × V := if st.c.sets = [] then (fun e => (st.held.share S e : Fq).valMinAbs, st.held.rest S)
    else (st.entry (2 * n), st.entry (2 * n + 1))
  let y ← orElse .Own (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf st.c.polys rest) st.c.D).toOption
  pure ⟨r, set, share, rest, y.1⟩
/-- Keys, on a store that has not changed since Load. -/
def keys (asked : List (ℕ × List ℕ)) : P (List Key) := do
  let rows ← asked.mapM st.admit
  need (st.c.sets = [] → st.held.Good ∧ st.held.drawn = st.tail.drop (st.tail.length - 32)) .Test
  (rows.zip asked).mapM fun y => st.key y.1 y.2.2
end Store

end Refine.GlazeKeygen
