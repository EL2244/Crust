import Refine.RimeWider.Statement.Named
/-! # Bound sessions (specs/rime-wider.md, section 7)

The steps of the option as functions on bytes, in the order and in the names of that file. They build on the steps of the plain form
in Refine.RimeWider.Statement. Where that file names no kind of refusal or no order of tests, they are those of the code. -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Finset Common
open Rust (le)
open Fips204 (part)
open Rime (xorBytes)
variable (φ : Fns)

/-! ## Keys

The dealer, Load and key generation are those of the plain form on the row with the mark. -/
/-- The bytes with 128 taken from the first one. -/
def plain : Bytes → Bytes | [] => [] | x :: rest => (x - 128) :: rest
/-- The row with the mark that a description or a record names. -/
def rowOf (b : Bytes) : Except Why Row := do
  need (∃ x ∈ b.head?, 128 ≤ x.val) .malformed
  Row.mark <$> must .malformed (Row.named ((plain b).take 5))
def readGroup (record : Bytes) : Except Why Group := do Group.on φ (← rowOf record) record
/-- The Load for measurements, with the key check on the set S alone. -/
def loadChecking (S : Parties) (ρ : Row) (seed : Bytes) (i : ℕ) (record : Bytes) (e : List Bytes) (parcel : Bytes) :
    Except Why Signer := do
  let g ← trusted φ ρ record e
  need (ρ.Quorum S ∧ i ∈ S) .refused
  let a ← expanded φ g i (← unwrap φ g seed i parcel)
  need (KeyCheck g.ρ (a.rest φ S)) .check
  pure a
/-- A description passes the tests of the plain form on its keys. -/
def read (b : Bytes) : Except Why Description := do
  let ρ ← rowOf b
  need (69 ≤ b.length) .malformed
  need (part b 5 64 = ρ.digest φ) .refused
  pure { ← Description.read φ (relabel φ ρ.plain b) with bound := true }
def describe (ρ : Row) (e : List Bytes) : Except Why Bytes := relabel φ ρ.mark <$> RimeWider.describe φ ρ e
def start (seed : Bytes) (i : ℕ) (description fresh : Bytes) : Except Why (Run × Bytes) := do
  Run.begin φ (← read φ description) seed i fresh
def checkRecord (description record certificate : Bytes) : Except Why Group := do
  (← read φ description).check φ record certificate

/-! ## A party -/
/-- The gate from j for l under the key of their pair, and the cover that a gate lays on the seed of l. -/
def gate (key ssid : Bytes) (j l : ℕ) : Bytes := φ.H "gate" [key, ssid, le 2 j, le 2 l] 32
def cover (ssid : Bytes) (j l : ℕ) (gate : Bytes) : Bytes := φ.H "cover" [ssid, le 2 j, le 2 l, gate] 48
def ssidOf (gid mu : Bytes) (S : Parties) (digests sum hds : Bytes) : Bytes :=
  φ.H "bound-session" [gid, mu, le 8 (bitset S), digests, sum, hds]
/-- The exclusive or of x and the values of f at the members of S other than i. -/
def xorOver (S : Parties) (i : ℕ) (x : Bytes) (f : ℕ → Bytes) : Bytes := ((members S).erase i).foldl (fun y j => xorBytes y (f j)) x
structure Offered where (owner : Owner) (v hd : Bytes)
structure Listed where (c : Committed) (S : Parties) (hds : Bytes)

section
variable (a : Signer)
def offer (nm fresh : Bytes) : Offered :=
  let x := φ.H "offer" [a.g.gid φ, le 2 a.i, a.key a.i, nm, fresh] 112
  ⟨⟨a.g.gid φ, a.i, a.g.ρ⟩, x.take 64, x.drop 64⟩
/-- The part of Commit in the plain form that follows the token (the claim Shares). -/
def commitOn (owner : Owner) (tk : Bytes) : Except Why (Committed × Bytes) := do
  let g := a.g; let ρ := g.ρ
  let sd := φ.H "seed" [tk] 48; let cm := φ.H "commit" [g.gid φ, le 2 a.i, sd]
  let y ← must .nobody (every (List.range ρ.K) fun k => sample ((32 * ρ.V, 1), (ρ.V, 1)) (φ.flow "nonce" [tk, le 2 k]))
  let sw (p : ℕ) := (g.cell (entry (image (g.A φ) (y (p / 1536))) (p % 1536)) + g.pad φ a.i sd (p / 1536) (p % 1536)) % 2 ^ ρ.bits
  pure (⟨owner, tk, y, sd, cm⟩, cm ++ packed ρ.bits (6 * ρ.K) sw)
/-- Commit, with (V12), for a party that serves the sets in serves. -/
def commit (serves : Parties → Prop) (o : Offered) (b fresh : Bytes) : Except Why (Listed × Bytes) := do
  need (a.Owns φ o.owner) .refused
  need (8 ≤ b.length) .malformed
  let S := setOf (num b 0 8); need (a.g.ρ.Quorum S ∧ a.i ∈ S ∧ serves S) .refused
  need (b.length = 8 + 48 * a.g.ρ.T) .malformed
  let hds := b.drop 8
  need (part hds (48 * (members S).idxOf a.i) 48 = o.hd) .coordinator
  let z ← commitOn φ a o.owner (φ.H "bound-token" [a.g.gid φ, le 2 a.i, o.v, le 8 (bitset S), hds, fresh])
  pure (⟨z.1, S, hds⟩, z.2)
/-- The seed under the cover from each other signer, then the gate for each of them. -/
def covered (sd : Bytes) (S : Parties) (ssid : Bytes) : Bytes :=
  xorOver S a.i sd (fun j => cover φ ssid j a.i (gate φ (a.key j) ssid j a.i)) ++
    ((members S).erase a.i).flatMap fun l => gate φ (a.key l) ssid a.i l
def reveal (l : Listed) (b ctx msg : Bytes) : Except Why (Revealed × Bytes) := do
  let g := a.g; need (a.Owns φ l.c.owner) .refused
  need (b.length = 64 * g.ρ.T + g.sumLen) .malformed
  let digests := b.take (64 * g.ρ.T); let sum := b.drop (64 * g.ρ.T)
  need (Group.digestOf l.S digests a.i = l.c.cm) .coordinator
  let mu ← g.mu φ ctx msg; let ssid := ssidOf φ (g.gid φ) mu l.S digests sum l.hds
  pure (⟨l.c, l.S, mu, ssid, digests, sum⟩, covered φ a l.c.sd l.S ssid)
/-- The value that (V13) expects. -/
def toward (S : Parties) (ssid : Bytes) : Bytes := xorOver S a.i (List.replicate 32 0) fun j => gate φ (a.key j) ssid j a.i
/-- Flag, with (V13) ahead of the step inner of the plain form. A false length is malformed. -/
def flag (inner : Bytes → Except Why (Flagged × Bytes)) (r : Revealed) (b : Bytes) : Except Why (Flagged × Bytes) := do
  need (a.Owns φ r.c.owner) .refused
  need (b.length = 48 * a.g.ρ.T + 32) .malformed
  need (b.drop (48 * a.g.ρ.T) = toward φ a r.S r.ssid) .nobody
  inner (b.take (48 * a.g.ρ.T))

/-! ## The same under heads -/
/-- From place start on, the request has room for T values of the length of x, and x stands at the place of the party in S. -/
def Stands (b : Bytes) (start : ℕ) (S : Parties) (x : Bytes) : Prop := let m := (members S).idxOf a.i
  start + x.length * a.g.ρ.T ≤ b.length ∧ a.i ∈ S ∧ m < a.g.ρ.T ∧ part b (start + x.length * m) x.length = x
def onOffer (b fresh : Bytes) : Except Why ((Offered × Bytes) × Bytes) := do
  need (b.length = 32) .malformed
  need (b.take 16 = (a.g.gid φ).take 16) .refused
  let nm := b.drop 16; let o := offer φ a nm fresh
  pure ((o, nm), head 0 a.i nm ++ o.hd)
def onCommit (serves : Parties → Prop) (o : Offered × Bytes) (b fresh : Bytes) : Except Why (Heard ((Listed × Bytes) × Bytes)) :=
  taken (a.Owns φ o.1.owner ∧ Stands a b 27 (setOf (num b 19 8)) o.1.hd) (head 1 0 o.2) b fun x => do
    let z ← commit φ a serves o.1 x fresh; pure ((z.1, o.2), head 1 a.i o.2 ++ z.2)
def onReveal (l : Listed × Bytes) (b ctx msg : Bytes) : Except Why (Heard (Revealed × Bytes)) :=
  taken (a.Owns φ l.1.c.owner ∧ Stands a b 19 l.1.S l.1.c.cm) (head 2 0 l.2) b fun x => do
    let z ← reveal φ a l.1 x ctx msg; pure (z.1, head 2 a.i z.1.ssid ++ z.2)
end

/-! ## The coordinator -/
/-- The group and its row, the signer set, the name, the handles, from Commit on the state of the plain form, and from Reveal on ssid. -/
structure Lead where (gid : Bytes) (ρ : Row) (S : Parties) (nm hds : Bytes) (d : Option Desk) (ssid : Bytes)
/-- The gate for j in the value of signer l. -/
def gateIn (S : Parties) (v : List Bytes) (l j : ℕ) : Bytes := part (valueOf S v l) (48 + 32 * ((members S).erase l).idxOf j) 32
/-- The seed of j without its covers, and the exclusive or of the gates for j. -/
def seedIn (ssid : Bytes) (S : Parties) (v : List Bytes) (j : ℕ) : Bytes :=
  xorOver S j ((valueOf S v j).take 48) fun l => cover φ ssid l j (gateIn S v l j)
def gatesIn (S : Parties) (v : List Bytes) (j : ℕ) : Bytes := xorOver S j (List.replicate 32 0) (gateIn S v · j)
namespace Lead
def offered (g : Group) (S : Parties) (nm : Bytes) (v : List Bytes) : Except Why (Lead × Bytes) := do
  need (g.ρ.Quorum S ∧ v.length = g.ρ.T) .refused
  let w ← bodiesOf 0 S nm v
  blame (members S) fun j => (valueOf S w j).length = 48
  pure (⟨g.gid φ, g.ρ, S, nm, w.flatten, none, List.replicate 64 0⟩, head 1 0 nm ++ (le 8 (bitset S) ++ w.flatten))
variable (n : Lead) (g : Group)
def committed (v : List Bytes) : Except Why (Unit × Lead) := do
  need (n.d = none ∧ g.gid φ = n.gid ∧ v.length = #n.S) .refused
  pure ((), { n with d := some (← Desk.committed φ g n.S (← bodiesOf 1 n.S n.nm v)) })
def reveal (ctx msg : Bytes) : Except Why (Bytes × Lead) := do
  let z ← (← must .refused n.d).reveal φ g ctx msg; let d := z.2
  pure (head 2 0 n.nm ++ (d.digests ++ d.sum), { n with d := some d, ssid := ssidOf φ n.gid d.mu n.S d.digests d.sum n.hds })
/-- A request for each signer. A seed that does not open names nobody. -/
def revealed (v : List Bytes) : Except Why (List Bytes × Lead) := do
  let d ← must .refused n.d
  d.ready φ g 2 v.length
  let w ← bodiesOf 2 n.S n.ssid v
  blame (members n.S) fun j => (valueOf n.S w j).length = 48 + 32 * (#n.S - 1)
  let z ← (d.revealed φ g ((members n.S).map (seedIn φ n.ssid n.S w))).mapError fun _ => .nobody
  pure ((members n.S).map (head 3 0 n.ssid ++ z.1 ++ gatesIn n.S w ·), { n with d := some z.2 })
def flagged (v : List Bytes) : Except Why (Option Bytes × Lead) := do
  let d ← must .refused n.d
  d.ready φ g 3 v.length
  let z ← d.flagged φ g (← bodiesOf 3 n.S n.ssid v)
  pure (z.1.map (head 4 0 n.ssid ++ ·), { n with d := some z.2 })
def responded (v : List Bytes) : Except Why (Option Bytes × Lead) := do
  let d ← must .refused n.d
  d.ready φ g 4 v.length
  let z ← d.responded φ g (← bodiesOf 4 n.S n.ssid v)
  pure (z.1, { n with d := some z.2 })
end Lead
end Refine.RimeWider.Bound
