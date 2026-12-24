import Refine.RimeEarned.Statement.Session
/-! # Keys on small groups (section 7, on specs/glaze-groups.md and specs/glaze-keygen.md)

Parties are numbered from 0, and a set is the integer with bit i for party i. Hk, H_x, identitySeed and kemSeed are
cSHAKE256 itself, whatever φ is. -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Finset Rust Fips204 RimeCapped
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii)
open Rime.Lemmas.Sampler (blk)
open RimeCappedAny (subsets)

/-! ## Hashes and sets -/
/-- The streams of Hk, on the parts one after the other, and of H_x, on encode_string of each part. -/
def Hk (label : String) (parts : List Bytes) : ℕ → Fin 256 := cshake256 (ascii ("glaze/key-" ++ label)) parts.flatten
def Hx (label : String) (parts : List Bytes) : ℕ → Fin 256 := cshake256 (ascii ("glaze-groups/" ++ label)) (parts.flatMap encodeString)
def members (Z : ℕ) : List ℕ := (List.range 32).filter Z.testBit
def size (Z : ℕ) : ℕ := (members Z).length
/-- The set of the listed parties, and that of all n parties. -/
def mask (l : List ℕ) : ℕ := l.foldl (fun Z u => Z ||| 2 ^ u) 0
def all (n : ℕ) : ℕ := 2 ^ n - 1
/-- The subsets of c members of Z, in order. -/
def ordered (Z c : ℕ) : List ℕ := (subsets c (members Z)).map mask
def windows (h Z : ℕ) : List ℕ := let z := size Z; let d := z.gcd h
  if z ≤ h then [Z] else (List.range (z / d)).map fun w => mask ((List.range h).map fun x => (members Z)[(w * d + x) % z]!)

/-! ## The class -/
/-- The lines of Table 2 that the rows read: the numbers alpha in thousandths, and 2^24 times gamma(2, 2), gamma(3, 2) and
gamma(3, 3) for T signers and for N. -/
def line : ℕ × ℕ × ℕ → List ℕ × List ℕ × List ℕ
  | (13, 19, 3) => ([56690, 93060, 247700, 1101000, 825200, 110100, 55010], [136320, 13826, 15738], [190488, 0, 21049])
  | (17, 25, 3) => ([91680, 201200, 738800, 4969000, 6211000, 1657000, 2485000, 709800, 29580], [79107, 6154, 6771], [110274, 0, 9140])
  | (17, 25, 5) => ([79950, 175500, 644200, 1251000, 1399000, 5594000, 2797000, 799100, 99890], [79095, 6158, 6771], [110259, 0, 9142])
  | _ => ([], [], [])
section
variable (ρ : Row)
def m : ℕ := ρ.N - ρ.T + 1
def g₀ : ℕ := min ρ.h 3
def kappa (z : ℕ) : ℕ := if z ≤ ρ.h then 1 else ρ.h / z.gcd ρ.h
def bar : ℕ := (List.range' 1 (m ρ)).foldl (fun a z => a.lcm (kappa ρ z)) 1
/-- steps(z) on both parts. -/
def steps (z : ℕ) : ℕ × ℕ := let v (w : ℕ) := (1024 * (line (ρ.T, ρ.N, ρ.h)).1[z - 1]! * w ^ 2) ⌈/⌉ 10 ^ 9; (v ρ.P1, v ρ.P2)
/-- W[z][j] for j from 2 on, for n signers. -/
def many (n z j : ℕ) : ℤ := let γ := if n = ρ.T then (line (ρ.T, ρ.N, ρ.h)).2.1 else (line (ρ.T, ρ.N, ρ.h)).2.2
  ((if (z, j) = (2, 2) then γ[0]! else if (z, j) = (3, 2) then γ[1]! else if (z, j) = (3, 3) then γ[2]! else 0) * ρ.den * bar ρ : ℕ)
/-- left[t] after the turns 1 to z. -/
def left (n : ℕ) : (z t : ℕ) → ℤ
  | 0, t => (2 ^ 24 * ρ.den * bar ρ / t : ℕ) -
      ∑ z ∈ Icc 2 (g₀ ρ), ∑ j ∈ Icc 2 z, many ρ n z j * ((t - 1).choose (j - 1) * (m ρ - t).choose (z - j) : ℕ)
  | z + 1, t => left n z t - left n z (m ρ - z) / kappa ρ (z + 1) * kappa ρ (z + 1) * (m ρ - t).choose z
/-- W[z][j] for n signers, where n is T or N. -/
def W (n z j : ℕ) : ℤ := if j ≠ 1 then many ρ n z j else if z ≤ ρ.N - n + 1 then left ρ n (z - 1) (m ρ - z + 1) / kappa ρ z else 0
def cd : Bytes := first (Hx "class" [ρ.record, [], le 8 ρ.h ++ le 8 prime ++ (List.range' 1 (m ρ)).flatMap fun z =>
  le 8 (steps ρ z).1 ++ le 8 (steps ρ z).2 ++ [ρ.T, ρ.N].flatMap fun n => [1, 2, 3].flatMap fun j => le 8 (W ρ n z j % 2 ^ 64).toNat]) 64
/-- Sample at the variances v, on 64 strings of 952 bytes from the start of a stream. The rule on 60 lanes is that of
Refine.Gauss. -/
def sample (v : ℕ × ℕ) (f : ℕ → Fin 256) : Option (ℕ → ℤ) := let B₁ := blk v.1 1; let B₂ := blk v.2 1
  let X (i p : ℕ) : Bool := decide (i < 64 ∧ p < 7616) && (f (952 * i + p / 8)).val.testBit (p % 8)
  if Gauss.fails ρ.l ρ.k X B₁ B₂ then none else some fun p =>
    if p < 256 * ρ.l then Gauss.first ρ.l ρ.k X B₁ (p / 256) (p % 256) else Gauss.second ρ.l ρ.k X B₁ B₂ (p / 256 - ρ.l) (p % 256)
/-- The sets of h that hold the set G, in order. -/
def holding (G : ℕ) : List ℕ := (ordered (all ρ.N) ρ.h).filter (G &&& · = G)
/-- The first set of z parties in order that has a window with i and j, and its first such window. -/
def firstWith (z i j : ℕ) : Option (ℕ × ℕ) :=
  (ordered (all ρ.N) z).findSome? fun Z => ((windows ρ.h Z).find? fun H => H.testBit i && H.testBit j).map (Z, ·)
/-- A vector as a part of a hash: each value modulo 2^32, in 4 bytes. -/
def words (x : ℕ → ℤ) : Bytes := (List.range (256 * (ρ.l + ρ.k))).flatMap fun p => le 4 (x p % 2 ^ 32).toNat
end

/-! ## Seeds, copies and rests -/
/-- What party i draws from: the names of the key, its own seed, and a seed for each set of h, of which it reads those of the
sets that hold it. -/
structure Seeds where (ρ : Row) (sid salt : Bytes) (i : ℕ) (own : Bytes) (shared : ℕ → Bytes)
namespace Seeds
variable (k : Seeds)
def root (G : ℕ) : Bytes := first (Hx "root" [k.sid, le 8 G, if G = 2 ^ k.i then k.own else (holding k.ρ G).flatMap k.shared]) 64
def copy (Z H : ℕ) : Option (ℕ → ℤ) := sample k.ρ (steps k.ρ (size Z)) (Hx "copy" [k.salt, le 8 Z, le 8 H, k.root H])
/-- The sets Z whose copies count in the rest for S, and their windows that hold the party. -/
def Counts (S Z : ℕ) : Prop := Z.testBit k.i ∧ size Z ≤ m k.ρ ∧ (g₀ k.ρ < size Z → size (Z &&& S) = 1)
def mine (Z : ℕ) : List ℕ := (windows k.ρ.h Z).filter (·.testBit k.i)
/-- The sum of Rest, if no copy in it fails to draw. -/
def total (S : ℕ) : Option (ℕ → ℤ) := if ∀ Z < 2 ^ k.ρ.N, k.Counts S Z → ∀ H ∈ k.mine Z, (k.copy Z H).isSome then
  some fun p => ∑ Z ∈ range (2 ^ k.ρ.N) with k.Counts S Z,
    ((k.mine Z).map fun H => W k.ρ (size S) (size Z) (size (Z &&& S)) * (k.copy Z H).getD 0 p).sum else none
/-- The sum over 2^e kappa-bar, to the nearest integer. Rest is the case e = 29. -/
def rest (e S : ℕ) : Option (ℕ → ℤ) := (k.total S).map fun x p => (x p + 2 ^ (e - 1) * bar k.ρ) / (2 ^ e * bar k.ρ)
/-- Sum(i, j), before it is taken modulo 2^32. -/
def sum (j : ℕ) : Option (ℕ → ℤ) := if j = k.i then k.copy (2 ^ j) (2 ^ j) else
  List.sum <$> ((List.range' 2 (m k.ρ - 1)).filterMap (firstWith k.ρ · k.i j)).mapM fun x => k.copy x.1 x.2
/-- The signer sets that Drawn reads. -/
def probes : List ℕ := let n := k.ρ.N - 1; let run := m k.ρ - 1; let others := members (all k.ρ.N ^^^ 2 ^ k.i)
  all k.ρ.N :: (List.range (n ⌈/⌉ run)).map fun r => all k.ρ.N ^^^ mask ((List.range run).map fun x => others[(r * run + x) % n]!)
def drawn : Option Bytes := do
  let sums ← (List.range k.ρ.N).mapM k.sum; let rests ← k.probes.mapM (k.rest 29)
  pure (first (Hx "drawn" [cd k.ρ, k.salt, le 2 k.i, (sums ++ rests).flatMap (words k.ρ)]) 64)
/-- Keys, steps 2 and 3, for the share f(i + 1). -/
def form (share : ℕ → ℤ) (S : ℕ) : Option Formed := ((k.rest 19 S).filter k.ρ.InRange).map fun X =>
  let lam : ZMod prime := (((members S).erase k.i).map fun j : ℕ => ((j : ZMod prime) + 1) * ((j : ZMod prime) - k.i)⁻¹).prod
  ⟨X, fun p => (lam * share p).valMinAbs⟩
end Seeds

/-! ## Descriptions -/
variable (φ : Fns)
def zeros (n : ℕ) : Bytes := List.replicate n 0
def identitySeed (seed : Bytes) : Bytes := first (cshake256 (ascii "glaze/enrol-identity") seed) 32
def kemSeed (seed : Bytes) : Bytes := first (cshake256 (ascii "glaze/enrol-kem") seed) 64
def dealerKey (seed : Bytes) : Except Why Bytes := do
  need (seed ≠ zeros 64) .refused; let vk := φ.identity (identitySeed seed); need (vk.length = 2592) .nobody; pure vk
def enrol (seed : Bytes) : Except Why Bytes := (· ++ φ.ek (kemSeed seed)) <$> dealerKey φ seed
/-- The bytes of a description for runs, or for a deal by the dealer with this key. They are empty unless the row is of kind 3
and each key has its length. -/
def written (ρ : Row) (dealer : Option Bytes) (serial : ℕ) (keys : List Bytes) : Bytes :=
  if ρ.kind = .groups ∧ (∀ e ∈ keys, e.length = 4160) ∧ ∀ vk ∈ dealer, vk.length = 2592 then
    [5, if dealer.isSome then 2 else 1, ρ.number, ρ.T, ρ.N].flatMap (le 1) ++ le 8 serial ++ cd ρ ++ dealer.getD [] ++ keys.flatten
  else []
def didOf (b : Bytes) : Bytes := first (Hk "description" [b]) 64
structure Description where (bytes : Bytes) (ρ : Row) (dealt : Bool)
namespace Description
variable (d : Description)
def did : Bytes := didOf d.bytes
def keysAt : ℕ := if d.dealt then 77 + 2592 else 77
def dealer : Bytes := part d.bytes 77 (d.keysAt - 77)
def both (j : ℕ) : Bytes := part d.bytes (d.keysAt + 4160 * j) 4160
def identity (j : ℕ) : Bytes := (d.both j).take 2592
def kem (j : ℕ) : Bytes := (d.both j).drop 2592
end Description
/-- (G0). It names the least place of an invalid encapsulation key. -/
def describe (b : Bytes) : Except Why Description := do
  need (77 ≤ b.length) .malformed
  let ρ ← must .malformed ((Row.find (num b 2 1)).filter (·.kind = .groups))
  need (num b 0 1 = 5 ∧ (num b 1 1 = 1 ∨ num b 1 1 = 2) ∧ num b 3 1 = ρ.T ∧ num b 4 1 = ρ.N) .malformed
  need (part b 13 64 = cd ρ) .refused
  let d : Description := ⟨b, ρ, num b 1 1 = 2⟩
  need (b.length = d.keysAt + 4160 * ρ.N) .malformed
  match (List.range ρ.N).find? (fun j => ¬ φ.valid (d.kem j)) with | some j => .error (.party j) | none => pure ()
  need (∀ j < ρ.N, d.identity j ≠ d.dealer ∧ ∀ l < j, d.identity j ≠ d.identity l ∧ d.kem j ≠ d.kem l) .nobody
  pure d
def forDeal (b : Bytes) : Except Why Description := do let d ← describe φ b; need d.dealt .refused; pure d
def forRuns (b : Bytes) : Except Why Description := do let d ← describe φ b; need (¬ d.dealt) .refused; pure d

/-! ## Records and stores -/
def recordLen (ρ : Row) : ℕ := 294 + 736 * ρ.k
def seeds (ρ : Row) : ℕ := (ρ.N - 1).choose (ρ.h - 1)
def storeLen (ρ : Row) : ℕ := 32 * (ρ.N + seeds ρ) + 640 * ρ.l + 64 + 32 + 16
structure Record where (d : Description) (bytes : Bytes)
namespace Record
variable (x : Record)
def «name» : Bytes := first (Hx (if x.d.dealt then "id" else "run-id") [x.bytes]) 64
def sid : Bytes := part x.bytes 134 64
def salt : Bytes := part x.bytes 198 64
def rho : Bytes := part x.bytes 262 32
def t₁ (p : ℕ) : ℤ := unpacked 23 (x.bytes.drop 294) p / 2 ^ 13
def t₀ (p : ℕ) : ℤ := 4096 - unpacked 23 (x.bytes.drop 294) p % 2 ^ 13
/-- The group under the name gid. ExpandA (cut at the bound of the crate mldsa) and tr are those of FIPS 204 on SHAKE128 and SHAKE256, whatever φ is. -/
def group (gid : Bytes) : Except Why Group := do
  let ρ := x.d.ρ; let pk := pkEncode ρ.P x.rho (polys ρ.k x.t₁)
  pure ⟨ρ, x.d.did, gid, ← must .nobody (expandA ρ.P real Mldsa.used x.rho), pk, real.h pk 64, x.t₀, []⟩
/-- The tag and the name in the store of party i. -/
def tag (i : ℕ) (body : Bytes) : Bytes := first (Hx "store" [x.name, le 2 i, body]) 32
def label (i : ℕ) : Bytes := x.name.take 14 ++ le 2 i
/-- The seeds, the share and the value Drawn in the store b of party i. -/
def held (i : ℕ) (b : Bytes) : Seeds := let ρ := x.d.ρ
  ⟨ρ, x.sid, x.salt, i, part b (32 * (ρ.N - 1)) 32, fun H => part b (32 * (ρ.N + (holding ρ (2 ^ i)).idxOf H)) 32⟩
def share (b : Bytes) : ℕ → ℤ := unpacked 20 (b.drop (32 * (x.d.ρ.N + seeds x.d.ρ)))
def stored (b : Bytes) : Bytes := part b (storeLen x.d.ρ - 112) 64
/-- The tests of a store. -/
def test (i : ℕ) (b : Bytes) : Except Why Unit := do
  let ρ := x.d.ρ; let n := storeLen ρ - 48
  need (i < ρ.N ∧ b.length = storeLen ρ) .malformed
  need (b.drop (n + 32) = x.label i) .refused
  need (part b n 32 = x.tag i (b.take n)) .nobody
  need ((∀ l < ρ.l, (∀ c < 256, x.share b (256 * l + c) < prime) ∧ ∃ c < 256, x.share b (256 * l + c) ≠ 0) ∧
    ∀ a < ρ.N - 1, part b (32 * a) 32 ≠ zeros 32 ∧ ∀ a' < a, part b (32 * a) 32 ≠ part b (32 * a') 32) .nobody
/-- The load of a store, where a failed test of tag, share, keys or Drawn is a fault. Step 1 of Keys passes on the values that it
leaves in memory. -/
def load (gid : Bytes) (i : ℕ) (b : Bytes) : Except Why Signer := do
  (x.test i b).mapError fun w => if w = .nobody then .fault else w
  need ((x.held i b).drawn = some (x.stored b)) .fault
  pure ⟨← x.group gid, i, φ.H "own" [gid, le 2 i, b.take (32 * (x.d.ρ.N - 1))] 32,
    fun l => φ.H "pair" [gid, le 2 (min i l), le 2 (max i l), part b (32 * if l < i then l else l - 1) 32] 32,
    (x.held i b).form (x.share b)⟩
end Record
/-- Keyed, and the test of its tag under a host key that is not zero. -/
def keyed (host : Bytes) (kind : ℕ) (x : Bytes) : Bytes := x ++ φ.H "sealed" [host, le 1 kind, x] 32
def sealed (host : Bytes) (kind : ℕ) (b : Bytes) : Except Why Unit :=
  need (host ≠ zeros 32 ∧ b = keyed φ host kind (b.take (b.length - 32))) .fault
namespace Description
variable (d : Description)
def head : Bytes := le 1 1 ++ le 1 d.ρ.number ++ zeros 4 ++ cd d.ρ ++ d.did
/-- The tests of a reader. -/
def read (b : Bytes) : Except Why Record := do
  need (b.length = recordLen d.ρ) .malformed
  need (b.take 134 = d.head) .refused
  let x : Record := ⟨d, b⟩
  need (∀ r < d.ρ.k, (∀ c < 256, 0 ≤ 2 ^ 13 * x.t₁ (256 * r + c) + x.t₀ (256 * r + c) ∧ 2 ^ 13 * x.t₁ (256 * r + c) + x.t₀ (256 * r + c) < q) ∧
    128 ≤ #((range 256).image fun c => x.t₁ (256 * r + c))) .malformed
  pure x
/-- The record of sid, the salt, rho and t modulo q, if it passes the tests of a reader. -/
def record (sid salt rho : Bytes) (t : ℕ → ℤ) : Except Why Record :=
  d.read (d.head ++ sid ++ salt ++ rho ++ packed 23 d.ρ.k fun p => 2 ^ 13 * (power2Round (t p)).1 + 4096 - (power2Round (t p)).2)
/-- The record of a deal with the name kid. -/
def named (kid b : Bytes) : Except Why Record := do let x ← d.read b; need (x.name = kid) .refused; pure x
/-- The inner record of the record of a run. -/
def inner (b : Bytes) : Except Why Record := do
  need (b.length = 288 + 736 * d.ρ.k) .malformed
  need (∀ p < d.ρ.nP, unpacked 23 (b.drop 288) p < q) .malformed
  need (b.take 64 = d.did) .refused
  d.record (part b 64 64) (part b 192 64) (part b 256 32) (unpacked 23 (b.drop 288))
/-- (G8). -/
def certified (kid b cert : Bytes) : Except Why Record := do
  let x ← d.inner b
  need (first (Hk "id" [b]) 64 = kid) .refused
  need (cert.length = 4627 * d.ρ.N) .malformed
  need (∀ j < d.ρ.N, φ.verify (d.identity j) (ascii "glaze/certify") (kid ++ le 2 j) (part cert (4627 * j) 4627)) .nobody
  pure x
end Description

/-! ## The loads and the groups of both uses -/
def dealtLoad (description kid : Bytes) (i : ℕ) (b host : Bytes) : Except Why Signer := do
  let d ← forDeal φ description; let n := recordLen d.ρ
  need (b.length = n + storeLen d.ρ + 32) .malformed
  sealed φ host 2 b
  (← d.named kid (b.take n)).load φ kid i (part b n (storeLen d.ρ))
def dealtGroup (description kid record : Bytes) : Except Why Group := do (← (← forDeal φ description).named kid record).group kid
def runLoad (description kid : Bytes) (i : ℕ) (b host cert : Bytes) : Except Why Signer := do
  let d ← forRuns φ description; let n := 2 + 288 + 736 * d.ρ.k; let body := part b n (storeLen d.ρ)
  need (b.length = n + storeLen d.ρ + 32 + 32) .malformed
  sealed φ host 1 b
  need (b.take 2 = le 2 i) .refused
  let x ← d.certified φ kid (part b 2 (n - 2)) cert
  need (part b (n + storeLen d.ρ) 32 = first (Hk "store" [kid, le 2 i, body]) 32) .fault
  x.load φ kid i body
def runGroup (description kid record cert : Bytes) : Except Why Group := do
  (← (← forRuns φ description).certified φ kid record cert).group kid
end Refine.RimeEarned.Groups
