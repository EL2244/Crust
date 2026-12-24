import Refine.RimeWider.Statement.Shares
/-! # A party in a session (section 7) -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le)
open Fips204 (part)
open AllLive.Tie (unpackAt Picked steerAt)
variable (φ : Fns)

namespace Group
variable (g : Group)
/-- Cell. -/
def cell (w : ℕ) : ℕ := (w + w / 2 ^ 10) / 2 ^ (23 - g.ρ.bits)
/-- Value p of pad(j, sd, k). -/
def pad (j : ℕ) (sd : Bytes) (k p : ℕ) : ℕ := (φ.flow "commit-pad" [g.gid φ, le 2 j, sd, le 2 k]).unpack g.ρ.bits p
/-- The bytes of the padded cells of all attempts. -/
def sumLen : ℕ := 192 * g.ρ.bits * g.ρ.K
/-- The seed of signer j among the seeds of S, and its digest among the digests. -/
def seedOf (S : Parties) (seeds : Bytes) (j : ℕ) : Bytes := part seeds (48 * (members S).idxOf j) 48
def digestOf (S : Parties) (digests : Bytes) (j : ℕ) : Bytes := part digests (64 * (members S).idxOf j) 64
/-- (V10) for signer j. -/
def Opens (S : Parties) (digests seeds : Bytes) (j : ℕ) : Prop :=
  φ.H "commit" [g.gid φ, le 2 j, seedOf S seeds j] = digestOf S digests j
/-- Open, for attempt k. -/
def opened (S : Parties) (sum seeds : Bytes) (k : ℕ) : Vec 6 Fq := fun p =>
  let x : ℤ := (unpackAt sum 0 g.ρ.bits (1536 * k + p.val) - ∑ j ∈ S, (g.pad φ j (seedOf S seeds j) k p.val : ℤ)) % 2 ^ g.ρ.bits
  ((2 * x + #S) * q / 2 ^ (g.ρ.bits + 1) : ℤ)
/-- Steer of the all-live signer, which reads hid alone of a row and the low part alone of a key. The vector 2^13 + t0 has the low
part t0. -/
def steer (mu : Bytes) (w : Vec 6 Fq) : Option Picked :=
  steerAt φ.fips { AllLive.stock3of5 with hid := g.ρ.hid } (g.A φ) (modq fun p => 2 ^ 13 + g.t0 p) mu w
end Group

/-- The key and the party that a state belongs to, and the row under which it was made. -/
structure Owner where (gid : Bytes) (i : ℕ) (ρ : Row)
structure Committed where (owner : Owner) (tk : Bytes) (y : ℕ → Pair) (sd cm : Bytes)
structure Revealed where (c : Committed) (S : Parties) (mu ssid digests sum : Bytes)
/-- x is the first part of the share mod q. -/
structure Flagged where
  (owner : Owner) (lb : Bytes) (S : Parties) (y : ℕ → Pair) (x : Vec 5 Fq) (pick : ℕ → Option Picked) (bit : ℕ → Bool)
/-- The attempts that a Respond request lists: one or two numbers, rising and below K. -/
def wanted (K : ℕ) (b : Bytes) : Option (List ℕ) :=
  let l := (List.range (b.length / 2)).map fun m => num b (2 * m) 2
  if (b.length = 2 ∨ b.length = 4) ∧ l.Pairwise (· < ·) ∧ ∀ k ∈ l, k < K then some l else none

namespace Signer
variable (a : Signer)
def Owns (o : Owner) : Prop := o.gid = a.g.gid φ ∧ o.i = a.i
def commit (fresh : Bytes) : Except Why (Committed × Bytes) := do
  let g := a.g; let ρ := g.ρ; let gid := g.gid φ
  let tk := φ.H "token" [gid, le 2 a.i, a.key a.i, fresh]; let sd := φ.H "seed" [tk] 48; let cm := φ.H "commit" [gid, le 2 a.i, sd]
  let y ← must .nobody (every (List.range ρ.K) fun k => sample ((32 * ρ.V, 1), (ρ.V, 1)) (φ.flow "nonce" [tk, le 2 k]))
  let sw (p : ℕ) := (g.cell (entry (image (g.A φ) (y (p / 1536))) (p % 1536)) + g.pad φ a.i sd (p / 1536) (p % 1536)) % 2 ^ ρ.bits
  pure (⟨⟨gid, a.i, ρ⟩, tk, y, sd, cm⟩, cm ++ packed ρ.bits (6 * ρ.K) sw)
def reveal (c : Committed) (b ctx msg : Bytes) : Except Why (Revealed × Bytes) := do
  let g := a.g; need (a.Owns φ c.owner) .refused
  need (8 ≤ b.length) .malformed
  let S := setOf (num b 0 8); need (g.ρ.Quorum S ∧ a.i ∈ S) .refused
  need (b.length = 8 + 64 * g.ρ.T + g.sumLen) .malformed
  let digests := part b 8 (64 * g.ρ.T); let sum := b.drop (8 + 64 * g.ρ.T)
  need (Group.digestOf S digests a.i = c.cm) .coordinator
  let mu ← g.mu φ ctx msg
  pure (⟨c, S, mu, φ.H "session" [g.gid φ, mu, le 8 (bitset S), digests, sum], digests, sum⟩, c.sd)
def flag (r : Revealed) (seeds : Bytes) : Except Why (Flagged × Bytes) := do
  let g := a.g; let ρ := g.ρ; need (a.Owns φ r.c.owner) .refused
  need (seeds.length = 48 * ρ.T) .malformed
  need (∀ j ∈ members r.S, g.Opens φ r.S r.digests seeds j) .coordinator
  let pick (k : ℕ) := g.steer φ r.mu (g.opened φ r.S r.sum seeds k)
  let lb := φ.H "label" [r.ssid, (List.range ρ.K).flatMap fun k => (pick k).elim (List.replicate 49 0) fun p => 1 :: p.ct]
  let G ← must .nobody (every (List.range ((4 * ρ.K + 1279) / 1280)) fun n =>
    sample ((2 ^ 31, 1), (1, 1)) (φ.flow "score-pad" [r.c.tk, lb, le 2 n]))
  let value (p : ℕ) : ℤ := (G (p / 1280)).1 (.ofNat _ (p % 1280))
  let pad (k : ℕ) := value (4 * k) + 2 ^ 14 * value (4 * k + 1) + 2 ^ 28 * value (4 * k + 2) + 2 ^ 42 * value (4 * k + 3)
  let coins := φ.H "coin" [r.c.tk, lb] (ρ.coins * ρ.K)
  let bit (k : ℕ) : Bool := ∃ p ∈ pick k, Accepts ρ (r.c.y k) p.c (a.rest φ r.S) (pad k) (part coins (ρ.coins * k) ρ.coins)
  pure (⟨r.c.owner, lb, r.S, r.c.y, (ρ.D : Fq)⁻¹ • modq (a.share φ r.S).1, pick, bit⟩, bitBytes ρ.K bit)
/-- The response to attempt k with the challenge c. -/
def response (f : Flagged) (k : ℕ) (c : Rime.Challenge) : Vec 5 Fq :=
  modq (f.y k).1 + scale c f.x +
    ∑ j ∈ f.S.erase a.i, (if a.i < j then 1 else -1 : ℤ) • tens 5 (φ.H "mask" [a.key j, f.lb, le 2 k] 12800) 0
def respond (f : Flagged) (b : Bytes) : Except Why Bytes := do
  need (a.Owns φ f.owner) .refused
  let l ← must .malformed (wanted a.g.ρ.K b)
  need (∀ k ∈ l, f.bit k) .refused
  pure (l.flatMap fun k => (f.pick k).elim [] fun p => packed 23 5 (entry (a.response φ f k p.c)))
end Signer
end Refine.RimeWider
