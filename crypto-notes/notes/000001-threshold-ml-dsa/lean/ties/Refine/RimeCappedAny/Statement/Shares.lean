import Refine.RimeCappedAny.Statement.World
/-! # Pieces, rests and keys, with parts of the test and of the key check (sections 4 and 5 of specs/rime-capped-any.md)

A vector has its first part at the places below 1,280, and its second part after them. -/
noncomputable section
namespace Refine.RimeCappedAny
open Classical Finset Rust Fips204 RimeCapped
variable (φ : Fns) (ρ : Row)

/-! ## Draws -/
/-- Sample of Rime's model at the variances v X1 / 2^8 and v X2 / 2^8, on the first 320 blocks of the stream x. -/
def Row.sample (v : ℕ) (x : ℕ → Fin 256) : Option (ℕ → ℤ) :=
  (Rime.gaussianSample (v * ρ.P1, 256) (v * ρ.P2, 256) fun m i => x (136 * m + i)).map fun y p =>
    if p < 1280 then y.1 (.ofNat _ p) else y.2 (.ofNat _ (p - 1280))
def piece (seed salt : Bytes) (m : ℕ) : Option (ℕ → ℤ) := let x := φ.flow "piece" [seed, salt, le 8 m]
  if ρ.gam = 0 then (digits (first x (room 9 2816)) 9 2816).map fun d p => 2 ^ 10 * (4 - nth d p) else ρ.sample ρ.gam x
/-- Common(G), where seed gives the seed at each place. -/
def common (seed : ℕ → Bytes) (G : Parties) : Bytes := (holding ρ.holders G).flatMap seed
def noise (seed : ℕ → Bytes) (salt : Bytes) (n : ℕ) : Option (ℕ → ℤ) := let G := ρ.groups[n]!
  ρ.sample (ρ.v G.length) (φ.flow "noise" [φ.HW "group-key" [le 8 (bitset G), common ρ seed G] 32, salt, le 8 n])
def whole (x : ℕ → ℤ) (p : ℕ) : ℤ := (x p + 512) >>> (10 : ℕ)

/-- What party i derives from its seeds: pieces and noises by their places, kappa_i, and kappa_il by l. -/
structure Shares where (piece noise : ℕ → ℕ → ℤ) (own : Bytes) (pair : ℕ → Bytes)
/-- All draws, from Common({i}). A place that i does not hold gets zero. -/
def shares (gid salt : Bytes) (i : ℕ) (seeds : Bytes) : Except Why Shares := do
  let seed (m : ℕ) := part seeds (32 * (ρ.held i).idxOf m) 32
  let x ← must .nobody (every ρ.holders.length fun m => if m ∈ ρ.held i then piece φ ρ (seed m) salt m else some 0)
  let y ← must .nobody (every ρ.groups.length fun n => if n ∈ ρ.own i then noise φ ρ seed salt n else some 0)
  pure ⟨x, y, φ.H "own" [gid, le 2 i, seeds] 32,
    fun l => φ.H "pair" [gid, le 2 (min i l), le 2 (max i l), common ρ seed [i, l]] 32⟩
namespace Shares
variable (s : Shares) (i : ℕ) (S : Parties)
def estimate (n p : ℕ) : ℤ := s.noise n p + ((holding ρ.holders ρ.groups[n]!).map (s.piece · p)).sum
def rest (p : ℕ) : ℤ :=
  ((ρ.held i).map fun m => (ρ.den / (ρ.holders[m]! ∩ S).length : ℕ) * s.piece m p).sum -
    ρ.odd * ((ρ.own i).map fun n => ρ.w ρ.groups[n]!.length (ρ.groups[n]! ∩ S).length * s.estimate ρ n p).sum
def answer (p : ℕ) : ℤ := (((ρ.held i).filter fun m => (ρ.holders[m]! ∩ S).head? = some i).map fun m => whole (s.piece m) p).sum
def drawn (seed gid : Bytes) : Bytes := φ.H "drawn" [seed, le 2 i, gid,
  ((ρ.held i).map s.piece ++ (ρ.own i).map s.noise).flatMap fun x => (List.range 2816).flatMap fun p => le 4 (x p % 2 ^ 32).toNat]
end Shares

/-! ## The test: e from e' -/
/-- e, from e' as 128 bits hold it. No claim shows that they hold it whole on a rest that passes line 2 of the key check. -/
def Row.reduced (e : ℤ) : ℤ := ⌈(e.bmod (2 ^ 128) : ℚ) / ρ.den ^ 2⌉

/-! ## The key check: rounded rests, line 2 and the label -/
def Row.rounded (x : ℕ → ℤ) (p : ℕ) : ℤ := (x p + ρ.den / 2) / ρ.den
/-- Line 2, for one rest. -/
def Row.Good (x : ℕ → ℤ) : Prop :=
  (∀ p < 1280, -2 ^ ρ.nb1 ≤ ρ.rounded x p ∧ ρ.rounded x p < 2 ^ ρ.nb1) ∧
  (∀ p < 1536, -2 ^ ρ.nb2 ≤ ρ.rounded x (1280 + p) ∧ ρ.rounded x (1280 + p) < 2 ^ ρ.nb2) ∧
  ρ.a1 * (ρ.X2 - 1) * ∑ p ∈ range 1280, x p ^ 2 + ρ.a2 * (ρ.X1 - 1) * ∑ p ∈ range 1536, x (1280 + p) ^ 2 ≤
    ρ.nr * (ρ.X1 - 1) * (ρ.X2 - 1) * ρ.den ^ 2
def checkLabel (gid : Bytes) (i : ℕ) : Bytes := φ.H "check" [gid, le 2 i]
end Refine.RimeCappedAny
