import Refine.RimeEarned.Statement.File
/-! # The public values of a session (section 8, on the third file)

A signer set is the integer with bit 0 for the first party. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
open RimeCappedLevers (tri place)
variable (φ : Fns)

/-! ## Heads and echoes -/
/-- The step that a request asks for, and the digest after it. -/
def head (b : Bytes) : Option (ℕ × Bytes) := if 73 ≤ b.length ∧ num b 0 1 ∈ Icc 1 6 then some (num b 0 1, part b 1 64) else none
/-- The handle cm in a reply to Commit. -/
def handleNamed (b : Bytes) : Option Bytes := if 80 ≤ b.length then some (part b 16 64) else none
/-- The name of the file and the signer set in a request of Open. -/
def fileNamed (b : Bytes) : Option Bytes := if 137 ≤ b.length ∧ num b 0 1 = 2 then some (part b 73 64) else none
def setNamed (ρ : Row) (b : Bytes) : Option ℕ :=
  if 137 + ρ.setLen ≤ b.length ∧ num b 0 1 = 2 then some (if ρ.kind = .fixed then 2 ^ ρ.N - 1 else num b 137 8) else none
/-- The context and the message in a request of Reveal. -/
def messageNamed (ρ : Row) (b : Bytes) : Option (Bytes × Bytes) := if b.length < 73 + bitsLen ρ.K ∨ num b 0 1 ≠ 4 then none else do
  let live ← takeBits ρ.K (part b 73 (bitsLen ρ.K)); let stop := 73 + bitsLen ρ.K + ρ.lenB * live.count true; let len := num b stop 1
  if stop + 1 + len ≤ b.length then some (part b (stop + 1) len, b.drop (stop + 1 + len)) else none
def echo (request x : Bytes) : Bytes := φ.H "echo" [request, x] 16
def wait (request : Bytes) : Bytes := φ.H "wait" [request] 16
/-- c' as 256 bytes with 255 for -1, and what the echo of Respond reads of a pick. -/
def signs (c : R) : Bytes := (List.range 256).flatMap fun i => le 1 (co c i % 256).toNat
def picked (ctilde : Bytes) (c : R) : Bytes := ctilde ++ signs c

namespace Group
variable (g : Group)
/-! ## Pads and views -/
/-- Low: cm and the pads p of all attempts. -/
def low (l : ℕ) (sd : Bytes) : Option (Bytes × List ℕ) := do
  let ρ := g.ρ; let n := ρ.nP - 256; let len := room ρ.L0 (256 * ρ.K)
  let b := φ.H "low" [g.gid, le 2 l, sd] (64 + len + room ρ.L (n * ρ.K))
  let zero ← digits (part b 64 len) ρ.L0 (256 * ρ.K); let rest ← digits (b.drop (64 + len)) ρ.L (n * ρ.K)
  pure (b.take 64, (List.range ρ.K).flatMap fun j => part zero (256 * j) 256 ++ part rest (n * j) n)
/-- High: cm', the pads p' and the pads p'' of all attempts. -/
def high (l : ℕ) (sd : Bytes) : Option (Bytes × (ℕ → ℤ) × List ℕ) := let n := g.ρ.nR * g.ρ.K; let tops := g.ρ.nP / 2 * g.ρ.K
  let b := φ.H "high" [g.gid, le 2 l, sd] (64 + tops + room g.ρ.L'' n)
  (digits (b.drop (64 + tops)) g.ρ.L'' n).map (b.take 64, unpacked 4 (part b 64 tops), ·)
/-- The values of K vectors in EncA, one after the other. -/
def sums (b : Bytes) : Option (List ℕ) :=
  (every g.ρ.K fun j => g.ρ.decA (part b (g.ρ.lenA * j) g.ρ.lenA)).map (List.range g.ρ.K).flatMap
/-- (C3), and the sums less all pads p, mod 16 L*. -/
def unpadded (S : List ℕ) (list seeds : Bytes) (sums : List ℕ) : Except Why (List ℕ) := do
  let pads ← S.zipIdx.mapM fun (l, a) => do
    let x ← must .nobody (g.low φ l (part seeds (48 * a) 48))
    need (x.1 = part list (128 * a) 64) (.party l); pure x.2
  pure ((List.range sums.length).map fun p => ((nth sums p - (pads.map (nth · p)).sum) % (16 * g.ρ.steps (p % g.ρ.nP))).toNat)
/-- (C7), and the sums of all pads p' and of all pads p''. -/
def highs (S : List ℕ) (list seeds : Bytes) : Except Why ((ℕ → ℤ) × (ℕ → ℤ)) := do
  let pads ← S.zipIdx.mapM fun (l, a) => do
    let x ← must .nobody (g.high φ l (part seeds (48 * a) 48))
    need (x.1 = part list (128 * a + 64) 64) (.party l); pure x.2
  pure (fun p => (pads.map (·.1 p)).sum, fun i => (pads.map (nth ·.2 i)).sum)
/-- The three views. A fixed set is not named, and keeps its first view. -/
def view (fd : Bytes) (set : ℕ) (list sums : Bytes) : Bytes :=
  φ.H "view" (if g.ρ.kind = .fixed then [g.gid, fd, list, sums] else [g.gid, fd, le 8 set, list, sums])
def view₂ (vw seeds named indices : Bytes) : Bytes := if g.ρ.kind = .fixed then vw else φ.H "view2" [vw, seeds, named, indices]
def view₃ (vw mu live sums : Bytes) : Bytes := if g.ρ.kind = .fixed then vw else φ.H "view3" [vw, mu, live, sums]

/-! ## Places and the pick -/
/-- The gain at a place and the sum of the scores, where base holds S_j less the pads p. -/
def gain (base : List ℕ) (o : ℕ → ℕ) (p : ℕ) : ℕ := let b := (base[p]! + (o p + g.ρ.dA / 2) / g.ρ.dA) % g.ρ.L; min b (g.ρ.L - b)
def score (base : List ℕ) (o : ℕ → ℕ) : ℕ := ∑ p ∈ Ico 256 g.ρ.nP, min ((g.gain base o p - g.ρ.d0) ^ 3) g.ρ.cap
/-- Places, with (C4). A place is taken if fewer than m places of its row rank above it. So a row gives m places, or more if
its ranks m and m + 1 tie. -/
def places (vw seeds : Bytes) (j : ℕ) (base : List ℕ) (o : ℕ → ℕ) : Option (List ℕ) :=
  let n := g.ρ.nP; let keys := φ.H "order" [vw, seeds, le 2 j] (4 * (n - 256))
  let rank (p : ℕ) : ℤ := 2 ^ 32 * g.gain base o p - num keys (4 * (p - 256)) 4
  let I := (List.range' 256 (n - 256)).filter fun p => #{p' ∈ range n | p' / 256 = p / 256 ∧ rank p < rank p'} < g.ρ.m
  if g.score base o ≤ g.ρ.S0 ∧ I.length = g.ρ.nR then some I else none
/-- Line 1 of Pick(j), where base holds the sums less the pads p and pads the sums of p' and p'', for all attempts. -/
def point (base : List ℕ) (pads : (ℕ → ℤ) × (ℕ → ℤ)) (j : ℕ) (o : ℕ → ℕ) (I S' : List ℕ) (p : ℕ) : ℤ :=
  let ρ := g.ρ; let i := I.idxOf p
  let k := (nth base (ρ.nP * j + p) - ρ.steps p * pads.1 (ρ.nP * j + p)) % (16 * ρ.steps p)
  let r := if p ∈ I then (nth S' i - pads.2 (ρ.nR * j + i) + ρ.L'' / 2) % ρ.L'' - ρ.L'' / 2 else 0
  ((ρ.grid p).dA * k + ρ.dB * r + o p) % (q - 1)
/-- Line 3: sixteen times the first place of I with the largest key that is not yet taken. -/
def near (x : ℕ → ℤ) (I : List ℕ) : List ℕ :=
  (fun l => l ++ ((I.filter (· ∉ l)).argmax fun p => |2 * x p - 1|).toList)^[16] []
/-- Lines 2 to 6, on the point a and the integer U. A candidate is named by its place n in Moves, and the challenge of a pick
is c'. -/
def pick (mu : Bytes) (U : ℕ) (a : ℕ → ℤ) (I : List ℕ) : Option Challenge :=
  let ρ := g.ρ; let x (p : ℕ) := place (a p)
  let move (n p : ℕ) : ℤ := if ∃ i ∈ moves[n]!, (near x I)[i]! = p then (if 0 < x p then 1 else -1) else 0
  let w₁ (n p : ℕ) : ℤ := ((a p + G / 2 - 1) / G + move n p) % 16
  let ctilde (n : ℕ) := first (φ.shake (mu ++ w1Encode ρ.P (polys ρ.k (w₁ n)))) (ρ.P.lambda / 4)
  let found := ((List.range ρ.nl).filterMap fun n => (fit φ ρ (ctilde n)).map (n, ·)).take ρ.ng
  let score (y : ℕ × R) := ∑ p ∈ range ρ.nP,
    tri (6 * ρ.T * 2 ^ 40 / ρ.weight I p).sqrt (G / 2 - |x p + times y.2 g.t₀ p - G * move y.1 p|)
  let before (y : ℕ × R) := found.countP fun z => score z < score y ∨ score z = score y ∧ z.1 < y.1
  if found.length < ρ.ng then none else (found.find? (before · = U % ρ.nk)).map fun y => ⟨w₁ y.1, ctilde y.1, y.2⟩
/-- Pick(j), under the view vw* and all seeds sd'. -/
def picks (mu vw seeds : Bytes) (base : List ℕ) (pads : (ℕ → ℤ) × (ℕ → ℤ)) (j : ℕ) (o : ℕ → ℕ) (I S' : List ℕ) : Option Challenge :=
  g.pick φ mu (number (φ.H "pick" [vw, seeds, le 2 j])) (g.point base pads j o I S') I
def mu (ctx msg : Bytes) : Bytes := first (φ.shake (g.tr ++ le 1 0 ++ le 1 ctx.length ++ ctx ++ msg)) 64
end Group
end Refine.RimeEarned
