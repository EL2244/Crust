import Refine.RimeCapped.Statement.Counts
/-! # A session (sections 8 and 9): public values, and the steps of a party on bare strings (no step, cue or echo) -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204

/-- What recovery data fix. ids and images are lists by party. -/
structure Group where
  (ρ : Row) (way : Way) (pid gid sid : Bytes) (ids : List Bytes) (A : Matrix) (images : List (Vector Rq 6)) (pk tr : Bytes)
/-- Party i with its key of F and its integer piece. -/
structure Signer where (g : Group) (i : ℕ) (key : Bytes) (x : ℕ → ℤ)
/-- The first part of the key part. -/
def Signer.s₁ (a : Signer) (p : ℕ) : ℤ := a.x p >>> (10 : ℕ)
variable (φ : Fns)

/-! ## Public values -/
/-- The high bits, the commitment hash and the challenge of an attempt. -/
structure Challenge where (w₁ : ℕ → ℤ) (ctilde : Bytes) (c : R)
namespace Group
variable (g : Group)
/-- Low: cm and the pads p of all attempts. -/
def low (l : ℕ) (sd : Bytes) : Option (Bytes × List ℕ) := let n := 1536 * g.ρ.K
  let b := φ.H "low" [g.gid, le 2 l, sd] (64 + room g.ρ.L n)
  (digits (b.drop 64) g.ρ.L n).map (b.take 64, ·)
/-- High: cm', the pads p' and the pads p'' of all attempts. -/
def high (l : ℕ) (sd : Bytes) : Option (Bytes × (ℕ → ℤ) × List ℕ) := let n := 6 * g.ρ.m * g.ρ.K; let tops := 768 * g.ρ.K
  let b := φ.H "high" [g.gid, le 2 l, sd] (64 + tops + room g.ρ.L'' n)
  (digits (b.drop (64 + tops)) g.ρ.L'' n).map (b.take 64, unpacked 4 (part b 64 tops), ·)
/-- The values of K vectors in EncA, one after the other. -/
def sums (b : Bytes) : Option (List ℕ) :=
  (every g.ρ.K fun j => g.ρ.decA (part b (g.ρ.lenA * j) g.ρ.lenA)).map (List.range g.ρ.K).flatMap
/-- (C3), and the sums S less all pads p, mod 16 L. -/
def unpadded (list seeds : Bytes) (S : List ℕ) : Except Why (List ℕ) := do
  let pads ← (List.range g.ρ.T).mapM fun l => do
    let x ← must .nobody (g.low φ (l + 1) (part seeds (48 * l) 48))
    need (x.1 = part list (128 * l) 64) (.party (l + 1)); pure x.2
  pure ((List.range S.length).map fun p => ((nth S p - (pads.map (nth · p)).sum) % (16 * g.ρ.L)).toNat)
/-- (C7), and the sums of all pads p' and of all pads p''. -/
def highs (list seeds : Bytes) : Except Why ((ℕ → ℤ) × (ℕ → ℤ)) := do
  let pads ← (List.range g.ρ.T).mapM fun l => do
    let x ← must .nobody (g.high φ (l + 1) (part seeds (48 * l) 48))
    need (x.1 = part list (128 * l + 64) 64) (.party (l + 1)); pure x.2
  pure (fun p => (pads.map (·.1 p)).sum, fun i => (pads.map (nth ·.2 i)).sum)
/-- Coefficient i of X^e a, for e below 512. -/
def rot (a : Rq) (e i : ℕ) : Fq := let f := (i + 512 - e) % 512; if f < 256 then a[f]! else -a[f - 256]!
/-- The image o of the offset e. -/
def offset (e p : ℕ) : ℕ := let row := g.A[p / 256]!
  (rot (intt row[0]) (e % 512) (p % 256) + rot (intt row[1]) (e / 512) (p % 256)).val
/-- The gain at a place and the sum of the scores, where base holds S_j less the pads p. -/
def gain (base : List ℕ) (e p : ℕ) : ℕ := let b := (base[p]! + (g.offset e p + g.ρ.dA / 2) / g.ρ.dA) % g.ρ.L; min b (g.ρ.L - b)
def score (base : List ℕ) (e : ℕ) : ℕ := ∑ p ∈ range 1536, min ((g.gain base e p - g.ρ.d0) ^ 3) g.ρ.cap
/-- Places, with (C4). A place is taken if fewer than m places of its row rank above it. So a row gives m places, or more if
its ranks m and m + 1 tie. -/
def places (vw seeds : Bytes) (j : ℕ) (base : List ℕ) (e : ℕ) : Option (List ℕ) :=
  let keys := φ.H "order" [vw, seeds, le 2 j] 6144
  let rank (p : ℕ) : ℤ := 2 ^ 32 * g.gain base e p - num keys (4 * p) 4
  let I := (List.range 1536).filter fun p => #{p' ∈ range 1536 | p' / 256 = p / 256 ∧ rank p < rank p'} < g.ρ.m
  if g.score base e ≤ g.ρ.S0 ∧ I.length = 6 * g.ρ.m then some I else none
/-- Challenge(j), where base holds the sums less the pads p and pads the sums of p' and p'', for all attempts. -/
def challenge (mu : Bytes) (base : List ℕ) (pads : (ℕ → ℤ) × (ℕ → ℤ)) (j e : ℕ) (I S' : List ℕ) : Option Challenge :=
  let ρ := g.ρ
  let k (p : ℕ) : ℤ := (nth base (1536 * j + p) - ρ.L * pads.1 (1536 * j + p)) % (16 * ρ.L)
  let r (p : ℕ) : ℤ := let i := I.idxOf p
    if p ∈ I then (nth S' i - pads.2 (6 * ρ.m * j + i) + ρ.L'' / 2) % ρ.L'' - ρ.L'' / 2 else 0
  let w₁ (p : ℕ) : ℤ := ((ρ.dA * k p + ρ.dB * r p + g.offset e p) % (q - 1) + G / 2 - 1) / G % 16
  let ctilde := first (φ.shake (mu ++ w1Encode ml65 (polys 6 w₁))) 48
  (φ.ball ctilde).map (⟨w₁, ctilde, ·⟩)
def mu (ctx msg : Bytes) : Bytes := first (φ.shake (g.tr ++ le 1 0 ++ le 1 ctx.length ++ ctx ++ msg)) 64
end Group

/-! ## States -/
/-- What names a state, with the row under which it was made. -/
structure Name where (ρ : Row) (gid : Bytes) (i : ℕ) (cm : Bytes)
/-- After Commit. seeds is sd and then sd', and fine holds the pads p''. -/
structure Committed where (owner : Name) (cm' tk seeds : Bytes) (fine : List ℕ) (nonces : ℕ → Nonce)
structure Opened extends Committed where (list : Bytes) (S : List ℕ) (vw : Bytes)
/-- A kept attempt: its offset, its places, the sum S' once it is live, and its nonce. -/
structure Kept where (e : ℕ) (I S' : List ℕ) (y n : ℕ → ℤ)
structure Refined where (owner : Name) (tk seeds list : Bytes) (base : List ℕ) (kept : ℕ → Option Kept)
structure Revealed extends Refined where (mu : Bytes)
/-- An attempt whose flag is set. -/
structure Ready where (y : ℕ → ℤ) (c : R) (ctilde : Bytes) (I : List ℕ) deriving Inhabited
structure Flagged where (owner : Name) (ready : ℕ → Option Ready)

/-! ## Steps -/
/-- A refusal ends the step with the counts c. -/
def andThen {α β : Type} (r : Except Why α) (c : Counts) (next : α → Step β) : Step β :=
  match r with | .ok x => next x | .error w => (.error w, c)
/-- A step that refuses closes the slots of its session. -/
def closing {α : Type} (cm : Bytes) (r : Step α) : Step α := match r.1 with | .ok _ => r | .error _ => (r.1, r.2.close cm)
/-- A relayed seed that fails its test names the coordinator. Numbers from 2^16 on stand for kinds that name nobody (see Wire). -/
def Why.relayed : Why → Why | .party j => if j < 2 ^ 16 then .coordinator else .party j | w => w
def byRelay {α : Type} (r : Except Why α) : Except Why α := r.mapError Why.relayed
namespace Signer
variable (a : Signer) (c : Counts)
/-- (C0) -/
def fits (n : Name) (b : Bytes) : Except Why Unit := do
  need (n.gid = a.g.gid ∧ n.i = a.i ∧ c.gid = a.g.gid ∧ c.i = a.i) .refused
  need (64 ≤ b.length) .malformed; need (b.take 64 = n.cm) .refused
def listed (n : Name) (b : Bytes) : Except Why Unit := do a.fits c n b; need (c.Lists n.cm) .refused

def commit (fresh : Bytes) : Except Why (Committed × Bytes) := do
  let ρ := a.g.ρ; let tk := (φ.block a.key 15 0 (φ.H "token" [a.g.gid, le 2 a.i, fresh])).take 64
  let x ← must .nobody (every ρ.K (nonce φ ρ a.g.A tk)); let seeds := φ.H "seeds" [tk] 96
  let (cm, low) ← must .nobody (a.g.low φ a.i (seeds.take 48))
  let (cm', top, fine) ← must .nobody (a.g.high φ a.i (seeds.drop 48))
  pure (⟨⟨ρ, a.g.gid, a.i, cm⟩, cm', tk, seeds, fine, x⟩, cm ++ cm' ++ (List.range ρ.K).flatMap fun j => ρ.encA
    ((List.range 1536).map fun p => (((x j).k p + nth low (1536 * j + p) + ρ.L * top (1536 * j + p)) % (16 * ρ.L)).toNat))

def «open» (d : Committed) (now : Now) (b : Bytes) : Step (Opened × Held) :=
  let ρ := a.g.ρ; let stop := 64 + 128 * ρ.T; let list := part b 64 (128 * ρ.T)
  andThen (c := c) (do
    a.fits c d.owner b; need (b.length = stop + ρ.K * ρ.lenA) .malformed
    let S ← must .malformed (a.g.sums (b.drop stop))
    need (part list (128 * (a.i - 1)) 128 = d.owner.cm ++ d.cm') .coordinator; pure S) fun S =>
  let r := c.open φ d.owner.cm now
  andThen r.1 r.2 fun _ => let h := r.2.hold φ (d.seeds.take 48)
  (.ok (⟨d, list, S, φ.H "view" [a.g.gid, list, b.drop stop]⟩, h.1), h.2)

def refine (o : Opened) (b : Bytes) : Step (Refined × Bytes) := closing o.owner.cm <| (·, c) do
  let ρ := a.g.ρ; let bitsAt := 64 + 48 * ρ.T; let stop := bitsAt + bitsLen ρ.K; let seeds := part b 64 (48 * ρ.T)
  a.listed c o.owner b; need (stop ≤ b.length) .malformed
  let named ← must .malformed (takeBits ρ.K (part b bitsAt (bitsLen ρ.K)))
  need (b.length = stop + 2 * named.count true) .malformed
  let base ← byRelay (a.g.unpadded φ o.list seeds o.S)
  let kept (j : ℕ) : Option (Kept × Bytes) := if ¬ named[j]! then none else do
    let e := num b (stop + 2 * (named.take j).count true) 2
    let I ← a.g.places φ o.vw seeds j (part base (1536 * j) 1536) e
    let (r, n) ← finer φ ρ o.tk j (o.nonces j) I
    pure (⟨e, I, [], (o.nonces j).y, n⟩,
      ρ.encB ((List.range (6 * ρ.m)).map fun i => ((r i + nth o.fine (6 * ρ.m * j + i)) % ρ.L'').toNat))
  pure (⟨o.owner, o.tk, o.seeds, o.list, base, fun j => (kept j).map (·.1)⟩,
    bitsToBytes ((List.range ρ.K).map (kept · |>.isSome)) ++ (List.range ρ.K).flatMap fun j => (kept j).elim [] (·.2))

/-- The application approves ctx and msg (C6). Of several live attempts that fail, the last one gives the reason. -/
def reveal (r : Refined) (ctx msg b : Bytes) : Step (Revealed × Bytes) := closing r.owner.cm <| (·, c) do
  let ρ := a.g.ρ; let sumsAt := 64 + bitsLen ρ.K
  a.listed c r.owner b; need (sumsAt ≤ b.length) .malformed
  let live ← must .malformed (takeBits ρ.K (part b 64 (bitsLen ρ.K)))
  let stop := sumsAt + ρ.lenB * live.count true; let len := num b stop 1
  need (stop + 1 + len ≤ b.length) .malformed
  let kept (j : ℕ) : Except Why Kept := do
    let S' ← must .malformed (ρ.decB (part b (sumsAt + ρ.lenB * (live.take j).count true) ρ.lenB))
    let x ← must .refused (r.kept j); pure { x with S' := S' }
  let _ ← ((List.range ρ.K).filter (live[·]!)).reverse.mapM kept
  need (part b (stop + 1) len = ctx ∧ b.drop (stop + 1 + len) = msg) .refused
  pure (⟨{ r with kept := fun j => if live[j]! then (kept j).toOption else none }, a.g.mu φ ctx msg⟩, r.seeds.drop 48)

def sign (v : Revealed) (b : Bytes) : Step (Flagged × Bytes) := closing v.owner.cm <| (·, c) do
  let ρ := a.g.ρ
  a.listed c v.owner b; need (b.length = 64 + 48 * ρ.T) .malformed
  let pads ← byRelay (a.g.highs φ v.list (b.drop 64))
  let ready (j : ℕ) : Option Ready := do
    let x ← v.kept j; let y ← a.g.challenge φ v.mu v.base pads j x.e x.I x.S'
    if Passes y.c ∧ Admits ρ x.I y.c ∧ Accepts (ρ.exponent x.y x.n (times y.c a.x) x.I) (number (φ.stream v.tk 4 j 0 0 12))
    then some ⟨x.y, y.c, y.ctilde, x.I⟩ else none
  pure (⟨v.owner, ready⟩, bitsToBytes ((List.range ρ.K).map (ready · |>.isSome)))

/-- The response to an attempt, if it fits. -/
def response (x : Ready) : Option Bytes := let z (p : ℕ) := x.y p + times x.c a.s₁ p
  if ∀ p < 1280, -2 ^ 18 ≤ z p ∧ z p < 2 ^ 18 then some (packed 19 5 fun p => z p + 2 ^ 18) else none
def respond (f : Flagged) (now : Now) (b : Bytes) : Step (Flagged × Held) :=
  let ρ := a.g.ρ; let ready (j : ℕ) := (f.ready j).getD default
  closing f.owner.cm <| andThen (c := c) (do
    a.listed c f.owner b
    let l ← must .malformed (decode (fun l => l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < ρ.K) (·.flatMap (le 2)) (b.drop 64))
    need (∀ j ∈ l, (f.ready j).isSome) .refused; pure l) fun l : List ℕ =>
  let r := c.answer φ f.owner.cm (l.map fun j => (j % ρ.ns, (ready j).ctilde, (ready j).I)) now
  andThen r.1 r.2 fun _ => let z := l.map fun j => a.response (ready j)
  let h := r.2.hold φ (le 1 (bitsToInteger (z.map (·.isSome))) ++ z.flatMap (·.getD []))
  (.ok (⟨f.owner, fun j => if ∃ j' ∈ l, j % ρ.ns = j' % ρ.ns then none else f.ready j⟩, h.1), h.2)
end Signer
end Refine.RimeCapped
