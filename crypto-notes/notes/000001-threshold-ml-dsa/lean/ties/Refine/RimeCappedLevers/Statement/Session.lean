import Refine.RimeCappedLevers.Statement.File
/-! # A session (section 8): public values, and the steps of a party from Commit to Respond

The steps serve both files. What differs stands in the records Form and Member. A signer set
is the integer with bit i - 1 set for party i. -/
noncomputable section
namespace Refine.RimeCappedLevers
open Classical Finset Rust Fips204 RimeCapped

/-- The parties of a set, in rising order. -/
def members (set : ℕ) : List ℕ := (List.range' 1 64).filter fun i => set.testBit (i - 1)
/-- What differs in the public values: the bytes of the set in Open and of a tag, the three views, the lengths that a reply to
Respond may have, the sum of u and the responses, and the test of the response at a place of the signer set. -/
structure Form where
  (setLen tagLen : ℕ) (view : (fd : Bytes) → (set : ℕ) → (list sums : Bytes) → Bytes)
  (view₂ : (vw seeds named indices : Bytes) → Bytes) (view₃ : (vw mu live sums : Bytes) → Bytes)
  (framed : Bytes → Prop) (sum : (u : ℕ → ℤ) → List Bytes → Option (ℕ → ℤ))
  (near : (commit sd sd' : Bytes) → (a j : ℕ) → R → Bytes → Prop)
structure Setup extends Public, Form
/-- Party i with its key of F, and what differs in its steps: (C1) with the own place in the set, the tags that it sends and those
that it expects (C9), the exponent of the test and the responses to a list of attempts. -/
structure Member where
  (g : Setup) (i : ℕ) (key : Bytes) (place : (set : ℕ) → (named : Bytes) → Except Why ℕ) (tags expects : (set : ℕ) → (vw : Bytes) → Bytes)
  (exponent : (set : ℕ) → R → (y n : ℕ → ℤ) → List ℕ → ℤ) (responses : (set : ℕ) → (vw : Bytes) → List (ℕ × Ready) → Bytes)
variable (φ : Fns)

/-! ## Heads and echoes -/
/-- The step that a request asks for, and the digest after it. -/
def head (b : Bytes) : Option (ℕ × Bytes) := if 73 ≤ b.length ∧ num b 0 1 ∈ Icc 1 6 then some (num b 0 1, part b 1 64) else none
def echo (request x : Bytes) : Bytes := φ.H "echo" [request, x] 16
/-- What the echo of Respond reads of a pick. -/
def picked (ctilde : Bytes) (c : R) : Bytes := ctilde ++ (List.range 256).flatMap fun i => le 1 (co c i % 256).toNat

/-! ## Public values -/
namespace Public
variable (g : Public)
/-- Low: cm and the pads p of all attempts. -/
def low (l : ℕ) (sd : Bytes) : Option (Bytes × List ℕ) := do
  let ρ := g.ρ; let len := room ρ.L0 (256 * ρ.K); let b := φ.H "low" [g.gid, le 2 l, sd] (64 + len + room ρ.L (1280 * ρ.K))
  let zero ← digits (part b 64 len) ρ.L0 (256 * ρ.K); let rest ← digits (b.drop (64 + len)) ρ.L (1280 * ρ.K)
  pure (b.take 64, (List.range ρ.K).flatMap fun j => part zero (256 * j) 256 ++ part rest (1280 * j) 1280)
/-- High: cm', the pads p' and the pads p'' of all attempts. -/
def high (l : ℕ) (sd : Bytes) : Option (Bytes × (ℕ → ℤ) × List ℕ) := let n := 5 * g.ρ.m * g.ρ.K; let tops := 768 * g.ρ.K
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
  pure ((List.range sums.length).map fun p => ((nth sums p - (pads.map (nth · p)).sum) % (16 * g.ρ.steps (p % 1536))).toNat)
/-- (C7), and the sums of all pads p' and of all pads p''. -/
def highs (S : List ℕ) (list seeds : Bytes) : Except Why ((ℕ → ℤ) × (ℕ → ℤ)) := do
  let pads ← S.zipIdx.mapM fun (l, a) => do
    let x ← must .nobody (g.high φ l (part seeds (48 * a) 48))
    need (x.1 = part list (128 * a + 64) 64) (.party l); pure x.2
  pure (fun p => (pads.map (·.1 p)).sum, fun i => (pads.map (nth ·.2 i)).sum)
/-- The gain at a place and the sum of the scores, where base holds S_j less the pads p. -/
def gain (base : List ℕ) (o : ℕ → ℕ) (p : ℕ) : ℕ := let b := (base[p]! + (o p + g.ρ.dA / 2) / g.ρ.dA) % g.ρ.L; min b (g.ρ.L - b)
def score (base : List ℕ) (o : ℕ → ℕ) : ℕ := ∑ p ∈ Ico 256 1536, min ((g.gain base o p - g.ρ.d0) ^ 3) g.ρ.cap
/-- Places, with (C4). A place is taken if fewer than m places of its row rank above it. So a row gives m places, or more if
its ranks m and m + 1 tie. -/
def places (vw seeds : Bytes) (j : ℕ) (base : List ℕ) (o : ℕ → ℕ) : Option (List ℕ) :=
  let keys := φ.H "order" [vw, seeds, le 2 j] 5120
  let rank (p : ℕ) : ℤ := 2 ^ 32 * g.gain base o p - num keys (4 * (p - 256)) 4
  let I := (List.range' 256 1280).filter fun p => #{p' ∈ range 1536 | p' / 256 = p / 256 ∧ rank p < rank p'} < g.ρ.m
  if g.score base o ≤ g.ρ.S0 ∧ I.length = 5 * g.ρ.m then some I else none
/-- Line 1 of Pick(j), where base holds the sums less the pads p and pads the sums of p' and p'', for all attempts. -/
def point (base : List ℕ) (pads : (ℕ → ℤ) × (ℕ → ℤ)) (j : ℕ) (o : ℕ → ℕ) (I S' : List ℕ) (p : ℕ) : ℤ :=
  let ρ := g.ρ; let i := I.idxOf p
  let k := (nth base (1536 * j + p) - ρ.steps p * pads.1 (1536 * j + p)) % (16 * ρ.steps p)
  let r := if p ∈ I then (nth S' i - pads.2 (5 * ρ.m * j + i) + ρ.L'' / 2) % ρ.L'' - ρ.L'' / 2 else 0
  ((ρ.grid p).dA * k + ρ.dB * r + o p) % (q - 1)
/-- Line 3: eight times the first place of I with the largest key that is not yet taken. -/
def near (x : ℕ → ℤ) (I : List ℕ) : List ℕ :=
  (fun l => l ++ ((I.filter (· ∉ l)).argmax fun p => |2 * x p - 1|).toList)^[8] []
/-- Lines 2 to 6, on the point a and the integer U. The challenge of a pick is c'. -/
def pick (mu : Bytes) (U : ℕ) (a : ℕ → ℤ) (I : List ℕ) : Option Challenge :=
  let ρ := g.ρ; let x (p : ℕ) := place (a p)
  let move (n p : ℕ) : ℤ := if ∃ i < 8, n.testBit i ∧ (near x I)[i]! = p then (if 0 < x p then 1 else -1) else 0
  let w₁ (n p : ℕ) : ℤ := ((a p + G / 2 - 1) / G + move n p) % 16
  let ctilde (n : ℕ) := first (φ.shake (mu ++ w1Encode ml65 (polys 6 (w₁ n)))) 48
  let found := ((List.range 256).filterMap fun n => (fit φ (ctilde n)).map (n, ·)).take ρ.ng
  let score (y : ℕ × R) := ∑ p ∈ range 1536,
    tri (6 * ρ.T * 2 ^ 40 / ρ.weight I p).sqrt (G / 2 - |x p + times y.2 g.t₀ p - G * move y.1 p|)
  let before (y : ℕ × R) := found.countP fun z => score z < score y ∨ score z = score y ∧ z.1 < y.1
  if found.length < ρ.ng then none else (found.find? (before · = U % ρ.nk)).map fun y => ⟨w₁ y.1, ctilde y.1, y.2⟩
/-- Pick(j), under the view vw* and all seeds sd'. -/
def picks (mu vw seeds : Bytes) (base : List ℕ) (pads : (ℕ → ℤ) × (ℕ → ℤ)) (j : ℕ) (o : ℕ → ℕ) (I S' : List ℕ) : Option Challenge :=
  g.pick φ mu (number (φ.H "pick" [vw, seeds, le 2 j])) (g.point base pads j o I S') I
def mu (ctx msg : Bytes) : Bytes := first (φ.shake (g.tr ++ le 1 0 ++ le 1 ctx.length ++ ctx ++ msg)) 64
end Public

/-! ## States -/
/-- What names a state, with the row under which it was made. -/
structure Name where (ρ : Row) (gid : Bytes) (i : ℕ) (cm : Bytes)
/-- After Commit. seeds is sd and then sd', and fine holds the pads p''. -/
structure Committed where (owner : Name) (cm' tk seeds : Bytes) (fine : List ℕ) (nonces : ℕ → Nonce)
structure Opened extends Committed where (set : ℕ) (fd list : Bytes) (S : List ℕ) (vw : Bytes)
/-- A kept attempt: the image of its offset, its places, the sum S' once it is live, and its nonce. -/
structure Kept where (o : ℕ → ℕ) (I S' : List ℕ) (y n : ℕ → ℤ)
/-- vw is the view that the last step left. -/
structure Refined where (owner : Name) (tk seeds : Bytes) (set : ℕ) (list : Bytes) (base : List ℕ) (kept : ℕ → Option Kept) (vw : Bytes)
structure Revealed extends Refined where (mu : Bytes)
structure Flagged where (owner : Name) (set : ℕ) (vw : Bytes) (ready : ℕ → Option Ready)

/-! ## Steps -/
/-- A refusal ends the step with the counts c. -/
def andThen {α β : Type} (r : Except Why α) (c : Counts) (next : α → Step β) : Step β :=
  match r with | .ok x => next x | .error w => (.error w, c)
/-- A step that refuses closes the slots of its session. -/
def closing {α : Type} (cm : Bytes) (r : Step α) : Step α := match r.1 with | .ok _ => r | .error _ => (r.1, r.2.close cm)
namespace Member
variable (a : Member) (c : Counts)
/-- (C0) -/
def fits (n : Name) (step : ℕ) (b : Bytes) : Except Why Unit := do
  need (n.gid = a.g.gid ∧ n.i = a.i ∧ c.gid = a.g.gid ∧ c.i = a.i) .refused
  need (73 ≤ b.length) .malformed; need (b.take 65 = le 1 step ++ n.cm) .refused
def listed (n : Name) (step : ℕ) (b : Bytes) : Except Why Unit := do a.fits c n step b; need (c.Lists n.cm) .refused

def commit (fresh b : Bytes) : Step (Committed × Bytes) :=
  andThen (c := c) (do
    need (b.length = 73) .malformed; need (c.gid = a.g.gid ∧ c.i = a.i ∧ b.take 65 = le 1 1 ++ a.g.gid) .refused) fun _ =>
  (·, c.stamp) do
  let ρ := a.g.ρ; let tk := (φ.block a.key 15 0 (φ.H "token" [a.g.gid, le 2 a.i, fresh, c.stamped])).take 64
  let x ← must .nobody (every ρ.K (nonce φ ρ a.g.A tk)); let seeds := φ.H "seeds" [tk] 96
  let (cm, low) ← must .nobody (a.g.low φ a.i (seeds.take 48))
  let (cm', top, fine) ← must .nobody (a.g.high φ a.i (seeds.drop 48))
  pure (⟨⟨ρ, a.g.gid, a.i, cm⟩, cm', tk, seeds, fine, x⟩, echo φ b [] ++ cm ++ cm' ++ (List.range ρ.K).flatMap fun j => ρ.encA
    ((List.range 1536).map fun p => (((x j).k p + nth low (1536 * j + p) + ρ.steps p * top (1536 * j + p)) % (16 * ρ.steps p)).toNat))

/-- The application names the signer set, and holds the file F (C1'). -/
def «open» (d : Committed) (now : Now) (F : File) (set : ℕ) (b : Bytes) : Step (Opened × Held) :=
  let ρ := a.g.ρ; let listAt := 137 + a.g.setLen; let stop := listAt + 128 * ρ.T; let list := part b listAt (128 * ρ.T)
  andThen (c := c) (do
    a.fits c d.owner 2 b; need (b.length = stop + ρ.K * ρ.lenA) .malformed
    let S ← must .malformed (a.g.sums (b.drop stop))
    let own ← a.place set (part b 137 a.g.setLen)
    need (part list (128 * own) 128 = d.owner.cm ++ d.cm') .coordinator
    need (F.gid = d.owner.gid ∧ part b 73 64 = F.fd) .refused; pure S) fun S =>
  let r := c.open φ d.owner.cm now
  andThen r.1 r.2 fun _ => let h := r.2.hold φ (echo φ b [] ++ d.seeds.take 48)
  (.ok (⟨d, set, F.fd, list, S, a.g.view F.fd set list (b.drop stop)⟩, h.1), h.2)

/-- The application holds the file F (C11). -/
def refine (o : Opened) (F : File) (b : Bytes) : Step (Refined × Bytes) := closing o.owner.cm <| (·, c) do
  let ρ := a.g.ρ; let bitsAt := 73 + 48 * ρ.T; let stop := bitsAt + bitsLen ρ.K; let seeds := part b 73 (48 * ρ.T)
  a.listed c o.owner 3 b; need (F.gid = o.owner.gid ∧ F.fd = o.fd) .refused; need (stop ≤ b.length) .malformed
  let named ← must .malformed (takeBits ρ.K (part b bitsAt (bitsLen ρ.K)))
  need (b.length = stop + 2 * named.count true) .malformed
  let base ← byRelay (a.g.unpadded φ (members o.set) o.list seeds o.S)
  let kept (j : ℕ) : Option (Kept × Bytes) := if ¬ named[j]! then none else do
    let mine := part base (1536 * j) 1536; let img := (F.off a.g.toPublic (num b (stop + 2 * (named.take j).count true) 2) mine).2
    let I ← a.g.places φ o.vw seeds j mine img
    let (r, n) ← finer φ ρ o.tk j (o.nonces j) I
    pure (⟨img, I, [], (o.nonces j).y, n⟩,
      ρ.encB ((List.range (5 * ρ.m)).map fun i => ((r i + nth o.fine (5 * ρ.m * j + i)) % ρ.L'').toNat))
  pure (⟨o.owner, o.tk, o.seeds, o.set, o.list, base, fun j => (kept j).map (·.1),
      a.g.view₂ o.vw seeds (part b bitsAt (bitsLen ρ.K)) (b.drop stop)⟩,
    echo φ b [] ++ bitsToBytes ((List.range ρ.K).map (kept · |>.isSome)) ++ (List.range ρ.K).flatMap fun j => (kept j).elim [] (·.2))

/-- The application approves gid, ctx and msg (C6). Of several live attempts that fail, the last one gives the reason. -/
def reveal (r : Refined) (gid ctx msg b : Bytes) : Step (Revealed × Bytes) := closing r.owner.cm <| (·, c) do
  let ρ := a.g.ρ; let sumsAt := 73 + bitsLen ρ.K
  a.listed c r.owner 4 b; need (sumsAt ≤ b.length) .malformed
  let live ← must .malformed (takeBits ρ.K (part b 73 (bitsLen ρ.K)))
  let stop := sumsAt + ρ.lenB * live.count true; let len := num b stop 1
  need (stop + 1 + len ≤ b.length) .malformed
  let kept (j : ℕ) : Except Why Kept := do
    let S' ← must .malformed (ρ.decB (part b (sumsAt + ρ.lenB * (live.take j).count true) ρ.lenB))
    let x ← must .refused (r.kept j); pure { x with S' := S' }
  let _ ← ((List.range ρ.K).filter (live[·]!)).reverse.mapM kept
  need (gid = r.owner.gid ∧ part b (stop + 1) len = ctx ∧ b.drop (stop + 1 + len) = msg) .refused
  let mu := a.g.mu φ ctx msg; let vw := a.g.view₃ r.vw mu (part b 73 (bitsLen ρ.K)) (part b sumsAt (ρ.lenB * live.count true))
  pure (⟨{ r with kept := fun j => if live[j]! then (kept j).toOption else none, vw := vw }, mu⟩,
    echo φ b [] ++ r.seeds.drop 48 ++ a.tags r.set vw)

def sign (v : Revealed) (b : Bytes) : Step (Flagged × Bytes) := closing v.owner.cm <| (·, c) do
  let ρ := a.g.ρ; let tagsAt := 73 + 48 * ρ.T; let seeds := part b 73 (48 * ρ.T)
  a.listed c v.owner 5 b; need (b.length = tagsAt + a.g.tagLen * (ρ.T - 1)) .malformed
  let pads ← byRelay (a.g.highs φ (members v.set) v.list seeds)
  need (b.drop tagsAt = a.expects v.set v.vw) .nobody
  let ready (j : ℕ) : Option Ready := do
    let x ← v.kept j; let y ← a.g.picks φ v.mu v.vw seeds v.base pads j x.o x.I x.S'
    if Admits ρ x.I y.c ∧ Accepts (a.exponent v.set y.c x.y x.n x.I) (number (φ.stream v.tk 4 j 0 0 12))
    then some ⟨x.y, y.c, y.ctilde, x.I⟩ else none
  pure (⟨v.owner, v.set, v.vw, ready⟩, echo φ b [] ++ bitsToBytes ((List.range ρ.K).map (ready · |>.isSome)))

def respond (f : Flagged) (now : Now) (b : Bytes) : Step (Flagged × Held) :=
  let ρ := a.g.ρ; let ready (j : ℕ) := (f.ready j).getD default
  closing f.owner.cm <| andThen (c := c) (do
    a.listed c f.owner 6 b
    let l ← must .malformed (decode (fun l => l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < ρ.K) (·.flatMap (le 2)) (b.drop 73))
    need (∀ j ∈ l, (f.ready j).isSome) .refused; pure l) fun l : List ℕ =>
  let r := c.answer φ f.owner.cm (l.map fun j => (j % ρ.ns, (ready j).ctilde, (ready j).I)) now
  andThen r.1 r.2 fun _ =>
  let h := r.2.hold φ (echo φ b (l.flatMap fun j => picked (ready j).ctilde (ready j).c) ++
    a.responses f.set f.vw (l.map fun j => (j, ready j)))
  (.ok ({ f with ready := fun j => if ∃ j' ∈ l, j % ρ.ns = j' % ρ.ns then none else f.ready j }, h.1), h.2)
end Member
end Refine.RimeCappedLevers
