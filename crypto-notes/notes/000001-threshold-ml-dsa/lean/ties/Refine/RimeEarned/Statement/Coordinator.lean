import Refine.RimeEarned.Statement.Session
/-! # The coordinator of a session (section 8)

No party relies on it. The screen of the search for an index is written out as the crate runs it, since the specification leaves
it open. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
open RimeCapped.Group (rot)
variable (φ : Fns)

namespace Group
variable (g : Group) (F : File)
/-! ## The search for an index -/
/-- The score at a place, from phases of the sum, of the image of the centre and of the turned image of v0. -/
def rough (base : List ℕ) (e p : ℕ) : ℕ := let ρ := g.ρ; let b := e / 512
  let x := (base[p]! % ρ.L * 65536 + ρ.L / 2) / ρ.L +
    RimeCapped.Group.phase (F.image g (RimeCappedLevers.File.lift (F.centred g b base) b) p) +
    RimeCapped.Group.phase (rot (g.A.times fun i => if i < 256 then F.v0 i else 0)[p / 256]! (e % 512) (p % 256)).val
  min ((((Int.bmod x 65536).natAbs + 32768 / ρ.L) * ρ.L / 65536 - ρ.d0) ^ 3) ρ.cap
/-- The bound of the screen after r rows. -/
def screen (r : ℕ) : ℕ := let ρ := g.ρ; let s (b : ℕ) := min ((min b (ρ.L - b) - ρ.d0) ^ 3) ρ.cap; let n := ρ.k - 1
  let one := ∑ b ∈ range ρ.L, s b; let two := ∑ b ∈ range ρ.L, s b ^ 2
  r * ρ.S0 / n + 5 * (256 * r * (n - r) * (two * ρ.L - one ^ 2) / (n * ρ.L ^ 2)).sqrt / 2 + 3 * ρ.cap
/-- The first index of least score among those that pass the screen and (C4). -/
def steer (base : List ℕ) : Option ℕ := let score (e : ℕ) := g.score base (F.off g e base).2
  ((List.range 65536).filter fun e =>
    (∀ r ∈ Icc 1 (g.ρ.k - 1), ∑ p ∈ Ico 256 (256 * (r + 1)), g.rough F base e p ≤ g.screen r) ∧ score e ≤ g.ρ.S0).argmin score

/-! ## Responses -/
/-- The response in the clear after its byte. -/
def opened (b : Bytes) (p : ℕ) : ℤ := unpacked 19 (b.drop 1) p - 2 ^ 18
/-- The forms that a reply to Respond may have. -/
def Framed (b : Bytes) : Prop := let l := g.ρ.l
  match g.ρ.kind with
  | .fixed => (b.length = 1 + 608 * l ∧ b.take 1 = [1]) ∨ b = [0]
  | .pieces => b.length = 640 * l
  | .groups => b.length = 640 * l ∧ ∀ p < 256 * l, unpacked 20 b p < prime
/-- The sum of u and the responses, if all fit. -/
def sum (u : ℕ → ℤ) (v : List Bytes) : Option (ℕ → ℤ) :=
  match g.ρ.kind with
  | .fixed => if [0] ∈ v then none else some fun p => u p + (v.map (opened · p)).sum
  | .pieces => some fun p => (u p + (v.map (unpacked 20 · p)).sum).bmod (2 ^ 20)
  | .groups => some fun p => (u p + (v.map (unpacked 20 · p)).sum).bmod prime
/-- For a fixed set, A z - c' t of the party at place a lies near its coarse point in attempt j at each place, if its response
fits. A masked response has no test. -/
def Near (commit sd sd' : Bytes) (a j : ℕ) (c : R) (b : Bytes) : Prop := let ρ := g.ρ
  ρ.kind = .fixed → b ≠ [0] →
  ∃ sent ∈ ρ.decA (part commit (128 + ρ.lenA * j) ρ.lenA), ∃ low ∈ g.low φ (a + 1) sd, ∃ high ∈ g.high φ (a + 1) sd',
  let w := sub (g.A.times (opened b)) (g.images[a]!.map (ringProduct (toRq c)))
  ∀ p < ρ.nP, let r := ρ.grid p
    let point := (nth sent p - nth low.2 (ρ.nP * j + p) - r.L * high.2.1 (ρ.nP * j + p)) % (16 * r.L) * r.dA
    |modpm (entries w p - point) q| ≤ r.hA * r.dA + 1 + (ρ.P.tau - 1 : ℕ) * 2 ^ (ρ.nb2 - 10)
/-- The most sessions that a wait for one response asks for. -/
def refill : ℕ := g.ρ.D ⌈/⌉ g.ρ.K
end Group

/-! ## Steps -/
inductive Stage | commit | «open» | refine | ready | reveal | sign | ask | respond | waiting | again
/-- An attempt in play: its index, u and o, its places, the sum S' and its pick. -/
structure Attempt where (e : ℕ) (u : ℕ → ℤ) (o : ℕ → ℕ) (I S' : List ℕ) (pick : Option Challenge)
/-- rounds counts the rounds of requests, and echoes holds the echo that each signer's next reply must start with. S holds the
sums, and after Open the sums less the pads p. asks counts the rounds of Respond and last holds the requests of the last one. waits
holds the reply wait to each of them until all have answered, and given holds the replies so far, where an empty one is still to
come. -/
structure Desk where
  (fd : Bytes) (stage : Stage) (set : ℕ) (seed : Bytes) (rounds : ℕ) (echoes commits : List Bytes) (list vw : Bytes) (S : List ℕ)
  (low high : Bytes) (attempts : ℕ → Option Attempt) (ctx msg : Bytes) (asked asks : ℕ) (last waits given : List Bytes)
/-- What the replies to Respond give. -/
inductive Answer | signed (sig : Bytes) | failed | waiting (places : List ℕ)
namespace Desk
variable (g : Group) (F : File) (t : Desk)
/-- The request to the signer at each place a: the step, gid or its digest cm, a cue and the body. The echoes read x. -/
def send (step : ℕ) (body : ℕ → Bytes) (x : Bytes := []) : Desk × List Bytes :=
  let r := (List.range g.ρ.T).map fun a =>
    le 1 step ++ (if step = 1 then g.gid else part t.list (128 * a) 64) ++ φ.H "fresh" [t.seed, le 2 t.rounds, le 2 a] 8 ++ body a
  ({ t with rounds := t.rounds + 1, echoes := r.map (echo φ · x) }, r)
def playing : List Bool := (List.range g.ρ.K).map (t.attempts · |>.isSome)
def Echoes (a : ℕ) (b : Bytes) : Prop := b.take 16 = t.echoes[a]!
def Waits (a : ℕ) (b : Bytes) : Prop := a < t.waits.length ∧ b = t.waits[a]!
/-- A wait answers only until the replies to ask are taken, since a late copy of the first wait has the bytes of a second. -/
def Answers (a : ℕ) (b : Bytes) : Prop := a < t.echoes.length ∧ (t.Echoes a b ∨ t.stage = .respond ∧ t.Waits a b)
def handle (a : ℕ) : Option Bytes := if a < t.list.length / 128 then some (part t.list (128 * a) 64) else none
/-- A reply that fails names the first signer that sent one. -/
def names (passes : ℕ → Prop) : Except Why Unit :=
  match (List.range g.ρ.T).find? (¬ passes ·) with | some a => .error (.party (g.ρ.members t.set)[a]!) | none => .ok ()
/-- The call comes in its turn with one reply for each signer. A reply that is empty or has another echo names nobody. It gives
the replies after their echoes. -/
def takes (s : Stage) (v : List Bytes) (fine : Bytes → Prop) : Except Why (List Bytes) := do
  need (t.stage = s ∧ v.length = g.ρ.T) .refused
  need ([] ∉ v) .nobody; need (∀ a < g.ρ.T, t.Echoes a v[a]!) .stale
  let v := v.map (·.drop 16); t.names g (fine v[·]!); pure v
def begin (set : ℕ) (seed : Bytes) : Except Why (Desk × List Bytes) := do
  need (g.ρ.Quorum set ∧ seed ≠ List.replicate 32 0) .refused
  pure (send φ g ⟨F.fd, .commit, set, seed, 0, [], [], [], List.replicate 64 0, [], [], [], fun _ => none, [], [], 0, 0, [], [], []⟩ 1
    fun _ => [])
def committed (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let ρ := g.ρ; let v ← t.takes g .commit v (·.length = 128 + ρ.K * ρ.lenA)
  t.names g fun a => (g.sums (v[a]!.drop 128)).isSome
  let S := (List.range (ρ.nP * ρ.K)).map fun p => (v.map fun b => ((g.sums (b.drop 128)).getD [])[p]!).sum % (16 * ρ.steps (p % ρ.nP))
  let list := v.flatMap (·.take 128); let sent := (List.range ρ.K).flatMap fun j => ρ.encA (part S (ρ.nP * j) ρ.nP)
  pure (send φ g { t with stage := .open, commits := v, list := list, vw := g.view φ t.fd t.set list sent, S := S } 2 fun _ =>
    t.fd ++ (le 8 t.set).take ρ.setLen ++ list ++ sent)
def opened (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let low := (← t.takes g .open v (·.length = 48)).flatten; let S ← g.unpadded φ (g.ρ.members t.set) t.list low t.S
  let named (j : ℕ) : Option Attempt := do
    let base := part S (g.ρ.nP * j) g.ρ.nP; let e ← g.steer F base; let x := F.off g e base
    if (∃ p < 256, 2 ^ 18 ≤ |x.1 p|) ∨ 8 * 2 ^ 17 < g.hints base x.2 then none else
    pure ⟨e, x.1, x.2, ← g.places φ t.vw low j base x.2, List.replicate g.ρ.nR 0, none⟩
  let bits := bitsToBytes ((List.range g.ρ.K).map (named · |>.isSome))
  let indices := (List.range g.ρ.K).flatMap fun j => (named j).elim [] (le 2 ·.e)
  pure (send φ g { t with stage := .refine, vw := g.view₂ φ t.vw low bits indices, low := low, S := S, attempts := named } 3 fun _ =>
    low ++ bits ++ indices)
def refined (v : List Bytes) : Except Why Desk := do
  let ρ := g.ρ; let head := bitsLen ρ.K; let kept (b : Bytes) := takeBits ρ.K (b.take head)
  let values (b : Bytes) (j : ℕ) := ρ.decB (part b (head + ρ.lenB * (((kept b).getD []).take j).count true) ρ.lenB)
  let v ← t.takes g .refine v fun b => ∃ x ∈ kept b, b.length = head + ρ.lenB * x.count true ∧
    ∀ j < ρ.K, x[j]! → (t.attempts j).isSome ∧ (values b j).isSome
  pure { t with stage := .ready, attempts := fun j => if ∀ b ∈ v, ((kept b).getD [])[j]! then (t.attempts j).map fun x =>
    { x with S' := (List.range ρ.nR).map fun i => (v.map fun b => ((values b j).getD [])[i]!).sum % ρ.L'' } else none }
def reveal (ctx msg : Bytes) : Except Why (Desk × List Bytes) := do
  need (t.stage = .ready ∧ ctx.length ≤ 255) .refused
  let live := bitsToBytes (t.playing g); let sums := (List.range g.ρ.K).flatMap fun j => (t.attempts j).elim [] (g.ρ.encB ·.S')
  pure (send φ g { t with stage := .reveal, vw := g.view₃ φ t.vw (g.mu φ ctx msg) live sums, ctx := ctx, msg := msg } 4 fun _ =>
    live ++ sums ++ le 1 ctx.length ++ ctx ++ msg)
def revealed (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let T := g.ρ.T; let v ← t.takes g .reveal v (·.length = 48 + g.ρ.tagLen * (T - 1))
  let high := v.flatMap (·.take 48); let pads ← g.highs φ (g.ρ.members t.set) t.list high
  let next (j : ℕ) : Option Attempt := (t.attempts j).map fun x =>
    { x with pick := g.picks φ (g.mu φ t.ctx t.msg) t.vw high t.S pads j x.o x.I x.S' }
  pure (send φ g { t with stage := .sign, high := high, attempts := next } 5 fun a => high ++
    ((List.range T).erase a).flatMap fun b => part v[b]! (48 + g.ρ.tagLen * ((List.range T).erase b).idxOf a) g.ρ.tagLen)
def flagged (v : List Bytes) : Except Why Desk := do
  let v ← t.takes g .sign v fun b => ∃ x ∈ takeBits g.ρ.K b, ∀ j < g.ρ.K, x[j]! → (t.attempts j).isSome
  pure { t with stage := .ask, attempts := fun j => if ∀ b ∈ v, ((takeBits g.ρ.K b).getD [])[j]! then t.attempts j else none }
/-- A session asks four times at most. -/
def ask : Option (Desk × List Bytes) := if t.stage ≠ .ask ∨ 4 ≤ t.asks then none else do
  let usable (j : ℕ) : Option Challenge := do let x ← t.attempts j; x.pick.filter (Admits g.ρ x.I ·.c)
  let j ← (List.range g.ρ.K).find? (usable · |>.isSome); let y ← usable j
  let (t', r) := send φ g { t with stage := .respond, asked := j, asks := t.asks + 1 } 6 (fun _ => le 2 j) (picked y.ctilde y.c)
  pure ({ t' with last := r, waits := r.map (wait φ), given := List.replicate g.ρ.T [] }, r)
/-- Combine on the sum and on c, which is c' with the constant term 1, if the signature passes ML-DSA.Verify. -/
def combined (u : ℕ → ℤ) (y : Challenge) (v : List Bytes) : Option Bytes := do
  let P := g.ρ.P; let z ← g.sum u v
  (Mldsa.assembleOn P g.A (y.c.set 0 1) g.pk y.ctilde (modq (polys P.l z)) (polys P.k y.w₁)).filter fun sig =>
    Fips204.verify P real Mldsa.used g.pk t.msg sig t.ctx = some (some true)
/-- The places whose reply is still to come. -/
def pending : List ℕ := (List.range t.given.length).filter (t.given[·]! = [])
/-- The replies to ask, one for each signer, or to again, one for each signer that waited. -/
def responded (v : List Bytes) : Except Why (Desk × Answer) := do
  need ((t.stage = .respond ∨ t.stage = .again) ∧ v.length = t.pending.length) .refused
  need ([] ∉ v) .nobody
  let t' := { t with given := (List.range t.given.length).map fun a =>
    let b := v[t.pending.idxOf a]!; if a ∈ t.pending ∧ ¬ t.Waits a b then b else t.given[a]! }
  need (∀ a < g.ρ.T, t'.given[a]! = [] ∨ t.Echoes a t'.given[a]!) .stale
  if t'.pending ≠ [] then
    need (t.stage = .respond) .waited; pure ({ t' with stage := .waiting }, .waiting t'.pending)
  else
    let v := t'.given.map (·.drop 16); t.names g (g.Framed v[·]!)
    let sig ← match t.attempts t.asked with
      | some ⟨_, u, _, _, _, some y⟩ => do
        let sig := t.combined g u y v
        t.names g fun a => sig = none → g.Near φ t.commits[a]! (part t.low (48 * a) 48) (part t.high (48 * a) 48) a t.asked y.c v[a]!
        pure sig
      | _ => pure none
    pure ({ t' with stage := .ask, waits := [], attempts := fun j => if j = t.asked then none else t.attempts j },
      sig.elim .failed .signed)
/-- The same requests once more, for the places that wait. -/
def again : Except Why (Desk × List Bytes) := do
  need (t.stage = .waiting) .refused; pure ({ t with stage := .again }, t.pending.map (t.last[·]!))
end Desk
end Refine.RimeEarned
