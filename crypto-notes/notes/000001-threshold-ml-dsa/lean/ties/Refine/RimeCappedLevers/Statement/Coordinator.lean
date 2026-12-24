import Refine.RimeCappedLevers.Statement.Session
/-! # The coordinator of a session (section 8)

No party relies on it. No step here reads the replies to Refine, so none leads from the stage refine to the stage ready. The screen of the search for an index
is written out in one form, since the specification leaves it
open. -/
noncomputable section
namespace Refine.RimeCappedLevers
open Classical Finset Rust Fips204 RimeCapped
open RimeCapped.Group (rot)
variable (φ : Fns)

/-! ## The search for an index -/
namespace Public
variable (g : Public) (F : File)
/-- The score at a place, from phases of the sum, of the image of the centre and of the turned image of v0. -/
def rough (base : List ℕ) (e p : ℕ) : ℕ := let ρ := g.ρ; let b := e / 512
  let x := (base[p]! % ρ.L * 65536 + ρ.L / 2) / ρ.L + Group.phase (F.image g (File.lift (F.centred g b base) b) p) +
    Group.phase (rot (g.A.times fun i => if i < 256 then F.v0 i else 0)[p / 256]! (e % 512) (p % 256)).val
  min ((((Int.bmod x 65536).natAbs + 32768 / ρ.L) * ρ.L / 65536 - ρ.d0) ^ 3) ρ.cap
/-- The bound of the screen after r rows. -/
def screen (r : ℕ) : ℕ := let ρ := g.ρ; let s (b : ℕ) := min ((min b (ρ.L - b) - ρ.d0) ^ 3) ρ.cap
  let one := ∑ b ∈ range ρ.L, s b; let two := ∑ b ∈ range ρ.L, s b ^ 2
  r * ρ.S0 / 5 + 5 * (256 * r * (5 - r) * (two * ρ.L - one ^ 2) / (5 * ρ.L ^ 2)).sqrt / 2 + 3 * ρ.cap
/-- The first index of least score among those that pass the screen and (C4). -/
def steer (base : List ℕ) : Option ℕ := let score (e : ℕ) := g.score base (F.off g e base).2
  ((List.range 65536).filter fun e =>
    (∀ r ∈ Icc 1 5, ∑ p ∈ Ico 256 (256 * (r + 1)), g.rough F base e p ≤ g.screen r) ∧ score e ≤ g.ρ.S0).argmin score
end Public

/-! ## Steps -/
inductive Stage | commit | «open» | refine | ready | reveal | sign | ask | respond
/-- An attempt in play: its index, u and o, its places, the sum S' and its pick. -/
structure Attempt where (e : ℕ) (u : ℕ → ℤ) (o : ℕ → ℕ) (I S' : List ℕ) (pick : Option Challenge)
/-- rounds counts the rounds of requests, and echoes holds the echo that each signer's next reply must start with. S holds the
sums, and after Open the sums less the pads p. -/
structure Desk where
  (fd : Bytes) (stage : Stage) (set : ℕ) (seed : Bytes) (rounds : ℕ) (echoes commits : List Bytes) (list vw : Bytes) (S : List ℕ)
  (low high : Bytes) (attempts : ℕ → Option Attempt) (ctx msg : Bytes) (asked : ℕ)
namespace Desk
variable (g : Setup) (F : File) (t : Desk)
/-- The request to the signer at each place a: the step, gid or its digest cm, a cue and the body. The echoes read x. -/
def send (step : ℕ) (body : ℕ → Bytes) (x : Bytes := []) : Desk × List Bytes :=
  let r := (List.range g.ρ.T).map fun a =>
    le 1 step ++ (if step = 1 then g.gid else part t.list (128 * a) 64) ++ φ.H "fresh" [t.seed, le 2 t.rounds, le 2 a] 8 ++ body a
  ({ t with rounds := t.rounds + 1, echoes := r.map (echo φ · x) }, r)
def playing : List Bool := (List.range g.ρ.K).map (t.attempts · |>.isSome)
def Answers (a : ℕ) (b : Bytes) : Prop := a < t.echoes.length ∧ b.take 16 = t.echoes[a]!
/-- A reply that fails names the first signer that sent one. -/
def names (passes : ℕ → Prop) : Except Why Unit :=
  match (List.range g.ρ.T).find? (¬ passes ·) with | some a => .error (.party (members t.set)[a]!) | none => .ok ()
/-- The call comes in its turn with one reply for each signer. A reply that is empty or has another echo names nobody. It gives
the replies after their echoes. -/
def takes (s : Stage) (v : List Bytes) (fine : Bytes → Prop) : Except Why (List Bytes) := do
  need (t.stage = s ∧ v.length = g.ρ.T) .refused
  need ([] ∉ v) .nobody; need (∀ a < g.ρ.T, t.Answers a v[a]!) stale
  let v := v.map (·.drop 16); t.names g (fine v[·]!); pure v
def begin (set : ℕ) (seed : Bytes) : Except Why (Desk × List Bytes) := do
  need (((members set).length = g.ρ.T ∧ set < 2 ^ g.ρ.N) ∧ seed ≠ List.replicate 32 0) .refused
  pure (send φ g ⟨F.fd, .commit, set, seed, 0, [], [], [], List.replicate 64 0, [], [], [], fun _ => none, [], [], 0⟩ 1 fun _ => [])
def committed (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let ρ := g.ρ; let v ← t.takes g .commit v (·.length = 128 + ρ.K * ρ.lenA)
  t.names g fun a => (g.sums (v[a]!.drop 128)).isSome
  let S := (List.range (1536 * ρ.K)).map fun p => (v.map fun b => ((g.sums (b.drop 128)).getD [])[p]!).sum % (16 * ρ.steps (p % 1536))
  let list := v.flatMap (·.take 128); let sent := (List.range ρ.K).flatMap fun j => ρ.encA (part S (1536 * j) 1536)
  pure (send φ g { t with stage := .open, commits := v, list := list, vw := g.view t.fd t.set list sent, S := S } 2 fun _ =>
    t.fd ++ (le 8 t.set).take g.setLen ++ list ++ sent)
def opened (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let low := (← t.takes g .open v (·.length = 48)).flatten; let S ← g.unpadded φ (members t.set) t.list low t.S
  let named (j : ℕ) : Option Attempt := do
    let base := part S (1536 * j) 1536; let e ← g.steer F base; let x := F.off g.toPublic e base
    if (∃ p < 256, 2 ^ 18 ≤ |x.1 p|) ∨ 8 * 2 ^ 17 < g.hints base x.2 then none else
    pure ⟨e, x.1, x.2, ← g.places φ t.vw low j base x.2, List.replicate (5 * g.ρ.m) 0, none⟩
  let bits := bitsToBytes ((List.range g.ρ.K).map (named · |>.isSome))
  let indices := (List.range g.ρ.K).flatMap fun j => (named j).elim [] (le 2 ·.e)
  pure (send φ g { t with stage := .refine, vw := g.view₂ t.vw low bits indices, low := low, S := S, attempts := named } 3 fun _ =>
    low ++ bits ++ indices)
def reveal (ctx msg : Bytes) : Except Why (Desk × List Bytes) := do
  need (t.stage = .ready ∧ ctx.length ≤ 255) .refused
  let live := bitsToBytes (t.playing g); let sums := (List.range g.ρ.K).flatMap fun j => (t.attempts j).elim [] (g.ρ.encB ·.S')
  pure (send φ g { t with stage := .reveal, vw := g.view₃ t.vw (g.mu φ ctx msg) live sums, ctx := ctx, msg := msg } 4 fun _ =>
    live ++ sums ++ le 1 ctx.length ++ ctx ++ msg)
def revealed (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let T := g.ρ.T; let v ← t.takes g .reveal v (·.length = 48 + g.tagLen * (T - 1))
  let high := v.flatMap (·.take 48); let pads ← g.highs φ (members t.set) t.list high
  let next (j : ℕ) : Option Attempt := (t.attempts j).map fun x =>
    { x with pick := g.picks φ (g.mu φ t.ctx t.msg) t.vw high t.S pads j x.o x.I x.S' }
  pure (send φ g { t with stage := .sign, high := high, attempts := next } 5 fun a => high ++
    ((List.range T).erase a).flatMap fun b => part v[b]! (48 + g.tagLen * ((List.range T).erase b).idxOf a) g.tagLen)
def flagged (v : List Bytes) : Except Why Desk := do
  let v ← t.takes g .sign v fun b => ∃ x ∈ takeBits g.ρ.K b, ∀ j < g.ρ.K, x[j]! → (t.attempts j).isSome
  pure { t with stage := .ask, attempts := fun j => if ∀ b ∈ v, ((takeBits g.ρ.K b).getD [])[j]! then t.attempts j else none }
def ask : Option (Desk × List Bytes) := if t.stage ≠ .ask then none else do
  let usable (j : ℕ) : Option Challenge := do let x ← t.attempts j; x.pick.filter (Admits g.ρ x.I ·.c)
  let j ← (List.range g.ρ.K).find? (usable · |>.isSome); let y ← usable j
  pure (send φ g { t with stage := .respond, asked := j } 6 (fun _ => le 2 j) (picked y.ctilde y.c))
/-- Combine on the sum and on c, which is c' with the constant term 1, if the signature verifies. -/
def combined (u : ℕ → ℤ) (y : Challenge) (v : List Bytes) : Option Bytes := do
  let z ← g.sum u v
  (Mldsa.assembleOn ml65 g.A (y.c.set 0 1) g.pk y.ctilde (modq (polys 5 z)) (polys 6 y.w₁)).filter (φ.stock g.pk t.ctx t.msg)
def responded (v : List Bytes) : Except Why (Desk × Option Bytes) := do
  let v ← t.takes g .respond v g.framed
  let sig ← match t.attempts t.asked with
    | some ⟨_, u, _, _, _, some y⟩ => do
      let sig := t.combined φ g u y v
      t.names g fun a => sig = none → g.near t.commits[a]! (part t.low (48 * a) 48) (part t.high (48 * a) 48) a t.asked y.c v[a]!
      pure sig
    | _ => pure none
  pure ({ t with stage := .ask, attempts := fun j => if j % g.ρ.ns = t.asked % g.ρ.ns then none else t.attempts j }, sig)
end Desk
end Refine.RimeCappedLevers
