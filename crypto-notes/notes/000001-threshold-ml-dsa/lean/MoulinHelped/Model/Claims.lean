import Common.Hops.Statement.Solver
import Moulin.Model.MixedQueries
import Moulin.Model.ReductionCalls
import Moulin.Model.ReductionConcrete
import MoulinMajority.Model.Reduction
import MoulinHelped.Model.Game
/-! # Winning conditions, the simulator, and the claims over ideal channels

The simulator runs the adversary once and plays the honest parties by the game's own steps, on streams that it draws
itself. At the first commit in a session it shifts the outputs so that each secret is 0 and each other value is the
ideal signer's reply or uniform, but a nonce mod q only loses one honest party's rounded share and gains an integer offset of the rounding, and the key mask is
not drawn again in a resharing where an honest old party and an honest new party hold unequal keys. Before each step of a signing session of six rounds it adds
the ideal signer's reply. Each shift is
a value times the polynomial that is 1 at 0 and 0 at the corrupt parties' points, or a change of an honest party's own part in a resharing, pad or wide mask, so
no corrupt party's view moves.
In a session of four rounds it sends uniform messages, and the last honest signer of each round closes the sum. In the tag test it draws the hiding values
again. It programs no oracle and extracts nothing, and its tests compare reported sums and stored shares with the true ones. In a resharing it also tests if the
coordinator has named the streams between an honest old party and an honest new party.

A win counts under each share that an honest party stored, and all keys share one bound. A message counts as signed
once every honest signer has sent the first message of a session on it. A signature is given decoded, with no limit on
the weight of its hint, which only helps the adversary. SampleInBall reads 256 bytes of output, and ExpandA returns
whole matrices. No advantage against MLWE or SelfTargetMSIS is bounded here, and running time is not counted. Strong
unforgeability is not claimed in this file. -/
open Common Common.Hop Moulin Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Gains Sends Layer)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (Ora X Output)
variable {G : Setup} {α : Type}

/-- The adversary names a stored share by its place in the list, with a message and a signature, with a secret key, or
with that party's share mod P or mod q. -/
inductive Win | forged (no : ℕ) (m : Bytes) (σ : Sig) | key (no : ℕ) (s : Pair) | shareModP (no : ℕ) (x : Both Fp) | shareModQ (no : ℕ) (y : Vec 5 Fq)
/-- Every honest signer has sent the first message of the session with transcript d. -/
def State.Signed (s : State G) (d : Transcript G) : Prop :=
  ∀ j ∈ d.task.signers \ G.corrupt, (∃ τ ∈ s.tags, τ.1 = j ∧ τ.2.1 = d) ∨ (j, d) ∈ s.fast.marks.map (·.1)
/-- The adversary wins if the ML-DSA verifier accepts and no signed session under that key has this message (or this μ, if
onMu is set), if it names a short preimage of t, or if it names an honest party's share. -/
def adversaryWins (onMu : Bool) : Win → State G → X Bool
  | .forged no m σ, s => s.stored[no]?.elim (pure false) fun (_, key, _) => do
    let pk := key.pk (← call (Ora.a key.rho)); let ok ← verify hash pk m σ; let mu ← digest hash pk m
    pure (decide (ok ∧ ∀ y ∈ s.sessions, y.1 = key.keyNo → s.Signed y.2.1 → if onMu then y.2.2.2 ≠ mu else y.2.2.1 ≠ m))
  | .key no k, s => s.stored[no]?.elim (pure false) fun (_, key, _) =>
    (fun A => decide (Finds A key.t k)) <$> call (Ora.a key.rho)
  | .shareModP no x, s => pure (decide (∃ y ∈ s.stored[no]?, x = both fun k => (y.2.2 k).1))
  | .shareModQ no x, s => pure (decide (∃ y ∈ s.stored[no]?, ∀ k, x k = (y.2.2 k).2))
/-- The key with its autocorrelation mod P, beside s1 mod q. -/
def keyAndGram (r : Row) (k : Pair) : Vals :=
  cut (2944, 1280) fun i => ((if i < 2816 then flat k i else nth (Proof.gram r k) (i - 2816) : ℤ) : Twin)
/-- Every honest member holds a share of k with true tags. The key is in range, passes the key test and has the image t. -/
def State.Consistent (s : State G) (A : Mat) (key : KeyInfo) (k : Pair) : Prop := let r := (G.params key.committee).row
  InRange k ∧ Proof.Passes r k ∧ Common.image A k = key.t ∧ ∃ c, cut (2944, 1280) (c 0) = keyAndGram r k ∧
    byCoef (369, 81) (fun b => shareBlock (c 0) b * tagKey (c 0) - tagAt (c 0) b) = 0 ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, (j, key, curve (G.f key.committee) c (G.point j)) ∈ s.stored
/-- For some key number, no single key is consistent with all that honest parties reported under it. -/
def inconsistent (_ : Unit) (s : State G) : X Bool := do
  let l ← s.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide (∃ of, ¬ ∃ k, ∀ x ∈ l, x.1.keyNo = of → s.Consistent x.2 x.1 k))

/-- Programs that call the ideal signer. -/
abbrev OverIdeal := Prog IdealSigner.Call IdealSigner.Call.Reply
/-- A call of the ideal signer under key number of. -/
def under (of : ℕ) (x : IdealSigner.Step) : OverIdeal (Option x.Value) := call (IdealSigner.Call.under of x)
/-- The polynomial that is 1 at 0 and 0 at the corrupt members of committee ρ, at party j. -/
def vanishing (ρ : ℕ) (j : Party G) : Twin := ∏ c ∈ G.members ρ ∩ G.corrupt, (1 - (G.point j : Twin) * (G.point c : Twin)⁻¹)
/-- The value at 0 through the points of the f + 1 least honest parties of s. -/
def secretOf (s : Finset (Party G)) (f : ℕ) (v : Party G → OutputShares) : OutputShares :=
  through G.point (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset v 0
/-- What is added to the outputs so that their secrets move from tot to aim. -/
def shiftTo (t : Task G) (tot aim : OutputShares) (j : Party G) (x : Output) : Vals := match t, x with
  | .reshare .., .part => if t.IsLeader j then aim .keyMask - tot .keyMask else 0
  | .reshare _ _ ρ, .keyMask => vanishing ρ j • (aim .keyMask - tot .keyMask)
  | _, x => vanishing t.committee j • (aim x - tot x)
/-- The secrets of the outputs κ in the session of run a. -/
def World.secrets (w : World G) (a : PrepRun G) (κ : PrepResult G) (x : Output) : Vals := let t := a.transcript.task
  let v (j : Party G) := (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)
  if x = .keyMask ∧ t.receivers ≠ ∅ then secretOf t.receivers (t.degree true) v x else secretOf t.holders t.f v x
/-- The f + 1 least honest holders of the run. -/
def Task.leastHonest (t : Task G) : Finset (Party G) := (((t.holders \ G.corrupt).sort (· ≤ ·)).take (t.f + 1)).toFinset
/-- The sum of their dithers for candidate c, without that of h. -/
def World.otherDithers (w : World G) (d : Transcript G) (h : Party G) (c : ℕ) : Pair := ∑ i ∈ d.task.leastHonest.erase h, (w.peerRun d i).elim 0 (·.own.2 c)
/-- The Gaussian that f + 1 narrow dithers have in excess of the ideal signer's dither. -/
def Task.excess (t : Task G) : PMF Pair := let e (d d' : ℕ × ℕ) := √((t.f + 1) * dev d' ^ 2 - dev d ^ 2)
  normal (e t.row.d1 t.roundingRow.d1) (e t.row.d2 t.roundingRow.d2)
/-- An integer offset of the rounding, carried back to values mod P. -/
def unlift (r : Row) (ρ : Pair) : Both Fp := (fun k => ρ.1 k / (q * r.lift1), fun k => ρ.2 k / (q * r.lift2))
/-- In a resharing an honest old party and an honest new party hold unequal keys, so neither commits. -/
def World.Doomed (w : World G) (d : Transcript G) : Prop := ∃ i ∈ d.task.parties \ G.corrupt, ∃ j ∈ d.task.receivers \ G.corrupt, ∃ a ∈ w.peerRun d i, w.KeysDiffer a j
def only (p : ℕ → Prop × Prop) (u : Vals) : Vals :=
  cut (64, 128) fun k => (if (p (k / 8)).1 then (u k).1 else 0, if (p (k / 16)).2 then (u k).2 else 0)
/-- The first commit in a session: the simulator calls the ideal signer and shifts the outputs. -/
def Sim.firstCommit (w : World G) (a : PrepRun G) (κ : PrepResult G) : OverIdeal (Party G → OutputShares) := do
  let t := a.transcript.task; let tot := w.secrets a κ
  let some h := (t.holders \ G.corrupt).min | pure 0
  let (π, u) ← sample (unif (Table G × (Fin 3 → Fin 5912 → Twin))); let test := only fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])
  let (aim, own) : OutputShares × Vals ← match t with
    | .keygen ρ => do
      let of := (← call (IdealSigner.Call.key (G.params ρ))).getD 0
      let D := (← under of (.mask 0 (a.transcript.reply 1).sid)).getD 0; let ω := (← under of (.seed 0)).getD 0
      let Xi := (← under of (.sums 0)).getD 0; let (b, Tz) := (← under of .publish).getD ((false, false), 0)
      pure (fun | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .seedCoin => ofP (nth ω) | .quotient => ofP ((q : Fp)⁻¹ • nth Tz)
                | .tieMask => cut (21, 1301) (nth (u 0)) | .macKeys => cat (16, 32) 0 (cut (2952, 1296) (nth (u 1))) | .tagTest => test (nth (u 2))
                | _ => 0, fun k => (if k < 1280 then -nth D k else nth Xi (k - 1280) : ℤ))
    | .batch _ key K => do
      let o := (w.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w.own; let c := candidateOf t (a.transcript.reply 3)
      let R ← sample (each 32 fun _ => t.excess); let ρ (τ : ℕ) := nth R τ - w.otherDithers a.transcript h (c τ)
      let _ ← each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * w.committed.length + b) fun i =>
        both (fun k => (tot (.nonce (4 * b + i)) k).1 - t.plan.additiveShare t h o (2816 * c (4 * b + i) + k)) - unlift t.row (ρ (4 * b + i))))
      pure (fun | .keyMask => cut (2816, 0) (nth (u 0))
                | .nonce τ => ofQ fun k => (tot (.nonce τ) k).2 - (flat (t.plan.roundedShare t h o (c τ) - ρ τ) k : ℤ) | _ => 0, 0)
    | .reshare .. => do
      let x := if w.Doomed a.transcript then tot .keyMask else cat (5912, 2608) (nth (u 0)) (nth (u 2))
      pure (fun | .keyMask => cat (5912, 2608) x (test (skip (5912, 2608) x)) | _ => 0, 0)
  pure fun j => shiftTo t tot aim j + Pi.single .pad (padOver j (t.padSet j \ G.corrupt) (fun i => (π j i, π i j)) .online) +
    Pi.single .wideMask (if j = h then own else 0)
/-- What party j holds under session number no. -/
def State.sharesOf (s : State G) (no : ℕ) (j : Party G) : OutputShares := (s.runs.find? fun b => b.party = j ∧ b.own.1 = no).elim 0 (·.own.2)
/-- Before the first honest message of each round of the tag test after the challenge, the simulator draws the hiding values again. In the last round it does so
only in a field where the tested values or the reported sum of the first masked product carry an error. -/
def State.retag (s : State G) (a : OnlineRun G) (k of : ℕ) (x : OutputShares → Vals) (sums : Vals) : X (State G) :=
  let no := a.own.1; let ρ := G.committee a.party; let tot := secretOf a.transcript.task.testers (G.f ρ) (s.sharesOf no); let hand := a.transcript.task.receivers ≠ ∅
  let base := (s.fast.drawn.lookup (of, 0)).getD (cut (2944, 1280) (x tot))
  let e := cat (5912, 2608) (x tot - base) (narrow (element (tot .tagTest) 2 + element sums 0))
  if k = 2 ∨ (s.fast.drawn.lookup (no, k)).isSome then pure s else do
  let p (n : ℕ) := if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k
  let u := only (fun n => (p n ∧ (k = 5 → ∃ g, (e g).1 ≠ 0), p n ∧ (k = 5 → ∃ g, (e g).2 ≠ 0))) (nth (← sample (unif (Fin 128 → Twin))))
  let v := if hand ∧ k ≠ 3 then u - cat (48, 96) 0 (fitSum (5960, 2704) (element (tot .tagTest) 7) (cat (5912, 2608) 0 u)) else u
  pure { s with
    fast.drawn := ((no, k), v) :: (if k < 5 then [] else [((of, 0), base)]) ++ s.fast.drawn
    runs := s.runs.map fun b => if b.own.1 = no ∧ b.party ∈ a.transcript.task.testers then
      { b with own := (no, b.own.2 + Pi.single .tagTest (vanishing ρ b.party • v)) } else b }
/-- The calls of the ideal signer before a step. -/
def Sim.calls (r : Row) (key : KeyInfo) (no : ℕ) (ts : List ℕ) (msg : Bytes) (tot : OutputShares) (x : Step) : OverIdeal OutputShares :=
  (∑ τ, · τ) <$> each 32 fun τ => let b := 8 * no + τ / 4; let i := Fin.ofNat 4 τ
    match x with
    | .w A img => if τ.val ∈ ts then (·.elim 0 fun w => Pi.single (.nonce τ) (ofQ (flat (0, w)))) <$>
        under key.keyNo (.use (.commit b i msg (imageOf A (fun k => (tot (.nonce τ) k).2) + img τ))) else pure 0
    | .testValue c => (c τ).elim (pure 0) fun c => (·.elim 0 fun testVal => Pi.single (.noise τ) (ofP (Pi.single 0 testVal))) <$>
        under key.keyNo (.use (.test b i c))
    | .accept testVal => (testVal τ).elim (pure 0) fun testVal => (·.join.elim 0 fun z => Pi.single (.nonce τ) (ofQ (nth z)) +
        Pi.single (.noise τ) (ofP (Pi.single (1 + (List.range 120).findIdx (Admitted r testVal ·)) 1))) <$>
        under key.keyNo (.use (.release b i))
    | _ => pure (0 : OutputShares)
/-- Oracle code, run through the ideal signer's oracle calls. -/
def viaIdeal (p : X α) : OverIdeal α := p.via fun z => call (IdealSigner.Call.ora z)
/-- Before the opening of w, of v or of b, the simulator makes the matching call for each attempt and adds the reply. -/
def Sim.before (a : OnlineRun G) (x : Step) (s : State G) : OverIdeal (State G) := match a.transcript.task, x with
  | _, .tag k of y sums => viaIdeal (s.retag a k of y sums)
  | .batch S key _, x => let no := a.own.1; let o := (a.transcript.past.getD 1 {}).request
    (fun v => { s with runs := s.runs.map fun b => if b.own.1 = no then { b with own := (no, b.own.2 + vanishing key.committee b.party • v) } else b }) <$>
      Sim.calls a.transcript.task.row key no o.1 o.2 (secretOf S a.transcript.task.f (s.sharesOf no)) x
  | _, _ => pure s
/-- All other honest signers have sent their message on this transcript. -/
def State.Last (s : State G) (a : OnlineRun G) : Prop := ∀ j ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, (j, a.transcript) ∈ s.fast.marks.map (·.1)
/-- The simulated secrets of a batch, with what fast phases added. -/
def State.secrets (s : State G) (a : OnlineRun G) : OutputShares := secretOf a.transcript.task.parties a.transcript.task.f (s.sharesOf a.own.1) + s.fast.extra a.own.1
/-- What the MACs add to the sum of a round: uniform values on the masked gaps of w and of v, verdicts that are 0 if w and its gap are true, and a mask on z
that is 0 if w, v and the gap of v are true and the attempt is accepted. Otherwise the verdicts and the mask on z are uniform. Nothing is added to w and v
themselves. -/
def State.macMask (s : State G) (a : OnlineRun G) (u : Vals) (x : Step) : Vals := let d := a.transcript; let n := 8 * #d.task.signers
  let e (k : ℕ) := (d.past.getD k {}).sum - (s.fast.notes.lookup ⟨d.task, d.past.drop (k + 1)⟩).getD 0
  let ts (k : ℕ) := (d.past.getD k {}).request.1; let W (k τ : ℕ) := ∀ g < 1536, (e k (1536 * (ts (k + 1)).idxOf τ + g)).2 = 0
  match x with
  | .testValue c => cut (0, 8 * ((ts 1).filter (c · ≠ none)).length) u
  | .accept testVal => let l := (ts 2).filter (testVal · ≠ none); cut (4 * l.length, n * l.length) fun k =>
      ((u k).1, if W 1 (l.getD (k / n) 0) ∧ ∀ g < 8, (e 0 (8 * (k / n) + g)).2 = 0 then 0 else (u k).2)
  | .release testVal => let l := (ts 3).filter (testVal · ≠ none); cut (1280 * l.length, 0) fun k => let b := k / 1280; let τ := l.getD b 0
      if W 2 τ ∧ (e 1 b).1 = 0 ∧ (∀ g < 4, (e 0 (4 * b + g)).1 = 0) ∧
        ∑ j ∈ range 120 with Admitted d.task.row ((testVal τ).getD 0) j, (s.secrets a (.noise τ) (1 + j)).1 = 1 then 0 else u k
  | _ => 0
/-- A round of the fast phase in the simulation. An honest message is uniform, and the last one brings the sum to its true
value plus the mask. -/
def State.ideal (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : X (Vals × State G) :=
  let d := a.transcript; let no := a.own.1; let H := d.task.signers \ G.corrupt; let sent := (s.fast.pads.lookup d).getD 0
  if f.holds (s.last a) then do
    let u ← nth <$> sample (unif (Fin (2 ^ 21) → Twin)); let v := s.macMask a u f.step
    let y := if s.Last a then ∑ j ∈ H, (f.body (additiveShares d.task j (s.sharesOf no j + vanishing d.task.committee j • s.fast.extra no))).sum + v -
      ∑ j ∈ H.erase a.party, sent j else u
    pure (State.formed { s with
      fast.pads := (d, update sent a.party y) :: s.fast.pads
      fast.notes := (if s.Last a then [(d, (f.body (update (s.secrets a) .part 0)).sum + v)] else []) ++ s.fast.notes } a f (y + x))
  else pure (0, s)
/-- The last honest signer on a transcript first makes the ideal signer's calls. -/
def Sim.pad (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : OverIdeal (Vals × State G) := do
  let .batch _ key _ := a.transcript.task | pure (0, s)
  let no := a.own.1; let o := (a.transcript.past.headD {}).request
  let v ← if f.holds (s.last a) ∧ s.Last a then Sim.calls a.transcript.task.row key no o.1 o.2 (s.secrets a) f.step else pure 0
  viaIdeal (State.ideal a f x { s with fast.extra := update s.fast.extra no (s.fast.extra no + v) })
/-- The simulator's hooks. One honest party draws no wide masks, since the ideal signer's replies stand for them. -/
def Sim.hooks : Hooks G OverIdeal := ⟨viaIdeal, fun h => if h then pure 0 else viaIdeal drawWideMask, Sim.before, Sim.pad⟩
/-- A forgery or a key goes to the ideal signer as it is. A share gives the key, as its difference from the simulator's
share divided by the vanishing polynomial. -/
def Sim.last : Win → State G → OverIdeal Box.Output
  | .forged no m σ, s => pure ⟨s.stored[no]?.map fun y => (y.2.1.keyNo, m, σ), []⟩
  | .key no k, s => pure ⟨none, (s.stored[no]?.map fun y => (y.2.1.keyNo, k)).toList⟩
  | .shareModP no x, s => pure ⟨none, (s.stored[no]?.map fun y => (y.2.1.keyNo, both fun k =>
      ((vanishing y.2.1.committee y.1).1⁻¹ * (flat x k - (y.2.2 k).1)).valMinAbs)).toList⟩
  | .shareModQ no x, s => s.stored[no]?.elim (pure ⟨none, []⟩) fun y => (fun A =>
      let s1 : Vec 5 Fq := fun k => (vanishing y.2.1.committee y.1).2⁻¹ * (x k - (y.2.2 k).2)
      ⟨none, [(y.2.1.keyNo, centred s1, centred (y.2.1.t - A.app s1))]⟩) <$> viaIdeal (call (Ora.a y.2.1.rho))
/-- A program on the ideal signer, as code of a layer with no oracle of its own. -/
def lowered (p : OverIdeal α) : Prog (IdealSigner.Call ⊕ Empty) (Two IdealSigner.Call.Reply Nothing) α := p.via fun y => call (Sum.inl y)
/-- The simulator as a layer between the adversary and the ideal signer. -/
def simulator (G : Setup) : Layer Unit (Move.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output where
  σ := GameState G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), .init)
  host x z := lowered (host (mode Sim.hooks Sim.firstCommit) x z)
  last o z := lowered (Sim.last o z.2)

/-- The caps of the ideal signer. A batch has at most eight blocks, and a resharing makes no call. -/
def Setup.caps (G : Setup) : Caps := ⟨G.maxKeys, 0, 8 * G.maxBatches, G.maxAttempts⟩
/-- The error for each run: 2^-329 for the batched check, the degree test and the tag test, and 2^-169 for the MACs of the
fast phase. -/
def checkError (G : Setup) : ℝ := G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169
/-- The factor that pays for the samplers of wide masks and dithers against exact Gaussians. -/
def samplerFactor (G : Setup) : ℝ := Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ) + G.maxBatches * 2 ^ (-76.4 : ℝ))
/-- A win on a new μ, with a key or with a share, costs a win against the ideal signer. -/
def Simulated : Prop := ∀ (G : Setup) (A : Adversary G Win), G.Ok →
  (game (adversaryWins true)).chance A ≤ checkError G + samplerFactor G * (idealGame G.caps).chance ((simulator G).run A)
/-- Key consistency. -/
def KeyConsistent : Prop := ∀ (G : Setup) (A : Adversary G Unit), G.Ok → (game inconsistent).chance A ≤ checkError G + G.maxKeys / 2 ^ 146
/-- Unforgeability and secrecy for an adversary with M messages and the gains v. A win on a new message adds a collision
of μ. -/
def BoundAt (G : Setup) (L : Chain.Constants) (a : ℝ) (v : Gains) (M : ℕ) (A : Adversary G Win) : Prop :=
  let x := checkError G + samplerFactor G * bound G.caps L a (v.under id (1024 * (M + 2))) (32 * (M + 2)) ((simulator G).run A)
  (game (adversaryWins true)).chance A ≤ x ∧ (game (adversaryWins false)).chance A ≤ x + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The bound holds for any gains, for classical adversaries with n oracle calls, and for adversaries that query the
oracles in superposition. -/
def Bound : Prop := ∀ (G : Setup) (a : ℝ), G.Ok → 1 < a → a ≤ 2 ^ 16 → let U := BoundAt G Chain.law21 a
  (∀ A v M, v.Bounds Move.isOra A → Sends Move.isOra A M → U v M A) ∧
  (∀ A n M, (∀ i, Law.Calls Move.isOra (A i) n) → Sends Move.isOra A M → U (Gains.counted n) M A) ∧
  ∀ (A : Quantum.Attacker Unit (Move G) Move.Reply Win) n d h M,
    A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → U (Gains.quantum n d h) M A.shadow
/-- The bound at 2^64 runs, batches and attempts, 2^23 keys, 2^90 messages and 2^258 oracle calls. Y bounds the sum of the
advantages against MLWE and SelfTargetMSIS for each key, and e the chance of two messages with one μ. -/
def Concrete : Prop := ∀ G : Setup, G.Ok → G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 64 →
  ∀ (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ) (Y : ℝ), A.Caps Move.isOra 1 n d h →
  Sends Move.isOra A.shadow M → n + d + h ≤ 2 ^ 258 → M ≤ 2 ^ 90 →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run A.shadow))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  let x := 1 / 2 ^ 89 + 1.001 * G.maxKeys * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
  (game (adversaryWins true)).chance A.shadow ≤ x ∧
    ∀ e, Up.Ranged Move.isOra A.shadow n d h e → (game (adversaryWins false)).chance A.shadow ≤ x + e
/-- The game answers an oracle call by one call at the same point, with no draw and no change of state. -/
def OraclesForwarded : Prop := ∀ (G : Setup) (α : Type) (last : α → State G → X Bool) z s,
  (game last).host (.online (.ora z)) s = .ask (.inr z) fun o => .ret (o, s)
/-- The two solvers forward each oracle call at most once and make at most 4,522 calls of their own for each message. If
no forgery is named, the solver of SelfTargetMSIS never succeeds. -/
def SolverCalls : Prop := ∀ (G : Setup) κ, let C := G.caps; let up (A) := (keyFree C).run ((oneKey C κ).run ((simulator G).run A))
  Solver ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C)))) Move.isOra (fun _ => false)
    (fun A => (toMLWE C).run (up A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written C ·.2.2.2) 2 4522 True ∧
  Solver ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C)))) Move.isOra (fun _ => true)
    (fun A => (toSelfTarget C).run (up A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written C ·.2.2.2) 2 4522 True ∧
  ∀ A : Adversary G Win, (∀ i, Leaves (fun o => ¬ o matches Win.forged ..) (A i)) → selfTarget ((toSelfTarget C).run (up A)) = 0
def Claims : Prop := Simulated ∧ KeyConsistent ∧ Bound ∧ Concrete ∧ OraclesForwarded ∧ SolverCalls
end MoulinHelped
