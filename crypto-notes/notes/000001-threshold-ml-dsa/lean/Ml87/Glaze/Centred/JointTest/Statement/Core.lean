import Ml87.Glaze.Centred.JointTest.Statement.Steer
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Glaze.Common.KeyOnly.Statement.Unguarded
-- A copy of `Glaze.Centred.JointTest.Statement.Core` at the constants of ML-DSA-87.
/-! # One joint test on the sum of local scores: the game on attempts

This is the core of Glaze. Each honest signer of an *attempt* draws its own nonce and shows its image. A public rule picks
the challenge from the summed images. Each honest signer has a score, and the attempt opens only the sum `v` of the honest scores
and a secret coin. The cheaters add a total that was confined by a toss. If the sum passes a public test, the sum of the honest
responses is released.

This file states that core as a game with no parties, messages or proofs. The adversary stands for the cheaters, the network and
all that a design does to hide nonces until they open, to share the coin and to check scores. A design shows that its
protocol is such an adversary. The game is an ideal signer in the sense of `Ml87/Glaze/Common/KeyOnly`, with its simulator written out.
Glaze alone stands on this copy. Pingo shares the core at ML-DSA-65.

* `Test` holds what a design fixes: signers, draws, scores, the coin, the toss and the test.
* `Test.Meets` holds the premises. Beside ranges, the size of a crew and the sum of its rests, each is a bound on masses.
* `Forges` bounds forgery by key-only forgery, given the values that the adversary knows of the key. `Ends` splits this term into
  a decision problem and SelfTargetMSIS.
* `FailsAtPick` bounds the chance that an honest signer cannot prove its score at the pick, under the twist of the toss.

In Glaze's letters (proofs/glaze.md): the crew is the set of signers outside `T - 1` parties that include all corrupt ones, a rest is `x⁽ⁱ⁾`, `off` is the known part of their sum, a twist is a rotation with two
shifts, the entries are the cheaters' values before the toss, `total` is `f`, `top` is `f_∞`, `safe` is `v ∈ 𝒲`, and `k` is `e_s`.

**Model.** The hash is a random oracle, the matrix is uniform and apart from its seed, and the adversary is classical. One key is dealt and
the open values are fixed before it moves, and no call hands out the state of a signer, so corruption is static. The win is on a new
message. Matrix and verifier are those of ML-DSA-87, and cells have 11 or 10 bits. No claim here says that a released sum gives a valid signature.

**Limits.**
* No level of security is claimed. The distribution of the key is free, and no row of Glaze ends in ML-DSA-87's own MLWE.
* The chain ends on a variant of SelfTargetMSIS with two calls of the hash. `Statement/Published` takes it to the published form with one oracle, at a price that no bound here includes. No claim in
  this folder takes the uniform matrix to ExpandA (`Game/Statement/Seeded` and `Centred/Statement/Rounds` read it from a seed by a random oracle).
* The verifier reads at most 256 bytes in SampleInBall. A verifier that reads on adds a term of about `q/2³³¹` for `q` calls (computed by code/calc/variants/glaze_87_lean_figures.py). No bound here
  includes it, and it exceeds `q²/2⁵¹³` for `q` below `2¹⁸²`.
* Designs with cells of 9 or 12 bits are no instance.
* A call shows the value that a loop keeps and not its count of tries (`Statement/Redraw`).

**What the reduction costs.** Hash calls are counted (`ForgerCalls`), and running time is not. The simulator computes `crew`, `rules`, `dev`,
`off` and `passes`, and it draws exactly from uniform values, `inside`, discrete Gaussians, `toss`, `total` and `tilted`. The reductions of `Ends` also draw the open values. Teams, entries,
twists and proofs come from the adversary, who has seen the public key. So the claims have content only for a design in which these
functions and draws are cheap, as its types and definitions must show. `Statement/Near` admits a sampler that is only near `tilted`. Glaze's sampler for heavy draws, which
occur in at most a quarter of the runs at full counts, is in `Game/Statement/Heavy`, the step to samplers is in `Statement/Redraw`, and the programs in fixed point are in `Game/Statement/Fixed`. The factor `k` is paid for each signer of each attempt.
At `2⁷²` attempts and `L = 57000` rounds the forger may make `q + 2^93.8` calls, and `q + 2⁹⁴` at the `L = 2¹⁶ - 2` of `Centred/Statement/Dealt`. It computes `rules` once a round, and for the rules of the specifications this is a search over
4,096 offsets of 2,048 places: `2¹¹¹` steps at the cap, and about `2⁹⁹` at the mean of some 13 rounds (estimated). As written, each round also forms the offsets anew. This work is not
computed here, and the count at ML-DSA-65 has it at up to `2^123.2` steps at the cap with zero terms skipped, and else `2^126.8`.

**Failed proofs.** The game releases whether or not a signer could prove its score. A design applies `FailsAtPick` once for each signer,
with a simulator that steers on that signer's view.

**Witnesses.** `Witness/Toy` meets the premises and shows that the test is needed, `Witness/Wins` wins the game under the key zero, and `Witness/Controls` bounds
the factor of the loop and gives a design with a slow simulator. -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal

/-- A key or a centre with real coefficients. -/
abbrev RealPair := Common.Vec 7 ℝ × Common.Vec 8 ℝ
def real (s : Pair) : RealPair := (fun i => s.1 i, fun i => s.2 i)
/-- `c x`, on both parts. -/
def shifted {S : Type} [CommRing S] (c : Chal) (x : Common.Vec 7 S × Common.Vec 8 S) : Common.Vec 7 S × Common.Vec 8 S :=
  (scale c x.1, scale c x.2)
/-- The image has no coefficient `q - 1`. -/
def Inside (w : Common.Vec 8 Fq) : Prop := ∀ i, w i ≠ -1
/-- A uniform image with no coefficient `q - 1`. -/
def inside : PMF (Common.Vec 8 Fq) := given (Common.unif _) Inside
/-- Independent discrete Gaussian coefficients around `u`, with the deviations `σ` on the two parts, but `σ₀` on the first polynomial of the second part. -/
def around (σ : ℝ × ℝ) (σ₀ : ℝ) (u : RealPair) : PMF Pair :=
  indep₂ (fun i => gauss σ.1 (u.1 i)) fun i => gauss (if i.val < 256 then σ₀ else σ.2) (u.2 i)

/-- What a design fixes. A *team* names the honest signers of an attempt, its *crew*. The key is `s` with the public vector
`t = A s₁ + s₂`. `Known` holds the dealer's data beside `s`, and `Open` the part of it that the proof hands to the adversary. -/
structure Test where
  (Known Open Team Member Twist Latent Entries Toss Proof : Type)
  seen : Known → Open
  crew : Team → Finset Member
  /-- The rules of steering. -/
  rules : Team → Rules
  /-- The deviations of one signer's nonce on the two parts, and on the first polynomial of the second part. -/
  (dev : Team → ℝ × ℝ) (dev₀ : Team → ℝ)
  /-- The part of its share on which a signer runs its test. -/
  rest : Known → Pair → Team → Member → RealPair
  /-- The rests of a crew sum to the key plus this known vector. -/
  off : Open → Team → RealPair
  /-- The hidden state and the nonce of a signer. The twist is a public value that the adversary names. -/
  draw : Known → Key → Team → Member → Twist → PMF (Latent × Pair)
  /-- The score at a challenge, and a bit that nobody sees: the signer cannot prove this score. -/
  score : Known → Key → Team → Member → Latent → Chal → PMF (ℤ × Bool)
  /-- The secret coin, and a bit that nobody sees: the coin is not in its last case. -/
  coin : Team → PMF (ℤ × Bool)
  /-- The public toss, drawn once the cheaters have fixed their entries. -/
  toss : Team → PMF Toss
  /-- The public test: the cheaters prove a total that takes `v` into the window. -/
  passes : Team → Entries → Toss → Chal → ℤ → Proof → Prop
  /-- A distribution of `v` with the coin's bit that reads no key and no challenge. -/
  total : Team → PMF (ℤ × Bool)
  /-- The simulator's joint draw of toss and `v`, once it has drawn the challenge. -/
  tilted : Team → Entries → Chal → PMF (Toss × ℤ)
  /-- The ideal mass of `v`, which the premises alone read. -/
  top : Team → ℤ → ℝ≥0∞
  /-- The values of `v` at which the tilted draw covers the ideal mass, which the premises alone read. -/
  safe : Team → Entries → Toss → Chal → ℤ → Prop
  /-- One signer of the crew, and the twist that the toss gives it. `FailsAtPick` alone reads them. -/
  (watched : Team → Member) (twist : Team → Toss → Twist)

namespace Test
variable (T : Test)

/-! ## The game -/
/-- The calls on one attempt. `last` opens a nonce like `draw`, and steers the attempt on a formatted message and on the sum of this
nonce's cells with `shift`. -/
inductive Act
  | start (A : T.Team) | toss (e : T.Entries) | draw (i : T.Member) (tw : T.Twist)
  | last (i : T.Member) (tw : T.Twist) (msg : Bytes) (shift : Pad 11) | score (i : T.Member) (c : Chal) | release (π : T.Proof)
variable {T} in
/-- A refused call gets `none`. So does a score, unless it is the last one of the crew. -/
abbrev Act.Reply : T.Act → Type
  | start _ => Unit | toss _ => Option T.Toss | draw .. | last .. => Option (Common.Vec 8 Fq) | score .. => Option ℤ
  | release _ => Option Pair
variable {T} in
def Act.refuse : (x : T.Act) → x.Reply | start _ => () | toss _ | draw .. | last .. | score .. | release _ => none

/-- What both the game and the simulator know of an attempt. -/
structure Seen where
  team : T.Team
  tossed : Option (T.Entries × T.Toss) := none
  images : T.Member → Option (Common.Vec 8 Fq) := fun _ => none
  /-- The pick, or `none` for a void attempt, and whether all others of the crew had opened before. -/
  closed : Option (Option Chal × Prop) := none
  scored : T.Member → Option Chal := fun _ => none
  shown : Option ℤ := none
  released : Prop := False
variable {T} in
/-- The rules on calls. A release asks that the whole crew scored at the pick of an attempt that its last member closed. -/
def Seen.Allows (z : T.Seen) : T.Act → Prop
  | .start _ => False
  | .toss _ => z.tossed = none ∧ z.closed = none
  | .draw i _ => i ∈ T.crew z.team ∧ z.images i = none
  | .last i .. => i ∈ T.crew z.team ∧ z.images i = none ∧ z.tossed ≠ none ∧ z.closed = none
  | .score i c => z.images i ≠ none ∧ z.scored i = none ∧ Fit c
  | .release π => ¬ z.released ∧ ∃ e ω c v, z.tossed = some (e, ω) ∧ z.closed = some (some c, True) ∧
      (∀ i ∈ T.crew z.team, z.scored i = some c) ∧ z.shown = some v ∧ T.passes z.team e ω c v π
variable {T} in
/-- All of the crew but `i` meet `P`. -/
def Seen.Others (z : T.Seen) (i : T.Member) (P : T.Member → Prop) : Prop := ∀ j ∈ T.crew z.team, j ≠ i → P j

/-- An attempt in the game, with the secrets of its crew. -/
structure Slot extends T.Seen where
  drawn : T.Member → Option (T.Twist × T.Latent × Pair) := fun _ => none
  scores : T.Member → Option (ℤ × Bool) := fun _ => none
  /-- The coin's bit. -/
  plain : Bool := false
/-- Notes the nonce of `i`. -/
def Slot.opened {T : Test} (A : Mat) (z : T.Slot) (i : T.Member) (tw : T.Twist) (d : T.Latent × Pair) : T.Slot :=
  { z with images := update z.images i (some (image A d.2)), drawn := update z.drawn i (some (tw, d)) }

/-- One allowed call on a started attempt, in the game. -/
def act (κ : T.Known) (k : Key) : (x : T.Act) → T.Slot → Prog (Ask (T.Latent × Pair)) Ask.Ans (x.Reply × T.Slot)
  | .start _, z => pure ((), z)
  | .toss e, z => do let ω ← sample (T.toss z.team); pure (some ω, { z with tossed := some (e, ω) })
  | .draw i tw, z => do let d ← sample (T.draw κ k z.team i tw); pure (some (image k.1.2 d.2), z.opened k.1.2 i tw d)
  | .last i tw msg shift, z => do
    let sum (d : T.Latent × Pair) := cellsAt (T.rules z.team).ten (image k.1.2 d.2) + shift
    match ← call (R := Ask.Ans) (Ask.attempt msg ((T.draw κ k z.team i tw).map fun d => (List.ofFn ((T.rules z.team).high k.pub (sum d)), d))) with
    | none => pure (none, z)
    | some (o, d) => do
      let c ← challenges (fun ct => call (R := Ask.Ans) (Ask.ball ct)) fun j => (o[j.val]?.map (·.2)).getD 0
      pure (some (image k.1.2 d.2), { z.opened k.1.2 i tw d with
        closed := some (((T.rules z.team).pick k.pub (sum d) c).map c, z.Others i (z.images · ≠ none)) })
  | .score i c, z => match z.drawn i with
    | none => pure (none, z)
    | some d => do
      let n ← sample (T.score κ k z.team i d.2.1 c)
      let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some n) }
      if z.Others i (z.scored · ≠ none) then do
        let E ← sample (T.coin z.team); let v := E.1 + ∑ j ∈ T.crew z.team, (z'.scores j).elim 0 (·.1)
        pure (some v, { z' with shown := some v, plain := E.2 })
      else pure (none, z')
  | .release _, z => pure (some (∑ j ∈ T.crew z.team, (z.drawn j).elim 0 (·.2.2) +
      shifted ((z.closed.bind (·.1)).getD 0) k.2), { z with released := True })

/-! ## The simulator -/
/-- What the simulator fixes at the toss: the pick with its commitment hash, the 64 answers for a void attempt, and `v`. -/
structure Ahead where (pick : Option (Dig × Chal)) (values : Fin 64 → Out) (v : ℤ)
/-- An attempt in the simulator, with the summed response that it would release. -/
structure Plan extends T.Seen where (ahead : Option Ahead := none) (sum : Pair := 0)
/-- A program that calls the hash at commitment hashes. -/
abbrev OnBall := Prog Dig fun _ => Out
/-- The pick for a uniform opened sum and 64 uniform answers. -/
def picking (A : T.Team) (k : Public) : OnBall (Option (Dig × Chal) × (Fin 64 → Out)) := do
  let x ← sample (Common.unif (Pad 11)); let y ← sample (Common.unif (Fin 64 → Out)); let c ← challenges call y
  pure (((T.rules A).pick k x c).map fun j => (seedOf (y j), c j), y)
/-- One round of the pick loop. It puts the commitment hash at a uniform choice, draws the summed response, solves for the last
image, and keeps the round if steering picks this choice. -/
def round (κ : T.Open) (k : Public) (z : T.Seen) (shift : Pad 11) (p : Dig × Chal) :
    OnBall (Option (Common.Vec 8 Fq × (Fin 64 → Out) × Pair)) := do
  let h : ℝ := √(#(T.crew z.team))
  let j ← sample (Common.unif (Fin 64)); let s ← sample (around (h * (T.dev z.team).1, h * (T.dev z.team).2) (h * T.dev₀ z.team) (-shifted p.2 (T.off κ z.team)))
  let w := image k.1.2 s - scale p.2 k.2 - ∑ l ∈ T.crew z.team, (z.images l).getD 0
  let y ← sample (Common.unif (Fin 64 → Out))
  let y := update y j fun i => if h : i.val < 64 then p.1 ⟨i, h⟩ else y j i
  let c ← challenges call y
  pure (if Inside w ∧ (T.rules z.team).pick k (cellsAt (T.rules z.team).ten w + shift) c = some j then some (w, y, s) else none)
/-- One allowed call on a started attempt, in the simulator, with at most `L` rounds of the loop. It reads `t` and no secret. -/
def fake (κ : T.Open) (L : ℕ) (k : Public) : (x : T.Act) → T.Plan → OnBall ((x.Reply × Writes) × T.Plan)
  | .start _, z => pure (((), []), z)
  | .toss e, z => if z.shown ≠ none then do
        let ω ← sample (T.toss z.team); pure ((some ω, []), { z with tossed := some (e, ω) })
      else do
        let (p, y) ← T.picking z.team k
        let (ω, v) ← sample (p.elim (do pure (← T.toss z.team, (← T.total z.team).1)) fun p => T.tilted z.team e p.2)
        pure ((some ω, []), { z with tossed := some (e, ω), ahead := some ⟨p, y, v⟩ })
  | .draw i _, z => do let w ← sample inside; pure ((some w, []), { z with images := update z.images i (some w) })
  | .last i _ msg shift, z => do
    let p := z.ahead.bind (·.pick); let y := z.ahead.elim 0 (·.values)
    let kept ← p.elim (pure none) fun p => firstSome (T.round κ k z.toSeen shift p) L
    let (w, y, s) ← kept.elim ((·, y, 0) <$> sample inside) pure
    pure ((some w, [(msg, List.ofFn fun j => ((T.rules z.team).high k (cellsAt (T.rules z.team).ten w + shift) j, y j))]),
      { z with images := update z.images i (some w), closed := some (p.map (·.2), z.Others i (z.images · ≠ none)), sum := s })
  | .score i c, z =>
    let z' := { z with scored := update z.scored i (some c) }
    if z.Others i (z.scored · ≠ none) then do
      let v ← z.ahead.elim ((·.1) <$> sample (T.total z.team)) fun a => pure a.v
      pure ((some v, []), { z' with shown := some v })
    else pure ((none, []), z')
  | .release _, z => pure ((some z.sum, []), { z with released := True })

/-! ## Many attempts under one key -/
/-- At most `a` attempts, named by the numbers below `a`, at most `s` releases, and `L` rounds of the simulator's loop. -/
structure Counts where (a s L : ℕ)
/-- The adversary asks for the public key, or makes a call on an attempt. -/
abbrev Call := Unit ⊕ ℕ × T.Act
abbrev Reply : T.Call → Type := Two (fun _ => Public) fun x => x.2.Reply
variable {T} in
def Act.isRelease : T.Act → Bool | .release _ => true | _ => false
/-- Runs a call on the attempt that it names, if the counts and rules allow it. The state also counts the releases. -/
def route {σ Q : Type} {R : Q → Type} {F : Type → Type} (N : Counts) (seen : σ → T.Seen) (new : T.Team → σ)
    (no : (x : T.Act) → F x.Reply) (run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)) (a : ℕ) (x : T.Act)
    (s : (ℕ → Option σ) × ℕ) : Prog Q R (F x.Reply × (ℕ → Option σ) × ℕ) :=
  match s.1 a, x with
  | none, .start A => pure (no _, if a < N.a then update s.1 a (some (new A)) else s.1, s.2)
  | none, _ => pure (no _, s)
  | some z, x => if (seen z).Allows x ∧ (x.isRelease → s.2 < N.s) then
      (fun r => (r.1, update s.1 a (some r.2), s.2 + x.isRelease.toNat)) <$> run x z
    else pure (no _, s)
/-- The simulator of all attempts. -/
def simulator (κ : T.Open) (N : Counts) (k : Public) :
    (x : T.Call) → (ℕ → Option T.Plan) × ℕ → OnBall ((T.Reply x × Writes) × (ℕ → Option T.Plan) × ℕ)
  | .inl _, s => pure ((k, []), s)
  | .inr x, s => T.route (F := (· × Writes)) N (·.toSeen) (fun A => { team := A }) (fun x => (x.refuse, [])) (T.fake κ N.L k) x.1 x.2 s
/-- The game for the dealer's data `κ` and a key drawn from `key`, beside the simulator for the open values `o`. -/
abbrev signer (κ : T.Known) (o : T.Open) (N : Counts) (key : PMF Key) : Signer where
  Call := T.Call
  Reply := T.Reply
  State := (ℕ → Option T.Slot) × ℕ
  Side := T.Latent × Pair
  Sim := (ℕ → Option T.Plan) × ℕ
  key := key
  start := (fun _ => none, 0)
  step k x s := match x with
    | .inl _ => pure (k.pub, s)
    | .inr x => T.route (F := id) N (·.toSeen) (fun A => { team := A }) Act.refuse (T.act κ k) x.1 x.2 s
  valid _ := True
  simStart := (fun _ => none, 0)
  sim := T.simulator o N
/-- The adversary gets the open values, and calls the hash and the game. -/
abbrev Player (α : Type) := T.Open → Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) α
/-- The run of the game, with a key from `deal`. It gives the result, the key, the last state and the messages of all calls `last`. -/
def play {α : Type} (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player α) :
    P (α × Key × ((ℕ → Option T.Slot) × ℕ) × List Bytes) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal
  let r ← (A (T.seen d.1)).serve (hostAll (T.signer d.1 (T.seen d.1) N (pure (a, d.2))) ⟨N.a, 64, 0⟩ (a, d.2)) ((fun _ => none, 0), [])
  pure (r.1, (a, d.2), r.2)
/-- The chance of a valid signature on a message on which no attempt was steered. -/
def forgery (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) : ℝ := Pr do
  let ((msg, s), k, _, l) ← T.play N deal A
  pure ((← accepts call 75 k.pub.pk msg s) ∧ msg ∉ l)
/-- The chance that some attempt ends in a state that meets `E`. -/
def reaches {α : Type} (N : Counts) (deal : PMF (T.Known × Pair)) (E : T.Slot → Prop) (A : T.Player α) : ℝ := Pr do
  let r ← T.play N deal A
  pure (∃ a z, r.2.2.1.1 a = some z ∧ E z)
/-- The simulator alone, as a signer whose own steps refuse. -/
abbrev bare (o : T.Open) (N : Counts) : Signer where
  Call := T.Call
  Reply := T.Reply
  State := Unit
  Side := Unit
  Sim := (ℕ → Option T.Plan) × ℕ
  key := pure 0
  start := ()
  step k x s := match x with | .inl _ => pure (k.pub, s) | .inr x => pure (x.2.refuse, s)
  valid _ := True
  simStart := (fun _ => none, 0)
  sim := T.simulator o N
/-- The key-only forger. It runs the adversary once beside the simulator, and reads the open values alone. -/
def forger (N : Counts) (A : T.Player (Bytes × Sig)) (o : T.Open) (k : Public) : P (Bytes × Sig) := toNma (T.bare o N) (A o) k

/-! ## The premises -/
variable (κ : T.Known)
/-- The nonces of a crew, `v` and the coin's bit, for given twists and challenges. -/
def joint (k : Key) (A : T.Team) (tw : T.crew A → T.Twist) (c : T.crew A → Chal) : PMF ((T.crew A → Pair) × ℤ × Bool) := do
  let d ← indep fun i : T.crew A => do let d ← T.draw κ k A i (tw i); pure (d.2, (← T.score κ k A i d.1 (c i)).1)
  let E ← T.coin A
  pure (fun i => (d i).1, E.1 + ∑ i, (d i).2, E.2)
/-- `𝒬`: nonces on the cosets of the images `w`, with the weights `φ_Σ(y + c x)`. -/
def onCosets (k : Key) (A : T.Team) (c : Chal) (w : T.crew A → Common.Vec 8 Fq) : PMF (T.crew A → Pair) :=
  indep fun i => given (around (T.dev A) (T.dev₀ A) (-shifted c (T.rest κ k.2 A i))) (image k.1.2 · = w i)
/-- The mass of the event that a signer shows the image `w` and cannot prove its score at `c`. -/
def failing (k : Key) (A : T.Team) (i : T.Member) (tw : T.Twist) (c : Chal) (w : Common.Vec 8 Fq) : ℝ≥0∞ :=
  (do let d ← T.draw κ k A i tw; pure (image k.1.2 d.2, (← T.score κ k A i d.1 c).2) : PMF _) (w, true)
end Test

/-- The figures of the premises: the largest crew `h`, a factor `k` for each signer, the factor `Z` of the tilted draw, the moment `M`
of order `α` of a release, the chance `tail` of a pass outside the safe values or in the coin's last case, and the error `η` of smoothing. -/
structure Figures where (h : ℕ) (k Z α M tail η : ℝ)

/-- The premises on one attempt, for each key that is `good` with its known values. -/
structure Test.Meets (T : Test) (good : T.Known → Key → Prop) (n : Figures) : Prop where
  ranges : 1 ≤ n.k ∧ 1 ≤ n.Z ∧ 1 < n.α ∧ 1 ≤ n.M ∧ 0 ≤ n.tail ∧ 0 ≤ n.η ∧ n.η ≤ 1 / 10 ^ 4 ∧ (∀ A, 2 ≤ (T.dev A).1) ∧ (∀ A, 2 ≤ (T.dev A).2) ∧
    ∀ A, (T.dev A).2 ≤ T.dev₀ A
  crews : ∀ A, (T.crew A).Nonempty ∧ #(T.crew A) ≤ n.h
  sums : ∀ κ k, good κ k → ∀ A, ∑ i ∈ T.crew A, T.rest κ k.2 A i = real k.2 + T.off (T.seen κ) A
  even : ∀ κ k, good κ k → ∀ A, Smoothing.Even n.η ((T.dev A).1 / √2) ((T.dev A).2 / √2) k.1.2
  /-- An image is nearly uniform. -/
  flat : ∀ κ k, good κ k → ∀ A, ∀ i ∈ T.crew A, ∀ tw, RatioLe (.ofReal n.k) ((T.draw κ k A i tw).map (image k.1.2 ·.2)) inside
  /-- Images and `v` read no key, also under unequal challenges (Glaze's lemma 5 (b)). -/
  shown : ∀ κ k, good κ k → ∀ A tw c, (∀ i, Fit (c i)) → ∀ w v,
    (T.joint κ k A tw c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) (w, v) ≤
      .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.total A v
  /-- A pass is a rejection step, up to a weight `Ξ` with a small moment (lemma 5 (c)). -/
  release : ∀ κ k, good κ k → ∀ A tw c, Fit c → ∃ Ξ : (T.crew A → Pair) → ℤ → ℝ≥0∞,
    (∀ w v, mean (T.onCosets κ k A c w) (Ξ · v ^ n.α) ≤ .ofReal n.M) ∧ ∀ y v, let w i := image k.1.2 (y i)
      T.joint κ k A tw (fun _ => c) (y, v, true) ≤
        .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.top A v * T.onCosets κ k A c w y * Ξ y v
  /-- For entries and a challenge that are fixed before the toss, the test rarely passes outside the safe case (lemma 8 (d)). -/
  tail : ∀ A e c, Fit c → mean (T.toss A) (fun ω => mean (T.total A) fun v =>
    ind ((∃ π, T.passes A e ω c v.1 π) ∧ ¬ (v.2 ∧ T.safe A e ω c v.1))) ≤ .ofReal n.tail
  /-- The tilted draw covers the true masses everywhere, and the ideal ones at safe values (lemmas 5 (a) and 9 (b)). -/
  tilt : ∀ A e c, Fit c → ∀ ω v, T.toss A ω * (T.total A).map (·.1) v ≤ .ofReal n.Z * T.tilted A e c (ω, v) ∧
    (T.safe A e ω c v → T.toss A ω * T.top A v ≤ .ofReal n.Z * T.tilted A e c (ω, v))

/-! ## The claims -/
section Claims
variable {K : Type}
/-- The chance that matrix and deal are not good. -/
def spoilt (deal : PMF (K × Pair)) (good : K → Key → Prop) : ℝ :=
  (mean (Common.unif (Rho × Mat)) fun a => mean deal fun d => ind ¬ good d.1 (a, d.2)).toReal
/-- Key-only forgery, for a forger that also gets the known values. -/
def keyOnly (deal : PMF (K × Pair)) (B : K → Public → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal; let t := image a.2 d.2
  let (msg, s) ← B d.1 (a, t)
  accepts call 75 (.of a t) msg s
/-- The price of fresh challenge inputs, for `q` calls of the hash and `m` calls of the game. -/
def freshTerm (n : Figures) (N : Test.Counts) (q m : ℕ) : ℝ := (q + 2 ^ 13 * (N.L + 2) * (m + 2)) * N.a * n.k / 2 ^ 7000
/-- The price of the pick loop for one attempt: smoothing, and the cap on its rounds. The cap is a factor here. For `2⁷²` attempts it costs
under 0.01 bit from `L = 57000` on, one bit near `L = 51500` (both computed by code/calc/variants/glaze_87_lean_figures.py), and at least `2²⁵` bits at `L = 2¹⁵` (`Witness.Rounds`). -/
def loopFactor (n : Figures) (L : ℕ) : ℝ := smoothFactor n.η ^ (n.h + 2) / (1 - Real.exp (-L / 1025))
/-- The adversary makes at most `q` calls of the hash and `m` calls of the game. -/
def Test.Player.Calls {T : Test} {α : Type} (A : T.Player α) (q m : ℕ) : Prop :=
  ∀ κ, Law.Calls Sum.isLeft (A κ) q ∧ Law.Calls Sum.isRight (A κ) m

/-- **Forgery reduces to key-only forgery.** The dealer deals until the key passes a check, which one deal does with chance `1/R`.
The key-only term is for one deal with no check. -/
def Forges : Prop := ∀ (T : Test) (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair))
  (pass : T.Known × Pair → Prop) (R : ℝ) (A : T.Player (Bytes × Sig)) (q m : ℕ), T.Meets good n → 0 < N.L →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → A.Calls q m →
  T.forgery N (given deal pass) A ≤ spoilt (given deal pass) good + freshTerm n N q m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
      (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)

/-- The forger calls the hash for the adversary, twice for each steered attempt, and at most `64 (L + 1)` times for each toss and loop. -/
def ForgerCalls : Prop := ∀ (T : Test) (N : Test.Counts) (A : T.Player (Bytes × Sig)) (q m : ℕ), A.Calls q m →
  ∀ κ k, Law.Calls (fun _ => true) (T.forger N A κ k) (q + (64 * (N.L + 1) + 2) * N.a)

/-- Tells the image of the key from a uniform vector, given the known values. -/
def decides (deal : PMF (K × Pair)) (D : K → World.rom.Distinguisher (Common.Vec 8 Fq)) : ℝ :=
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal; D d.1 a (image a.2 d.2)) -
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal; D d.1 a (← sample (Common.unif _)))
/-- Runs the forger on the challenge vector as a key, and accepts if it forges. -/
def accepting (B : K → Public → P (Bytes × Sig)) (κ : K) : World.rom.Distinguisher (Common.Vec 8 Fq) := fun a t => do
  let (msg, s) ← B κ (a, t); accepts call 75 (.of a t) msg s
/-- Draws the known values, runs the forger on the target as a key, and reads `μ`, `w₁` and `z` off its forgery. -/
def solving (known : PMF K) (B : K → Public → P (Bytes × Sig)) (a : Rho × Mat) (t : Common.Vec 8 Fq) : P World.Target := do
  let (msg, s) ← B (← sample known) (a, t); let (mu, w1, _) ← recompute call (.of a t) msg s
  pure (mu, w1, s.z)
/-- **The end.** Key-only forgery is at most the decision problem plus SelfTargetMSIS at the bounds of ML-DSA-87, in the form with two calls of the hash.
If the key is a draw from `χ` plus a known vector `u`, the decision problem is MLWE at `χ`, for any `χ`. In other cases it is no named problem, and a design needs
an end of its own. Glaze's rows with `T = N` take a Gaussian `χ` that is narrower than the standard's, and its rows with `T < N` end at grid MLWE. -/
def Ends : Prop := ∀ (K : Type) (B : K → Public → P (Bytes × Sig)),
  (∀ deal, keyOnly deal B ≤ decides deal (accepting B) + World.rom.stmsis87 (solving (deal.map (·.1)) B)) ∧
  ∀ (known : PMF K) (χ : PMF Pair) (u : K → Pair) D, decides (do let κ ← known; pure (κ, (← χ) + u κ)) D =
    World.rom.mlwe χ fun a t => do let κ ← sample known; D κ a (t + image a.2 (u κ))

/-- The watched signer opened its nonce under the twist of the toss, scored at the pick, and cannot prove its score. -/
def Test.Slot.FailedAtPick {T : Test} (z : T.Slot) : Prop := ∃ e ω c b d n, z.tossed = some (e, ω) ∧ z.closed = some (some c, b) ∧
  z.drawn (T.watched z.team) = some (T.twist z.team ω, d) ∧ z.scored (T.watched z.team) = some c ∧
  z.scores (T.watched z.team) = some (n, true)
/-- **Failure at the pick.** Under the premises, let a failure have, image by image, at most `k` times the uniform mass times a weight of twist and challenge
whose mean over the toss is at most `ε`, for each admissible challenge that is fixed
before it. Then the fresh pick keeps this bound in the game: the chance is at most `k² ε` for each attempt, beside the terms for bad keys and fresh inputs. -/
def FailsAtPick : Prop := ∀ (T : Test) (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair))
  (α : Type) (A : T.Player α) (q m : ℕ) (ε : ℝ), T.Meets good n → A.Calls q m → 0 ≤ ε →
  (∀ κ k, good κ k → ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
    mean (T.toss A) (fun ω => φ (T.twist A ω) c) ≤ .ofReal ε) →
  T.reaches N deal (·.FailedAtPick) A ≤ spoilt deal good + freshTerm n N q m + N.a * n.k ^ 2 * ε
end Claims

end JointTest
