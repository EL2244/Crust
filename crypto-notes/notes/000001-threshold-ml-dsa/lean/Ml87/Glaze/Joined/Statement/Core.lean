import Ml87.Glaze.Joined.Statement.Steer
-- A copy of `Glaze.Joined.Statement.Core` at the constants of ML-DSA-87.
/-! # The joined form: the game on blocks

The core of the proof, as `Centred/JointTest/Statement/Core` states it for single attempts, with these changes (lemmas A8 (e), A9 and A12 of proofs/glaze-joined.md).

* A *block* has several attempts and one toss, which is drawn when the block starts, on the entries of the cheaters for all its attempts. The simulator draws the toss and all opened sums of a block together.
* A block releases one attempt at most.
* Steering has 1,024 points, and a round of the pick loop ends it with a chance of about `1/(256 · 1024)` or more under a good matrix (`loopFactor` reads `1/(2¹⁸ + 2⁸)`). No share of admissible challenges is read.
* The bound on a release holds off a rare set of nonces (the event `ℬ` of proofs/glaze-shaped.md).

As there, each member may be scored on any admissible challenge once its image is open, and a release asks that all scored at the pick. The model and the limits of that file hold: random oracle,
uniform matrix, classical adversary, static corruption, exact draws, calls counted and time not. -/
noncomputable section
namespace Glaze.Game.Joined
open Common Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

/-- What a design fixes. A *team* names the honest signers of a block, its *crew*. The key is `s` with the public vector `t = A s₁ + s₂`. `Known` holds the dealer's data beside `s`, and `Open` the part
of it that the proof hands to the adversary. -/
structure Test where
  (Known Open Team Member Twist Latent Entries Toss Proof : Type)
  seen : Known → Open
  crew : Team → Finset Member
  /-- The attempts of a block. -/
  size : Team → ℕ
  rules : Team → Rules
  /-- The deviations of one signer's nonce on the two parts, and on the first polynomial of the second part. -/
  (dev : Team → ℝ × ℝ) (dev₀ : Team → ℝ)
  /-- The part of its share on which a signer runs its test. The rests of a crew sum to the key plus the known vector `off`. -/
  rest : Known → Pair → Team → Member → RealPair
  off : Open → Team → RealPair
  /-- The hidden state and the nonce of a signer in one attempt. The twist is a public value that the adversary names. -/
  draw : Known → Key → Team → Member → Twist → PMF (Latent × Pair)
  /-- The score at a challenge, and a bit that nobody sees: the signer cannot prove this score. -/
  score : Known → Key → Team → Member → Latent → Chal → PMF (ℤ × Bool)
  /-- The secret coin of an attempt, and a bit that nobody sees: the coin is not in its last case. -/
  coin : Team → PMF (ℤ × Bool)
  /-- The public toss of a block. -/
  toss : Team → PMF Toss
  /-- The public test on an attempt: the cheaters prove a total that takes `v` into the window. -/
  passes : Team → Entries → Toss → ℕ → Chal → ℤ → Proof → Prop
  /-- A distribution of `v` with the coin's bit that reads no key and no challenge. -/
  total : Team → PMF (ℤ × Bool)
  /-- The simulator's joint draw of the toss and of `v` for each attempt, once it has drawn the picks. -/
  tilted : (A : Team) → Entries → (Fin (size A) → Option Chal) → PMF (Toss × (Fin (size A) → ℤ))
  /-- The ideal mass of `v`, and the values of `v` at which the tilted draw covers it. The premises alone read them. -/
  top : Team → ℤ → ℝ≥0∞
  safe : Team → Entries → Toss → ℕ → Chal → ℤ → Prop
  /-- One signer of the crew, and the twist that the toss gives it for each attempt. `FailsAtPick` alone reads them. -/
  (watched : Team → Member) (twist : Team → Toss → ℕ → Twist)

namespace Test
variable (T : Test)

/-! ## The game -/
/-- The calls on a started block, each on one attempt. `last` opens a nonce like `draw`, and steers the attempt on a formatted message and on the sum of this nonce's cells with `shift`. -/
inductive Act
  | draw (i : T.Member) (tw : T.Twist) | last (i : T.Member) (tw : T.Twist) (msg : Bytes) (shift : Pad 11) | score (i : T.Member) (c : Chal) | release (π : T.Proof)
variable {T} in
/-- A refused call gets `none`. So does a score, unless it is the last one of the crew. -/
abbrev Act.Ans : T.Act → Type | draw .. | last .. => Common.Vec 8 Fq | score .. => ℤ | release _ => Pair
variable {T} in
def Act.isRelease : T.Act → Bool | .release _ => true | _ => false

/-- What both the game and the simulator know of an attempt. -/
structure Shot where
  images : T.Member → Option (Common.Vec 8 Fq) := fun _ => none
  /-- The pick, or `none` for a void attempt, and whether all others of the crew had opened before. -/
  closed : Option (Option Chal × Prop) := none
  scored : T.Member → Option Chal := fun _ => none
  shown : Option ℤ := none
/-- What they know of a block as a whole. -/
structure Head where (team : T.Team) (entries : T.Entries) (tossed : T.Toss) (released : Prop := False)
variable {T} in
/-- The rules on calls, for attempt `n`. A release asks that the block has released nothing, and that the whole crew scored at the pick of an attempt that its last member closed. -/
def Head.Allows (p : T.Head) (n : ℕ) (z : T.Shot) : T.Act → Prop
  | .draw i _ => i ∈ T.crew p.team ∧ z.images i = none
  | .last i .. => i ∈ T.crew p.team ∧ z.images i = none ∧ z.closed = none
  | .score i c => z.images i ≠ none ∧ z.scored i = none ∧ Fit c
  | .release π => ¬ p.released ∧ ∃ c v, z.closed = some (some c, True) ∧ (∀ i ∈ T.crew p.team, z.scored i = some c) ∧ z.shown = some v ∧
      T.passes p.team p.entries p.tossed n c v π
/-- All of the crew but `i` meet `P`. -/
def Others (A : T.Team) (i : T.Member) (P : T.Member → Prop) : Prop := ∀ j ∈ T.crew A, j ≠ i → P j

/-- An attempt in the game, with the secrets of its crew and the coin's bit. -/
structure Slot extends T.Shot where
  drawn : T.Member → Option (T.Twist × T.Latent × Pair) := fun _ => none
  scores : T.Member → Option (ℤ × Bool) := fun _ => none
  plain : Bool := false
/-- Notes the nonce of `i`. -/
def Slot.opened {T : Test} (A : Mat) (z : T.Slot) (i : T.Member) (tw : T.Twist) (d : T.Latent × Pair) : T.Slot :=
  { z with images := update z.images i (some (image A d.2)), drawn := update z.drawn i (some (tw, d)) }
/-- One allowed call on an attempt, in the game. -/
def act (κ : T.Known) (k : Key) (A : T.Team) : (x : T.Act) → T.Slot → Prog (KeyOnly.Ask (T.Latent × Pair)) KeyOnly.Ask.Ans (Option x.Ans × T.Slot)
  | .draw i tw, z => do let d ← sample (T.draw κ k A i tw); pure (some (image k.1.2 d.2), z.opened k.1.2 i tw d)
  | .last i tw msg shift, z => do
    let sum (d : T.Latent × Pair) := cells (image k.1.2 d.2) + shift
    match ← call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.attempt msg ((T.draw κ k A i tw).map fun d => (List.ofFn ((T.rules A).high k.pub (sum d)), d))) with
    | none => pure (none, z)
    | some (o, d) => do
      let c ← challenges (fun ct => call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball ct)) fun j => (o[j.val]?.map (·.2)).getD 0
      pure (some (image k.1.2 d.2), { z.opened k.1.2 i tw d with closed := some (((T.rules A).pick k.pub (sum d) c).map c, T.Others A i (z.images · ≠ none)) })
  | .score i c, z => match z.drawn i with
    | none => pure (none, z)
    | some d => do
      let n ← sample (T.score κ k A i d.2.1 c)
      let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some n) }
      if T.Others A i (z.scored · ≠ none) then do
        let E ← sample (T.coin A); let v := E.1 + ∑ j ∈ T.crew A, (z'.scores j).elim 0 (·.1)
        pure (some v, { z' with shown := some v, plain := E.2 })
      else pure (none, z')
  | .release _, z => pure (some (∑ j ∈ T.crew A, (z.drawn j).elim 0 (·.2.2) + shifted ((z.closed.bind (·.1)).getD 0) k.2), z)

/-! ## The simulator -/
/-- An attempt in the simulator. At the toss it fixes the pick with its commitment hash, the 1,024 answers for a void attempt, and `v`. It keeps the summed response that it would release. -/
structure Plan extends T.Shot where (pick : Option (Dig × Chal) := none) (values : Fin 1024 → Out := 0) (v : ℤ := 0) (sum : Pair := 0)
/-- A program that calls the hash at commitment hashes. -/
abbrev OnBall := Prog Dig fun _ => Out
/-- The pick for a uniform opened sum and 1,024 uniform answers. -/
def picking (A : T.Team) (k : Public) : OnBall (Option (Dig × Chal) × (Fin 1024 → Out)) := do
  let x ← sample (Common.unif (Pad 11)); let y ← sample (Common.unif (Fin 1024 → Out)); let c ← challenges call y
  pure (((T.rules A).pick k x c).map fun j => (seedOf (y j), c j), y)
/-- The start of a block: the picks of all attempts, and then the tilted draw. -/
def planning (k : Public) (A : T.Team) (e : T.Entries) : OnBall (T.Toss × (ℕ → T.Plan)) := do
  let p ← each (T.size A) fun _ => T.picking A k
  let (ω, v) ← sample (T.tilted A e fun n => (p n).1.map (·.2))
  pure (ω, fun n => if h : n < T.size A then { pick := (p ⟨n, h⟩).1, values := (p ⟨n, h⟩).2, v := v ⟨n, h⟩ } else {})
/-- One round of the pick loop. It puts the commitment hash at a uniform choice, draws the summed response, solves for the last image, and keeps the round if steering picks this choice. -/
def round (κ : T.Open) (k : Public) (A : T.Team) (z : T.Shot) (shift : Pad 11) (p : Dig × Chal) : OnBall (Option (Common.Vec 8 Fq × (Fin 1024 → Out) × Pair)) := do
  let h : ℝ := √(#(T.crew A))
  let j ← sample (Common.unif (Fin 1024)); let s ← sample (around (h * (T.dev A).1, h * (T.dev A).2) (h * T.dev₀ A) (-shifted p.2 (T.off κ A)))
  let w := image k.1.2 s - scale p.2 k.2 - ∑ l ∈ T.crew A, (z.images l).getD 0
  let y ← sample (Common.unif (Fin 1024 → Out))
  let y := update y j fun i => if h : i.val < 64 then p.1 ⟨i, h⟩ else y j i
  let c ← challenges call y
  pure (if Inside w ∧ (T.rules A).pick k (cells w + shift) c = some j then some (w, y, s) else none)
/-- One allowed call on an attempt, in the simulator, with at most `L` rounds of the loop. It reads `t` and no secret. -/
def fake (κ : T.Open) (L : ℕ) (k : Public) (A : T.Team) : (x : T.Act) → T.Plan → OnBall ((Option x.Ans × Writes) × T.Plan)
  | .draw i _, z => do let w ← sample inside; pure ((some w, []), { z with images := update z.images i (some w) })
  | .last i _ msg shift, z => do
    let kept ← z.pick.elim (pure none) fun p => firstSome (T.round κ k A z.toShot shift p) L
    let (w, y, s) ← kept.elim ((·, z.values, 0) <$> sample inside) pure
    pure ((some w, [(msg, List.ofFn fun j => ((T.rules A).high k (cells w + shift) j, y j))]),
      { z with images := update z.images i (some w), closed := some (z.pick.map (·.2), T.Others A i (z.images · ≠ none)), sum := s })
  | .score i c, z =>
    let z' := { z with scored := update z.scored i (some c) }
    pure (if T.Others A i (z.scored · ≠ none) then ((some z.v, []), { z' with shown := some z.v }) else ((none, []), z'))
  | .release _, z => pure ((some z.sum, []), z)

/-! ## Many blocks under one key -/
/-- At most `a` attempts in all blocks, at most `s` releases, and `L` rounds of the simulator's loop. -/
structure Counts where (a s L : ℕ)
/-- The adversary asks for the public key, starts a block under a number on the entries of the cheaters, or makes a call on an attempt of a block. -/
inductive Call | key | start (b : ℕ) (A : T.Team) (e : T.Entries) | act (b n : ℕ) (x : T.Act)
variable {T} in
abbrev Call.Reply : T.Call → Type | key => Public | start .. => Option T.Toss | act _ _ x => Option x.Ans
/-- The blocks, the count of attempts in them, and the count of releases. -/
structure Desk (σ : Type) where (blocks : ℕ → Option (T.Head × (ℕ → σ)) := fun _ => none) (attempts releases : ℕ := 0)
/-- Runs a call if the counts and rules allow it. `F` adds what the simulator writes to a reply, and `bare` adds nothing. -/
def route {σ Q : Type} {R : Q → Type} {F : Type → Type} (N : Counts) (k : Public) (shot : σ → T.Shot) (bare : {α : Type} → α → F α)
    (start : T.Team → T.Entries → Prog Q R (T.Toss × (ℕ → σ))) (run : T.Team → (x : T.Act) → σ → Prog Q R (F (Option x.Ans) × σ)) :
    (x : T.Call) → T.Desk σ → Prog Q R (F x.Reply × T.Desk σ)
  | .key, s => pure (bare k, s)
  | .start b A e, s => if s.blocks b = none ∧ s.attempts + T.size A ≤ N.a then
      (fun r => (bare (some r.1), { s with blocks := update s.blocks b (some (⟨A, e, r.1, False⟩, r.2)), attempts := s.attempts + T.size A })) <$> start A e
    else pure (bare none, s)
  | .act b n x, s => match s.blocks b with
    | none => pure (bare none, s)
    | some (p, z) => if n < T.size p.team ∧ p.Allows n (shot (z n)) x ∧ (x.isRelease → s.releases < N.s) then
        (fun r => (r.1, { s with blocks := update s.blocks b (some ({ p with released := p.released ∨ x.isRelease }, update z n r.2)),
                                 releases := s.releases + x.isRelease.toNat })) <$> run p.team x (z n)
      else pure (bare none, s)
/-- The simulator of all blocks. -/
def simulator (κ : T.Open) (N : Counts) (k : Public) : (x : T.Call) → T.Desk T.Plan → OnBall ((x.Reply × Writes) × T.Desk T.Plan) :=
  T.route (F := (· × Writes)) N k (·.toShot) (fun r => (r, [])) (T.planning k) (T.fake κ N.L k)
/-- The game for the dealer's data `κ` and a key drawn from `key`, beside the simulator for the open values `o`. -/
abbrev signer (κ : T.Known) (o : T.Open) (N : Counts) (key : PMF Key) : Signer where
  Call := T.Call
  Reply := Call.Reply
  State := T.Desk T.Slot
  Side := T.Latent × Pair
  Sim := T.Desk T.Plan
  key := key
  start := {}
  step k := T.route (F := id) N k.pub (·.toShot) id (fun A _ => (·, fun _ => {}) <$> sample (T.toss A)) (T.act κ k)
  valid _ := True
  simStart := {}
  sim := T.simulator o N
/-- The adversary gets the open values, and calls the hash and the game. -/
abbrev Player (α : Type) := T.Open → Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) Call.Reply) α
/-- The run of the game, with a key from `deal`. It gives the result, the key, the last state and the messages of all calls `last`. -/
def play {α : Type} (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player α) : P (α × Key × T.Desk T.Slot × List Bytes) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal
  let r ← (A (T.seen d.1)).serve (hostAll (T.signer d.1 (T.seen d.1) N (pure (a, d.2))) ⟨N.a, 1024, 0⟩ (a, d.2)) ({}, [])
  pure (r.1, (a, d.2), r.2)
/-- The chance of a valid signature on a message on which no attempt was steered. -/
def forgery (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) : ℝ := Pr do
  let ((msg, s), k, _, l) ← T.play N deal A
  pure ((← accepts call 75 k.pub.pk msg s) ∧ msg ∉ l)
/-- The chance that some attempt `n` of some block ends in a state that meets `E`. -/
def reaches {α : Type} (N : Counts) (deal : PMF (T.Known × Pair)) (E : T.Head → ℕ → T.Slot → Prop) (A : T.Player α) : ℝ := Pr do
  let r ← T.play N deal A
  pure (∃ b p z n, r.2.2.1.blocks b = some (p, z) ∧ E p n (z n))
/-- The simulator alone, as a signer whose own steps refuse. -/
abbrev bare (o : T.Open) (N : Counts) : Signer where
  Call := T.Call
  Reply := Call.Reply
  State := Unit
  Side := Unit
  Sim := T.Desk T.Plan
  key := pure 0
  start := ()
  step k x s := match x with | .key => pure (k.pub, s) | .start .. => pure (none, s) | .act .. => pure (none, s)
  valid _ := True
  simStart := {}
  sim := T.simulator o N
/-- The key-only forger. It runs the adversary once beside the simulator, and reads the open values alone. -/
def forger (N : Counts) (A : T.Player (Bytes × Sig)) (o : T.Open) (k : Public) : P (Bytes × Sig) := toNma (T.bare o N) (A o) k

/-! ## The premises -/
variable (κ : T.Known)
/-- The nonces of a crew, `v` and the coin's bit in one attempt, for given twists and challenges. -/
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

/-- The figures of the premises: the largest crew `h`, a factor `k` for each signer, the factor `Z` of the tilted draw for each attempt, the moment `M` of order `α` of a release, the chances
`tail` of a pass outside the safe values or in the coin's last case and `rare` of the set of nonces that the moment leaves out, and the error `η` of smoothing. -/
structure Figures where (h : ℕ) (k Z α M tail rare η : ℝ)

/-- The premises on one block, for each key that is `good` with its known values. -/
structure Test.Meets (T : Test) (good : T.Known → Key → Prop) (n : Figures) : Prop where
  ranges : 1 ≤ n.k ∧ 1 ≤ n.Z ∧ 1 < n.α ∧ 1 ≤ n.M ∧ 0 ≤ n.tail ∧ 0 ≤ n.rare ∧ 0 ≤ n.η ∧ n.η ≤ 1 / 10 ^ 4 ∧ (∀ A, 2 ≤ (T.dev A).1) ∧ (∀ A, 2 ≤ (T.dev A).2) ∧
    ∀ A, (T.dev A).2 ≤ T.dev₀ A
  crews : ∀ A, (T.crew A).Nonempty ∧ #(T.crew A) ≤ n.h
  sizes : ∀ A, 0 < T.size A
  sums : ∀ κ k, good κ k → ∀ A, ∑ i ∈ T.crew A, T.rest κ k.2 A i = real k.2 + T.off (T.seen κ) A
  even : ∀ κ k, good κ k → ∀ A, Smoothing.Even n.η ((T.dev A).1 / √2) ((T.dev A).2 / √2) k.1.2
  /-- An image is nearly uniform. -/
  flat : ∀ κ k, good κ k → ∀ A, ∀ i ∈ T.crew A, ∀ tw, RatioLe (.ofReal n.k) ((T.draw κ k A i tw).map (image k.1.2 ·.2)) inside
  /-- Images and `v` read no key, also under unequal challenges (lemma 5 (b) of proofs/glaze.md). -/
  shown : ∀ κ k, good κ k → ∀ A tw c, (∀ i, Fit (c i)) → ∀ w v,
    (T.joint κ k A tw c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) (w, v) ≤ .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.total A v
  /-- Off a rare set of nonces, a pass is a rejection step, up to a weight `Ξ` with a small moment (lemma 5 (c), as Theorem W reads it). -/
  release : ∀ κ k, good κ k → ∀ A tw c, Fit c → ∃ (Ξ : (T.crew A → Pair) → ℤ → ℝ≥0∞) (B : (T.crew A → Pair) → Prop),
    (∀ w v, mean (T.onCosets κ k A c w) (Ξ · v ^ n.α) ≤ .ofReal n.M) ∧
    (∀ y v, ¬ B y → let w i := image k.1.2 (y i)
      T.joint κ k A tw (fun _ => c) (y, v, true) ≤ .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.top A v * T.onCosets κ k A c w y * Ξ y v) ∧
    ∀ w : T.crew A → Common.Vec 8 Fq, mean (T.joint κ k A tw fun _ => c) (fun x => ind (B x.1 ∧ ∀ i, image k.1.2 (x.1 i) = w i)) ≤ .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * .ofReal n.rare
  /-- For entries and a challenge that are fixed before the toss, the test rarely passes outside the safe case (lemma 8 (d)). -/
  tail : ∀ A e a c, a < T.size A → Fit c → mean (T.toss A) (fun ω => mean (T.total A) fun v =>
    ind ((∃ π, T.passes A e ω a c v.1 π) ∧ ¬ (v.2 ∧ T.safe A e ω a c v.1))) ≤ .ofReal n.tail
  /-- The tilted draw covers the true masses everywhere, and the ideal mass of one attempt at a safe value beside the true masses of the others (lemma A12 (a) to (c)). -/
  tilt : ∀ A e (c : Fin (T.size A) → Option Chal), (∀ a, ∀ x ∈ c a, Fit x) → ∀ ω v, let f := (T.total A).map (·.1)
    T.toss A ω * ∏ a, f (v a) ≤ .ofReal n.Z ^ T.size A * T.tilted A e c (ω, v) ∧
    ∀ a, ∀ x ∈ c a, T.safe A e ω a x (v a) → T.toss A ω * T.top A (v a) * ∏ a' ∈ univ.erase a, f (v a') ≤ .ofReal n.Z ^ T.size A * T.tilted A e c (ω, v)

/-! ## The claims -/
/-- The price of fresh challenge inputs, for `q` calls of the hash and `m` calls of the game. -/
def freshTerm (n : Figures) (N : Test.Counts) (q m : ℕ) : ℝ := (q + 2 ^ 21 * (N.L + 2) * (m + 2)) * N.a * n.k / 2 ^ 6900
/-- The price of the pick loop for one attempt: smoothing, and the cap on its rounds as a factor. -/
def loopFactor (n : Figures) (L : ℕ) : ℝ := smoothFactor n.η ^ (n.h + 2) / (1 - Real.exp (-L / (2 ^ 18 + 2 ^ 8)))
/-- The adversary makes at most `q` calls of the hash and `m` calls of the game. -/
def Test.Player.Calls {T : Test} {α : Type} (A : T.Player α) (q m : ℕ) : Prop := ∀ κ, Law.Calls Sum.isLeft (A κ) q ∧ Law.Calls Sum.isRight (A κ) m

/-- **Forgery reduces to key-only forgery.** The dealer deals until the key passes a check, which one deal does with chance `1/R`. The key-only term is for one deal with no check. The premises hold for
the draws `t`. The forger draws from `T.tilted`, which lies within the statistical distance `s` for each attempt of a block. A block has at most `L` attempts. -/
def Forges : Prop := ∀ (T : Test) (t : (A : T.Team) → T.Entries → (Fin (T.size A) → Option Chal) → PMF (T.Toss × (Fin (T.size A) → ℤ))) (s : ℝ)
  (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (R : ℝ)
  (A : T.Player (Bytes × Sig)) (q m : ℕ), Test.Meets { T with tilted := t } good n → 0 ≤ s →
  (∀ B e c, (∀ a, ∀ x ∈ c a, Fit x) → statDist (t B e c) (T.tilted B e c) ≤ T.size B * s) → 0 < N.L → (∀ B, T.size B ≤ N.L) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → A.Calls q m →
  T.forgery N (given deal pass) A ≤ spoilt (given deal pass) good + freshTerm n N q m + N.a * n.k ^ n.h * (n.tail + n.rare) +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
      (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + N.a * s + (q + 2 ^ 12 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)
/-- The forger calls the hash for the adversary, twice for each steered attempt, and at most `1024 (L + 1)` times for the pick and the loop of each attempt. -/
def ForgerCalls : Prop := ∀ (T : Test) (N : Test.Counts) (A : T.Player (Bytes × Sig)) (q m : ℕ), A.Calls q m →
  ∀ κ k, Law.Calls (fun _ => true) (T.forger N A κ k) (q + (1024 * (N.L + 1) + 2) * N.a)
/-- The watched signer opened its nonce under the twist of the toss, scored at the pick, and cannot prove its score. -/
def Test.FailedAtPick (T : Test) (p : T.Head) (a : ℕ) (z : T.Slot) : Prop := ∃ c b d n, z.closed = some (some c, b) ∧
  z.drawn (T.watched p.team) = some (T.twist p.team p.tossed a, d) ∧ z.scored (T.watched p.team) = some c ∧ z.scores (T.watched p.team) = some (n, true)
/-- **Failure at the pick.** Under the premises, let a failure have, image by image, at most `k` times the uniform mass times a weight of twist and challenge
whose mean over the toss is at most `ε`, for each attempt and each admissible challenge that is fixed before the toss. Then the fresh pick keeps this
bound in the game: the chance is at most `k² ε` for each attempt, beside the terms for bad keys and fresh inputs. -/
def FailsAtPick : Prop := ∀ (T : Test) (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair))
  (α : Type) (A : T.Player α) (q m : ℕ) (ε : ℝ), T.Meets good n → (∀ B, T.size B ≤ N.L) → A.Calls q m → 0 ≤ ε →
  (∀ κ k, good κ k → ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
    ∀ a < T.size A, mean (T.toss A) (fun ω => φ (T.twist A ω a) c) ≤ .ofReal ε) →
  T.reaches N deal T.FailedAtPick A ≤ spoilt deal good + freshTerm n N q m + N.a * n.k ^ 2 * ε

end Glaze.Game.Joined
