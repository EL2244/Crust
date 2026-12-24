import Ml87.Pingo.Statement.Steer
-- A copy of `Ml87.Glaze.JointTest.Statement.Core` with the bits of a cell free, cut to what is used here.
/-! # The game on attempts, with cells of `b` bits (Games 7 to 9)

This is the game on attempts of `Ml87/Glaze/JointTest/Statement/Core`, whose notes on the game, its model and its limits hold here. `Statement/Design` gives the cost of the reduction at Pingo's counts.
Three things change. A design names the bits of its cells (`Test.bits`), the opened sum and the shift of the call `last` are taken modulo `2^b`, and the two fields
that only the claims on failed proofs read are left out. The definitions that read no design (`Fit`, `inside`, `around`, `Figures`, `spoilt`, `keyOnly`, the terms of the
bound and the last step `Ends`) are those of that file. `Forges` is Games 7 to 9 of proofs/pingo.md (its Lemmas 10 and 11), for a design that meets `Test.Meets`.

The game has no parties, messages or proofs. The adversary stands for the cheaters, the network and all that a design does to hide nonces until they open, to
share the coin and to check scores. The hash is a random oracle, the matrix is uniform and apart from its seed, one key is dealt, corruption is static, the adversary is
classical, and the win is on a string on which no attempt was steered, under the verifier of ML-DSA-87. Calls of the hash are counted and running time is not, so the
claims have content only for a design whose functions and draws are cheap. No claim here says that a released sum gives a valid signature. -/
noncomputable section
namespace Ml87.Pingo
open Common Common.KeyOnly Function Classical
open _root_.JointTest (Chal Fit seedOf challenges RealPair real shifted Inside inside around Figures spoilt keyOnly freshTerm loopFactor)
open Finset hiding image
open scoped ENNReal

/-- What a design fixes. A *team* names the honest signers of an attempt, its *crew*. The key is `s` with the public vector
`t = A s₁ + s₂`. `Known` holds the dealer's data beside `s`, and `Open` the part of it that the proof hands to the adversary. -/
structure Test where
  (Known Open Team Member Twist Latent Entries Toss Proof : Type)
  seen : Known → Open
  crew : Team → Finset Member
  /-- The bits `b` of a cell, and the rules of steering. -/
  bits : ℕ
  rules : Team → Rules bits
  /-- The deviations of one signer's nonce. -/
  dev : Team → ℝ × ℝ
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

namespace Test
export _root_.JointTest.Test (Ahead OnBall Counts)
variable (T : Test)

/-! ## The game -/
/-- The calls on one attempt. `last` opens a nonce like `draw`, and steers the attempt on a formatted message and on the sum of this
nonce's cells with `shift`. -/
inductive Act
  | start (A : T.Team) | toss (e : T.Entries) | draw (i : T.Member) (tw : T.Twist)
  | last (i : T.Member) (tw : T.Twist) (msg : Bytes) (shift : Pad T.bits) | score (i : T.Member) (c : Chal) | release (π : T.Proof)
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
    let sum (d : T.Latent × Pair) := cells T.bits (image k.1.2 d.2) + shift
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
/-- An attempt in the simulator, with the summed response that it would release. -/
structure Plan extends T.Seen where (ahead : Option Ahead := none) (sum : Pair := 0)
/-- The pick for a uniform opened sum and 64 uniform answers. -/
def picking (A : T.Team) (k : Public) : OnBall (Option (Dig × Chal) × (Fin 64 → Out)) := do
  let x ← sample (Common.unif (Pad T.bits)); let y ← sample (Common.unif (Fin 64 → Out)); let c ← challenges call y
  pure (((T.rules A).pick k x c).map fun j => (seedOf (y j), c j), y)
/-- One round of the pick loop. It puts the commitment hash at a uniform choice, draws the summed response, solves for the last
image, and keeps the round if steering picks this choice. -/
def round (κ : T.Open) (k : Public) (z : T.Seen) (shift : Pad T.bits) (p : Dig × Chal) :
    OnBall (Option (Common.Vec 8 Fq × (Fin 64 → Out) × Pair)) := do
  let h : ℝ := √(#(T.crew z.team))
  let j ← sample (Common.unif (Fin 64)); let s ← sample (around (h * (T.dev z.team).1, h * (T.dev z.team).2) (-shifted p.2 (T.off κ z.team)))
  let w := image k.1.2 s - scale p.2 k.2 - ∑ l ∈ T.crew z.team, (z.images l).getD 0
  let y ← sample (Common.unif (Fin 64 → Out))
  let y := update y j fun i => if h : i.val < 64 then p.1 ⟨i, h⟩ else y j i
  let c ← challenges call y
  pure (if Inside w ∧ (T.rules z.team).pick k (cells T.bits w + shift) c = some j then some (w, y, s) else none)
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
    pure ((some w, [(msg, List.ofFn fun j => ((T.rules z.team).high k (cells T.bits w + shift) j, y j))]),
      { z with images := update z.images i (some w), closed := some (p.map (·.2), z.Others i (z.images · ≠ none)), sum := s })
  | .score i c, z =>
    let z' := { z with scored := update z.scored i (some c) }
    if z.Others i (z.scored · ≠ none) then do
      let v ← z.ahead.elim ((·.1) <$> sample (T.total z.team)) fun a => pure a.v
      pure ((some v, []), { z' with shown := some v })
    else pure ((none, []), z')
  | .release _, z => pure ((some z.sum, []), { z with released := True })

/-! ## Many attempts under one key -/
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
  indep fun i => given (around (T.dev A) (-shifted c (T.rest κ k.2 A i))) (image k.1.2 · = w i)
end Test

/-- The premises on one attempt, for each key that is `good` with its known values. -/
structure Test.Meets (T : Test) (good : T.Known → Key → Prop) (n : Figures) : Prop where
  ranges : 1 ≤ n.k ∧ 1 ≤ n.Z ∧ 1 < n.α ∧ 1 ≤ n.M ∧ 0 ≤ n.tail ∧ 0 ≤ n.η ∧ n.η ≤ 1 / 10 ^ 4 ∧ (∀ A, 2 ≤ (T.dev A).1) ∧ ∀ A, 2 ≤ (T.dev A).2
  crews : ∀ A, (T.crew A).Nonempty ∧ #(T.crew A) ≤ n.h
  sums : ∀ κ k, good κ k → ∀ A, ∑ i ∈ T.crew A, T.rest κ k.2 A i = real k.2 + T.off (T.seen κ) A
  even : ∀ κ k, good κ k → ∀ A, Smoothing.Even n.η ((T.dev A).1 / √2) ((T.dev A).2 / √2) k.1.2
  /-- An image is nearly uniform. -/
  flat : ∀ κ k, good κ k → ∀ A, ∀ i ∈ T.crew A, ∀ tw, RatioLe (.ofReal n.k) ((T.draw κ k A i tw).map (image k.1.2 ·.2)) inside
  /-- Images and `v` read no key, also under unequal challenges. -/
  shown : ∀ κ k, good κ k → ∀ A tw c, (∀ i, Fit (c i)) → ∀ w v,
    (T.joint κ k A tw c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) (w, v) ≤
      .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.total A v
  /-- A pass is a rejection step, up to a weight `Ξ` with a small moment. -/
  release : ∀ κ k, good κ k → ∀ A tw c, Fit c → ∃ Ξ : (T.crew A → Pair) → ℤ → ℝ≥0∞,
    (∀ w v, mean (T.onCosets κ k A c w) (Ξ · v ^ n.α) ≤ .ofReal n.M) ∧ ∀ y v, let w i := image k.1.2 (y i)
      T.joint κ k A tw (fun _ => c) (y, v, true) ≤
        .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.top A v * T.onCosets κ k A c w y * Ξ y v
  /-- For entries and a challenge that are fixed before the toss, the test rarely passes outside the safe case. -/
  tail : ∀ A e c, Fit c → mean (T.toss A) (fun ω => mean (T.total A) fun v =>
    ind ((∃ π, T.passes A e ω c v.1 π) ∧ ¬ (v.2 ∧ T.safe A e ω c v.1))) ≤ .ofReal n.tail
  /-- The tilted draw covers the true masses everywhere, and the ideal ones at safe values. -/
  tilt : ∀ A e c, Fit c → ∀ ω v, T.toss A ω * (T.total A).map (·.1) v ≤ .ofReal n.Z * T.tilted A e c (ω, v) ∧
    (T.safe A e ω c v → T.toss A ω * T.top A v ≤ .ofReal n.Z * T.tilted A e c (ω, v))

/-! ## The claims -/
/-- The adversary makes at most `q` calls of the hash and `m` calls of the game. -/
def Test.Player.Calls {T : Test} {α : Type} (A : T.Player α) (q m : ℕ) : Prop :=
  ∀ κ, Law.Calls Sum.isLeft (A κ) q ∧ Law.Calls Sum.isRight (A κ) m

/-- **Forgery reduces to key-only forgery.** The dealer deals until the key passes a check, which one deal does with chance `1/R`.
The key-only term is for one deal with no check. -/
def Forges : Prop := ∀ (T : Test) (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair))
  (pass : T.Known × Pair → Prop) (R : ℝ) (A : T.Player (Bytes × Sig)) (q m : ℕ), 9 ≤ T.bits → T.bits ≤ 11 → T.Meets good n → 0 < N.L →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → A.Calls q m →
  T.forgery N (given deal pass) A ≤ spoilt (given deal pass) good + freshTerm n N q m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
      (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)

/-- The forger calls the hash for the adversary, twice for each steered attempt, and at most `64 (L + 1)` times for each toss and loop. -/
def ForgerCalls : Prop := ∀ (T : Test) (N : Test.Counts) (A : T.Player (Bytes × Sig)) (q m : ℕ), A.Calls q m →
  ∀ κ k, Law.Calls (fun _ => true) (T.forger N A κ k) (q + (64 * (N.L + 1) + 2) * N.a)

end Ml87.Pingo
