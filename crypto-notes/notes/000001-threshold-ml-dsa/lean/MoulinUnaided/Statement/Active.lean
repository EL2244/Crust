import MoulinUnaided.Statement.MadeKeys
import MoulinUnaided.Statement.Crossed
import MoulinUnaided.Statement.EngineApart
import Common.Channels.Statement.Apart
/-! # Unaided Moulin on real messages, with an active network in the exchange of keys

The game of `OneKey`, where each party makes its own key for each pair. It encapsulates to the KEM key of its peer's membership,
decapsulates the ciphertext that the coordinator hands it, and derives the key on a context with the task, the pair and both
ciphertexts as it saw them. The coordinator may hand on, change, forge or cross ciphertexts, also between sessions, tasks and pairs.
The stored key is the PRF under the party's own key. Each stream of the engine's rounds and of the later rounds is read under the
key of the party that reads it. No run is lost because two names read one input under one key: that event is part of the one
term for collisions.

*The limits of the model.* All else is as `OneKey` lists it.
- *Adversary.* It is classical. It corrupts fewer than `T` parties of each committee, a committee has 128 parties at most, and all committees and
  corrupt parties are fixed before the game. There is one key generation, a request names one attempt, a refresh needs a committee of a new number, and a message
  counts as signed from round 1. Forgery is existential, on decoded signatures.
- *Random oracles:* `H`, ExpandA, the hash of the weights, the engine's `G` and the hash of commitments. The PRF, the hash and the KEM are
  fixed functions.
- *Ideal:* nonces, coins, the constants of the reference string, the passing of seeds, the pads of nonces and of the shares of `s₁`, and
  the store of the engine's outputs.
- *Left out:* the pads of the engine's openings, the step from byte streams to values, ranges of values, the input checks of the KEM, the
  hashes that bind derived values, the echo after storing, restarts, erasure and running time.
- *Refusals of the game.* The caps on runs, tries and attempts are kept by refusals that read the corrupt set, so they are devices of the game
  and no code of a party (`EngineWire`). A party sends once at a place, commits once in a context and drops a check that has failed
  (`Common/Channels`). The bounds hold for any pad in the key step, so they do not show what this pad protects.
- *Less than the protocol gives the adversary.* The encapsulations to each KEM key are laid out before the game, so each key has a cap.
  No step of the protocol keeps this cap. A party gets no key toward a peer whose cap is spent, and a run counts as lost if a party
  reads under a key that it has not made (`Refused/Keyed` refuses such messages instead). Each membership has one KEM key and each key has one membership, so an honest key in a
  list that its holder never accepted cannot be played. We see no attack there and have no proof.
- *More.* All KEM keys and ciphertexts are known from the start. A ciphertext may be handed over at any time before the first use
  of the key, where the specification puts it into the reply to round 1.
- *Premises on the KEM.* It calls no oracle, so its own use of SHAKE is read as apart from the random oracles. `Figure` asks for failures below
  `2^-174`, where FIPS 203 estimates `2^-174.8` for ML-KEM-1024, and for no secret with a chance above `2^-240` under any key. The second premise has
  no source. For ML-KEM it says that SHA3-512 gives no secret for more than `2^16` seeds, and that this holds is a guess.
- *Formats.* The context of a key holds the task whole, and its type keeps a corrupt sender apart from an honest pair. The specification
  hashes the task and has no such mark. `Written` takes that step for a hash of the model's tasks, at one collision, which the bounds here do
  not print. That hash, like the hash of names and digests, is fixed before the game, while the specification's tasks hold KEM keys and
  values of earlier sessions. `KeysFirst` lets both hashes read the honest keys. A name has an entry for each membership, also outside its session, so
  the hash of names is read on an encoding that keeps these entries apart. The step needs the labels `X`, on which a host gives its half for a corrupt peer, to name only corrupt senders. This premise is read
  from the specification, where a holder builds each context itself.
  A stored share is named by the number of its session, and the later rounds run by party and not by membership. `OneKey`, `EngineWire` and
  `Wire` list the other differences, in names, digests, fields, coins and what the adversary may repeat.

*Sizes.* A party uses one encapsulation for each honest peer in a session, and keys and stored keys are at most as many as
encapsulations. `Figure` covers `2^38` of them, summed over the caps of all keys. On a schedule that is known ahead this serves `2^22` sessions of 256
parties. On a free schedule the caps of `Figure` cannot be used together, since the coordinator chooses which sessions fail. At `2^29`
memberships an even layout gives each key 512 encapsulations. A move into a committee of 128 and a move out of it take 383, and with
one retry of the move in they take 638. A free schedule of `2^22` tries fits 257 memberships, and over `2^29` memberships it needs `2^59`
encapsulations. The cap on tries binds the first honest party alone, so a layout that no adversary within the other caps can spend
has about `2^91`. By section 3.2 of specs/moulin-unaided.md a run makes at most one hand-over toward a key, so `2^62 + 2^55` slots, the cap on runs, for each of
`2^29` keys serve all runs. No claim links runs to hand-overs, and in
the model the calls to the exchange may pass the slots of a key. `InUse` prices such a layout by these calls, with one term of IND-CCA under many
keys and ciphertexts. From IND-CCA under one key the claims give that term no better number than the sum over the layout. By our reading the hybrid
of Bellare, Boldyreva and Micali gives `U min(c, 2 t)` terms for `U` keys, `c` slots to a key and `t` calls, or `2^68` at `t = 2^38`.

*Prices.* At `2^38` the bound loses 38 bits on IND-CCA and 40 on the PRF under one key. A search with `2^180` evaluations on a seed or key of 32
bytes has the advantage `2^-76`. With this value for `ε` and `ε'` the term for the KEM is `2^-38` and all terms of the keys are `2^-36`. At `2^59`
encapsulations they are `2^-15`, and at `2^91` the bound says nothing. Read under many keys, the three terms for the PRF give about `2^-74`, since
an input serves few keys. No claim states that step, and it leaves the term for the KEM as it is. By the estimates in Table 2 of security/margins.md, that term
at `2^38` encapsulations and `2^180` calls is `2^-34.4` in core-SVP (`2^-34.6` for the lattice problem alone, 38 + 180 - 252.6, beside the `2^-38` of the
search) and `2^-26.3` in gates (38 + 180 + 18 - 262.3). ML-KEM-1024 stands 58.6 bits above
ML-DSA-65 in gates (Table 3 there), so 20.6 bits remain at `2^38`, and 0.4 are missing at `2^59`.

*Calls.* A solver against the KEM asks for `d` decapsulations, the most that the adversary makes the holder of one key perform. A run of the
specification decapsulates 255 ciphertexts at most, so `d` is below `2^30` for a key that serves `2^22` tries, and near `2^70` for one that serves all runs
within the caps. `Figure` puts no cap on `d`, and `2^70` is above the usual limit of `2^64` decapsulations for each key. At the caps the solvers for the keys
and the hash call the oracles fewer than `2^181` times and read `r < 2^84` streams. The
first solver against the PRF calls its challenge `U d + 2 r` times at most, which is above `2^84`, and about `2^99` at `2^29` keys and `d = 2^70`.

*Witnesses* play a key generation to a signature (`ActivePlay`) and a resharing on fixed values (`ActiveReshare`), each with a positive chance along one
path. Controls show that a changed or crossed ciphertext stops a session in the engine (`ActiveStops`), and that a party's own encapsulation
and the term for the KEM are needed (`CrossedKeys`). -/
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Early Late Stream Hashed PairKey keyFor seat closed AtCaps isWhole isSmall)
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Read naming compileParts)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

/-! ## Inputs, keys and sides -/
/-- The inputs of streams before the hash, in the engine's rounds and in the later rounds. -/
abbrev Plain := EngineWire.Plain (Z.setup C R) ⊕ T.suite.Input
def pairKey : Plain T → PairKey T | .inl x => .inl x.handle | .inr x => keyFor T (T.suite.handle x.2.1 x.2.2.1 x)
def flat : Plain T → Early (Z.setup C R) ⊕ Late := Sum.map T.engine.flat T.suite.hashed
/-- Sessions, origins and labels are those of `MadeKeys`, and an input names its session through its key. -/
@[reducible] def plan : KeyChain.Plan := { MadeKeys.plan T with H := Plain T, root := (MadeKeys.plan T).root ∘ pairKey T }
/-- Party `i` acts in the greater membership of the pair. -/
def second (i : Option ℕ) (h : T.suite.Handle) : Bool :=
  (keyFor T h).elim (fun k => i.bind (seat (C := C) (R := R) h.1.2) = some k.2.2) fun _ => false

/-! ## The game -/
/-- The oracles, two calls that no party makes (the solvers cut sides in the engine, and the proof asks whether a cut came late), and the engine's streams. -/
abbrev Ora (G : Engine.Setup) := Oracle ⊕ (EngineWire.Apart.Cut G ⊕ Unit) ⊕ Read G
abbrev Ora.Ans (G : Engine.Setup) : Ora G → Type :=
  Two Oracle.Answer (Two (Two (fun _ => Unit) fun _ => Prop) fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad)
def inner {G : Engine.Setup} {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog (Ora G) (Ora.Ans G) β := p.via fun z => .ask (.inl z) .ret
def onStore : (x : Top (rest Q Z C R).face ⊕ Read (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => inner (around Q Z C R x w)
  | .inr y, w => .ask (.inr (.inr y)) fun r => .ret (r, w)
/-- The protocol `OneKey.opened` on the network whose streams name their reader. -/
@[reducible] def heard : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closed Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def board : Model (heard Q T L n).onBoard := capped _ Q
variable (κ : Capsule K₀) (σ : Slots)
/-- An adversary makes the moves of `OneKey`, reads the public side of the exchange and hands ciphertexts to parties. -/
abbrev Player (X α : Type) := Beside (closed Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α
variable {Q T L n κ σ}
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (heard Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def logged (win : Goal (heard Q T L n).onBoard α) : LogGoal (heard Q T L n) α :=
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
def upward (A : Player Q T L n κ σ X α) : Beside (heard Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α := fun w => (A w).via fun
  | .inl x => (up x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- The real game with the exchange and all streams of honest pairs left open. A stream names its input and the party that reads it. -/
abbrev named (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) := readGame (board Q T L n) C (logged win) (upward A)
/-- The same, where a stream names the side that reads it. -/
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (named win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  Crossed.chance party F₀ Ψ.prf (flat T) (game win A) (.random Oracle.law)
variable (A : Player Q T L n κ σ X (Forgery τ))
/-- **The chance of a forgery on real messages under an active network.** -/
def forgery : ℝ := chance party F₀ Ψ ((board Q T L n).unanswered 4) A

/-! ## The solvers -/
/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTerms : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (game ((board Q T L n).unanswered 4) A) (.random Oracle.law)
variable (T) in
/-- The inputs of the hash that serve an input of a stream. -/
def Hashes (y : Hashed (Z.setup C R)) : Plain T → Prop
  | .inl (.inl x) => ∃ z, y = .inl z ∧ T.engine.Hashes z x
  | .inl (.inr (i, j, d)) => ∃ z, y = .inl z ∧ T.engine.Hashes z (.inl (.one, i, j, d, []))
  | .inr x => ∃ l ∈ (readView x.2.2.2).2.tails, y = .inr (lastInput T.later.hash (readView x.2.2.2).1 l)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl .go)), .inr (.inr (default, .inl .go)))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (game ((board Q T L n).unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash party F₀ A)
/-- The sides of keys, in the engine and in the later rounds, that belong to the side `s` of a session. -/
def early (s : Crossed.Side (plan T)) : EngineWire.Apart.Cut (Z.setup C R) :=
  fun i h => ∃ k ∈ (MadeKeys.plan T).root (.inl h), (k.1, decide (i = h.2.2)) = s
def later (s : Crossed.Side (plan T)) : Apart.Cut (τ := τ) T.suite :=
  fun i h => ∃ k ∈ (MadeKeys.plan T).root (keyFor T h), (k.1, second T i h) = s
/-- Passes moves on, runs the ideal exchange on the drawn keys and ciphertexts `w`, and cuts a side as `Crossed.judge` does. -/
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
    (y : Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) →
    Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)) →
    Prog (Move (Real (heard Q T L n) T.suite) ⊕ Apart.Cut (τ := τ) T.suite) (Two Move.Reply fun _ => Unit)
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y ×
        Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)))
  | .inl x, U => (·, U) <$> (up x).via fun y => .ask (.inl y) .ret
  | .inr (.inl y), U => (fun r => (r.1, r.2, U.2)) <$> KeyChain.publicSide F₀ w y U.1
  | .inr (.inr (s, a, u, c)), U => if Crossed.Free party U.2 s a u then let p := Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then
        .ask (.inl (.oracle (.inr (.inl (.inl (early s)))))) fun _ => .ask (.inr (later s)) .ret else pure () else pure ((), U)
def alone : Apart.Cutter (heard Q T L n) T.suite (Forgery τ) := fun x => do
  Prod.fst <$> (A x).serve (passing party F₀ (← sample drawAll)) (fun _ => none, fun _ => none)
variable (Q T L n) in
abbrev Book := Log (heard Q T L n).onBoard × (ℕ → Set ℕ)
abbrev Lower (Q : Caps) (T : Tools (Z.setup C R)) := Prog ((EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine) ⊕
  EngineWire.Apart.Cut (Z.setup C R)) (Two (EngineWire.Asking _ T.engine) fun _ => Unit)
def below (x : Move (scheme Q)) : Lower Q T (Option x.Reply) := (JoinedWhole.below Q T.engine x).via fun y => .ask (.inl y) .ret
/-- `OneKey.lowering`, which also passes cuts on. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (heard Q T L n).onBoard) → Book Q T L n → Lower Q T (x.Reply × Book Q T L n)
  | .oracle (.inl z), w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below (.oracle z)
  | .oracle (.inr (.inl (.inl p))), w => .ask (.inr p) fun r => .ret (r, w)
  | .oracle (.inr (.inl (.inr _))), w => pure (False, w)
  | .oracle (.inr (.inr _)), w => pure (((default, 0), 0), w)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board Q T L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> below (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> below (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q T.engine y then pure (some none, w) else .ask (.inl y) fun r => .ret (some (some r), w)
    else pure (none, w)
/-- The adversary against the engine's network with cut sides, which simulates the channels of the later rounds. -/
def lower : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ) := fun i => Prod.fst <$>
  (Apart.simulator 2 (alone party F₀ A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the network with no cuts, and the one against the scheme over ideal preprocessing. -/
def plainly : EngineWire.Asker (rest Q Z C R).face T.engine (Forgery τ) := EngineWire.Apart.guarded T.wider (lower party F₀ A)
def reduce : Adversary (scheme Q) (Forgery τ) := JoinedReal.reduceParts L n (plainly party F₀ A)
/-- The bound, if `x` bounds the chance in the scheme's game, for `s` steps, `m` messages and `q` calls of `G` in the engine. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.guesses T.engine m q + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + collisions party F₀ A + keyTerms party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  (Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))

/-! ## Claims -/
/-- The counts of `OneKey.Bounded`, and `d` ciphertexts at most that the adversary makes the holder of one KEM key decapsulate. -/
structure Bounded (A : Player Q T L n κ σ X α) (k s m w p d : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls (Sum.elim Move.isOracle fun _ => false) k
  steps : ∀ x, (A x).Calls (· matches .inl (.step ..)) s
  hashes : ∀ x, (A x).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)
  messages : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false Want.isMessage) fun _ => false) m
  whole : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isWhole) fun _ => false) w
  parts : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isSmall) fun _ => false) p
  opens : ∀ j x, (A x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d
  caps : s ≤ 2 ^ 72 ∧ m ≤ R
abbrev Always (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (K₀ X : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin Z.n)
    (_ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (_ : MadeKeys.Storing T) (_ : Player Q T L n κ σ X (Forgery τ)),
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q Z C R T L n K₀ X κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ A k s m w q d, Bounded A k s m w q d →
    p Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d

/-- **The game is that of `OneKey`.** Let any host `g` with a state answer the calls to the exchange. With the side dropped and the input hashed,
both games are one program, where the adversary of `OneKey` runs this host itself. -/
def Ties : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X υ : Type) (κ : Capsule K₀) (σ : Slots)
  (g : (y : Crossed.Asks (plan T) κ σ X) → υ → PMF (y.Ans (plan T) κ σ X (Octets 32) × υ)) (u : υ) (A : Player Q T L n κ σ X (Forgery τ)),
  Prod.fst <$> (game ((board Q T L n).unanswered 4) A).serve (fun
    | .inl (.inl z), u => .ask (.inl z) fun r => .ret (r, u) | .inl (.inr y), u => sample (g y u)
    | .inr y, u => .ask (.inr (pairKey T y.2, flat T y.2)) fun r => .ret (r, u)) u =
  OneKey.game ((OneKey.board Q T L n).unanswered 4) fun w => Prod.fst <$> (A w).serve (fun
    | .inl x, u => .ask x fun r => .ret (r, u) | .inr y, u => sample (g y u)) u
variable (T) in
/-- The side `b` of the key that serves `x` is that of the membership `i`. -/
def Owns (i : Option (Fin Z.n)) (b : Bool) (x : Plain T) : Prop := ∀ k ∈ (plan T).root x, i = some (Crossed.Side.owner (k.1, b))
/-- **Each stream is read under the key of its reader.** The side that `game` names is that of the membership in which the reader acts, in
the engine's rounds and in the later rounds, for all tasks. -/
def OwnSide : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (A : Player Q T L n κ σ X (Forgery τ)), (named ((board Q T L n).unanswered 4) A).Calls (fun
    | .inl (.inl (.inr (.inr (i, x)))) => decide ¬ Owns T i (i = some x.handle.2.2) (.inl x)
    | .inr (i, h, x) => decide ¬ Owns T (i.bind (seat (C := C) (R := R) h.1.2)) (second T i h) (.inr x)
    | _ => false) 0
/-- **A forger under an active network is a forger against the scheme**, but for the terms of the keys, one term for the hash, the
engine's terms and the guesses. -/
def ToScheme : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p _ => Z.Ok C → Injective party →
  forgery party F₀ Ψ A ≤ total party F₀ Ψ A s m (w + p) (MoulinUnaided.forgery Q C (reduce party F₀ A))
/-- **Calls of the reduction**, and the whole values that a solver draws behind the compiler, as in `OneKey`. -/
def Counted : Prop := Always fun Q Z C R _ L _ _ _ _ _ _ _ _ party F₀ _ A k s m w _ _ =>
  (∀ i, Law.Calls Move.isOracle (reduce party F₀ A i) k) ∧ Sends Move.isOracle (reduce party F₀ A) (5 * s + 2 * m) ∧
  ∀ x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N,
    let p := (EngineWire.wiredParts L (plainly party F₀ A) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
      (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
    compileParts L (plainly party F₀ A) x = EngineWire.parted (Prod.fst <$> p) ∧
      p.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ p.Calls (· matches .inl (.coin ..)) m
/-- **Calls of the solvers for the KEM, the PRF and the hash.** They run the real game, in which a step calls the oracles 39 times, the last
test 5 times, and a step or a message in the engine reads 1,280 streams, at most. A solver against the KEM asks for `d` decapsulations. -/
def Solvers : Prop := Always fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d =>
  Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board Q T L n).unanswered 4) A) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
  (toHash party F₀ A).Calls (fun _ => true) (k + 39 * s + 5)
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduce party F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := total party F₀ Ψ A s m (w + p) (signer + Q.extra k M)
  forgery party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps of `OneKey.Figure` and `2^38` encapsulations, for a KEM that fails with a chance below `2^-174` and gives no secret with
a chance above `2^-240`. Here `ε` bounds each advantage against the KEM, and `ε'` each advantage against the PRF under one key, of solvers
with the calls of `Solvers`. The term `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := Always fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n k m w p → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ A); let rest := 2 ^ 38 * (ε + 3 * ε') + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
/-- **The arithmetic of the sizes and prices above.** -/
def Sizes : Prop := 2 ^ 22 * (128 * 128 + 128 * 255) ≤ 2 ^ 38 ∧ 2 ^ 38 / 2 ^ 29 = 512 ∧ 255 + 128 = 383 ∧ 2 * 255 + 128 = 638 ∧
  2 ^ 38 / (2 ^ 22 * 255) = 257 ∧ 2 ^ 29 * 2 ^ 22 * 255 ≤ 2 ^ 59 ∧ 2 ^ 91 ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) ∧
  255 * 2 ^ 22 < 2 ^ 30 ∧ 2 ^ 180 + 39 * 2 ^ 72 + 5 < 2 ^ 181 ∧ 1280 * (2 ^ 72 + 2 ^ 72) < 2 ^ 84 ∧ let ε : ℝ := 2 ^ 180 / 2 ^ 256
  2 ^ 38 * ε = 1 / 2 ^ 38 ∧ 2 ^ 38 * (ε + 3 * ε) = 1 / 2 ^ 36 ∧ 2 ^ 59 * (ε + 3 * ε) = 1 / 2 ^ 15 ∧ 1 < 2 ^ 91 * ε
end MoulinUnaided.Active
