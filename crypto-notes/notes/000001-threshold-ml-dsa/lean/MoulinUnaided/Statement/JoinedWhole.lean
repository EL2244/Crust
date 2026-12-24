import MoulinUnaided.Statement.JoinedParts
import MoulinUnaided.Statement.EngineWhole
/-! # Unaided Moulin on real messages, with a real pad in the key step and calls of `G` for one part

The claims of `JoinedReal`, where the engine runs on the network of `EngineWhole`. The pad of the key step is a zero-share under the
keys of tags and ciphertexts, and all solvers draw one part for a call of `G` that asks for one part. The adversary is classical,
corruption is static, and all committees are fixed before the game. There is one key generation, a request names one attempt,
and a message counts as signed from round 1.

*Ideal:* nonces, coins, the constants of the reference string, the keys of pairs, the passing of seeds, the pads of nonces and of
the shares of `s₁`, and the store of the engine's outputs.
*Left out:* the pads of the engine's openings and the making of keys. Openings go bare here, so the term for the PRF never meets
the inputs of their pads. The bounds hold for any pad in the key step, so they do not show what this pad protects.
*Differences:* the engine's rounds and the later rounds have keys, hashes and running digests of their own, where the
specification uses one key and one hash under different labels. `OneKey` joins them, and `MadeKeys` makes the keys. All else is as
`JoinedReal` lists it.

*Counts.* The numbers `q` and `M` count a call for a part as one call. A part of toss 1 is one entry of two bits, and a block of
cSHAKE256 holds 544 of them, so `2^180` blocks are fewer than `2^190` parts. `JoinedReal.Small` and `JoinedReal.Added` cover that
many, and the terms that are no advantages are the same as there. The step from byte streams to parts is not written. Each term
for a PRF is one advantage under all keys in use, and no claim here counts keys or streams. As `M` counts calls of `G`, the calls shown for
the solvers pass `2^202` at these caps. `OneKey` drops them from `M`, counts whole draws and gives one figure at a named order, and
`KeyChain.Counts` counts keys by encapsulations and by starts of exchanges, which no premise caps. No run is shown to end in this game: `Witness/WholePlay` plays that of `OneKey` on the same network.
*Work* is not counted. Each honest read of a toss still draws the whole toss, under `2^34` bits, and each solver behind the
compiler first draws a matrix and a trapdoor for each name. -/
noncomputable section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits Wider naming compileParts drawingParts)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits) (n : ℕ)

/-! ## The real engine under the scheme over the board -/
abbrev Attacker := EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ)
variable {Q Γ} (A : Attacker Q Γ)
/-- The chance of a forgery with `n` runs of the engine on this network. -/
def forgery : ℝ := EngineWire.wholeChance Φ (rules n) L (after Q Z C R) A
/-- The bound, if `x` bounds the chance in the scheme's game, for `m` messages to honest parties and `q` calls of `G`. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (drawingParts Φ A)
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.wholeCost Φ (rules n) L (after Q Z C R) A m q
/-- The adversary against the scheme. -/
def reduce : Adversary (scheme Q) (Forgery τ) := JoinedReal.reduceParts L n (drawingParts Φ A)
def isOracle : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ → Bool | .inl (.base (.inl (.oracle _))) => true | _ => false
/-- **A forger on this network is a forger against the scheme**, but for the terms of the engine and its channels. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n
  (A : Attacker Q Γ) m q, Z.Ok C → EngineWire.Asks A m q →
  forgery Φ L n A ≤ total Φ L n A m q (MoulinUnaided.forgery Q C (reduce Φ L n A))
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most two moves for each other move. -/
def Counted : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n
  (A : Attacker Q Γ) k M, (∀ i, (A i).Calls isOracle k) → (∀ i, (A i).Calls (!isOracle ·) M) →
  (∀ i, Law.Calls Move.isOracle (reduce Φ L n A i) k) ∧ Sends Move.isOracle (reduce Φ L n A) (2 * M)

/-! ## The whole as one protocol -/
section
variable {G : Engine.Setup} {F : Face G}
/-- The state of the network with the keys of honest pairs. -/
abbrev Net (Γ : EngineWire.Suite G) := EngineWire.Whole Γ × (EngineWire.Handle G → Option Γ.K)
def fresh (Γ : EngineWire.Suite G) : Net Γ := (.init, fun _ => none)
/-- The network under a uniform key for each handle. -/
def network {Γ : EngineWire.Suite G} (Φ : Wider Γ) (L : Limits) (ρ : Rules G) (s : Crs G) (y : EngineWire.Move F Γ ⊕ EngineWire.Small Γ)
    (w : Net Γ) : Prog (Top F) (Top.Reply F) (EngineWire.Asking F Γ y × Net Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (EngineWire.lines Φ ρ L s y w.1).serve (underKeys Φ.F) w.2
end
variable (Q Γ)
/-- A party fetches its outputs and asks whether an attempt is live. The adversary reads the constants and moves in the engine. -/
inductive Want | fetch (sid : ℕ) (t : Task) (new : Bool) | live (sid : ℕ) (a : Slot) | crs
  | engine (y : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ)
abbrev Want.Ans : Want Q Γ → Type
  | .fetch .. => Option Fetched | .live .. => Prop | .crs => Crs (Z.setup C R) | .engine y => Option (EngineWire.Asking _ Γ y)
/-- The calls of the scheme's steps. -/
def pass : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Prog ((Oracle ⊕ Want Q Γ) ⊕ Act rounds Val F)
    (Two (Two Oracle.Answer (Want.Ans Q Γ)) (Act.Ans rounds)) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.inr (.fetch sid t new)) => .ask (.inl (.inr (.fetch sid t new))) .ret | .inl (.inr (.name ..)) => pure ()
def isBase : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ → Bool | .inl (.base _) => true | _ => false
variable {Γ}
/-- The protocol of `JoinedWire` with this network as its resource. -/
@[reducible] def joined : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × Net Γ) × Store Z C R
  Ask := Want Q Γ
  Ans := Want.Ans Q Γ
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, fresh Γ), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x _ m := if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
    if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
      (fun r => (r.1, r.2, insert k m.2)) <$> (m.1.step i k x).via (pass Q Γ)
    else pure ((none, []), m)
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> (protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0)
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q Γ y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (network Φ L (rules n) z.1.1 y z.1.2).serve (around Q Z C R) z.2
  verify := (protocol Q).verify
def board : Model (joined Q Φ L n).onBoard := capped _ Q
abbrev Book := Log (joined Q Φ L n).onBoard × (ℕ → Set ℕ)
variable (Γ) in
/-- A move of the scheme's game, as a move of the first part. -/
def below (x : Move (scheme Q)) : Prog (EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ) (EngineWire.Asking _ Γ) (Option x.Reply) :=
  call (Sum.inl (EngineWire.Move.base (F := (rest Q Z C R).face) (Sum.inl x)))
/-- Passes each move on, keeps the log and answers where a party refuses. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (joined Q Φ L n).onBoard) → Book Q Φ L n →
    Prog (EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ) (EngineWire.Asking _ Γ) (x.Reply × Book Q Φ L n)
  | .oracle z, w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below Q Γ (.oracle z)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board Q Φ L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> below Q Γ (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> below Q Γ (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q Γ y then pure (some none, w) else (fun r => (some (some r), w)) <$> call y
    else pure (none, w)
variable {Q Φ L n}
def lower (B : Adversary (joined Q Φ L n).onBoard (Forgery τ)) : Attacker Q Γ := fun i => Prod.fst <$>
  (B ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering Q Φ L n i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
variable (f : Functions) (A : Adversary (Real (joined Q Φ L n) (suite f)) (Forgery τ))
/-- **The chance of a forgery on real messages in all rounds.** -/
def wireForgery : ℝ := (wired (board Q Φ L n)).adv (.random Oracle.law) C ((wired (board Q Φ L n)).unanswered 4) A
/-- The real game with the streams of the later rounds left open. -/
def leftOpen := openGame (board Q Φ L n) C (onLog ((board Q Φ L n).unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)) A
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What the later rounds cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A) + 1 / 2 ^ 149
def Want.isMessage : Want Q Γ → Bool | .engine (.inl (.begin ..)) | .engine (.inl (.reply ..)) | .engine (.inl (.pass ..)) => true | _ => false
def Want.isHash : Want Q Γ → Bool | .engine (.inl (.G _)) | .engine (.inr _) => true | _ => false
/-- The caps of the later rounds, and `m` messages and `q` calls of `G` in the engine, for a whole value or for one part. -/
structure Bounded (m q : ℕ) : Prop where
  steps : ∀ w, (A w).Calls (· matches .step ..) (2 ^ 72)
  hashes : ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
  messages : ∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) false Want.isMessage) m
  tosses : ∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) false Want.isHash) q
  cap : m ≤ R

/-- **A forger against the protocol over the board wins the game of the first part** at least as often. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n B,
  (board Q Φ L n).adv (.random Oracle.law) C ((board Q Φ L n).unanswered 4) B ≤ forgery Φ L n (lower B)
/-- **A forger on real messages wins against the ideal signer**, but for the terms of the channels, of the engine and of the
checks. -/
def ToSigner : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n f
  (A : Adversary (Real (joined Q Φ L n) (suite f)) (Forgery τ)) m q, Z.Ok C → Q.names = 1 → Bounded f A m q →
  let B := lower (simulator 2 A)
  wireForgery f A ≤ total Φ L n B m q ((IdealSigner.game Q.signer .message).chance (reduction Q C (reduce Φ L n B)) + Q.checks) + wireCost f A
/-- **And so solvers for the engine's LWE problems and for ML-DSA-65's own problems.** The adversary makes `k` calls of the
oracles, and `M` steps and moves in the engine, its calls of the engine's `G` among them. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n f
  (A : Adversary (Real (joined Q Φ L n) (suite f)) (Forgery τ)) m q α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Bounded f A m q → (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) k) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → k + 5580 * M ≤ 2 ^ 256 →
  let B := lower (simulator 2 A); let D := reduction Q C (reduce Φ L n B)
  let bound (signer : ℝ) := total Φ L n B m q (signer + Q.extra k (10 * M)) + wireCost f A
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (10 * M) / 2 ^ 512))
end MoulinUnaided.JoinedWhole
