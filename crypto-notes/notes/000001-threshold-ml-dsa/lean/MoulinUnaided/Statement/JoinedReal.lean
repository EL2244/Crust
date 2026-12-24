import MoulinUnaided.Statement.JoinedWire
import MoulinUnaided.Statement.EngineCompiled
/-! # Unaided Moulin on real messages in all rounds

The engine's rounds travel on the real messages of `EngineWire`, and the rounds after the final check on those of `Wire`. The
first part joins the real engine to the scheme over the board. The second part writes the whole as one protocol, whose only
other resource is the real network of the engine, and compiles the later rounds by `Common/Channels`. The adversary is classical,
corruption is static, and all committees are fixed before the game. There is one key generation, a request names one attempt,
and a message counts as signed from round 1.

*Ideal:* nonces, coins, the constants of the reference string, the keys of pairs, the passing of seeds, the pads of nonces and of
the shares of `s₁`, and the store from which each party fetches its outputs after the final check.
*Named by the adversary:* the pad of the key step.
*Left out:* the pads of the engine's openings, which go bare here, and the making of keys.
*Differences:* the engine's rounds and the later rounds have keys and hashes of their own, where the specification uses one key
and one hash under different labels, and the later rounds start a fresh digest. All else is as `Joined`, `EngineWire` and `Wire`
list it.

*Terms and work.* Each of the two terms for a PRF is one advantage under many keys, and no claim here counts the keys. The engine's
terms count `256 (tries + 1)` names of matrices in place of the memberships, and `Small` counts these terms. The solvers' work is
not counted. One call of `G` makes each solver draw 128 matrices or a whole toss, about `2^31` to `2^34` bits for any number of
memberships. `JoinedWhole` states claims of the same form with a real pad in the key step and one small draw for a call that asks for
one part, and `OneKey` and `MadeKeys` state them under shared and made keys. No claim says that one of these games implies another. No run is shown to end in this game: `Witness/WholePlay` plays that of `OneKey` on the network of `JoinedWhole`. -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits naming compile)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (L : Limits) (n : ℕ)

/-! ## The real engine under the scheme over the board -/
abbrev Attacker := EngineWire.Attacker (rest Q Z C R).face Γ (Forgery τ)
variable {Q Γ} (A : Attacker Q Γ)
/-- The chance of a forgery with `n` runs of the engine on real messages. -/
def forgery : ℝ := EngineWire.chance (rules n) L (after Q Z C R) A
/-- The bound, if `x` bounds the chance in the scheme's game, for `m` messages to honest parties and `q` calls of `G`. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compile L A
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.cost (rules n) L (after Q Z C R) A m q
/-- The adversary against the scheme: the compiler and the engine's simulator around `A`, under the translator. -/
def reduce : Adversary (scheme Q) (Forgery τ) := translate Q (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulator (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (compile L A))
def isOracle : EngineWire.Move (rest Q Z C R).face Γ → Bool | .base (.inl (.oracle _)) => true | _ => false
/-- **A forger on the real engine is a forger against the scheme**, but for the terms of the engine and its channels. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n
  (A : Attacker Q Γ) m q, Z.Ok C → EngineWire.Bounded A m q → forgery L n A ≤ total L n A m q (MoulinUnaided.forgery Q C (reduce L n A))
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most two moves for each other move. -/
def Counted : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n
  (A : Attacker Q Γ) k M, (∀ i, Law.Calls isOracle (A i) k) → Sends isOracle A M →
  (∀ i, Law.Calls Move.isOracle (reduce L n A i) k) ∧ Sends Move.isOracle (reduce L n A) (2 * M)

/-! ## The whole as one protocol -/
section
variable {G : Engine.Setup} {F : Face G} {Γ : EngineWire.Suite G} (ρ : Rules G) (s : Crs G)
/-- The parties, the named keys with the tables of `G`, and the keys of honest pairs. -/
abbrev Ground (Γ : EngineWire.Suite G) :=
  EngineWire.Parties G × (EngineWire.Named Γ × EngineWire.Tosses.State Γ.plan) × (EngineWire.Handle G → Option Γ.K)
/-- The PRF under a uniform key for each handle. -/
def keyed {O : Type} {RO : O → Type} (y : EngineWire.Handle G × EngineWire.Input G (Engine.Digest G) (EngineWire.Name G))
    (T : EngineWire.Handle G → Option Γ.K) : Prog O RO ((Γ.Tag × Engine.Dealt) × (EngineWire.Handle G → Option Γ.K)) :=
  (fun r => (Γ.F r.1 (Γ.hashed y.2), r.2)) <$> Suite.lookup T y.1
def beneath : (x : EngineWire.Op F ⊕ EngineWire.Prim Γ) → Ground Γ →
    Prog (Top F) (Top.Reply F) (Two (EngineWire.Op.Ans F) (EngineWire.Prim.Ans Γ) x × Ground Γ)
  | .inl x, z => (fun r => (r.1, r.2, z.2)) <$> ofCoins (EngineWire.parties ρ s x z.1)
  | .inr x, z => (fun r => (r.1.1, z.1, r.1.2, r.2)) <$> (EngineWire.primitives x z.2.1).serve keyed z.2.2
/-- The engine's real network answers one move. -/
def network (y : EngineWire.Move F Γ) (w : EngineWire.Desk G × Ground Γ) :
    Prog (Top F) (Top.Reply F) (y.Reply × EngineWire.Desk G × Ground Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (EngineWire.wire L s.W y w.1).serve (beneath ρ s) w.2
def fresh (Γ : EngineWire.Suite G) : EngineWire.Desk G × Ground Γ :=
  (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, ⟨[], [], 0⟩, (fun _ _ _ => default, .init _), fun _ => none)
end
variable (Q Γ)
/-- A party fetches its outputs and asks whether an attempt is live. The adversary reads the constants and moves in the engine. -/
inductive Want | fetch (sid : ℕ) (t : Task) (new : Bool) | live (sid : ℕ) (a : Slot) | crs
  | engine (y : EngineWire.Move (rest Q Z C R).face Γ)
abbrev Want.Ans : Want Q Γ → Type
  | .fetch .. => Option Fetched | .live .. => Prop | .crs => Crs (Z.setup C R) | .engine y => Option y.Reply
/-- The calls of the scheme's steps. -/
def pass : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Prog ((Oracle ⊕ Want Q Γ) ⊕ Act rounds Val F)
    (Two (Two Oracle.Answer (Want.Ans Q Γ)) (Act.Ans rounds)) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.inr (.fetch sid t new)) => .ask (.inl (.inr (.fetch sid t new))) .ret | .inl (.inr (.name ..)) => pure ()
def isBase : EngineWire.Move (rest Q Z C R).face Γ → Bool | .base _ => true | _ => false
/-- The protocol of `JoinedWire` with the real network as its resource. -/
@[reducible] def joined : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Desk (Z.setup C R) × Ground Γ) × Store Z C R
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
        (network L (rules n) z.1.1 y z.1.2).serve (around Q Z C R) z.2
  verify := (protocol Q).verify
def board : Model (joined Q Γ L n).onBoard := capped _ Q
abbrev Book := Log (joined Q Γ L n).onBoard × (ℕ → Set ℕ)
/-- A move of the scheme's game, as a move of the first part. -/
def below (x : Move (scheme Q)) : Prog (EngineWire.Move (rest Q Z C R).face Γ) EngineWire.Move.Reply (Option x.Reply) :=
  call (EngineWire.Move.base (F := (rest Q Z C R).face) (Sum.inl x))
/-- Passes each move on, keeps the log and answers where a party refuses. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (joined Q Γ L n).onBoard) → Book Q Γ L n →
    Prog (EngineWire.Move (rest Q Z C R).face Γ) EngineWire.Move.Reply (x.Reply × Book Q Γ L n)
  | .oracle z, w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below Q Γ (.oracle z)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board Q Γ L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> below Q Γ (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> below Q Γ (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q Γ y then pure (some none, w) else (fun r => (some (some r), w)) <$> call y
    else pure (none, w)
variable {Q Γ L n}
def lower (B : Adversary (joined Q Γ L n).onBoard (Forgery τ)) : Attacker Q Γ := fun i => Prod.fst <$>
  (B ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering Q Γ L n i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
variable (f : Functions) (A : Adversary (Real (joined Q Γ L n) (suite f)) (Forgery τ))
/-- **The chance of a forgery on real messages in all rounds.** -/
def wireForgery : ℝ := (wired (board Q Γ L n)).adv (.random Oracle.law) C ((wired (board Q Γ L n)).unanswered 4) A
/-- The real game with the streams of the later rounds left open. -/
def leftOpen := openGame (board Q Γ L n) C (onLog ((board Q Γ L n).unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)) A
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What the later rounds cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A) + 1 / 2 ^ 149
def Want.isMessage : Want Q Γ → Bool | .engine (.begin ..) | .engine (.reply ..) | .engine (.pass ..) => true | _ => false
def Want.isHash : Want Q Γ → Bool | .engine (.G _) => true | _ => false
/-- The caps of the later rounds, and `m` messages and `q` calls of `G` in the engine. -/
structure Bounded (m q : ℕ) : Prop where
  steps : ∀ w, (A w).Calls (· matches .step ..) (2 ^ 72)
  hashes : ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
  messages : ∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) false Want.isMessage) m
  tosses : ∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) false Want.isHash) q
  cap : m ≤ R

/-- **A forger against the protocol over the board wins the game of the first part** at least as often. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n B,
  (board Q Γ L n).adv (.random Oracle.law) C ((board Q Γ L n).unanswered 4) B ≤ forgery L n (lower B)
/-- **A forger on real messages wins against the ideal signer**, but for the terms of the channels, of the engine and of the
checks. -/
def ToSigner : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n f
  (A : Adversary (Real (joined Q Γ L n) (suite f)) (Forgery τ)) m q, Z.Ok C → Q.names = 1 → Bounded f A m q →
  let B := lower (simulator 2 A)
  wireForgery f A ≤ total L n B m q ((IdealSigner.game Q.signer .message).chance (reduction Q C (reduce L n B)) + Q.checks) + wireCost f A
/-- **And so solvers for the engine's LWE problems and for ML-DSA-65's own problems.** The adversary makes `k` calls of the
oracles, and `M` steps and moves in the engine, its calls of the engine's `G` among them. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n f
  (A : Adversary (Real (joined Q Γ L n) (suite f)) (Forgery τ)) m q α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Bounded f A m q → (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) k) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → k + 5580 * M ≤ 2 ^ 256 →
  let B := lower (simulator 2 A); let D := reduction Q C (reduce L n B)
  let bound (signer : ℝ) := total L n B m q (signer + Q.extra k (10 * M)) + wireCost f A
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (10 * M) / 2 ^ 512))
/-- **In numbers.** At up to `2^62 + 2^55` runs, `2^22` starts of key generations and resharings at their first honest party, failed ones included, `2^72` messages and `2^190` calls of `G`, with
tags of 256 bits, the terms that are no advantages stay below `2^-68`, the factor below 1.0003, and the number of advantages against
the engine's LWE problems below `2^93`. The coordinator alone can spend the cap on starts, and the game then refuses them. Here `extra` bounds the scheme's added terms. The ideal signer's own terms lie inside
`IdealSigner.bound` and are not part of this figure. -/
def Small : Prop := ∀ (G : Engine.Setup) (Γ : EngineWire.Suite G) (L : Limits) (n m q : ℕ) (extra : ℝ), n ≤ 2 ^ 62 + 2 ^ 55 →
  L.tries ≤ 2 ^ 22 → Fintype.card Γ.Tag = 2 ^ 256 → m ≤ 2 ^ 72 → q ≤ 2 ^ 190 → extra ≤ 1 / 2 ^ 71 → let ν := naming L G
  128 * ν.cover.card / 2 ^ 294 + Engine.soundnessError n + Engine.factor n * (n * 2 ^ (-135 : ℝ) + extra) +
    EngineWire.guesses Γ m q + 1 / 2 ^ 149 ≤ 1 / 2 ^ 68 ∧
  Engine.factor n ≤ 1.0003 ∧ 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93
/-- **The scheme's added terms in `Secure` meet that premise** at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^190` calls
of the oracles and `2^190` other moves. -/
def Added : Prop := ∀ (Q : Caps) k M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 →
  k ≤ 2 ^ 190 → M ≤ 2 ^ 190 → Q.extra k (10 * M) ≤ 1 / 2 ^ 71
end MoulinUnaided.JoinedReal
