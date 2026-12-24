import MoulinUnaided.Statement.Joined
import MoulinUnaided.Statement.Wire
/-! # Unaided Moulin on the lattice engine and on real messages

The joined protocol of `Joined` is here one protocol over channels, whose only other resource is the network of the engine
with the honest parties' code in it. `Common/Channels` then compiles the rounds after the final check to padded messages,
echoes with tags and hash commitments, as in `Wire`. A party refuses a request on a void attempt, and it takes messages only in runs that it has started.

*Ideal:* the channels, echoes, tosses and reference string of the engine's own rounds, the keys of pairs, and the pads of
nonces and of the shares of `s₁`. The adversary is classical. The term for the PRF is one advantage under many keys, and no claim here counts the keys. All else is as `Joined` and `Wire` list it. -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Outputs Crs Tossed World Top)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)

/-- What the engine has handed over, and the tosses. -/
abbrev Store := (Prep × Lives) × Tossed (Z.setup C R)
/-- What the engine's runs ask of the world around them: tosses, draws, and the hand-over of outputs. -/
def around : (x : Top (rest Q Z C R).face) → Store Z C R → Prog Oracle Oracle.Answer (x.Reply _ × Store Z C R)
  | .base (.inr (none, .toss ρ v)), w => if w.2.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .draw exact l, w => (·, w) <$> sample (l.pmf exact)
  | .enter v e, w => let t := taskOf v.key e.t; let b := w.1.1
    if Takes Q C b v.sid t then (fun f => (some (), ({ b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) },
      update w.1.2 v.sid (Live e.t (unlisted e.told))), w.2)) <$> sample (handed v (Engine.honestPart e))
    else pure (some (), w)
  | .base (.inl (.oracle z)), w => (·, w) <$> call z
  | .base (.inl (.step ..)), w | .base (.inl (.corrupt _)), w | .base (.inl (.ideal ..)), w
  | .base (.inr (some _, .toss ..)), w | .base (.inr (_, .final ..)), w => pure (none, w)
/-- A party fetches its outputs and asks whether an attempt is live. The adversary reads the string and moves in the engine. -/
inductive Want | fetch (sid : ℕ) (t : Task) (new : Bool) | live (sid : ℕ) (a : Slot) | crs
  | engine (y : Engine.Move (rest Q Z C R).face)
abbrev Want.Ans : Want Q Z C R → Type
  | .fetch .. => Option Fetched | .live .. => Prop | .crs => Crs (Z.setup C R) | .engine y => Option y.Reply
abbrev Steps' := Prog ((Oracle ⊕ Want Q Z C R) ⊕ Act rounds Val F) (Two (Two Oracle.Answer (Want.Ans Q Z C R)) (Act.Ans rounds))
/-- The calls of the scheme's steps. -/
def pass : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Steps' Q Z C R (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.inr (.fetch sid t new)) => .ask (.inl (.inr (.fetch sid t new))) .ret | .inl (.inr (.name ..)) => pure ()
def isBase : Engine.Move (rest Q Z C R).face → Bool | .base _ => true | _ => false
/-- The attempt that a command asks for. -/
def asked : Command τ ⊕ In → Option (ℕ × Slot) | .inl (.sign ⟨_, _, _, .attempt sid a⟩) => some (sid, a) | _ => none
/-- The joined protocol. A party also keeps the runs that it started. -/
@[reducible] def joined : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × World (Z.setup C R)) × Store Z C R
  Ask := Want Q Z C R
  Ans := Want.Ans Q Z C R
  setup := do pure ((), fun _ => (.init, ∅), (← Engine.draws Engine.crs, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x _ m := if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
    if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
      (fun r => (r.1, r.2, insert k m.2)) <$> (m.1.step i k x).via (pass Q Z C R)
    else pure ((none, []), m)
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> (protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0)
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q Z C R y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (ofCoins (Engine.answer (rules n) z.1.1 (Engine.real (rules n) z.1.1) y z.1.2)).serve (around Q Z C R) z.2
  verify := (protocol Q).verify
def board : Model (joined Q Z C R n).onBoard := capped _ Q

/-! ## From the protocol over the board to the game of `Joined` -/
/-- The log over the board, and the runs that parties started. -/
abbrev Book := Log (joined Q Z C R n).onBoard × (ℕ → Set ℕ)
/-- A move of the scheme's game, as a move of the game of `Joined`. -/
def below (x : Move (scheme Q)) : Prog (Engine.Move (rest Q Z C R).face) Engine.Move.Reply (Option x.Reply) :=
  call (Engine.Move.base (F := (rest Q Z C R).face) (Sum.inl x))
/-- Passes each move on, keeps the log and answers where a party refuses. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (joined Q Z C R n).onBoard) → Book Q Z C R n →
    Prog (Engine.Move (rest Q Z C R).face) Engine.Move.Reply (x.Reply × Book Q Z C R n)
  | .oracle z, w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below Q Z C R (.oracle z)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board Q Z C R n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> below Q Z C R (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> below Q Z C R (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q Z C R y then pure (some none, w) else (fun r => (some (some r), w)) <$> call y
    else pure (none, w)
variable {Q Z C R n}
def lower (B : Adversary (joined Q Z C R n).onBoard (Forgery τ)) : Attacker Q Z C R := fun i => Prod.fst <$>
  (B ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering Q Z C R n i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
variable (f : Functions) (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ))
/-- The chance of a forgery on the engine and on real messages. -/
def wireForgery : ℝ := (wired (board Q Z C R n)).adv (.random Oracle.law) C ((wired (board Q Z C R n)).unanswered 4) A
/-- The real game with the streams of honest pairs left open, on which the solvers for the PRF and the hash run. -/
def leftOpen := openGame (board Q Z C R n) C (onLog ((board Q Z C R n).unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)) A
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A) + 1 / 2 ^ 149
def Bounded : Prop := (∀ w, (A w).Calls (· matches .step ..) (2 ^ 72)) ∧ ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)

/-- **A forger against the protocol over the board wins the game of `Joined`** at least as often. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) B,
  (board Q Z C R n).adv (.random Oracle.law) C ((board Q Z C R n).unanswered 4) B ≤ forgery Q n (lower B)
/-- **A forger on real messages gives one in the game of `Joined`.** -/
def OnWire : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)),
  Bounded f A → wireForgery f A ≤ forgery Q n (lower (simulator 2 A)) + wireCost f A
/-- **A forger on the engine and on real messages wins against the ideal signer**, but for the terms of the channels, of
the engine and of the checks. -/
def WireToSigner : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f
  (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)), Z.Ok C → Q.names = 1 → Bounded f A →
  let B := lower (simulator 2 A)
  wireForgery f A ≤ total Q n B ((IdealSigner.game Q.signer .message).chance (reduction Q C (reduce Q n B)) + Q.checks) + wireCost f A
/-- **And so solvers for the engine's LWE problems and for ML-DSA-65's own problems.** The adversary makes `k` calls of the
oracles, and `M` steps and moves in the engine. -/
def WireSecure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f
  (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)) α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Bounded f A → (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) k) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → k + 2790 * M ≤ 2 ^ 256 →
  let B := lower (simulator 2 A); let D := reduction Q C (reduce Q n B)
  let bound (signer : ℝ) := total Q n B (signer + Q.extra k (5 * M)) + wireCost f A
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (5 * M) / 2 ^ 512))
end MoulinUnaided.Joined
