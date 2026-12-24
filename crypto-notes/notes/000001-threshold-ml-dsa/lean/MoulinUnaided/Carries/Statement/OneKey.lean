import MoulinUnaided.Carries.Statement.JoinedWhole
import MoulinUnaided.Statement.OneKey
/-! # `MoulinUnaided.Statement.OneKey`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. This file has no claim. -/
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Handle naming compileParts drawingParts)
open JoinedWhole (Want isBase Attacker)
open IdealSigner (Oracle)

variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α : Type}

/-- The protocol as `JoinedWhole` has it. An adversary makes the moves of this protocol. -/
abbrev closedC := JoinedWhole.joinedC Q T.wider L n
abbrev PlayerC (α : Type) := Adversary (Real (closedC Q T L n) T.suite) α
/-- The same protocol, where the engine's streams are left open. -/
@[reducible] def openedC : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closedC Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.linesC T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def boardC : Model (openedC Q T L n).onBoard := capped _ Q
variable {Q T L n}
/-- The same move. No move of the adversary reads a stream. -/
def upC : (x : Move (Real (closedC Q T L n) T.suite)) → Prog (Move (Real (openedC Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def liftedC (A : PlayerC Q T L n α) : Adversary (Real (openedC Q T L n) T.suite) α := fun w => (A w).via upC
/-- A goal of the game that reads the log alone. -/
def loggedC (win : Goal (openedC Q T L n).onBoard α) : LogGoal (openedC Q T L n) α :=
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
/-- The real game with all streams of honest pairs left open. This is the solver against the PRF. -/
def gameC (win : Goal (openedC Q T L n).onBoard α) (A : PlayerC Q T L n α) :=
  (openGame (boardC Q T L n) C (loggedC win) (liftedC A)).via (merged T)
/-- The chance to reach the goal, under a uniform key for each key name. -/
def chanceC (win : Goal (openedC Q T L n).onBoard α) (A : PlayerC Q T L n α) : ℝ :=
  (Env.random Oracle.law).Pr (Prod.fst <$> (gameC win A).serve (underKeys T.prf) fun _ => none)
variable (A : PlayerC Q T L n (Forgery τ))

/-- The adversary makes `k` calls of the oracles, `s` steps, `2^180` calls of the hash of commitments in the later rounds, and in the engine
`m` messages, `w` calls of `G` for a whole value and `p` small ones, at most. -/
structure BoundedC {α : Type} (A : PlayerC Q T L n α) (k s m w p : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls Move.isOracle k
  steps : ∀ x, (A x).Calls (· matches .step ..) s
  hashes : ∀ x, (A x).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
  messages : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false Want.isMessage) m
  whole : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false isWhole) w
  parts : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false isSmall) p
  caps : s ≤ 2 ^ 72 ∧ m ≤ R

end MoulinUnaided.OneKey
