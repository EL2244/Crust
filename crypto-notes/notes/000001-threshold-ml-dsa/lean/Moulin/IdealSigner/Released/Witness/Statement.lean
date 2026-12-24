import Moulin.IdealSigner.Statement.Released
import Moulin.IdealSigner.Witness.Statement
/-! # The game with late approval can be played and won

These callers show that a message stays open to forgery after a commitment, after `v` and after a rejection, and that a release
closes its own message and no other. Three games with another rule in place of the released list serve as controls.

Each win is a blind guess of the commitment hash of one fixed signature, whose chance lies far below the floor `2^-198` of the
bound. So the callers test the game and the premises, and not the solvers' terms or the factor 2.545. How often an honest
attempt is released is not stated here. The verifier is Verify_internal, which takes any string as the message, the empty one
too. The code `asking` and `picking` and the caller `forger` are those of `Moulin/IdealSigner/Witness/Statement`. -/
noncomputable section
namespace Moulin.IdealSigner.Released.Witness
open Common Classical IdealSigner.Witness

/-- The game with the list `closed` in place of the released messages. -/
def gameBy (closed : State → Book → List (Bytes × Bytes)) (C : Caps) (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answer C σ.1 x σ.2.1)
    fun o σ => wins (call <| Oracle.hash ·) new o { σ.2.1 with log := closed σ.2.1 σ.2.2 }
/-- A wrong rule: one release closes every message that was committed to. -/
def all (σ : State) (B : Book) : List (Bytes × Bytes) := match B.released with | [] => [] | _ :: _ => σ.log
/-- A wrong rule: an attempt that has shown `v` and is then left closes every such message. -/
def seen (σ : State) (B : Book) : List (Bytes × Bytes) :=
  if ∀ b ∈ σ.blocks, ∀ j p c v, (b.2 j).stage ≠ .tested p c v then B.released else σ.log
/-- The fixed signature, with `z = 0` and no hints. -/
abbrev fixedSig : Sig := ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩

/-- The caller that commits to the empty message and then hands in a signature on it can win both games with late approval.
It wins neither of the first games. -/
def Forges : Prop := ∀ new, 0 < (game ⟨0, 1, 1⟩ new).chance (IdealSigner.Witness.forger []) ∧
  (IdealSigner.game ⟨0, 1, 1⟩ new).chance (IdealSigner.Witness.forger []) = 0
/-- A caller that opens an attempt on the empty message at the size `k`, tests it on the pick, sees `v`, leaves it and hands in the
fixed signature. -/
def leaver (k : Size) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let _ ← call (Call.block (0, k) 0); let w ← call (Call.commit (0, k) 0 [] 0 0)
  let p ← asking (picking (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (w.getD 0))
  let v ← call (Call.test (0, k) 0 (p.elim 0 Pick.c))
  pure ⟨if v.isSome then some ([], fixedSig) else none, []⟩
/-- It can win. Control: it never wins under the rule `seen`. -/
def Leaves : Prop := ∀ k new, 0 < (game ⟨0, 1, 1⟩ new).chance (leaver k) ∧ (gameBy seen ⟨0, 1, 1⟩ new).chance (leaver k) = 0
/-- A caller that runs the attempt to its release, and hands in the fixed signature if the verdict is `b`. -/
def finisher (k : Size) (b : Bool) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let _ ← call (Call.block (0, k) 0); let w ← call (Call.commit (0, k) 0 [] 0 0)
  let p ← asking (picking (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (w.getD 0))
  let _ ← call (Call.test (0, k) 0 (p.elim 0 Pick.c)); let z ← call (Call.release (0, k) 0)
  pure ⟨if z.map Option.isSome = some b then some ([], fixedSig) else none, []⟩
/-- It meets the premises of `Classical`. -/
def Meets : Prop := ∀ k b, Range ⟨0, 1, 1⟩ 2 ∧ (∀ i, Law.Calls Call.isOracle (finisher k b i) 35) ∧
  Sends Call.isOracle (finisher k b) 7 ∧ 35 + 7 ≤ 2 ^ 256
/-- It can win after a rejection. -/
def Rejected : Prop := ∀ k new, 0 < (game ⟨0, 1, 1⟩ new).chance (finisher k false)
/-- Control: it never wins after a response, and it does win there if a release closes nothing. -/
def Closed : Prop := ∀ k new, (game ⟨0, 1, 1⟩ new).chance (finisher k true) = 0 ∧
  0 < (gameBy (fun _ _ => []) ⟨0, 1, 1⟩ new).chance (finisher k true)
/-- A caller that commits to the empty message and then to `[0]`, runs the first attempt to its release, and after a response
hands in the fixed signature on `[0]`. -/
def twice (k : Size) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let _ ← call (Call.block (0, k) 0); let w ← call (Call.commit (0, k) 0 [] 0 0); let _ ← call (Call.commit (0, k) 1 [0] 0 0)
  let p ← asking (picking (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (w.getD 0))
  let _ ← call (Call.test (0, k) 0 (p.elim 0 Pick.c)); let z ← call (Call.release (0, k) 0)
  pure ⟨if z.map Option.isSome = some true then some ([0], fixedSig) else none, []⟩
/-- It can win, so a release closes its own message alone. Control: it never wins under the rule `all`. Both are shown
for the game on messages alone. -/
def Own : Prop := ∀ k, 0 < (game ⟨0, 1, 2⟩ .message).chance (twice k) ∧ (gameBy all ⟨0, 1, 2⟩ .message).chance (twice k) = 0
/-- A quantum adversary that plays as `finisher k false`, and then calls `H` on two points in equal superposition. -/
def player (k : Size) : Quantum.Attacker Unit Call Call.Reply Output where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start z := if z.2.1 0 = 0 then (√2)⁻¹ else 0
  tree i := Quantum.after (finisher k false i) fun o =>
    .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun y => .ret ((y 0).val : ZMod 2)) (.ret o)
/-- It meets the premises of `Quantum`, `AtStock` and `Figure`, and it can win. -/
def Plays : Prop := ∀ k, Range ⟨0, 1, 1⟩ 4096 ∧ (player k).Caps Call.isOracle 1 1 1 35 ∧ Sends Call.isOracle (player k).shadow 7 ∧
  1 + 35 + 64 * (7 + 2) ≤ 2 ^ 180 ∧ ∀ new, 0 < (game ⟨0, 1, 1⟩ new).chance (player k).shadow
/-- Control: at the smaller size, which sets the constant of `Rate`, the bound fails at 0.605. -/
def Tight : Prop := ¬ ∀ v, publicChance Size.small.row v ≤ 0.605
end Moulin.IdealSigner.Released.Witness
