import MoulinMajority.Sealed.Identify.Forms
/-! # Identification under the sealed layer: parties that the cheaters did not name in this run

`Identify/Values` asks that the cheaters name a party on no branch of their program. Here a log holds the parties that their answers named in the run, and both
events read it. So the cheaters may choose at run time whom to name, and one error covers all honest parties that this run left unnamed. The log changes nothing
else, and a party that the cheaters spare stays out of it. The claims are stated for cheaters with a state and for cheaters that are one program, classical or quantum.
The error of the first claim has the classical figures of `Identify/Values` and the quantum figure of `Identify/Forms`, about 2^-60. The second claim has the error of
`FailedSetsBounded`, with the figures of `Identify/Statement` and `Identify/Alone`.

The cheaters give no order in run 0, to any party and on any branch, which asks more than `Spare`. Both events read run 0. By reading, the first claim needs the premise, since one
refused start of the cheaters in run 0 removes the excuse, and the second does not, since such orders only narrow its event. No claim states either. `RunZeroFree` gives cheaters that meet it, with the same chance for each event that leaves the run numbers unread (the
proof raises each number by 1). With no premise on run 0 this gives a weaker form of the first claim, `LateAnyRun`, for classical cheaters with a state: no refused order of anyone had cause.

Limits, beside those of `Identify/Values`, `Identify/Alone` and `Identify/Forms`. The log has no order: one name removes a party before and after it, for the whole life. It takes names
from each answer, also where the coordinator does not read them, and it is not proved that cheaters lose nothing by leaving these out. Where f = N - T, as at 17 of 25 and
86 of 128, and f members are corrupt, the second claim covers only runs that name no honest member. `Witness/KnockStatement` has a control on this log, and none for `NoCause`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The summary of the life, the parties that answers named, and the sums and tags that the coordinator read. -/
abbrev Naming (G : Setup) := (RunSummary G × Finset (Party G)) × List (Read G)
/-- Moves and questions pass, and the parties that an answer names join the log. -/
def noting : (x : Threshold.Move (layered D) ⊕ Sight G V) → Finset (Party G) → CoordCode D (Two Threshold.Move.Reply (fun _ => Answer G) x × Finset (Party G))
  | .inl x, l => .ask (.inl x) fun y => .ret (y, l)
  | .inr u, l => .ask (.inr u) fun a => .ret (a, l ∪ a.mute)
/-- The code of the coordinator with this log. -/
def namingCode (dec : Reader G) (n : ℕ) (z : Start D) : CoordCode D (Naming G) := (fun y => ((y.1.1, y.2), y.1.2.read)) <$> (coordCode dec n z).serve noting ∅
/-- This code beside cheaters with a state. -/
def Cheaters.naming (B : Cheaters D) (dec : Reader G) (n : ℕ) : Threshold.Adversary (layered D) (Naming G) := fun z =>
  Prod.fst <$> (namingCode dec n z).serve (fun
    | .inl x, s => .ask x fun y => .ret (y, s)
    | .inr x, s => do
      let y ← B.act x s
      x.2.salt.elim (pure y) fun _ => (fun v => ({ y.1 with salt := v }, y.2)) <$> sample (unif Dig)) (B.first z)
/-- Without the log these are the program and the code of the base files, and a spared party is never in the log. -/
def NamesDropped : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n z, B.joined dec n z = (fun y => (y.1.1, y.2)) <$> B.naming dec n z ∧
  (fun y => (y.1, y.2.read)) <$> coordCode dec n z = (fun y => (y.1.1, y.2)) <$> namingCode dec n z ∧ ∀ j, B.Spare j → Leaves (fun y => j ∉ y.1.2) (B.naming dec n z)
/-- The cheaters give no order in run 0, to any party. -/
def Cheaters.OffZero (B : Cheaters D) : Prop := ∀ j x s, Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (B.act x s) 0
/-- An order with the run number r gets the number f r. -/
def renumber (f : ℕ → ℕ) : (x : Threshold.Move (layered D)) → Prog (Threshold.Move (layered D)) Threshold.Move.Reply x.Reply
  | .step i r (.inr x) => call (R := Threshold.Move.Reply) (Threshold.Move.step (S := layered D) i (f r) (.inr x))
  | x => call (R := Threshold.Move.Reply) x
/-- The state of the game with the run numbers of orders struck from the log. -/
def unnumbered (g : Config (layered D)) : Config (layered D) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i _ (.inr x) o n => .step i 0 (.inr x) o n | e => e⟩, g.state, g.shared⟩
/-- All cheaters with a state give cheaters that meet the premise, with the same counts and the same chances. -/
def RunZeroFree : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (B : Cheaters D), ∃ B' : Cheaters D, B'.OffZero ∧ ∀ dec n,
  (∀ z q, (Law.Calls Threshold.Move.isOracle (B.naming dec n z) q → Law.Calls Threshold.Move.isOracle (B'.naming dec n z) q) ∧
    (Law.Calls (!·.isOracle) (B.naming dec n z) q → Law.Calls (!·.isOracle) (B'.naming dec n z) q)) ∧
  ∀ P : Naming G → Config (layered D) → Prop, (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y (unnumbered g))) (B.naming dec n) =
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y (unnumbered g))) (B'.naming dec n)
/-- An honest party that no answer of the run named is late, with no refusal or a first refusal that had no cause. -/
def Knocked (y : Naming G) (g : Config (layered D)) : Prop := ∃ j ∉ G.corrupt, j ∉ y.1.2 ∧ Late y.1.1 j ∧ ¬ Excused j (g.state j).1.1 g.log
def LateInRun : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec → B.OffZero →
  Grows v → v.Bounds Threshold.Move.isOracle (B.naming dec n) → Sends Threshold.Move.isOracle (B.naming dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (Knocked y g)) (B.naming dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
/-- An unnamed honest party is late, and no refused order to it in run 0 had cause. -/
def NoCause (y : Naming G) (g : Config (layered D)) : Prop := ∃ j ∉ G.corrupt, j ∉ y.1.2 ∧ Late y.1.1 j ∧
  ∀ x u, (.step j 0 (.inr x) (.nothing, none) [] :: u) <:+ g.log.events → ¬ Cause j (g.state j).1.1 u x
/-- With no premise on run 0. The event reads the log with all orders in run 0, those of the cheaters too. -/
def LateAnyRun : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M q, G.Ok → Reads D dec →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.naming dec n z) q) → Sends Threshold.Move.isOracle (B.naming dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (NoCause y (unnumbered g))) (B.naming dec n) ≤
    (Gains.counted q).collide 1 (own G M) (1 / 2 ^ 384) + (Gains.counted q).collide 1 (own G M) (1 / 2 ^ 512)
/-- The bound on failed sets for the corrupt parties and those that the run named. -/
def TimelyInRun : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → B.OffZero → Grows v →
  v.Bounds Threshold.Move.isOracle (B.naming dec n) → Sends Threshold.Move.isOracle (B.naming dec n) M → let c := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (Overrun y.1.2 y.1.1 g)) (B.naming dec n))
    (blameError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The program gives no order in run 0, on any branch. -/
def Avoids : Prog (Turn D) Turn.Reply (Answer G) → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids (k b)
  | .ask x k => (∀ j y, x ≠ .inl (.step j 0 (.inr y))) ∧ ∀ r, Avoids (k r)
/-- The chance of an event for one program under the coordinator with the log. -/
def chanceNaming (dec : Reader G) (n : ℕ) (A : Rogue D) (P : Naming G → Config (layered D) → Prop) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y g)) ((coordinating call (fun _ => sample (unif Dig)) (namingCode dec n)).run A)
def LateInRunAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v, G.Ok → Reads D dec → (∀ z, Avoids (A z)) → Capped A m v →
  let c := own G (m + coordMoves G n) + coordCalls G n
  chanceNaming dec n A Knocked ≤ v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)
def TimelyInRunAlone : Prop := ForAll fun G _ _ dec n A v c M => (∀ z, Avoids (A z)) → Near (chanceNaming dec n A fun y g => Overrun y.1.2 y.1.1 g)
  (blameError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
end MoulinMajority.Sealed.Identify
