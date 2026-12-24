import MoulinMajority.Sealed.Identify.Witness.IntrudeStatement
import MoulinMajority.Sealed.Identify.Named
/-! # A control for the claims on timely parties

The intruder of `Witness/IntrudeStatement` moves in run 1 here. It names nobody and gives no order in run 0, but it gives inputs to the
processes of the coordinator. So the run drops one premise of the first claim of `Identify/Values`, and two of the second, which also asks for room. Then an honest party is late
with no cause, and more sets fail with a finding than the rule allows where no member is corrupt or late. Such a run also wins both events of `Identify/Named` on the code with the log (in the proof it is the same run).

Limits are those of `Witness/IntrudeStatement`: the claims show a path and bound no chance from below, beyond 0. The run has no corrupt party, no request and no name. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games
variable {G : Setup} {V : Type}

/-- They answer a, and in run 1 give process 0 of each machine a reply to round 1 with the hash bad each time that inputs are due. -/
def knocking (D : Form G V) (a : Answer G) (bad : Dig) (x : Held G × Seen G V) : Net D (Answer G) :=
  if ∃ j, x.2.given j ≠ none then (fun _ => a) <$> (each G.n fun i => Sealed.tell D i 1 (.inr (.give 0 (.first 0 fun _ => bad)))) else pure a
/-- They win both events of `Identify/Values`, and meet both parts of `Cheaters.Spare` for each party. -/
def Knocks : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (g : (z : Moulin.Proof.Box.Ora) → z.Ans),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧ a.proc = (fun _ => 0) ∧
  (∀ bad j x, Leaves (fun y => j ∉ y.mute) (knocking D a bad x) ∧ Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (knocking D a bad x) 0) ∧
  ∀ o : (z : Oracle G) → Oracle.Ans G z, (∀ z, o (.inl z) = g z) → ∀ bad, bad ≠ o (.inr (.hash (.part 0 0 none))) →
    ∃ y ∈ (fixed o ((model D).play G.corrupt (loosely D dec (knocking D a bad) 1))).support,
    (∃ j ∉ G.corrupt, Late y.1 j ∧ ¬ Excused j (y.2.state j).1.1 y.2.log) ∧ Overrun ∅ y.1 y.2 ∧
      maxFailures (G.f y.1.1.committee) (#(G.members y.1.1.committee) - G.threshold y.1.1.committee) 0 < y.1.2.2.1.countP (·.2.Nonempty)
/-- The code with the log of names beside cheaters that keep no state and may move each process. -/
def looselyNaming {D : Form G V} (dec : Reader G) (act : Held G × Seen G V → Net D (Answer G)) (n : ℕ) : Threshold.Adversary (layered D) (Naming G) := fun z =>
  (namingCode dec n z).via fun
    | .inl x => call x
    | .inr x => do let y ← act x; x.2.salt.elim (pure y) fun _ => (fun v => { y with salt := v }) <$> sample (unif Dig)
/-- For cheaters that keep apart from the processes of the coordinator, this is the adversary of the claims. -/
def SameNaming : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (act : Held G × Seen G V → Net D (Answer G)) apart n z,
  looselyNaming dec act n z = Cheaters.naming ⟨Unit, fun _ => (), fun x s => (·, s) <$> act x, apart⟩ dec n z
/-- They win both events of `Identify/Named`. -/
def KnocksInRun : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (g : (z : Moulin.Proof.Box.Ora) → z.Ans), G.Ok ∧ Reads D dec ∧ Reported D ∧
  a.proc = (fun _ => 0) ∧ ∀ o : (z : Oracle G) → Oracle.Ans G z, (∀ z, o (.inl z) = g z) → ∀ bad, bad ≠ o (.inr (.hash (.part 0 0 none))) →
    ∃ y ∈ (fixed o ((model D).play G.corrupt (looselyNaming dec (knocking D a bad) 1))).support, Knocked y.1 y.2 ∧ Overrun y.1.1.2 y.1.1.1 y.2
end MoulinMajority.Sealed.Identify
