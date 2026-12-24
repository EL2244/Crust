import Graupel.Turns.Keys.Statement.FormZero
import Graupel.Turns.Keys.Strong.Statement.Plain
/-! # After key generation: the strong and one-more forms of Graupel by turns in form 0

The game is that of Keys/Statement/FormZero. An
attempt excuses once each honest party of a signer set has approved the message on its batch and the attempt meets the count.
Its picked point is the ranked point μ ‖ w₁ at which the least honest member of the crew reads the commitment hash in the
second online round. The two goals are as in Tokens, in this folder.

The wrapper of FormZero reduces each form to the same form of Graupel at threshold f + 1 (Plain). It adds the terms of
FormZero, and the term for searches counts 2 ^ 14 more calls for each message, since the goal reads the commitments again.
So the bound has one term on MSIS and 11 or 7 more calls of the hash for each listed signature. After the ideal key
generation nine of its terms draw from the adversary's sampler, that on MSIS among them. For lists of up to 2 ^ 61 signatures
it is 2 ^ (-125.56) in the setting of FormZero (computed).
The premises, caps and limits are those of FormZero and Plain. So no claim here gives a bound for a real key
generation, and quantum calls, seeded dealers and marks by the commitment hash are not covered. By points an attempt excuses
its point, and by one more it excuses one signature at any point. At the count by answered attempts a rejected attempt and a
false value excuse too, which makes about twice as many. One approval can cover 56 attempts of a batch. No claim states these forms for the dealt key with no change. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Finset Function Common Common.Threshold
open Graupel.Turns.Crew (Sizes barred pairPrf approvalPrf search namedPair directions)
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Test Opens)
open Graupel.Release (Entry)
open FormZero (dealt noting wrapping)
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) {α : Type}

/-! ## The goals -/
section
variable (l : List Entry) (w : Log (Crew.scheme F Z)) (h : Threshold.Holding Crew.types) (msg : Bytes)
/-- The attempt that z names excuses, on the batch rid, the inputs y and the signer set S. -/
def Excuses (rid : Digest) (y : Crew.Inputs) (z : Context × Context) (S : Finset Party) : Prop := (Crew.model F Z).Trivial w
  (fun c r => r.signers = S ∧ Crew.Approved F Z w rid c r ∧ Crew.Pass.Passed F Z l w rid y z S msg) false h msg 4
/-- The number of attempts that excuse. -/
def excused : ℕ := Set.ncard {x : Digest × Attempt | ∃ y z S, z.1.attempt = x.2 ∧ Excuses F Z l w h msg x.1 y z S}
/-- The signer set, the message and the batch on which party c opened in this run, with its view and its crew. -/
def openedAt (c : Party) (run : ℕ) : Option (Finset Party × Bytes × Digest × Digest × Finset Party) := w.events.findSome? fun
  | .step c' run' (.inl cmd) (.openers view A ..) _ =>
      if c' = c ∧ run' = run then (Crew.asked cmd).map fun x => (x.1, x.2.1, x.2.2.1, view, A) else none
  | _ => none
/-- The bodies that party c accepted for the batch rid. -/
def bodiesOf (c : Party) (rid : Digest) : Option Bodies :=
  (w.events.findSome? fun
    | .step c' run _ (.other (.commitments rid' _)) _ => if c' = c ∧ rid' = rid then some run else none
    | _ => none).bind fun run => w.events.findSome? fun
      | .step c' run' (.inr (.bodies x)) (.other .done) _ => if c' = c ∧ run' = run then some x else none
      | _ => none
end
/-- The picked points of the attempts that excuse, computed again from the log at the least honest member of each crew. -/
def picked (l : List Entry) (w : Log (Crew.scheme F Z)) (h : Threshold.Holding Crew.types) (msg : Bytes) :
    Prog Crew.Oracle Crew.Oracle.Ans (List Bytes) := Prog.via (fun y => Crew.primitives F (fun _ => 0) (.inl y)) do
  let μ ← digest shake w.pub.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.openers u)) (.other (.valueShares _)) _ => (openedAt F Z w c run).elim (pure []) fun (S, m, rid, view, A) =>
        (bodiesOf F Z w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap p) <$> each 56 fun a =>
          if m = msg ∧ IsLeast {j | j ∈ A ∧ ¬ w.Corrupt j} c ∧ ∃ v' z, z.1.attempt = a ∧ Excuses F Z l w h msg rid (view, A, u, v') z S
          then Release.Marks.pointOf w.pub.A μ A rid x u a else pure none
    | _ => pure []
abbrev Listed := Many Crew.types.Aux Crew.types.Mark
abbrev Aim (α : Type) := List Entry → Goal (Crew.scheme F Z) α
/-- Under a protected key, the list holds a valid signature at a point that is not picked, or two different valid signatures
at one point. -/
def byPoints : Aim F Z Listed := fun l (h, msg, L) g => do
  let m ← L.mapM fun s => do
    let ok ← (Crew.scheme F Z).verify g.log.pub h.key msg s
    let r ← recompute (fun y => call (R := Crew.Oracle.Ans) (Sum.inl (Oracle.H y))) h.key msg s
    pure (s, ok, r.1 ++ w1Encode r.2.1)
  let p ← picked F Z l g.log h msg
  pure ((Crew.model F Z).Protects g.log true h ∧
    ((∃ e ∈ m, e.2.1 ∧ e.2.2 ∉ p) ∨ ∃ e ∈ m, ∃ e' ∈ m, e.2.1 ∧ e'.2.1 ∧ e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2))
/-- More distinct valid signatures than there are attempts that excuse. -/
def oneMore : Aim F Z Listed := fun l => (Crew.model F Z).oneMore (excused F Z l)
def goal : Form → Aim F Z Listed | .points => byPoints F Z | .more => oneMore F Z
abbrev Caller (α : Type) := Player o (Crew.scheme F Z) Change α
/-- The chance that A reaches the goal win, whole and with the response on request. -/
def chance (test : Test E) (win : Aim F Z α) : Caller F Z o α → ℝ := (dealt F Z C).chance o C (Crew.model F Z) (noting F Z test) win
def chanceHeld (test : Test E) (win : Aim F Z α) := let W := Crew.Held.rule F Z
  ((dealt F Z C).held W).chance o C (W.model (Crew.model F Z)) (Noting.held W (noting F Z test)) fun l => W.goal (win l)
abbrev relay := Keys.relay (dealt F Z C) o (Crew.Held.rule F Z) (α := Listed)

/-! ## The reductions -/
def toPairPrf (win : Aim F Z α) := let L := Crew.toPairPrf F Z C (barred F Z)
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr z)) () L.host (noting F Z Opens)
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via fun z => call (Sum.inr z)) false
def toApprovalPrf (win : Aim F Z α) := let L := Crew.toApprovalPrf F Z C (barred F Z)
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr (Sum.inl z))) () L.host (noting F Z Opens)
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via fun z => call (Sum.inr (Sum.inl z))) false
/-- The adversary against Graupel at threshold f + 1. It passes the list on, and it moves the message as Crew.toGraupel does. -/
def wrapped (A : Caller F Z o Listed) : Plain.Caller F.toPrimitives (Z.f + 1) Z.N o Graupel.Many :=
  (wrapping F Z o C fun (a : Listed) g => (fun f => (f.origin, f.msg, a.2.2)) <$>
    (Crew.toGraupel F Z C).last ⟨a.1, a.2.1, ⟨[], 0, fun _ => false⟩⟩ g).run A
/-- The chance that the wrapper's list holds a collision of the hash, in Graupel's game with random functions. -/
def advCollision (A : Caller F Z o α) : ℝ := collision F.toPrimitives ((FormZero.random F Z o C).run ((wrapping F Z o C fun _ g =>
  pure ((g.2.hashed ×ˢ g.2.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)).run A) ())
/-- The reduction of Graupel's game to the PRF, around the wrapper. -/
def keyed (form : Form) (A : Caller F Z o Listed) :=
  (Plain.toPrf F.toPrimitives (Z.f + 1) Z.N o C (Plain.goal F.toPrimitives (Z.f + 1) Z.N form)).run (wrapped F Z o C A) ()
/-- The terms that the step to Graupel adds. -/
def added (form : Form) (A : Caller F Z o Listed) (qH M : ℕ) : ℝ :=
  advantage (pairPrf F) ((toPairPrf F Z o C (goal F Z form)).run A ()) +
    advantage (approvalPrf F) ((toApprovalPrf F Z o C (goal F Z form)).run A ()) + advCollision F Z o C A +
    search (qH + 2 ^ 14 * M) M + advantage (prf F.toPrimitives) (keyed F Z o C form A)

/-! ## The claims -/
/-- Each adversary at a pass gives one against the same form of Graupel at a true release, with a list of the same length. -/
def FromGraupel : Prop := ∀ (form : Form) (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party)
  (A : Caller F Z o Listed) (qH M : ℕ), Bounded o A qH M → let B := wrapped F Z o C A; let G := F.toPrimitives
  Bounded o B (qH + 2 ^ 15 * (M + 1)) M ∧ (∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → ∀ i, Leaves (·.2.2.length ≤ n) (B i)) ∧
  chance F Z o C Opens (goal F Z form) A ≤
    added F Z o C form A qH M + Plain.chance G (Z.f + 1) Z.N o C Opens (Plain.goal G (Z.f + 1) Z.N form) B
/-- The relay has the chance of A in the whole form, with no more oracle calls or messages and no longer list. -/
def Relays : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) Z o C A,
  (∀ form test, chanceHeld F Z o C test (goal F Z form) A = chance F Z o C test (goal F Z form) ((relay F Z o C).run A)) ∧
  (∀ qH M, BoundedHeld o _ A qH M → Bounded o ((relay F Z o C).run A) qH M) ∧
  ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → ∀ i, Leaves (·.2.2.length ≤ n) ((relay F Z o C).run A i)
/-- The bound for A, with Graupel's terms read at the wrapped adversary. -/
def limit (form : Form) (n : ℕ) (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (ε : ℝ) (qH M : ℕ)
    (A : Caller F Z o Listed) : ℝ := added F Z o C form A qH M + Plain.limit F.toPrimitives (Z.f + 1) Z.N o C form n x y
  (Graupel.bound (calls (qH + 2 ^ 15 * (M + 1) + form.calls * n) M) ε) (wrapped F Z o C A)
/-- Against a classical adversary that lists at most n signatures, at each count, whole and on request. -/
def Unforgeable : Prop := ∀ (form : Form) (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ) (qH M n : ℕ),
  Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε →
  (∀ A, Bounded o A qH M → (∀ i, Leaves (·.2.2.length ≤ n) (A i)) →
    chance F Z o C c.test (goal F Z form) A ≤ limit F Z o C form n x y (c.error ε) qH M A) ∧
  ∀ A, BoundedHeld o _ A qH M → (∀ i, Leaves (·.2.2.length ≤ n) (A i)) →
    chanceHeld F Z o C c.test (goal F Z form) A ≤ limit F Z o C form n x y (c.error ε) qH M ((relay F Z o C).run A)
/-- The calls of the three reductions to a PRF, with the counts of FormZero.Costs. The counts of Graupel's solvers are those
of Plain.Costs, read at the wrapped adversary. The three reductions run the goal on the whole list, with no cut at n. So each
makes up to 7 hashes for each signature and 8,960 oracle calls for each step in the log, tests pairs of signatures, and scans
the log for the attempts that excuse. No claim counts this work (see Graupel/Statement/Strong/Release/Costs). -/
def Costs : Prop := ∀ (form : Form) (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party)
  (A : Caller F Z o Listed) (qH M : ℕ), Bounded o A qH M →
  let pairs := (toPairPrf F Z o C (goal F Z form)).run A (); let approvals := (toApprovalPrf F Z o C (goal F Z form)).run A ()
  Asks pairs (2 ^ 14 * M) ∧ Law.Calls (fun c => ¬ (c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2)) pairs 0 ∧ Asks approvals (2 ^ 7 * M) ∧
    Law.Calls (fun x => ¬ (x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi))) approvals 0 ∧
    Leaves (#· ≤ 16256) (directions approvals) ∧ Asks (keyed F Z o C form A) (2 ^ 14 * (M + 2))
end Graupel.Turns.Keys.Strong.Zero
