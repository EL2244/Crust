import Graupel.Turns.Keys.Statement.Tokens.Claim
import Graupel.Turns.Keys.Strong.Statement.Lists
/-! # After key generation: the strong and one-more forms with tokens and by turns

The claims are for forms 1 and 3 in the game of
Keys/Statement/Tokens/Game. An attempt excuses once each honest party of a signer set has approved the message on its batch
and the attempt meets the count. Its picked point is the ranked point μ ‖ w₁ at which the least honest member of the crew
reads the commitment hash in round R2. A list of signatures on one message wins by points if it holds a valid signature at a
point that no such attempt picked, or two different valid signatures at one point. It may hold invalid and repeated
signatures. A list of distinct valid signatures wins by one more if it is longer than the number of such attempts, each named
by its batch and number.

The bounds are those of Keys/Statement/Tokens/Claim plus the advantage against MSIS, over other reductions, at 11 more calls
of the hash for each listed signature by points and 7 by one more. The premises, caps and limits are those of that file. By
points an attempt excuses its point, also if no response has left, and by one more it excuses one signature at any point. At
the count by answered attempts a rejected attempt and a false value excuse too, which makes about twice as many. One approval
can cover 56 attempts of a batch. The list holds decoded triples, each of which has one string (Fips204.Main.canonical).
No claim states these forms for the dealt key with no change, or for a dealer that works from seeds.

For lists of up to 2 ^ 61 signatures the figures are those of that file to one decimal (computed). No claim here gives a bound for a real key generation. Not
covered: marks by the commitment hash, random
functions in place of the PRF, and all that the file named above leaves out. No claim derives the one-more form from the
form by points. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.OneMore (unpack)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole (tokensBound quantumTokensBound pairPrf)
open WithTokens (Shift Caller)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α : Type}

/-! ## The goals -/
section
variable (l : List Whole.Pass.Entry) (w : Log (Whole.scheme F Z)) (h : Threshold.Holding Crew.types) (msg : Bytes)
/-- The attempt that z names excuses, on the batch rid, the inputs y and the signer set S. -/
def Excuses (rid : Digest) (y : Crew.Inputs) (z : Context) (S : Finset Party) : Prop := (Whole.model F Z).Trivial w
  (fun c r => r.signers = S ∧ Whole.Approved F Z w rid c r ∧ Whole.Pass.Passed F Z l w rid y z S msg) false h msg 4
/-- The number of attempts that excuse. -/
def excused : ℕ := Set.ncard {x : Digest × Attempt | ∃ y z S, z.attempt = x.2 ∧ Excuses F Z l w h msg x.1 y z S}
/-- The signer set, the message and the batch on which party c opened in this run, with its view and its crew. -/
def openedAt (c : Party) (run : ℕ) : Option (Finset Party × Bytes × Digest × Digest × Finset Party) := w.events.findSome? fun
  | .step c' run' (.inl cmd) (.openers view A ..) _ =>
      if c' = c ∧ run' = run then (Crew.asked cmd).map fun x => (x.1, x.2.1, x.2.2.1, view, A) else none
  | _ => none
/-- The bodies that party c accepted for the batch rid. -/
def bodiesOf (c : Party) (rid : Digest) : Option Bodies :=
  (w.events.findSome? fun
    | .step c' run _ (.commitments rid' _) _ => if c' = c ∧ rid' = rid then some run else none
    | _ => none).bind fun run => w.events.findSome? fun
      | .step c' run' (.inr (.bodies x)) .done _ => if c' = c ∧ run' = run then some x else none
      | _ => none
end
/-- The point μ ‖ w₁ that round R2 picks for attempt a of the crew A. -/
def pointOf (B : Mat) (μ : Bytes) (A : Finset Party) (rid : Digest) (x : Bodies) (u : Attempt → ByParty Opener) (a : Attempt) :
    Code E (Option Bytes) :=
  openAll A (fun j u => oracle (.wCommit rid a j u)) (x a).2 (u a) >>= fun
    | none => pure none
    | some streams => do
      let y := rankedPoints B μ (Graupel.widen (Whole.drop #A) ((x a).1 - ∑ j ∈ A, (streams j).getD 0))
      let v ← each 16 fun j => shake (y j)
      let c ← each 16 fun j => sampleInBall <$> shake (take 48 (v j))
      pure ((firstGood c).map y)
/-- The picked points of the attempts that excuse, computed again from the log at the least honest member of each crew. -/
def picked (l : List Whole.Pass.Entry) (w : Log (Whole.scheme F Z)) (h : Threshold.Holding Crew.types) (msg : Bytes) :
    Prog Crew.Oracle Crew.Oracle.Ans (List Bytes) := Prog.via (fun y => Whole.primitives F (fun _ => 0) (.inl y)) do
  let μ ← digest shake w.pub.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.openers u)) (.valueShares _) _ => (openedAt F Z w c run).elim (pure []) fun (S, m, rid, view, A) =>
        (bodiesOf F Z w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap p) <$> each 56 fun a =>
          if m = msg ∧ IsLeast {j | j ∈ A ∧ ¬ w.Corrupt j} c ∧ ∃ v' z, z.attempt = a ∧ Excuses F Z l w h msg rid (view, A, u, v') z S
          then pointOf w.pub.A μ A rid x u a else pure none
    | _ => pure []
/-- Graupel's oracles among those of the game. -/
abbrev ora (z : Oracle) : Prog Crew.Oracle Crew.Oracle.Ans z.Ans := call (Sum.inl z)
abbrev Listed := Many Crew.types.Aux Crew.types.Mark
/-- Under a protected key, the list holds a valid signature at a point that is not picked, or two different valid signatures
at one point. -/
def byPoints : Whole.Pass.Aim F Z Listed := fun l (h, msg, L) g => do
  let m ← L.mapM fun s => do
    let ok ← (Whole.scheme F Z).verify g.log.pub h.key msg s
    let r ← recompute (fun y => ora (.H y)) h.key msg s
    pure (s, ok, r.1 ++ w1Encode r.2.1)
  let p ← picked F Z l g.log h msg
  pure ((Whole.model F Z).Protects g.log true h ∧
    ((∃ e ∈ m, e.2.1 ∧ e.2.2 ∉ p) ∨ ∃ e ∈ m, ∃ e' ∈ m, e.2.1 ∧ e'.2.1 ∧ e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2))
/-- More distinct valid signatures than there are attempts that excuse. -/
def oneMore : Whole.Pass.Aim F Z Listed := fun l => (Whole.model F Z).oneMore (excused F Z l)
/-- The key is protected and no member was barred, and the string holds a commitment w₁ whose point is not picked, or more
signatures than there are attempts that excuse. The reduction to the PRF returns this test. -/
def beyond : Whole.Pass.Aim F Z (Forgery Crew.types) := fun l f g => do
  let μ ← digest (fun y => ora (.H y)) g.log.pub.pk f.msg
  let p ← picked F Z l g.log f.origin f.msg
  pure ((Whole.model F Z).Protects g.log true f.origin ∧ ¬ (← Whole.barred F Z f g) ∧
    ((∃ e ∈ unpack f.sig.ct, μ ++ w1Encode e.1 ∉ p) ∨ excused F Z l g.log f.origin f.msg < (unpack f.sig.ct).length))

/-! ## The reductions -/
/-- The first layers: by one more, and by points. -/
def packs (n : ℕ) := packing Shift (Whole.scheme F Z) o ora n
def sifts (n : ℕ) := sifting Shift (Whole.scheme F Z) o ora n
/-- The reduction to MSIS. Its dealer is that of the game, for the given seed of the matrix. -/
def msis (n : ℕ) := toMsis o ora n C (Whole.model F Z) (fun ρ => { WithTokens.dealt F Z C with deal := do
    let κ ← (keysAt ρ).via ora; let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key))
    let b ← sample (unif (Fin Z.f → Vec 5 Fq))
    pure (κ, Whole.Pass.dealt F Z κ a K b, ()) }) fun a => fun
  | .inl (.expandA ρ) => if ρ = a.1 then pure a.2 else call (Sum.inr (Sum.inl (Oracle.expandA ρ)))
  | z => call (Sum.inr z)
section
variable (P : Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) α (Whole.Given E) (Reply o (Whole.Moves F Z) Shift)
  (Forgery Crew.types))
/-- The layers of Keys/Statement/Tokens below the first layer P: down to the ideal signer, with a uniform table, and with fresh
blocks. -/
def carried (raised : Sign.Output) := ((((((P.comp (WithTokens.toWide F Z o C)).comp (WithTokens.control F Z o C)).comp
  (WithTokens.toHanded F Z o C)).comp (WithTokens.toHeld E Z o C)).comp (WithTokens.toSign E Z o C)).comp (WithTokens.ownMasks o)).comp
  (WithTokens.toTokens o raised)
def tableless (raised : Sign.Output) := (carried F Z o C P raised).comp (WithTokens.toCore o)
def freshBlocks (raised : Sign.Output) := (tableless F Z o C P raised).comp (WithTokens.toInner o)
/-- The solvers below P. -/
def keyed := P.comp (WithTokens.toPairPrf F Z o C (beyond F Z))
def colliding := P.comp (WithTokens.toCollision F Z o C)
def opening := (carried F Z o C P flag).comp (toOpening (· = flag) o)
def circling := (carried F Z o C P flag).comp (toCircular (· = flag) o)
def generating := (tableless F Z o C P flag).comp (toBlocks o (· = flag))
def locking (m : Fin 5) := ((freshBlocks F Z o C P flag).comp (toLock o (· = flag))).comp (Lock.reduction (Sign.setup caps engine) m)
def forging := (freshBlocks F Z o C P none).comp (toForger o)
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Caller F Z o α)
set_option exponentiation.threshold 600 in
/-- A bound f on the terms below P, with x at the reduction to the generator, y at the forger and more beside the PRF. -/
def limit (f : ℝ → ℝ → ℝ → ℝ) (more : ℝ) : ℝ :=
  f (advantage (pairPrf F) ((keyed F Z o C P).run A ()) + Whole.collision F ((colliding F Z o C P).run A ()) + more)
    (advantage (WithTokens.openingLwe o) ((opening F Z o C P).run A ()) + advantage (WithTokens.circular o) ((circling F Z o C P).run A ()) +
      x ((generating F Z o C P).run A ()) + ∑ m, advantage lockLwe ((locking F Z o C P m).run A ()) + 2 ^ (-131.9 : ℝ))
    (2 ^ (1.21 : ℝ) * y ((forging F Z o C P).run A))
end

/-! ## The claims -/
/-- For each form: the goal, the first layer and the reduction to MSIS. -/
def _root_.Graupel.Turns.Keys.Strong.Form.goal : Form → Whole.Pass.Aim F Z Listed
  | .points => byPoints F Z | .more => oneMore F Z
def _root_.Graupel.Turns.Keys.Strong.Form.first (n : ℕ) : Form → Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) Listed (Whole.Given E)
    (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types)
  | .points => (sifts F Z o n).comp (packs F Z o n) | .more => packs F Z o n
def _root_.Graupel.Turns.Keys.Strong.Form.solver (n : ℕ) : Form → Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) Listed (Rho × Mat) (fun _ : Bytes => Out)
    (Vec 5 Fq × Vec 6 Fq)
  | .points => (sifts F Z o n).comp (msis F Z o C n) | .more => msis F Z o C n
/-- Against a classical adversary that lists at most n signatures, with approvers and on a key that allows none. -/
def Unforgeable : Prop := ∀ (form : Form) (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party) (ε : ℝ) (A : Caller F Z o Listed) (qH M n : ℕ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε → Bounded o A qH M → (∀ i, Leaves (·.2.2.length ≤ n) (A i)) →
  let bound (more : ℝ) := World.rom.msis65 ((form.solver F Z o C n).run A) +
    limit F Z o C (form.first F Z o n) x y A (tokensBound (Whole.calls (qH + form.calls * n) M) (c.error ε)) more
  WithTokens.chance F Z o C c.test (form.goal F Z) A ≤ bound (WithTokens.approving F Z o C A qH M) ∧
  (Z.approvers = false → WithTokens.chance F Z o C c.test (form.goal F Z) A ≤ bound 0)
abbrev Attacker := Quantum.Attacker (Whole.Given E) _ (Reply o (Whole.Moves F Z) Shift) Listed
/-- The bound in the quantum random oracle model, with the terms of the classical shadow. As for plain forgery, it bounds
these forms only on a key that allows no approvers, where the chance of the goal barred is 0. -/
def QuantumUnlessBarred : Prop := ∀ (form : Form) (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party) (ε : ℝ) (B : Attacker F Z o) (q d h M n : ℕ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε → B.Caps (isOracle o) 1 q d h →
  (∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow i)) →
  let A : Caller F Z o Listed := B.shadow
  WithTokens.chance F Z o C c.test (form.goal F Z) A ≤ WithTokens.chance F Z o C Opens (WithTokens.barred F Z) A +
    (World.rom.msis65 ((form.solver F Z o C n).run A) + limit F Z o C (form.first F Z o n) x y A
      (quantumTokensBound (d * q + Whole.calls (q + (h + form.calls * n)) M) (c.error ε)) 0)
/-- The calls of the reductions. Lean counts no gates, time or memory. The uncounted work is that of
Keys/Statement/Tokens/Claim and of Graupel/Statement/Strong/Release/Costs. -/
def Costs : Prop := ∀ (form : Form) (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)
  (A : Caller F Z o Listed) (qH M n : ℕ), Bounded o A qH M → let P := form.first F Z o n
  (∀ a, Asks ((form.solver F Z o C n).run A a) 0) ∧ Asks ((keyed F Z o C P).run A ()) (2 ^ 13 * M) ∧
  Asks ((opening F Z o C P).run A ()) 1 ∧ Asks ((circling F Z o C P).run A ()) 1 ∧ Asks ((generating F Z o C P).run A ()) (2 ^ 64) ∧
  (∀ m, Asks ((locking F Z o C P m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  Standard.Few (forging F Z o C P) (generating F Z o C P) A (qH + (2 ^ 24 * (M + 2) + 2 * form.calls * n)) ∧
  ∀ i, Asks ((forging F Z o C P).run A i) (qH + (2 ^ 24 * (M + 2) + 2 * form.calls * n))
/-- The counts of each reduction as a quantum program. -/
def Lifted : Prop := ∀ (form : Form) (E : Evaluator) (F : Whole.Primitives E) Z o C (B : Attacker F Z o) (q d h M n : ℕ),
  B.Caps (isOracle o) 1 q d h → (∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M) →
  let P := form.first F Z o n; let own := 2 ^ 24 * (M + 2) + 2 * form.calls * n
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) Listed I R α)
    (mark : Bool) (k m : ℕ) : Prop := ∀ a, Lifts L (fun _ => mark) B a k q d (own + k * h) m
  (Row (form.solver F Z o C n) false 1 0 ∧ Row (keyed F Z o C P) false 1 (2 ^ 13 * M) ∧ Row (colliding F Z o C P) false 1 0 ∧
    Row (opening F Z o C P) false 2 1 ∧ Row (circling F Z o C P) false 2 1 ∧ Row (generating F Z o C P) false 2 (2 ^ 64) ∧
    (∀ m, Row (locking F Z o C P m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forging F Z o C P) true 2 0 ∧
    ∀ a k m, (capped (served (forging F Z o C P) B) (fun _ => true) a k m).Meets (fun _ => false)
      (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (forging F Z o C P) (generating F Z o C P) B q d (own + 2 * h)
end Graupel.Turns.Keys.Strong.Tokens
