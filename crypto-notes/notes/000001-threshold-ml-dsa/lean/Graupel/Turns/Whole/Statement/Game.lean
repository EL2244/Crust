import Graupel.Turns.Crew.Statement.Game
import Graupel.Turns.Whole.Statement.Protocol
/-! # Graupel with tokens in the security game for threshold signatures

The dealer is Graupel's at threshold f + 1, and in form 3 it also shares s1 modulo q at degree f. At most f parties are
corrupt from the start, and the caps on blocks and attempts are Graupel's. Commands, consent and oracles are those of
Graupel/Turns/Crew/Statement/Game. All that Graupel/Statement/Game lists as not modelled is not modelled here, and the
parties run this scheme alone on their records. As in Graupel the game runs 128 machines, and those numbered N or more
hold shares too. So the claims bound the number of all corrupt machines by f. The test on sizes that a party runs when it
loads its key is the premise Sizes.Fit of the claims. Steps are atomic: two steps of one party never overlap. The cap on
blocks counts at each party, so crews of 128 have 2 ^ 57 blocks.

There are two counts of signed messages. In the first, a message is signed once each honest party of one signer set has
approved it on one batch. In the second, each honest member of the crew has also sent its lock on the same view, openers
and values, for one attempt or more. This holds whether or not the attempt passed, and also if the members' builds gave
other values of LockHash. It is one round before the last message. Pass/Game counts later, once an attempt has passed with the true value and an accept. No
claim counts at the release of a share
of z. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
export Crew (types Oracle Oracle.Ans Oracle.dist holding asked Moment)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes)

/-- The dealer shares the opening key, and in form 3 also s1, by random polynomials of degree f, and draws a key for each
pair i ≤ j. The handle hashes the published values, the three sizes, the form and whether approvers are allowed. -/
def deal : Prog Graupel.Oracle Graupel.Oracle.Ans (Table × (Party → State E)) := do
  let κ ← keyGen; let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key))
  let b ← sample (unif (Fin Z.f → Vec 5 Fq))
  pure (κ.table, fun i => ⟨⟨i, Z.f + 1, Z.N, κ.table, F.hash (.inr (.key κ.table.toPublished Z)),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩,
    if Z.exact then modq κ.s.1 + ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • b k else 0, fun _ => .idle, fun _ => none⟩)
/-- How the calls of a party's code are answered. -/
def primitives (keys : Party → Key) : (x : Call E ⊕ Extra) → Prog Oracle Oracle.Ans (Two Call.Ans Extra.Ans x)
  | .inl (.oracle z) => call (Sum.inl z)
  | .inl (.hash x) => pure (F.hash (.inl x))
  | .inl (.prf j x) => pure (F.prf (keys j) (.inl x))
  | .inr (.mask q) => call (Sum.inr q)
  | .inr (.hash x) => pure (F.hash (.inr x))
  | .inr (.prf j x) => pure (F.prf (keys j) (.inr x))
  | .inr (.approval j x) => pure (F.approve (F.prf (keys j) (.inr (.approvalKey x.toDirection))) x)
/-- The input that a command or a message gives to a run. A party opens with consent if it lies in S and as a helper if
it does not. Messages cannot start a run. -/
def input (p : Secrets) : Command types ⊕ Input → Option Input
  | .inl (.other (.start t)) => some (.start t)
  | .inl (.sign ⟨h, S, msg, .opening rid I⟩) =>
      if h = holding Z.toSizes p.table.pk ∧ p.id ∈ S then some (.opening S rid I msg) else none
  | .inl (.other (.helping S msg rid I)) => if p.id ∉ S then some (.opening S rid I msg) else none
  | .inl (.sign ⟨h, S, msg, .approval rid D⟩) => if h = holding Z.toSizes p.table.pk then some (.approval S rid D msg) else none
  | .inl _ | .inr (.start _) | .inr (.opening ..) | .inr (.approval ..) => none
  | .inr x => some x
def scheme : Scheme types Oracle Oracle.Ans where
  In := Input
  Out := Output
  State := State E
  setup := (fun d => (d.1, d.2, ())) <$> (deal F Z).via fun z => call (Sum.inl z)
  card _ i := i
  given pub h := h = holding Z.toSizes pub.pk
  coins := pure ()
  step _ r x _ s := onOracles <| (input Z s.secrets x).elim (pure ((.refused, []), s)) fun x =>
    (fun y => ((y.1, []), y.2)) <$> (step Z s r x).via (primitives F s.secrets.keys)
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (Sum.inl (Graupel.Oracle.H x))) 55 pk msg σ

/-- The blocks that honest parties were asked to start, counted at each party. -/
def blocks (w : Log (scheme F Z)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.start t))) .. => t.extra.val + 1 | _ => 0).sum
/-- The attempts that honest parties were asked to open, each named by its batch and number. -/
def attempts (w : Log (scheme F Z)) : Set (Digest × Attempt) :=
  {x | ∃ i run c S msg I, w.Started i run c ∧ asked c = some (S, msg, x.1, I) ∧ x.2 ∈ I}
/-- Static corruption of at most f parties, at most 2 ^ 64 blocks and at most 2 ^ 60 attempts. -/
def model : Model (scheme F Z) where
  tolerates _ B := #B ≤ Z.f
  allows w i run x := let w' := w.add (.step i run x Output.refused [])
    blocks F Z w' ≤ 2 ^ 64 ∧ (attempts F Z w').ncard ≤ 2 ^ 60
abbrev Adversary (α : Type) := Threshold.Adversary (scheme F Z) α

variable (w : Log (scheme F Z))
/-- Party c approved the signers and the message of r on the batch rid: it had the consent, and its tests passed. The
attempts or members that the command names are not part of what is approved, so an approval toward no member counts, also
on an identifier that names no batch. -/
def Approved (rid : Digest) (c : Party) (r : Request types) : Prop := ∃ run aux y, y ≠ Output.refused ∧
  ((∃ I, aux = .opening rid I) ∨ ∃ D, aux = .approval rid D) ∧
  .step c run (.inl (.sign { r with aux := aux })) y [] ∈ w.events
/-- In one run on the batch rid, for the signers S and the message msg, member c sent its openers, its shares of v and its
locks on the inputs y: the view and the crew of the first round, the openers of the second and the values of the third. -/
def Finished (rid : Digest) (y : Crew.Inputs) (S : Finset Party) (msg : Bytes) (c : Party) : Prop :=
  ∃ run cmd I masked gates x x', asked cmd = some (S, msg, rid, I) ∧
    .step c run (.inl cmd) (Output.openers y.1 y.2.1 masked gates) [] ∈ w.events ∧
    .step c run (.inr (Input.openers y.2.2.1)) (Output.valueShares x) [] ∈ w.events ∧
    .step c run (.inr (Input.values y.2.2.2)) (Output.locks x') [] ∈ w.events
/-- Some member finished on the inputs y, for one attempt or more, and so did each honest member of their crew. -/
def Answered (rid : Digest) (y : Crew.Inputs) (S : Finset Party) (msg : Bytes) : Prop := (∃ a, (y.2.2.2 a).isSome) ∧
  (∃ c, Finished F Z w rid y S msg c) ∧ ∀ c ∈ y.2.1, ¬ w.Corrupt c → Finished F Z w rid y S msg c
/-- No request for the message reached the moment (TS-UF-4 in the hierarchy of Bellare, Tessaro and Zhu, for the request
that names a batch, a signer set and a message). At the moment answered the crew has also sent its locks. -/
def Unsigned : Moment → Log (scheme F Z) → Forgery types → Prop
  | .approved, w, f => ∀ rid, (model F Z).New w (Approved F Z w rid) false 4 f
  | .answered, w, f => ∀ rid y,
      (model F Z).New w (fun c r => Approved F Z w rid c r ∧ Answered F Z w rid y r.signers r.msg) false 4 f
/-- A valid signature on a message that does not count as signed. -/
def goal (moment : Moment) : Goal (scheme F Z) (Forgery types) := (model F Z).forged 4 (Unsigned F Z moment)
/-- The chance that A reaches a goal, with the parties of C corrupt. -/
def chance {α : Type} (win : Goal (scheme F Z) α) (C : Finset Party) (A : Adversary F Z α) : ℝ :=
  (model F Z).adv (.random Oracle.dist) C win A
/-- An honest member answered the openers in a run on a batch, a signer set and a message, and at that time some honest
approver of that set had approved, on that batch and set, no message with the same μ. It cannot occur if no approver is
allowed. -/
def barred {α : Type} : Goal (scheme F Z) α := fun _ g => do
  let w := g.log
  let named := w.events.filterMap fun
    | .step _ _ (.inl (.sign r)) .. => some r.msg | .step _ _ (.inl (.other (.helping _ msg ..))) .. => some msg | _ => none
  let μ ← named.mapM fun m => (m, ·) <$> digest (fun x => call (Sum.inl (Graupel.Oracle.H x))) w.pub.pk m
  pure (∃ c run cmd S msg rid I view A masked gates o x earlier, asked cmd = some (S, msg, rid, I) ∧
    .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events ∧
    .step c run (.inr (Input.openers o)) (Output.valueShares x) [] :: earlier <:+ w.events ∧ ∃ j ∈ S \ A, ¬ w.Corrupt j ∧
    ∀ m d, (msg, d) ∈ μ → (m, d) ∈ μ →
      ¬ Approved F Z ⟨w.pub, earlier⟩ rid j ⟨holding Z.toSizes w.pub.pk, S, m, .opening rid I⟩)
/-- A forgery at the second count in a run in which no member was barred. -/
def clean : Goal (scheme F Z) (Forgery types) := fun f g =>
  (fun a b => a ∧ ¬ b) <$> goal F Z .answered f g <*> barred F Z f g
end Graupel.Turns.Whole
