import MoulinUnaided.Statement.Released
import MoulinUnaided.Statement.Joined
/-! # Late approval on the lattice engine

The game of `Joined`, where a party notes its release at round 4 as in `Released`. A message counts as signed if each honest signer
of one request sent round 4 for one and the same commitment hash, and these with the corrupt parties reach the threshold. It counts
only then (`unreleased`, at the highest level). The engine, the hand-over of its outputs, the reduction and the engine's terms are
those of `Joined`. So are its lists of what is ideal, what is more than the protocol gives and what is less, but not the files to which they point. The adversary is classical, corruption is
static, all committees are fixed before the game, the later rounds run over the board, there is one key generation, and a request
names one attempt. `Stronger` shows that each win in the game of `Joined` is a win here. `Witness/ReleasedJoined` shows, with two honest
parties, no corrupt party and no resharing, that the goal can be reached, that an honest run signs, and that the goal differs from that of `Joined`.

*Limits, as in `Released`.* Round 4 counts also if the hidden test rejects the attempt, or if a party got false replies before it.
No move models consent: the command `sign` starts the attempt, and the step of round 4 stands for the consent. Attempts that
nobody approves count toward the cap of `2^60`, so the coordinator alone can spend it. A second signature on a signed message is
no forgery. One limit of `Released` is gone: the parties draw their wide masks from their table sampler, and `Engine.factor` pays for
the step to the exact Gaussians of the functionality.

*No late form.* This form is not joined to `ReleasedWire`, so no claim has late approval on the lattice engine and on real messages
together. The forms with quantum adversaries (`JoinedQuantum`, `JoinedQuantumWire`), many keys (`JoinedMany`), real messages
(`JoinedWire`), keys from a KEM (`JoinedKeys`) and the engine's real messages and matrices (`JoinedReal`, `JoinedWhole`) count a message as signed from round 1.

*Range.* The claims cover `2^60` attempts and `2^61` batches. The factor 2.545 of late approval multiplies the advantage of the
solvers for ML-DSA-65's problems in both endings, under the power `(511/512)(1 - 1/α)` of the ideal signer. It does not multiply
the engine's terms. `Figure` gives the bound in numbers. The premises also admit sizes at which it passes 1, such as `n = 2^131` runs
(`Witness/ReleasedSizes`).

*Solvers.* The engine's solvers run the whole game, and their calls and work are not counted. They decide the goal, which
quantifies over all commitment hashes, requests and holdings. Those that the log names suffice (`Witness.Late.InLog`), and the finite
search over them is not written. -/
noncomputable section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Moulin Classical
open IdealSigner (Oracle)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

/-- The scheme's answer to a move, with the notes of late approval in the reply and in the log. -/
def answer : (x : Move (scheme Q)) → Config (scheme Q) → Prog Oracle Oracle.Answer (x.Reply × Config (scheme Q))
  | .step i n x, g => (fun r => r.1.elim r fun y => let l := Released.notes n x (g.state i) y.2
      (some (y.1, l), { r.2 with log := g.log.add (.step i n x y.1 l) })) <$> (model Q).answer (.step i n x) g
  | x, g => (model Q).answer x g
/-- The scheme's game as the protocol that follows the engine, with these answers and the goal of late approval. -/
@[reducible] def rest (Z : Members) (C : Finset ℕ) (R : ℕ) : Engine.Rest (Z.setup C R) (Forgery τ) :=
  { Joined.rest Q Z C R with
    answer x w := (fun r => (r.1, r.2, w.2)) <$> gate Q w.2 (answer Q) x w.1
    last f w := (decide ·) <$> (model Q).unreleased 4 f w.1 }
/-- An adversary against the joined protocol. It gets the reference string, and makes the moves of both halves. -/
abbrev Attacker (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).I × Engine.Crs (Z.setup C R) →
  Prog (Engine.Move (rest Q Z C R).face) Engine.Move.Reply (Forgery τ)
/-- The game after the final check. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).after layout
/-- The chance of a forgery on a message that is not released, against the joined protocol. -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance A
/-- The game after the final check with the written draw of `Joined`. The engine's solvers run this form. -/
abbrev drawn (Z : Members) (C : Finset ℕ) (R : ℕ) := Engine.Draw.after (K := rest Q Z C R) (draw Q Z C R) layout
/-- The bound, if `x` bounds the chance in the game of `Released`. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := (drawn Q Z C R).trapdoorTerms (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((drawn Q Z C R).hidingTerms (rules n) A + x)
/-- A move of the scheme, as the same move of the scheme with late approval. -/
def toLate : (x : Move (scheme Q)) → Prog (Move (Released.scheme Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := Released.scheme Q) z)
  | .step i n x => call (Move.step (S := Released.scheme Q) i n x)
  | .corrupt _ => pure none
  | .ideal c x => call (Move.ideal (S := Released.scheme Q) c x)
/-- The calls of the ideal game are those of `Joined`. -/
def asJoined : (x : (rest Q Z C R).Call) → Prog (Joined.rest Q Z C R).Call (Joined.rest Q Z C R).Reply ((rest Q Z C R).Reply x)
  | .inl x => call (R := (Joined.rest Q Z C R).Reply) (.inl x) | .inr x => call (R := (Joined.rest Q Z C R).Reply) (.inr x)
/-- The translator of `Joined` around an adversary against the functionality. -/
def translate (B : (rest Q Z C R).I → Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) : Adversary (Released.scheme Q) (Forgery τ) :=
  fun i => (Joined.translate Q (fun j => (B j).via (asJoined Q)) i).via (toLate Q)
/-- The engine's simulator around `A`, under the translator. -/
def reduce (n : ℕ) (A : Attacker Q Z C R) : Adversary (Released.scheme Q) (Forgery τ) :=
  translate Q (Z := Z) (C := C) (R := R) ((Engine.simulator (F := (rest Q Z C R).face) (rules n)).run A)
/-- Marks the adversary's calls of the oracles. -/
def isOracle : Engine.Move (rest Q Z C R).face → Bool | .base (.inl (.oracle _)) => true | _ => false

/-- **The functionality shows no more than the scheme's preprocessing**, also with late approval. `Z.Ok C` says that each committee
is empty, or has a valid size and fewer than `T` parties in `C`. -/
def Translates : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B, Z.Ok C →
  (after Q Z C R).ideal.chance B ≤ Released.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme with late approval**, but for the engine's terms. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (Released.forgery Q C (reduce Q n A))
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most one move for each other move.
`Released.Counted` counts the reduction around it. -/
def Counted : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M,
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  (∀ i, Law.Calls Move.isOracle (reduce Q n A i) k) ∧ Sends Move.isOracle (reduce Q n A) M
open IdealSigner.Released (late toLattices toForgery) in
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS at the parameters of ML-DSA-65**, and also to a key-only forger
with `t` in full or a finder of the key. Both endings pay the ideal signer's loss and the factor of late approval. The adversary makes `k`
calls of the oracles and `M` other moves. With `Q.names = 1` a check of the core names one value, as the scheme's does. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 558 * M ≤ 2 ^ 256 →
  let B := Released.reduction Q C (reduce Q n A); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgery Q n A ≤ total Q n A (bound (late (toLattices Q.signer B)) + Q.extra k M) ∧
  forgery Q n A ≤ total Q n A (bound (late (toForgery Q.signer B + hashed k M / 2 ^ 512)) + Q.extra k M)
/-- The engine's LWE advantages in `total`, which are its two sums without their constant terms. -/
def learnings (n : ℕ) (A : Attacker Q Z C R) : ℝ := (drawn Q Z C R).trapdoorTerms (rules n) A - Z.n / 2 ^ 294 +
  Engine.factor n * ((drawn Q Z C R).hidingTerms (rules n) A - n * 2 ^ (-135 : ℝ))
open IdealSigner.Released (toLattices toForgery) in
/-- **In numbers**, at the order `2^12`, `2^22` resharings, `2^55` batches, `2^60` attempts, `2^62 + 2^55` runs of single parties, `2^40`
memberships and `2^180` calls and moves, for both endings. At `Y = 2^-128` the first term is `2^-126.3`, and at `2^180` calls the estimates put it at `2^-4.4` in gates and above 1 in core-SVP. It reaches `2^-68`, most of which is
the engine's soundness error, at `Y = 2^-69.5`, so the 1.35 bits of late approval show only above that. `learnings` holds about `2^92`
advantages at `2^29` honest memberships and `2^103` at `2^40`, and `Engine.factor n` is below 1.0003. As `Joined` says, the solvers as written
draw about `2^98` bits at these sizes (`2^98.06` by code/calc/moulin/solver_draws.py), beside the answers of oracles, and read about `2^120` coefficients of
lists over all memberships. No claim counts their work. -/
def Figure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → Q.names = 1 →
  Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → n ≤ 2 ^ 62 + 2 ^ 55 → Z.n ≤ 2 ^ 40 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M ≤ 2 ^ 180 →
  let B := Released.reduction Q C (reduce Q n A)
  ∀ Y ∈ [toLattices Q.signer B, toForgery Q.signer B],
    forgery Q n A ≤ 2.61 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 68 + learnings Q n A

/-! ## The game of `Joined` -/
/-- The kind and place of honest acts, as the board shows them. -/
abbrev Acts := List (Channels.Act rounds Unit Unit)
/-- The notes of `Joined`: no release at round 4, and a release where a party acts on a request. -/
def earlier (x : Command τ ⊕ In) (acts : Acts) (l : List (Note τ)) : List (Note τ) :=
  l.filter (fun y => !(y matches .release _)) ++ if (x matches .inl (.sign _)) ∧ acts ≠ [] then [.release []] else []
/-- A move of the scheme's game, with the notes that it expects. After each step the board shows whether the party acted, and `seen`
keeps these acts until the adversary asks for them. -/
def noting : (x : Move (scheme Q)) → Acts → Prog (Move (scheme Q)) Move.Reply (x.Reply × Acts)
  | .step i n x, seen => do
    let r ← call (Move.step (S := scheme Q) i n x)
    let acts := (← call (Move.ideal (S := scheme Q) none (.inr (.inr .heads)))).getD []
    pure (r.map fun o => (o.1, earlier x acts o.2), seen ++ acts)
  | .ideal c (.inr (.inr .heads)), seen =>
    (fun r => r.elim (none, seen) fun _ => (some seen, [])) <$> call (Move.ideal (S := scheme Q) c (.inr (.inr .heads)))
  | x, seen => (·, seen) <$> call x
/-- A move of the scheme's game, as a move of this game. -/
def inGame : (x : Move (scheme Q)) → Prog (Engine.Move (rest Q Z C R).face) Engine.Move.Reply x.Reply
  | .oracle z => (·.getD (Oracle.law z).support_nonempty.some) <$> call (Engine.Move.base (F := (rest Q Z C R).face) (.inl (.oracle z)))
  | .step i n x => Option.join <$> call (Engine.Move.base (F := (rest Q Z C R).face) (.inl (.step i n x)))
  | .corrupt i => Option.join <$> call (Engine.Move.base (F := (rest Q Z C R).face) (.inl (.corrupt i)))
  | .ideal c x => Option.join <$> call (Engine.Move.base (F := (rest Q Z C R).face) (.inl (.ideal c x)))
/-- A move in the game of `Joined`, as moves of this game. -/
def fromEarly : (y : Engine.Move (Joined.rest Q Z C R).face) → Acts → Prog (Engine.Move (rest Q Z C R).face) Engine.Move.Reply (y.Reply × Acts)
  | .base (.inl x), seen => (fun r => (some r.1, r.2)) <$> (noting Q x seen).via (inGame Q)
  | .base (.inr _), seen => pure (none, seen)
  | .start j t, seen => (·, seen) <$> call (Engine.Move.start (F := (rest Q Z C R).face) j t)
  | .audit c, seen => (·, seen) <$> call (Engine.Move.audit (F := (rest Q Z C R).face) c)
  | .coin e d, seen => (·, seen) <$> call (Engine.Move.coin (F := (rest Q Z C R).face) e d)
  | .pass c v, seen => (·, seen) <$> call (Engine.Move.pass (F := (rest Q Z C R).face) c v)
  | .reply c r held off, seen => (·, seen) <$> call (Engine.Move.reply (F := (rest Q Z C R).face) c r held off)
  | .look, seen => (·, seen) <$> call (Engine.Move.look (F := (rest Q Z C R).face))
/-- **This game covers that of `Joined`**: each win there is a win here. -/
def Stronger : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Joined.Attacker Q Z C R),
  Joined.forgery Q n A ≤ forgery Q n fun i => Prod.fst <$> (A i).serve (fromEarly Q) []
end MoulinUnaided.Joined.Late
