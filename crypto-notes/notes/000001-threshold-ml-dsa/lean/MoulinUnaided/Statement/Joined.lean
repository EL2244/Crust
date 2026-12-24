import MoulinUnaided.Statement.Outputs
import MoulinUnaided.Statement.Composed
import MoulinUnaided.Statement.EngineDrawn
/-! # Unaided Moulin on the lattice engine

This game joins the two halves. Honest parties run the engine's code on the specification's programs and layouts. When the
first honest party of a session passes the final check, the outputs go to the parties, and the protocol goes on as the
scheme of `Scheme` in the game `Common.Threshold`, where a party now fetches what the engine gave it. The adversary is the
coordinator and the network of both halves. It is classical here, and `JoinedQuantum` has the quantum form. A party refuses a request on a void attempt.

*Ideal:* the channels, echo broadcast, tosses and reference string of the engine, the board for the later rounds, and the
pads of nonces and of the shares of `s₁`. `H`, ExpandA and the hash of the weights are random oracles.
*More than the protocol gives:* a session of the engine needs no command, and the coordinator names its number, the key
of the stored share, the pads of corrupt parties, the sum of all pads and each party's pad on the field Ko. No term pays
for the streams from which honest pairs derive these pads.
*Less:* one key generation (`JoinedMany` has many), and all committees and corrupt parties are fixed before the game, where the specification
lets the adversary name later committees as it goes. Each membership has one uniform escrow matrix from the start, where
the specification takes constants by index in key generation and expands the later ones from a toss. `JoinedReal` takes that step. A refresh needs a
committee of a new number, and a request names one attempt.

*The engine's terms.* For `n` runs of single parties, `m` memberships in all and `h` honest ones, they hold `32 m + 2 n (h + 3)`
advantages: against ring-LWE in degree 16,384 with 1, 3 and 177 samples, and against module-LWE of rank 6 in degree 1,024
with 6 and 38 samples, all with noise of deviation 3.2, modulo the engine's `Q` (164 bits) and `Q0` (68 bits). These are not the instances of ML-DSA-65.
They run the game with the sampler `redrawn` in the functionality. All solvers of this folder run the parties' code. Their
work is not bounded here. By code/calc/moulin/solver_draws.py, a run draws about `2^36.0` bits for any `m` (`2^35.4` for its three tosses and `2^34.5` for its
own samplers), and `2^36.6` with the final call of its session (`2^34.9`). This gives about `2^98.1` bits at `2^62 + 2^55` runs with `2^55` batches and `2^22`
resharings, and `2^98.6` at `n = 2^62` if each run has a final call. Answers of oracles are not counted. The string (`2^63.7` bits at `2^40` memberships) and
the trapdoors (`2^58.6` exact values) have a part for each
membership and are drawn once. The lists of a run
have an entry for each membership, which is zero or unread outside its computing set. A run draws nothing for the entries of other memberships. As written it
still walks these lists: at `2^40` memberships, `2^44.6` entries in `Moulin.Engine.secrets` and `2^58.2` coefficients in its tests of replies, or `2^106.6` and
`2^120.2` over `2^62 + 2^55` runs. No claim counts this work. Forgery is existential, a message counts as signed from the first online round,
and signatures are decoded, as at the ideal signer. The form on real messages is not combined with many keys. -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Outputs Crs Tossed)
open MoulinUnaided.Layout (unlisted)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

/-- The attempts that may be used, by session. -/
abbrev Lives := ℕ → Slot → Prop
/-- The adversary names no preprocessing, and asks for no void attempt. -/
def Open (live : Lives) : Move (scheme Q) → Prop
  | .ideal _ (.inl (.name ..)) => False
  | .step _ _ (.inl (.sign ⟨_, _, _, .attempt sid a⟩)) => live sid a
  | _ => True
/-- A move, which is answered by `h` if it is open and refused if not. -/
def gate {O σ : Type} {RO : O → Type} (live : Lives) (h : (x : Move (scheme Q)) → σ → Prog O RO (x.Reply × σ)) :
    (x : Move (scheme Q)) → σ → Prog O RO (x.Reply × σ)
  | .oracle z, w => h (.oracle z) w
  | .corrupt i, w => h (.corrupt i) w
  | .step i n x, w => if Open Q live (.step i n x) then h (.step i n x) w else pure (none, w)
  | .ideal c x, w => if Open Q live (.ideal c x) then h (.ideal c x) w else pure (none, w)
/-- The resource takes a new session. -/
def Takes (C : Finset ℕ) (b : Prep) (sid : ℕ) (t : Task) : Prop :=
  b.named sid = none ∧ ((b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩).named sid).isSome
/-- The scheme's game as the protocol that follows the engine. -/
@[reducible] def rest (Z : Members) (C : Finset ℕ) (R : ℕ) : Engine.Rest (Z.setup C R) (Forgery τ) where
  σ := Config (scheme Q) × Lives
  Z := IdealSigner.Oracle
  Q := Move (scheme Q)
  I := Unit × (ℕ → Option Machine)
  W := Entry
  T := Unit
  V := IdealSigner.Oracle.Answer
  R := Move.Reply
  ν := IdealSigner.Oracle.law
  init := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False)
  answer x w := (fun r => (r.1, r.2, w.2)) <$> gate Q w.2 (model Q).answer x w.1
  takes _ _ := True
  enter v e w := let t := taskOf v.key e.t; let b := w.1.shared.1.1
    if Takes Q C b v.sid t then do
      let b' := { b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (← sample (handed v e)) }
      pure ((), { w.1 with shared := ((b', 0), w.1.shared.2) }, update w.2 v.sid (Live e.t (unlisted e.told)))
    else pure ((), w)
  last f w := (decide ·) <$> (model Q).unanswered 4 f w.1
/-- An adversary against the joined protocol. It gets the reference string, and makes the moves of both halves. -/
abbrev Attacker (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).I × Crs (Z.setup C R) →
  Prog (Engine.Move (rest Q Z C R).face) Engine.Move.Reply (Forgery τ)
/-- The game after the final check, and the rules for at most `n` runs of the engine. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).after layout
def rules (n : ℕ) : Engine.Rules (Z.setup C R) := ⟨n, layout⟩
/-- The chance of a forgery against the joined protocol. -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance A

/-- The final call of the functionality as a written program: it draws by `redrawn` and hands the result over. -/
def draw (Z : Members) (C : Finset ℕ) (R : ℕ) : Engine.Draw (rest Q Z C R) := fun v a u out w =>
  let t := taskOf v.key a.t; let b := w.1.shared.1.1
  if Takes Q C b v.sid t then (fun f => ((), { w.1 with shared := (({ b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with
    drawn := update b.drawn v.sid (some f) }, 0), w.1.shared.2) }, update w.2 v.sid (Live a.t (unlisted out.told)))) <$>
      sample (redrawn v a u out)
  else pure ((), w)
/-- The game after the final check with this program. The engine's solvers run this form. -/
abbrev drawn (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q Z C R).after layout
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := (drawn Q Z C R).trapdoorTerms (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((drawn Q Z C R).hidingTerms (rules n) A + x)

/-! ## From an adversary against the functionality to one against the scheme -/
/-- Clears the fields of void attempts in a sum that the board shows. -/
def clear (live : Slot → Prop) (y : Val) : Val := update y .dw fun a => if live a then y .dw a else 0
def patch (live : Lives) : (x : Move (scheme Q)) → x.Reply → x.Reply
  | .ideal _ (.inr (.inr (.sum a))), r => r.map (·.map (clear (live a.1.sid)))
  | _, r => r
/-- The translator passes moves on, draws the tosses, tests each account and names its shares to the resource. It keeps
the live attempts, the tosses and the resource's list of names. On the accounts of the engine's simulator the layout is the
task's own, and the rest of the test is a finite computation on the account, the named secrets and the tosses. -/
def translator (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : (rest Q Z C R).Call) → Lives × Tossed (Z.setup C R) × Prep →
    Prog (Move (scheme Q)) Move.Reply ((rest Q Z C R).Reply x × Lives × Tossed (Z.setup C R) × Prep)
  | .inl x, w => gate Q w.1 (fun x w => (patch Q w.1 x ·, w) <$> call x) x w
  | .inr (none, .toss ρ v), w => if w.2.1.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2.1, w.2.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .inr (some v, .final a u out), w => let t := taskOf v.key a.t
    if Engine.Consistent layout w.2.1 a u out then
      if Takes Q C w.2.2 v.sid t then do
        let _ ← call (Move.ideal (S := scheme Q) none (.inl (.name v.sid t (names v a u out))))
        pure (some (), update w.1 v.sid (Live a.t (unlisted out.told)), w.2.1, w.2.2.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩)
      else pure (some (), w)
    else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : (rest Q Z C R).I → Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) :
    Adversary (scheme Q) (Forgery τ) := fun i => Prod.fst <$> (B i).serve (translator Q Z C R) (fun _ _ => False, [], .empty)

/-- The adversary against the scheme: the engine's simulator around `A`, under the translator. -/
def reduce (n : ℕ) (A : Attacker Q Z C R) : Adversary (scheme Q) (Forgery τ) :=
  translate Q (Z := Z) (C := C) (R := R) ((Engine.simulator (F := (rest Q Z C R).face) (rules n)).run A)

/-- **The functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B, Z.Ok C →
  (after Q Z C R).ideal.chance B ≤ MoulinUnaided.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme**, but for the engine's terms. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (MoulinUnaided.forgery Q C (reduce Q n A))
/-- **Down to the ideal signer.** -/
def ToSigner : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C → Q.names = 1 →
  forgery Q n A ≤ total Q n A ((IdealSigner.game Q.signer .message).chance (reduction Q C (reduce Q n A)) + Q.checks)
/-- Marks the adversary's calls of the oracles. -/
def isOracle : Engine.Move (rest Q Z C R).face → Bool | .base (.inl (.oracle _)) => true | _ => false
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most one move for each other move. -/
def Counted : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M,
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  (∀ i, Law.Calls Move.isOracle (reduce Q n A i) k) ∧ Sends Move.isOracle (reduce Q n A) M
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery against ML-DSA-65**, for an adversary with `k` calls of the
oracles and `M` other moves. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 558 * M ≤ 2 ^ 256 →
  let B := reduction Q C (reduce Q n A)
  forgery Q n A ≤ total Q n A (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + Q.extra k M) ∧
  forgery Q n A ≤ total Q n A (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
/-- **In numbers.** At up to `2^62 + 2^55` runs of single parties, which covers `2^55` batches of 128 signers and `2^22`
resharings, the terms that are no advantages stay below `2^-68`, and the factor below 1.0003. Here `m` counts the
memberships, and `extra` bounds the scheme's added terms. -/
def Small : Prop := ∀ n ≤ 2 ^ 62 + 2 ^ 55, ∀ m ≤ 2 ^ 40, ∀ extra ≤ (1 : ℝ) / 2 ^ 71, Engine.factor n ≤ 1.0003 ∧
  (m : ℕ) / 2 ^ 294 + Engine.soundnessError n + Engine.factor n * (n * 2 ^ (-135 : ℝ) + extra) ≤ 1 / 2 ^ 68
end MoulinUnaided.Joined
