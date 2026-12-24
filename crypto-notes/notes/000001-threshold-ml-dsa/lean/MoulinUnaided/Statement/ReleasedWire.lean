import MoulinUnaided.Statement.Released
import MoulinUnaided.Statement.Wire
/-! # Late approval on real messages

The protocol of `Released`, compiled as in `Wire` to padded messages, echoes with tags and hash commitments. A message counts as
signed if each honest signer of one request noted its release at round 4 for one and the same commitment hash, and these with the
corrupt parties reach the threshold. It counts only then (`unreleased`, at the highest level). Preprocessing and the keys of pairs are
ideal, corruption is static, there is one key generation, a request names one attempt, and the adversary is classical. The
differences from the specification are those of `Wire`.

*Limits, as in `Released`.* Round 4 counts also if the hidden test rejects the attempt, or if a party got false replies before it.
No move models consent: the command `sign` starts the attempt, and the step of round 4 stands for the consent. Attempts that
nobody approves count toward the cap of `2^60`, so the coordinator alone can spend it. A second signature on a signed message is
no forgery, and masks are exact Gaussians. The note comes from the protocol's state and input, while the channels send nothing at a
used place or for a party outside `S`. `StepExact` and `WireExact` show that a step that notes a release still sends its message of
round 4, in each run of the game. `Witness/ReleasedWire` shows that the game can be won, that a relay delivers, and that the game
differs from that of `Wire`, which it covers (`WireStronger`).

*No late form.* This form is not joined to `ReleasedJoined`, so no claim has late approval on the lattice engine and on real messages
together. The forms with keys from a KEM (`WireKeys`, `Exchanges`), quantum adversaries on real messages (`QuantumWire`), many keys
(`ManyKeys`), several attempts in a request (`Lists`) and the parties' sampler (`Sampled`) count a
message as signed from round 1. Over the board alone, `ReleasedQuantum` has quantum adversaries and `Strong` has second signatures.

*Range.* The claims cover `2^72` steps, `2^180` calls of the hash of commitments, `2^60` attempts and `2^61` batches. An attempt and a
batch each cost an honest signer four steps, so these attempts and batches fit in these steps at 128 signers. The factor 2.545 of late
approval multiplies the solvers' advantage in both endings, under the power `(511/512)(1 - 1/α)` of the ideal signer. `WireFigure`
gives the bound in numbers. The premises also admit sizes at which it passes 1, such as `M = 2^242` (`Witness/ReleasedSizes`).

*Solvers.* The solvers for the PRF and the hash run the whole game, and their calls and work are not counted. They decide the goal,
which quantifies over all commitment hashes, requests and holdings. Those that the log names suffice (`Witness.Late.InLog`), and
the finite search over them is not written. The term for the PRF is one advantage under many keys, and no claim bounds their
number, which is about `2^37` at `2^22` resharings from 128 parties to 128. -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Common.Channels Moulin Classical
open IdealSigner (Oracle)

/-- The parties' programs, with the note of release at round 4. -/
@[reducible] def protocol (Q : Caps) : Protocol τ Oracle Oracle.Answer rounds :=
  { MoulinUnaided.protocol Q with step := fun i n x c m => (fun r => ((r.1.1, notes n x m r.1.2), r.2)) <$> (MoulinUnaided.protocol Q).step i n x c m }
def board (Q : Caps) : Model (protocol Q).onBoard := capped _ Q
/-- Over the board this protocol is the scheme of `Released`, move for move. -/
def same (Q : Caps) : (x : Move (protocol Q).onBoard) → Prog (Move (scheme Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := scheme Q) z)
  | .step i n x => call (Move.step (S := scheme Q) i n x)
  | .corrupt i => call (Move.corrupt (S := scheme Q) i)
  | .ideal c x => call (Move.ideal (S := scheme Q) c x)
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
/-- The adversary over the board that the simulator of the channels makes of `A`. -/
def overBoard : Adversary (scheme Q) (Forgery τ) := fun x => (simulator 2 A x).via (same Q)
/-- The chance of a forgery on real messages, on a message that is not released. -/
def wireForgery : ℝ := (wired (board Q)).adv (.random Oracle.law) C ((wired (board Q)).unreleased 4) A
/-- The real game with the streams of honest pairs left open, on which the solvers for the PRF and the hash run. -/
def leftOpen := openGame (board Q) C (onLog ((board Q).unreleased 4) (fun _ => .init, (.empty, 0), .init _)) A
/-- Two inputs of the hash with one value, from two views with one digest. -/
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- The advantages of the solvers for the PRF and for the hash of digests. -/
def wireAdvantages : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A)
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := wireAdvantages f Q C A + 1 / 2 ^ 149
/-- At most `2^72` steps and `2^180` calls of the hash of commitments. -/
def Bounded : Prop := (∀ w, (A w).Calls (· matches .step ..) (2 ^ 72)) ∧ ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
/-- **A forger on real messages gives one over the board.** -/
def OnWire : Prop := ∀ f Q C A, Bounded f Q A → wireForgery f Q C A ≤ forgery Q C (overBoard f Q A) + wireCost f Q C A
/-- **Calls of the simulator.** It passes each call of an oracle on once, and makes at most five moves for each step or call of the
preprocessing. `Released.Counted` counts the reduction around it. -/
def WireCounted : Prop := ∀ f Q A n M, (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) →
  (∀ w, Law.Calls Move.isOracle (overBoard f Q A w) n) ∧ Sends Move.isOracle (overBoard f Q A) (5 * M)
open IdealSigner.Released (late toLattices toForgery) in
/-- **And so solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65**, and also a key-only forger with `t` in full or a finder
of the key. Both endings pay the ideal signer's loss and the factor of late approval. The adversary makes `n` calls of the oracles and
`M` steps and calls of the preprocessing. With `Q.names = 1` a check of the core names one value, as the scheme's does. -/
def WireSecure : Prop := ∀ f Q C A α n M, Q.names = 1 → IdealSigner.Range Q.signer α → Bounded f Q A →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → n + 2790 * M ≤ 2 ^ 256 →
  let B := reduction Q C (overBoard f Q A); let extra := Q.extra n (5 * M) + wireCost f Q C A
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer B)) + extra ∧
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512)) + extra
open IdealSigner.Released (toLattices toForgery) in
/-- **In numbers**, at the order `2^12`, `2^22` resharings, `2^55` batches, `2^60` attempts and `n + 5 M ≤ 2^180`, for both endings. The factor
2.6 is 1.02 where a message counts from round 1. At `Y = 2^-128` the first term is `2^-126.3`, and at `2^180` calls the estimates put it at `2^-4.4` in gates and above 1 in core-SVP. It reaches `2^-71` at `Y = 2^-72.5`, so the 1.35
bits of late approval show only above that. The checks take up to `2^-71.6` of this term, and nearly all the rest is slack. -/
def WireFigure : Prop := ∀ f Q C A n M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → Bounded f Q A →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → n + 5 * M ≤ 2 ^ 180 →
  let B := reduction Q C (overBoard f Q A)
  ∀ Y ∈ [toLattices Q.signer B, toForgery Q.signer B],
    wireForgery f Q C A ≤ 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 + wireAdvantages f Q C A

/-! ## The note, and the game of `Wire` -/
/-- **The step that notes a release** calls one oracle, hands its message of round 4 to the channels and closes the run. It first runs the
channels' test on the proof `e` beside the reply, and neither the message nor the release depends on the verdict. -/
def StepExact : Prop := ∀ f Q i n x e s y, releases n (.inr x) s.1 = some y → ∃ (z : Oracle) (val : z.Answer → Val), ∃ sid t a msg σ v W D dw,
  (Real (protocol Q) (suite f)).step i n (.inr (x, e)) () s = do
    let (_, l) ← (protocol Q).code (suite f) (Suite.hear i s.2 e)
    let A ← .ask (.inl z) .ret
    let (m, l) ← (protocol Q).code (suite f) (Suite.emit i n e l (.send (Place.at ⟨sid, t, some (a, msg), [.sum σ, .v v, .W W, .loaded D dw]⟩) (val A)))
    pure (((none, [m]), [.release y]), s.1.set n none, l)
/-- **The channels send that message.** In each run of the game, a step that notes a release reads the sum of round 3 and sends one
padded message. -/
def WireExact : Prop := ∀ f Q C (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)),
  Leaves (fun r => ∀ i n x o l y, .step i n x o l ∈ r.2.log.events → .release y ∈ l → (∃ σ e, x = .inr (.sum σ, e)) ∧ ∃ v, o.2 = [.padded v])
    ((wired (board Q)).play C A)
/-- The notes of `Wire`: no release at round 4, and a release where a party answers a request with messages. -/
def earlier (x : Command τ ⊕ In × (suite f).Proof) (sent : List (suite f).Msg) (l : List (Note τ)) : List (Note τ) :=
  l.filter (fun y => !(y matches .release _)) ++ if (x matches .inl (.sign _)) ∧ sent ≠ [] then [.release []] else []
/-- A move in the game of `Wire` as the same move in this game, with the notes that it expects. -/
def fromEarly : (x : Move (Real (MoulinUnaided.protocol Q) (suite f))) → Prog (Move (Real (protocol Q) (suite f))) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := Real (protocol Q) (suite f)) z)
  | .step i n x => Option.map (fun r => (r.1, earlier f x r.1.2 r.2)) <$> call (Move.step (S := Real (protocol Q) (suite f)) i n x)
  | .corrupt i => call (Move.corrupt (S := Real (protocol Q) (suite f)) i)
  | .ideal c x => call (Move.ideal (S := Real (protocol Q) (suite f)) c x)
/-- **This game covers that of `Wire`**: each win there is a win here. -/
def WireStronger : Prop := ∀ f Q C (A : Adversary (Real (MoulinUnaided.protocol Q) (suite f)) (Forgery τ)),
  MoulinUnaided.wireForgery f Q C A ≤ wireForgery f Q C fun w => (A w).via (fromEarly f Q)
end MoulinUnaided.Released
