import Block.Joined.Statement.Outputs
import Block.Statement.Composed
/-! # Unaided Moulin with one block in a session, on the lattice engine

This game joins the two halves. Honest parties run the engine's code on the programs and layouts of the folder `Layout`, which follow the
specification for key generation, resharing and blocks of 238 attempts, and which are a part of this statement. A block reads its public
signs from toss 1 of its session. Let `i₀` be the honest signer of least index in a session. Once all honest parties have tagged their
last messages and `i₀` passes the final check, the adversary may hand the outputs to the parties. The protocol then goes on as the
scheme of `Block.Statement.Scheme` in the game `Common.Threshold`, where a party now fetches what the engine gave it. The
adversary is the coordinator and the network of both halves, and it is classical.

*The bound.* Over `n` runs of single parties on the engine, a forgery has at most the chance
`trapdoor terms + n 2^-130.7 + exp(n 2^-73.8) (hiding terms + x)`, where `x` is the bound of `Block.Statement.Composed` and the hiding
terms hold tails of `n 2^-135`. This is a form of the bound in section 6 of `proofs/block-sessions.md` for row 0.
It has no term for channels, pads or the hash in the tosses, which are ideal, and no factor for tries of key
generation. The written `2^-65.6` is taken at `2^64` runs, where `Figure` has `2^-66`. It ends at MLWE and SelfTargetMSIS, or at key-only forgery with `t` in full plus key recovery, each under a power below 1.
Both endings stop short of the standard's own game. The proof takes the engine's `ClaimDrawn` with `LayoutsFit` and `Right`, which follows
from `Gives`, then `Tosses`, `Translates` and `Counted`, and then the claims on the scheme.

*The coin.* The game does not call the scheme's coin. Toss 1 is an ideal draw of the engine, which shows once all honest parties have
tagged one digest. When `i₀` sends the message that opens its piece of toss 1 in a block, the reduction calls the scheme's coin and
writes it into the streams of that toss (`tossing`), as the simulator of Theorem B′ in that file does. So each run of `i₀` that sends this
message counts against the cap on blocks, whether or not the session passes. The part of Theorem B′ on a toss by hash commitments is not
here, and no term pays for a total that was read early. `Block.Statement.Tossed` states it apart from the engine. That all honest
parties of a session read one value of each toss and one list of outputs is built into the engine's model.

*The rules around the engine* (`admit`). The adversary cannot call the scheme's coin. A party starts its run of a block only if it stores
a share under the session number that the task names, which is a part of the test C1. A block is named by the number of the run of `i₀`,
where the specification hashes the task and the nonces. Past the cap on blocks, `i₀` takes no reply to round 1. The last two rules read
the corrupt set, so they are devices of the game and no code of a party. The test of the share is a step of the later game under the
number of the engine's run as its label, and a refused start spends this label. That this test and the naming of blocks cost a forger no chance, at up to twice
its moves beside calls of the oracles, is proved in `proofs/block-sessions-names.md` and not in Lean.

*Ideal:* the channels, echo broadcast, tosses and reference string of the engine, the board for the later rounds, and the pads of
nonces and of the shares of `s₁`. `H`, ExpandA and the hash of the weights are random oracles.
*More than the protocol gives:* the model has no round 0, and the nonces come with the reply to round 1. Key generation and resharing
need no command on the engine, and the coordinator names their numbers. The test at the start of a block reads neither the key nor the
committee of the stored share. The coordinator names the key of that share, the pads of corrupt parties, the sum of all pads and each
party's pad on the field Ko. No term pays for the streams from which honest pairs derive these pads.
*Less:* one key generation, and all committees and corrupt parties are fixed before the game, where the specification lets the adversary
name later committees as it goes. Each committee has fewer corrupt parties than its threshold, also one that never holds the key. All
blocks take one parameter set, whatever the number of signers, as the key sets 5 and 6 of the specification do. Each membership
has one uniform escrow matrix from the start, where the specification takes constants by index in key generation and expands the later
ones from a toss. A refresh needs a committee of a new number, a request names one attempt, and a party refuses a void attempt.
*Caps.* The game refuses runs past `n`, dealings past `R` and requests past `Q.attempts`. It drops the outputs of a second key generation
and of resharings past `Q.resharings`. No party keeps these caps, and nothing is claimed past them. The number `n` also counts runs that are
started and spoiled, which need no consent, and `R` costs no term.
*Left out:* what the headers of `Block.Statement.Scheme` and `Block.Engine.Statement` leave out, among it the byte of
the key set, the key file, the centred row, copied runs and sources that repeat, real messages, many keys, quantum calls and adaptive
corruption. `Refine.MoulinBlock` in `ties` holds the code to these programs and layouts. Beyond `Statement/Fits`, `PlacingOk` and `Ruled` no theorem here reads
the slots or the order of openings.

*The engine's terms.* For `m` memberships in all and `h` honest ones, they hold `32 m + 2 n (h + 3)` advantages: against ring-LWE in degree
16,384 with 1, 3 and 657 samples, and against module-LWE of rank 6 in degree 1,024 with 6 and 38 samples, all with noise of deviation
3.2, modulo the engine's `Q` (164 bits) and `Q0` (68 bits). These are not the instances of ML-DSA-65. At `n = 2^60` this is `2^62.6` terms of
ring-LWE and `2^61 h` of module-LWE.
*Work.* No claim bounds the work of a solver. The engine's solvers run the game with the sampler `redrawn`, which conditions on nothing,
and the solvers at ML-DSA-65 run the engine's simulator (`reduce`). The
engine's header has the cost of the root of a matrix.

Forgery is existential, a message counts as signed from the first online round (`Block/Late` counts it from round 4), and signatures are
decoded, as at the ideal signer. -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs Tossed Rest Draw Rules Digest Consistent honest simulator soundnessError factor)
open MoulinTracked.Signer (Loss bound toLattices toForgery lines18)
open Block.Joined.Layout (opened coinOf overwrite)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

/-! ## The game -/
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
/-- The resource names a new session. If the coin is `trusted`, a block must hold the coin that the resource drew for it. If not, it
brings its own. -/
def enrol (trusted : Bool) (C : Finset ℕ) (b : Prep) (sid : ℕ) (t : Task) : Prep :=
  let own : List (ℕ × kit.Pub) := match t with | .batch _ _ _ k => [(sid, k)] | _ => []
  { Prep.name { b with coins := if trusted then b.coins else own } Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with coins := b.coins }
/-- The resource takes the session. -/
def Takes (trusted : Bool) (C : Finset ℕ) (b : Prep) (sid : ℕ) (t : Task) : Prop :=
  b.named sid = none ∧ ((enrol Q trusted C b sid t).named sid).isSome
/-- The session enters with the parts `f` of the parties, and with its live attempts. -/
def entered (trusted : Bool) (C : Finset ℕ) (w : Config (scheme Q) × Lives) (sid : ℕ) (t : Task) (live : Slot → Prop)
    (f : ℕ → Fetched) : Config (scheme Q) × Lives := let b := w.1.shared.1.1
  ({ w.1 with shared := (({ enrol Q trusted C b sid t with drawn := update b.drawn sid f }, 0), w.1.shared.2) }, update w.2 sid live)
/-- The scheme's game as the protocol that follows the engine. -/
@[reducible] def rest (Z : Members) (C : Finset ℕ) (R : ℕ) : Rest (Z.setup C R) (Forgery τ) where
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
  enter v e w := let t := taskOf v.key (coinOf e.told) e.t
    if Takes Q false C w.1.shared.1.1 v.sid t then
      (fun f => ((), entered Q false C w v.sid t (Live e.t (opened e.told)) f)) <$> sample (handed v e)
    else pure ((), w)
  last f w := (decide ·) <$> (model Q).unanswered 4 f w.1
/-- The calls into the later game. -/
abbrev face (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).face
/-- The moves of both halves. -/
abbrev Play (Z : Members) (C : Finset ℕ) (R : ℕ) := MoulinBlock.Engine.Move (face Q Z C R)
/-- An adversary against the joined protocol. It gets the reference string. -/
abbrev Attacker (Z : Members) (C : Finset ℕ) (R : ℕ) := (face Q Z C R).I × Crs (Z.setup C R) →
  Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (Forgery τ)
/-- The game after the final check, and the rules for at most `n` runs of the engine. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).after layout
def rules (n : ℕ) : Rules (Z.setup C R) := ⟨n, layout⟩
/-- Party `j` is `i₀` in a block, and its run waits for the reply to round 1. Its next message opens its piece of toss 1. -/
def Opens (j : Fin Z.n) (d : Digest (Z.setup C R)) : Prop := d.1.kind matches .batch .. ∧ (honest d.1.old).head? = some j ∧ d.2 = []
/-- The rules around the engine. The state counts the runs of `i₀` that opened toss 1 of a block, and `look` lists all runs. -/
def admit : (x : Play Q Z C R) → ℕ → Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (x.Reply × ℕ)
  | .base (.inl (.ideal _ (.inl (.coin _)))), n => pure (none, n)
  | .start j t@⟨.batch _ _ old _⟩, n => do
    let c := (← call (.look : Play Q Z C R)).length
    let r ← call (.base (.inl (.step (Z.card j) c (.inl (.other (.coin c old))))) : Play Q Z C R)
    if ∃ y ∈ r.join, .token () ∈ y.2 then (·, n) <$> call (.start j t : Play Q Z C R) else pure (none, n)
  | .reply c r held off, n => do
    let go := call (.reply c r held off : Play Q Z C R)
    if ∃ x ∈ (← call (.look : Play Q Z C R))[c]?, Opens x.1 x.2.1 then
      if n < Q.blocks then (fun y => (y, n + y.isSome.toNat)) <$> go else pure (none, n)
    else (·, n) <$> go
  | .pass c v, n => do
    let named := ∃ x ∈ (← call (.look : Play Q Z C R))[c]?, x.2.1.1.kind matches .batch ..
    (·, n) <$> call (.pass c (if named then { v with sid := c } else v) : Play Q Z C R)
  | x, n => (·, n) <$> call x
variable {Q} in
/-- The adversary under these rules. -/
def admitted (A : Attacker Q Z C R) : Attacker Q Z C R := fun i => Prod.fst <$> (A i).serve (admit Q) 0
/-- **The chance of a forgery against the joined protocol.** -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance (admitted A)

/-- The final call of the functionality as a written program: it draws by `redrawn` and hands the result over. -/
def draw (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) : Draw (rest Q Z C R) := fun v a u out w =>
  let t := taskOf v.key (coinOf out.told) a.t
  if Takes Q trusted C w.1.shared.1.1 v.sid t then
    (fun f => ((), entered Q trusted C w v.sid t (Live a.t (opened out.told)) f)) <$> sample (redrawn v a u out)
  else pure ((), w)
/-- The game after the final check with this program. The engine's solvers run the form in which a block brings its own coin. -/
abbrev drawn (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q trusted Z C R).after layout
/-- **The written draw has the distribution of the functionality's draw**, so the engine's solvers condition on nothing. -/
def Right : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ), Z.Ok C → (draw Q false Z C R).Right layout
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := let K := drawn Q false Z C R
  K.trapdoorTerms (rules n) (admitted A) + soundnessError n + factor n * (K.hidingTerms (rules n) (admitted A) + x)

/-! ## From toss 1 to the trusted coin -/
/-- The engine's simulator, with one more step. Once `i₀` has sent the message that opens toss 1 of a block, the newest tag holds the
value of the toss, which no one has read. The step calls the coin under the number of the run, and writes it into the bits of this
value that lines read. -/
def tossing (n : ℕ) : Layer ((face Q Z C R).I × Crs (Z.setup C R)) (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ)
    (face Q Z C R).I (face Q Z C R).R (Forgery τ) :=
  { simulator (rules n) with
    host := fun
      | .reply c r held off, t => do
        let y ← (simulator (rules n)).host (.reply c r held off) t
        if (∃ a ∈ t.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then
          let k ← call (Sum.inl (Sum.inl (Move.ideal (S := scheme Q) none (.inl (.coin c)))))
          let write (g : MoulinBlock.Engine.Coins _) := ((g.1.1, k.join.elim g.1.2 (overwrite · g.1.2)), g.2)
          pure (y.1, y.2.1, { y.2.2 with tags := y.2.2.tags.modifyHead fun τ => { τ with coin := τ.coin.map write } })
        else pure y
      | x, t => (simulator (rules n)).host x t }
/-- **Toss 1 becomes the trusted coin**, with no loss. -/
def Tosses : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R),
  (drawn Q false Z C R).ideal.chance ((simulator (rules n)).run (admitted A)) ≤
    (drawn Q true Z C R).ideal.chance ((tossing Q n).run (admitted A))

/-! ## From an adversary against the functionality to one against the scheme -/
/-- Clears the fields of void attempts in a sum that the board shows. -/
def clear (live : Slot → Prop) (y : Val) : Val := update y .dw fun a => if live a then y .dw a else 0
def patch (live : Lives) : (x : Move (scheme Q)) → x.Reply → x.Reply
  | .ideal _ (.inr (.inr (.sum a))), r => r.map (·.map (clear (live a.1.sid)))
  | _, r => r
/-- Notes a coin that the resource shows for the first time. -/
def heard (b : Prep) : (x : Move (scheme Q)) → x.Reply → Prep
  | .ideal _ (.inl (.coin sid)), some (some k) => if b.coins.lookup sid = none then b.toss sid k else b
  | _, _ => b
/-- The translator passes moves on, draws the tosses that test dealings, tests each account and names its shares to the resource. It
keeps the live attempts, these tosses, and the resource's lists of names and coins. The test `Consistent` is a proposition and no program,
here and in the engine's solvers. On the accounts of the engine's simulator the layout is the task's own, its fit and that of the setup
hold by `LayoutsFit` and `Members.Ok`, and the rest is decided by running the program on the opened values, testing these and the announced sums on the named
secrets, and comparing the dealt points with the list of tosses. -/
def translator (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : (face Q Z C R).Q) → Lives × Tossed (Z.setup C R) × Prep →
    Prog (Move (scheme Q)) Move.Reply ((face Q Z C R).R x × Lives × Tossed (Z.setup C R) × Prep)
  | .inl x, w => gate Q w.1 (fun x w => (fun r => (patch Q w.1 x r, w.1, w.2.1, heard Q w.2.2 x r)) <$> call x) x w
  | .inr (none, .toss ρ v), w => if w.2.1.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2.1, w.2.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .inr (some v, .final a u out), w => let t := taskOf v.key (coinOf out.told) a.t
    if Consistent layout w.2.1 a u out then
      if Takes Q true C w.2.2 v.sid t then do
        let _ ← call (Move.ideal (S := scheme Q) none (.inl (.name v.sid t (names v a u out))))
        pure (some (), update w.1 v.sid (Live a.t (opened out.told)), w.2.1, enrol Q true C w.2.2 v.sid t)
      else pure (some (), w)
    else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : (face Q Z C R).I → Prog (face Q Z C R).Q (face Q Z C R).R (Forgery τ)) : Adversary (scheme Q) (Forgery τ) :=
  fun i => Prod.fst <$> (B i).serve (translator Q Z C R) (fun _ _ => False, [], .empty)
/-- **With a trusted coin, the functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (drawn Q true Z C R).ideal.chance B ≤ Block.forgery Q C (translate Q B)

/-! ## The claims -/
/-- The adversary against the scheme: the simulator with the coin around `A`, under the translator. -/
def reduce (n : ℕ) (A : Attacker Q Z C R) : Adversary (scheme Q) (Forgery τ) :=
  translate Q (Z := Z) (C := C) (R := R) ((tossing Q n).run (admitted A))
/-- **A forger against the joined protocol is a forger against the scheme**, but for the engine's terms. -/
def ToScheme : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (Block.forgery Q C (reduce Q n A))
/-- **Down to the ideal signer** on lines. -/
def ToSigner : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C → Q.names = 1 →
  forgery Q n A ≤ total Q n A ((MoulinTracked.Signer.game Q.signer .message).chance (reduction Q C (reduce Q n A)) + Q.checks)
/-- Marks the adversary's calls of the oracles. -/
def isOracle : Play Q Z C R → Bool | .base (.inl (.oracle _)) => true | _ => false
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most one move for each other move. -/
def Counted : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M,
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  (∀ i, Law.Calls Move.isOracle (reduce Q n A i) k) ∧ Sends Move.isOracle (reduce Q n A) M
/-- The claim for an adversary with `k` calls of the oracles and `M` other moves, when the blocks that open toss 1 hold at most `N`
attempts in all and at most `2^60` attempts are requested. Here `l` is the loss of the nonce's rejection theorem at its order `a`, `α` is
the order that pays for share conversion, and `bound` raises the advantage to the power `(1 - 1/a) (1 - 1/α)`. The premises on `Q.names`
(a check names one value) and on `k + 510 M` are those of `Block.Within`. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 510 * M ≤ 2 ^ 256 → let B := reduction Q C (reduce Q n A)
  forgery Q n A ≤ total Q n A (bound l Q.resharings α (toLattices Q.signer B) + Q.extra k M) ∧
  forgery Q n A ≤ total Q n A (bound l Q.resharings α (toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, or to key-only forgery with `t` in
full plus key recovery**, at each of the two sets as the only set under the key. The rows at `2^60` and `2^64` attempts allow `2^52.1` and
`2^56.1` blocks, where `proofs/block-sessions.md` has rows at `2^52` and `2^56`. -/
def Lines : Prop := (@Secure .small (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure .small (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure .large (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure .large (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The two sets give the kits of `Block.Statement.Composed`. -/
def Sets : Prop := @kit .small = lines18 ∧ @kit .large = wide18
/-- At up to `2^e` runs of single parties, the factor stays below `f`, and the terms of `total` that are no advantages stay below `2^-d`.
Here `m` counts the memberships, and `extra` bounds the scheme's added terms. -/
def Below (e : ℕ) (f : ℝ) (d : ℕ) : Prop := ∀ n ≤ 2 ^ e, ∀ m ≤ 2 ^ 40, ∀ extra ≤ (1 : ℝ) / 2 ^ 71, factor n ≤ f ∧
  (m : ℕ) / 2 ^ 294 + soundnessError n + factor n * (n * 2 ^ (-135 : ℝ) + extra) ≤ 1 / 2 ^ d
/-- **The small terms**, as arithmetic for `Figure`. The first row has room for blocks of 128 signers that hold `2^60` attempts, and the
second for those that hold `2^64`, each with `2^22` resharings, if few runs are spoiled. -/
def Small : Prop := Below 60 1.0001 69 ∧ Below 64 1.0012 66
/-- The claim at the order `2^12`, with at most `2^r` runs of single parties, `2^22` resharings and `2^180` calls and moves. The advantage at
ML-DSA-65 takes a factor `κ` and a power `e`, and `2^-300` covers `hashed k M / 2^512`. The last term covers the soundness error, the floor
of `bound` and `Q.extra k M`. -/
def InNumbers (N : ℕ) (κ e : ℝ) (r : ℕ) (f : ℝ) (d : ℕ) : Prop :=
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → n ≤ 2 ^ r → Q.resharings ≤ 2 ^ 22 →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + M ≤ 2 ^ 180 → let K := drawn Q false Z C R; let B := reduction Q C (reduce Q n A)
  let sum (x : ℝ) := K.trapdoorTerms (rules n) (admitted A) + f * (K.hidingTerms (rules n) (admitted A) + κ * x ^ e) + 1 / 2 ^ d
  forgery Q n A ≤ sum (toLattices Q.signer B + 1 / 2 ^ 4000) ∧ forgery Q n A ≤ sum (toForgery Q.signer B + 1 / 2 ^ 300)
/-- **The bound in numbers**, for the four rows of `Lines` in their order. The rows at `2^60` attempts take the first row of `Small`, and
those at `2^64` the second. -/
def Figure : Prop :=
  (@InNumbers .small (2 ^ 60) 1.06 0.9991 60 1.0001 69 ∧ @InNumbers .small (2 ^ 64) 1.24 0.9982 64 1.0012 66) ∧
  @InNumbers .large (2 ^ 60) 1.09 0.999 60 1.0001 69 ∧ @InNumbers .large (2 ^ 64) 1.37 0.9976 64 1.0012 66
end Block.Joined
