import Block.Statement.Composed
import MoulinUnaided.Statement.Counts
/-! # Blocks with many key generations

The parties run the machines of `Scheme`, over the same board. The resource now names up to `G` tries of key generation (`G` is `Q_kg`), and
each try gets a key of its own. `G` counts every try that is named, also one that fails and one that no party runs. So these claims
cover a key that is made at a later try, which the claims on `Scheme` do not, since its resource names one try alone. One machine holds the
shares of all keys, and all keys have the kit's parameter set.

*Names.* In the protocol the name of a session is a hash of its task, so it fixes the stored share that a block reads. Here the name
`sid` of a session that makes a block fixes that share as `home sid`, and the scheme tests this. A party refuses to join such a session on
another share, and the resource refuses to name a block in it on another share. The specification has neither test. Both stand for
the rule that each party derives the name from a task that names the share. So a coin serves the key under which its session was joined, and the adversary still names the signers after
it has seen the coin. Without the tests a coin that was shown before a key was made could serve that key, which neither the
protocol nor the ideal signer allows. No control shows that the claims fail without them, and no term pays for two
tasks with one hash.

*Caps.* The caps on resharings, coins and attempts count over all keys, where `proofs/block-sessions.md` counts resharings and coins for each
key. The rows for `2^60` attempts hold the coins of one key at its cap of `2^52`, and those for `2^64` the coins of 17 such keys.

*Loss.* Keys share no secret. So a reduction guesses the number `g` of the attacked try, passes the sessions on that key to the game with
one key, and runs all other sessions itself. The claims cost a sum of `G` terms. The reduction passes on the name of every resharing, so
each term pays the factor `exp ((1 + Q_rs) α/10^12)` for the resharings of all keys, where the bound of that file pays for those of one key. At an
advantage of `2^-128` and the best order `α`, share conversion costs each term under 0.1 bit at `2^22` resharings in all, and about 5, 14 and 57
bits at `2^35`, `2^38` and `2^42` (computed, not proved here). At the order `2^12` of the figures each term passes 1 at `2^35` (`AllResharings`).

The adversary is classical, and `ManyQuantum` has the quantum form. What is ideal and what is left out is listed in `Scheme` and `Prep`. The coin is
trusted. Long-term keys are left out. A party draws them afresh for each committee, so only the tries of one committee share
them. The engine's escrow matrices, which all key generations share, are left out with the engine. -/
noncomputable section
namespace Block
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]

/-! ## The scheme -/
/-- The keys that the resource holds from the start, and the number of the key on which each session works. -/
structure Keys where (key : List Pair) (number : ℕ → ℕ)
/-- The stored share that the name of a block's session fixes. Each share is the home of infinitely many names. -/
def home (sid : ℕ) : ℕ := sid.unpair.1
/-- The command has a party join a session on another share than the name fixes. -/
def Astray (x : Command τ ⊕ In) : Prop := ∃ sid old, x = .inl (.other (.coin sid old)) ∧ home sid ≠ old
/-- A block reads the share that the name of its session fixes. -/
def Task.Homed (sid : ℕ) : Task → Prop | .batch old .. => home sid = old | _ => True
/-- `Prep.name` with the cap `G` on tries of key generation, and with the test of a block's name. -/
def Prep.nameUpTo (b : Prep) (G : ℕ) (Q : Caps) (bad : ℕ → Prop) (sid : ℕ) (t : Task) (N : Named) : Prep :=
  let n := b.count + match t with | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)
  if b.named sid = none ∧ t.Fit bad ∧ n ≤ (G, Q.resharings, Q.blocks) ∧ b.Tossed sid t ∧ t.Homed sid then
    { b with named := update b.named sid (t, N), count := n } else b
/-- A key generation works on the key with its own number, and any other session on the key of the session that it reads. -/
def Keys.draw (bad : ℕ → Prop) (sid : ℕ) (t : Task) (N : Named) (k : Keys) : Prog Oracle Oracle.Answer ((ℕ → Fetched) × Keys) := do
  let j := k.number (t.old.getD sid)
  pure (deliver bad t N (← sample (totals (k.key.getD j 0) t)) (← sample Extra.law), ⟨k.key, update k.number sid j⟩)
/-- The protocol with `G` keys. Tries of key generation are numbered from 0 in the order in which the adversary names them. A party
that is told to join a session on the wrong share does nothing. -/
@[reducible] def manyProtocol (G : ℕ) (Q : Caps) : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := (protocol Q).Out
  State := Machine
  Shared := Prep × Keys
  Ask := Ask
  Ans := Ask.Ans
  setup := do pure ((), fun _ => .init, .empty, ⟨.ofFn (← sample (each G fun _ => Stock.key)), 0⟩)
  card _ i := i
  coins := .pure ()
  step i n x _ m := if Astray x then m.quiet else m.step i n x
  ideal bad
    | _, .name sid t N, (b, k) => pure ((), b.nameUpTo G Q bad sid t N,
        if b.named sid = none then ⟨k.key, update k.number sid b.count.1⟩ else k)
    | c, x, z => Prep.answer Q bad (Keys.draw bad) (fun _ => sample (unif kit.Pub)) c x z
  verify := (protocol Q).verify
abbrev many (G : ℕ) (Q : Caps) : Scheme τ Oracle Oracle.Answer := (manyProtocol G Q).onBoard
/-- The chance of a forgery under any of the keys, in the model and at the level of `forgery`. -/
def forgeryMany (G : ℕ) (Q : Caps) (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) : ℝ :=
  (capped _ Q).adv (.random Oracle.law) C ((capped _ Q).unanswered 4) A

variable {G : ℕ} {Q : Caps} (g : ℕ)

/-! ## The reduction to one key -/
/-- The session is try number `g`, or it reads the shares of such a session. Code for this test walks a chain of up to `Q.resharings + 2`
names, with a guard, since a resharing may name itself. -/
inductive Ours (z : Prep × Keys) : ℕ → Prop
  | born {sid c N} : z.1.named sid = some (.keygen c, N) → z.2.number sid = g → Ours z sid
  | next {sid t N o} : z.1.named sid = some (t, N) → t.old = some o → Ours z o → Ours z sid
/-- The session in which a command starts a run. A party that joins a session reads its stored share alone, and a coordinator's
run reads public values alone. -/
def session : Command τ → Option ℕ
  | .keygen _ (.keygen sid) | .reshare _ _ (.reshare sid ..) | .other (.coin _ sid) | .other (.batch sid ..)
  | .sign ⟨_, _, _, .attempt sid _⟩ => sid
  | _ => none
/-- The command starts the run of a new party of a resharing. -/
def Joins (x : Command τ ⊕ In) : Prop := ∃ h c sid old S, x = .inl (.reshare h c (.reshare sid old S true))
/-- The game with many keys lets the step run, the party does not refuse it, and its run belongs to a session on key `g`. -/
def Passed (u : Config (many G Q)) (i n : ℕ) (x : Command τ ⊕ In) : Prop :=
  (¬ u.log.Corrupt i ∧ (capped _ Q).allows u.log i n x ∧ (x.isLeft → ∀ c, ¬ u.log.Started i n c)) ∧ ¬ Astray x ∧
    ∃ c, (x = .inl c ∨ u.log.Started i n c) ∧ ∃ sid ∈ session c, Ours g u.shared.1 sid
/-- The names that go on: try number `g`, each resharing of any key, and each block on key `g`. -/
def Serves (z : Prep × Keys) : Task → Prop | .keygen _ => z.1.count.1 = g | .reshare .. => True | .batch old .. => Ours g z old
abbrev Outer (Q : Caps) := Prog (Move (scheme Q)) Move.Reply
/-- A move in the game with one key. -/
def pass (x : Move (scheme Q)) : Outer Q x.Reply := call x
/-- The reduction answers the move on its own copy `u` of the game with many keys. -/
def here (x : Move (many G Q)) (u : Config (many G Q)) : Outer Q (x.Reply × Config (many G Q)) :=
  ((capped _ Q).answer x u).via fun z => pass (.oracle z)
/-- How the reduction answers. The copy keeps the whole log, all names, all coins and the order of all honest acts. -/
def keyHost : (x : Move (many G Q)) → Config (many G Q) → Outer Q (x.Reply × Config (many G Q))
  | .step i n x, u =>
    if Joins x then do
      let r ← here (.step i n x) u
      if r.1.isSome then let _ ← pass (.step i n x)
      pure r
    else if Passed g u i n x then do
      let y ← pass (.step i n x); let l ← pass (.ideal none (.inr (.inr .heads)))
      pure (y, ⟨y.elim u.log fun y => u.log.add (.step i n x y.1 y.2), u.state, u.shared.1,
        { u.shared.2 with heads := u.shared.2.heads ++ l.getD [] }⟩)
    else here (.step i n x) u
  | .ideal c (.inl (.name sid t N)), u => do
    let r ← here (.ideal c (.inl (.name sid t N))) u
    if u.shared.1.1.named sid = none ∧ (r.2.shared.1.1.named sid).isSome ∧ Serves g u.shared.1 t then
      let _ ← pass (.ideal c (.inl (.name sid t N)))
    pure r
  | .ideal c (.inl (.coin sid)), u => let b := u.shared.1.1
    if Ours g u.shared.1 (home sid) ∧ b.coins.lookup sid = none ∧ b.coins.length < Q.blocks then
      (fun y => (y, ⟨u.log, u.state, ((Option.join y).elim b (b.toss sid), u.shared.1.2), u.shared.2⟩)) <$> pass (.ideal c (.inl (.coin sid)))
    else here (.ideal c (.inl (.coin sid))) u
  | .ideal c (.inr (.inr (.sum a))), u => if Ours g u.shared.1 a.1.sid then (·, u) <$> pass (.ideal c (.inr (.inr (.sum a))))
    else here (.ideal c (.inr (.inr (.sum a)))) u
  | .ideal c (.inr (.inr (.check a))), u => if Ours g u.shared.1 a.1.sid then (·, u) <$> pass (.ideal c (.inr (.inr (.check a))))
    else here (.ideal c (.inr (.inr (.check a)))) u
  | .ideal c (.inr (.inr (.offer i σ p))), u => do
    let _ ← pass (.ideal c (.inr (.inr (.offer i σ p)))); here (.ideal c (.inr (.inr (.offer i σ p)))) u
  | x, u => here x u
/-- The adversary against the scheme with one key that bets on try number `g`. It first draws `G` keys for its copy. -/
def atKey {α : Type} (C : Finset ℕ) (A : Adversary (many G Q) α) : Adversary (scheme Q) α := fun _ => do
  let (_, state, shared) ← (many G Q).setup.via fun z => pass (.oracle z)
  Prod.fst <$> (A ((), fun i => if i ∈ C then some (state i) else none)).serve (keyHost g) ⟨⟨(), C.toList.map .corrupt⟩, state, shared⟩

/-! ## Claims -/
/-- **Many keys from one.** A forger against `G` tries of key generation wins no more often than the `G` reductions win together. -/
def ManyKeys : Prop := ∀ [Kit] G Q C (A : Adversary (many G Q) (Forgery τ)),
  forgeryMany G Q C A ≤ ∑ g ∈ range G, forgery Q C (atKey g C A)
/-- A move against the scheme with one key, as the same move against the scheme with many. -/
def toMany : (x : Move (scheme Q)) → Prog (Move (many G Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := many G Q) z)
  | .step i n x => call (Move.step (S := many G Q) i n x)
  | .corrupt i => call (Move.corrupt (S := many G Q) i)
  | .ideal c x => call (Move.ideal (S := many G Q) c x)
/-- The move fails one of the two tests of names, which the scheme with one key does not make. -/
def Stray : Move (scheme Q) → Prop
  | .step _ _ x => Astray x
  | .ideal _ (.inl (.name sid t _)) => ¬ t.Homed sid
  | _ => False
/-- The adversary makes no such move, whatever the replies, but for draws of chance 0. -/
def Keeps {α : Type} (A : Adversary (scheme Q) α) : Prop := ∀ x, Law.Calls (Stray ·) (A x) 0
/-- **With one try this is the scheme of `Scheme`**, for adversaries whose names pass the tests. -/
def OneKey : Prop := ∀ [Kit] Q C (A : Adversary (scheme Q) (Forgery τ)), Keeps A →
  forgeryMany 1 Q C (fun x => (A x).via toMany) = forgery Q C A
/-- **The reduction makes few calls.** It forwards each oracle call once, and makes at most 39 oracle calls and 2 other moves for each
other move. Its time is not counted. -/
def CheapKeys : Prop := ∀ [Kit] G Q g, Light Move.isOracle Move.isOracle (keyHost (G := G) (Q := Q) g) 39 2
section
variable (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) (n M : ℕ)
/-- The adversary makes `n` oracle calls and `M` other moves, the drawn blocks of all keys hold at most `N` attempts, at most `2^60` attempts
are requested under all keys, and a check names one value. -/
def ManyWithin (N : ℕ) : Prop := kit.m * Q.blocks ≤ N ∧ Q.attempts ≤ 2 ^ 60 ∧ Q.names = 1 ∧
  (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M
/-- The three endings, for a bound `b` on each guess as a function of its solvers' advantage and a term `e` for all guesses together. The
term `hit` pays for a message whose `μ` equals `H(pk)`. The first ending is MLWE plus SelfTargetMSIS at the parameters of ML-DSA-65. The second is
key-only forgery against ML-DSA-65 with `t` in full, plus key recovery. The third is EUF-CMA of the stock signer with the stock public key
and the loop bound `L`, by two forgers that ask for `probes` signatures each and run a solver `S` of linear programs. It is void at `2^37`
signatures and loses under `2^-170` at `2^38` (`Probing` in `Quantum`). No claim here counts the calls or the time of this last step. -/
def Endings (b : ℝ → ℝ) (hit e : ℝ) : Prop := let B g := reduction Q C (atKey g C A)
  forgeryMany G Q C A ≤ ∑ g ∈ range G, b (toLattices Q.signer (B g)) + e ∧
  forgeryMany G Q C A ≤ ∑ g ∈ range G, b (toForgery Q.signer (B g) + hit) + e ∧
  ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → forgeryMany G Q C A ≤ ∑ g ∈ range G, b (toStock Q.signer (B g) pre S probes L + hit) + e
end
/-- **A forger under any of `G` keys** gives solvers for each guess, at the loss `l` of the nonce's rejection theorem. -/
def ManySecure (N : ℕ) (l : Loss) : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)) α n M, ManyWithin A n M N →
  1 < α → α ≤ 2 ^ 16 → n + 1059 * M ≤ 2 ^ 256 →
  Endings C A (bound l Q.resharings α) (hashed (n + 39 * M) (2 * M) / 2 ^ 512) (G * Q.extra (n + 39 * M) (2 * M))
/-- **Any kit**, given the claim for one key at a loss with an order from 1 and no negative term. -/
def ManyComposes : Prop := ∀ [Kit] N l, 1 ≤ l.a → 0 ≤ l.c → 0 ≤ l.e → Secure N l → ManySecure N l
/-- **Blocks of 238 attempts on lines in 18 directions**, at each of the two parameter sets as the only set of all keys, and at both caps. -/
def ManyLines : Prop :=
  (@ManySecure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @ManySecure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @ManySecure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @ManySecure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- **The added terms.** At the caps of `Small`, read over all keys, the terms for checks and collisions stay below `G/2^71`. Each guess pays for
all checks of the game, although each check belongs to one key, so this term is loose by up to the factor `G`. -/
def ManySmall : Prop := ∀ (G : ℕ) (Q : Caps) n M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → 238 * Q.blocks ≤ 2 ^ 64 → Q.attempts ≤ 2 ^ 60 →
  n + 41 * M ≤ 2 ^ 180 → G * Q.extra (n + 39 * M) (2 * M) ≤ G / 2 ^ 71
/-- At `2^22` resharings over all keys, `2^180` calls and moves and the order `2^12`: a factor `k` and a power `p` on each guess's advantage, and for
each guess the floor `1.05 * 2^-E` of the ideal signer and the `2^-71` of `ManySmall`. With all advantages 0, and at the stock ending about `2^38` signatures for each forger, this is
about `G/2^71`. -/
def ManyInNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)) n M, ManyWithin A n M N →
  Q.resharings ≤ 2 ^ 22 → n + 41 * M ≤ 2 ^ 180 →
  Endings C A (fun Y => k * (Y + 1 / 2 ^ 4000) ^ p) (1 / 2 ^ 300) (G * (1.05 / 2 ^ E + 1 / 2 ^ 71))
/-- **In numbers**, at both sets and both caps. -/
def ManyFigure : Prop := (@ManyInNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @ManyInNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @ManyInNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @ManyInNumbers wide18 (2 ^ 64) 1.37 0.9976 130
/-- **A limit.** At the order `2^12` and `2^35` resharings in all, such as `2^13` keys with `2^22` each, each term of the sum passes 1, at the loss of
each row and whatever the advantage. -/
def AllResharings : Prop := ∀ (l : Loss) (Y : ℝ), 0 ≤ l.c → 1 / 2 ^ 131 ≤ l.e → 0 ≤ Y + 1 / 2 ^ 4000 → 1 < bound l (2 ^ 35) 4096 Y
end Block
