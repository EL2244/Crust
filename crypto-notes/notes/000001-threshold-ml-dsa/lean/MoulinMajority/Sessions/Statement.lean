import Resets.Statement.Guarded
import MoulinMajority.Model.KeyOnly
import MoulinMajority.Sessions.NoDraws
/-! # Majority Moulin in sessions: the protocol, the reduction and its claims

The protocol is an instance of Resets.Sessions. Each party has its own memory, and there is no ideal resource. Streams
and tags are values of one more random oracle at a pair key. The set-up is a program that plays the game of
Model/Game, such as an honest or a cheating key generation or resharing. It names a public value and the shares that
parties keep. Pair keys are uniform and come from the set-up.

The reduction runs the set-up in the game and then answers the adversary. It starts the runs of all parties of a task
when the first of them starts, names to the game the streams of honest parties with corrupt ones, makes the tags
itself, and marks each sender whose tag fails.

A key may be kept by several committees, as during a resharing. Its holding joins their parties, so an approval in any
of them counts, and requests name one threshold for the joined holding, which level reads off the public list of kept
keys. For one committee it can be the threshold of that committee. For several, their least threshold protects the key
while their corrupt parties together are fewer. Beyond that, Given bounds the threshold and Overlaps shows that a
value above the number of corrupt parties exists, but this value is a label chosen with the corrupt set. Approvals of
one request add up across these committees and across sessions, and at level 4 a request names its signing set, which
need not be one that the parties would accept. So with several committees, as few honest approvals as the weakest of
them needs can excuse a message. No witness has two committees.

Ideal or left out. Key generation and resharing run over ideal channels, before the first batch, and the set-up is
classical: no call in superposition comes before its end. The shares of corrupt parties reach the adversary through
the public value of the set-up. Pair keys are uniform strings of 64 bytes: ML-KEM, run keys, salts, seeds and their
hashes are left out, with their terms. Round 1 is absent: the number of the session stands for its nonces, and a party
remembers each number that it has used. A party that forgets one repeats its masks, which the compilers of Resets
address, and no term covers a repeated nonce or two sessions with one identifier. Messages are field elements, and a
tag covers the whole list of replies where the specification hashes it. The coordinator names the draw of the audit,
as in Model/Game. Steps note no release, so the claims count at approval alone. Commands to move a key, which the parties refuse or ignore, can make it count as
lost, and no forgery counts after this (Sessions/Refused has bounds without this loss). The caps bound all steps: M is at most
2^59, and a signature takes tens of steps. The calls and moves of the reduction are counted in Sessions/Claims, and
its work is not. A call of its private oracle on streams gets all 38 streams of an ordered pair of parties in one answer. No claim shows that a session signs. -/
open Common.Hop Common.Threshold MoulinMajority.Clean
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V Y α β : Type}

/-- A session, its task, a sender and a receiver. -/
structure Link (G : Setup) where (n : ℕ) (t : Task G) (a b : Party G)
/-- What the keyed oracle reads beside the key. -/
inductive Use (G : Setup) | stream (x : Link G) | tag (x : Link G) (late : Bool) (past : List (Broadcast G)) (e : Vals)
abbrev Use.Ans : Use G → Type | stream _ => PairStreams | tag .. => Mac
def Use.law : (x : Use G) → PMF x.Ans | stream _ => unif _ | tag .. => unif _
/-- H, ExpandA and the hash of the tie weights, and the keyed oracle. -/
abbrev Oracle (G : Setup) := Ora ⊕ PairKey × Use G
abbrev Oracle.Ans (G : Setup) : Oracle G → Type := Two Ora.Ans fun x => x.2.Ans
def Oracle.law (G : Setup) : (z : Oracle G) → PMF (Oracle.Ans G z) := laws Ora.law fun x => x.2.law
def lift (p : X α) : Prog (Oracle G) (Oracle.Ans G) α := p.via fun z => .ask (.inl z) .ret
/-- Party i answers its calls in session n from the oracles and its pair keys. -/
def Need.keyed (i : Party G) (keys : Party G → PairKey) (n : ℕ) : (x : Need G) → Prog (Oracle G) (Oracle.Ans G) x.Ans
  | .ora z => .ask (.inl z) .ret
  | .stream t j out => .ask (.inr (keys j, .stream (if out then ⟨n, t, i, j⟩ else ⟨n, t, j, i⟩))) .ret
  | .tag t j late past e => .ask (.inr (keys j, .tag ⟨n, t, i, j⟩ late past e)) .ret
  | .check t j late past e y => .ask (.inr (keys j, .tag ⟨n, t, j, i⟩ late past e)) fun v => .ret (decide (y = v))

abbrev Moves (G : Setup) := Prog (Move G) Move.Reply
/-- A set-up plays moves of the game, and names a public value and the shares to keep. -/
abbrev Driver (G : Setup) (V : Type) := Moves G (V × (KeyInfo → Bool))
/-- How the game of Model/Game answers a move. -/
abbrev core : (x : Move G) → GameState G → X (x.Reply × GameState G) := host (mode realHooks fun _ _ _ => pure 0)
/-- The pair of two parties, in order. -/
def pairOf (a b : Party G) : Party G × Party G := (min a b, max a b)
/-- What party i keeps: its own shares, and the public parts of the others. -/
def mine (l : Shares G) (i : Party G) : Shares G := l.map fun y => if y.1 = i then y else (y.1, y.2.1, 0)
/-- Each party gets what it keeps of the shares that the set-up names, and its pair keys. -/
def setup (D : Driver G V) : Prog (Oracle G) (Oracle.Ans G) ((types G V).Pub × (Party G → Shares G × (Party G → PairKey))) := do
  let ((v, keep), z) ← lift (D.serve core .init)
  let K ← sample (unif (Party G × Party G → PairKey))
  let l := z.2.stored.filter (keep ·.2.1)
  pure ((l.map (·.2.1), v), fun i => (mine l i, fun j => K (pairOf i j)))
/-- A key counts if an honest party keeps a share of it, all kept shares with its number carry one public key, and each
committee that keeps them reaches the threshold of the holding with its own threshold and the corrupt parties of the
others. -/
def Given (level : List KeyInfo → ℕ → ℕ) (pub : (types G V).Pub) (h : Holding (types G V)) : Prop := ∃ key ∈ pub.1, holding G V level pub.1 key = h ∧
  ∀ k ∈ pub.1, k.keyNo = key.keyNo → holding G V level pub.1 k = h ∧ h.com.T ≤ G.threshold k.committee + #((h.com.parties ∩ G.corrupt) \ G.members k.committee)
/-- A set-up, the threshold that requests name for each number of a key, and the form in which the answer of a party
leaves it. -/
structure Form (G : Setup) (V Y : Type) where (driver : Driver G V) (level : List KeyInfo → ℕ → ℕ) (code : Out G → Y)
/-- The protocol. Its verifier is Verify_internal of ML-DSA-65 with at most 55 hints. -/
@[reducible] def sessions (D : Form G V Y) : Resets.Sessions (types G V) (Oracle G) (Oracle.Ans G) where
  In := In G
  Out := Y
  Store := Shares G × (Party G → PairKey)
  Mem := Option ℕ × Memory G
  Coins := Coins G
  setup := setup D.driver
  card _ i := i
  given := Given D.level
  coins := coinLaw G
  fresh := (none, {})
  next i s m n x c := (fun y => ((D.code y.1, []), some (m.1.getD x.1), y.2)) <$>
    (step D.level i s.1 c m.2 (slot m.1 x.1) x.2).via (Need.keyed i s.2 n)
  tossed _ _ _ _ _ _ := (((still_step ..).via fun x => ⟨by cases x <;> exact fun _ => trivial⟩).map _).1
  verify _ k msg σ := lift do KeyOnly.accepts hash 55 ⟨k.1, ← call (Ora.a k.1), k.2⟩ msg σ
  echo _ _ := none
abbrev plain (D : Form G V Y) := (sessions D).plain
/-- Static corruption. The claims add the bound of Setup.Ok on each committee. -/
def model (D : Form G V Y) : Model (plain D) := .static fun c => c.T - 1
/-- The chance of a forgery at level 4, counted at approval, with all oracles random. -/
def forgery (D : Form G V Y) (A : Threshold.Adversary (plain D) (Forgery (types G V))) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt ((model D).unapproved 4) A

/-- The reduction's own oracles: the keyed oracle at any key, and its values under the key of each pair. -/
abbrev Cell (G : Setup) := Keyed.Cell PairKey (Party G × Party G) (Use G)
abbrev Both (G : Setup) := Prog (Move G ⊕ Cell G) (Two Move.Reply (Keyed.Cell.Ans Use.Ans))
def move (x : Move G) : Both G x.Reply := .ask (.inl x) .ret
def Use.pair : Use G → Party G × Party G | stream x | tag x .. => pairOf x.a x.b
/-- The value at x under the key of its pair. -/
def cell (x : Use G) : Both G x.Ans := .ask (.inr (.own x.pair x)) .ret
/-- The counts of runs before and after the commit point, and of tags. -/
structure Counts where (runs phases tags : ℕ)
def counts : Both G Counts := do
  let a ← move .look; let b ← move (.online .look); pure ⟨a.2, b.2.1.length, a.1.length + b.1.length⟩
/-- A run of an honest party: its number in the game, its replies, the count of replies that it took in this phase, and
whether it waits. -/
structure Place (G : Setup) where (no : ℕ) (past : List (Broadcast G)) (took : ℕ) (waits : Bool)
/-- The runs of one honest party in one session. -/
structure Book (G : Setup) where (t : Task G) (batch : Place G) (phases : ℕ → Option (Place G))
/-- kept lists the shares that parties keep, shown the keys of pairs with a corrupt party, nonces the numbers in the game
of the runs of each session and task, made the tags that honest parties made, and first the number of the first input
of each party in each session. -/
structure Books (D : Form G V Y) where
  (log : Log (plain D)) (kept : List (Party G × KeyInfo)) (shown : List ((Party G × Party G) × PairKey))
  (nonces : List ((ℕ × Task G) × (Party G → ℕ ⊕ ℕ))) (made : List (Use G)) (book : Party G → ℕ → Option (Book G))
  (first : Party G → ℕ → Option ℕ)
variable {D : Form G V Y} (b : Books D) (i : Party G) (n : ℕ) (t : Task G)
def Books.set (x : Book G) (made : List (Use G)) : Books D :=
  { b with book := update b.book i (update (b.book i) n (some x)), made := made ++ b.made }
/-- The parties whose tags fail. The tag of an honest party counts only if that party made it. -/
def failing (late : Bool) (past : List (Broadcast G)) (l : Party G → Vals) (tags : Party G → Mac) : Both G (Finset (Party G)) :=
  (fun ok => univ.filter (ok · = false)) <$> each G.n fun j => let x := Use.tag ⟨n, t, j, i⟩ late past (l j)
    (fun v => decide (tags j = v ∧ (j ∈ G.corrupt ∨ x ∈ b.made))) <$> cell x
/-- The move x of the game for party i, with the tags on its message if the game logs one, and the counts before and
after. -/
def play (x : Move G) (said : x.Reply → Response G) (at' : Counts → Counts → Bool × List (Broadcast G)) :
    Both G (Out G × List (Use G) × Counts × Counts) := do
  let c ← counts; let y ← said <$> move x; let c' ← counts
  let point (body : Message G) (j : Party G) := Use.tag ⟨n, t, i, j⟩ (at' c c').1 (at' c c').2 (body.entry j)
  match y with
  | .sent body => if c'.tags ≤ c.tags then pure ((y, 0), [], c, c') else
      (fun tags => ((y, tags), ((List.finRange G.n).map (point body)).reverse, c, c')) <$> each G.n fun j => cell (point body j)
  | _ => pure ((y, 0), [], c, c')
def sent (y : Out G) : Bool := y.1 matches .sent _
/-- The first party of a session and task starts the runs of all its parties in the game. -/
def startRuns : Both G (Books D × (Party G → ℕ ⊕ ℕ)) := (b.nonces.lookup (n, t)).elim (do
    let l ← (t.parties.sort (· ≤ ·)).mapM fun j => do
      let c ← counts; let _ ← move (.start j t); let c' ← counts
      pure (j, if c.runs < c'.runs then Sum.inl c.runs else .inr 0)
    let root (j : Party G) : ℕ ⊕ ℕ := (l.lookup j).getD (.inr 0)
    pure ({ b with nonces := ((n, t), root) :: b.nonces }, root)) fun root => pure (b, root)
/-- The answer to a step of honest party i in run k of session n. -/
def answer (k : ℕ) (x : Command (types G V) ⊕ In G) : Both G (Out G × Books D) :=
  let idle : Both G (Out G × Books D) := pure ((.quiet, 0), b)
  match k, x, b.book i n with
  | 0, .inl (.other (.task t@(.batch _ key _))), none => if t.Ok ∧ i ∈ t.parties ∧ (i, key) ∈ b.kept then do
      let (b, root) ← startRuns b n t
      let named ← each G.n fun j => if j ∈ G.corrupt then do
        pure (some (← cell (.stream ⟨n, t, i, j⟩), ← cell (.stream ⟨n, t, j, i⟩))) else pure none
      let no := (root i).getLeft?.getD 0
      let (y, made, _) ← play i n t (.reply no { nonces := root } ⟨named, 0, ∅⟩) id fun _ _ => (false, [{}])
      pure (y, b.set i n ⟨t, ⟨no, [{}], 0, sent y⟩, fun _ => none⟩ made)
    else idle
  | k + 1, .inl (.sign r@⟨_, _, _, .attempts ts⟩), some s => match s.phases 0, s.t.afterCommit with
    | some p, .batch S key _ =>
      if s.phases (k + 1) = none ∧ r.share = holding G V D.level (b.kept.map (·.2)) key ∧ r.signers = S ∧ ts.length ≤ 32 then do
        let past := { request := (ts, r.msg) } :: p.past
        let (y, made, c, c') ← play i n s.t (.online (.sign p.no ts r.msg)) id fun _ _ => (true, past)
        pure (y, if c.phases < c'.phases then
          b.set i n { s with phases := update s.phases (k + 1) (some ⟨c.phases, past, 0, sent y⟩) } made else b)
      else idle
    | _, _ => idle
  | k, .inr (.reply r handed tags), some s => if r.request.1 ≠ [] then idle else match s.phases k with
    | some p => if p.waits then do
        let spread := p.took = if k = 0 then 0 else 1
        let bad ← failing b i n s.t true p.past (if spread then handed false else r.list) tags
        let (y, made, _) ← play i n s.t (.online (.next p.no r ⟨fun _ => none, handed, bad⟩)) id fun _ _ => (true, r :: p.past)
        pure (y, b.set i n { s with phases := update s.phases k (some ⟨p.no, r :: p.past, p.took + 1, sent y⟩) } made)
      else idle
    | none => if k = 0 ∧ s.batch.waits then do
        let bad ← failing b i n s.t false s.batch.past r.list tags
        let d : Transcript G := ⟨s.t, r :: s.batch.past⟩
        let (y, made, c, c') ← play i n s.t (.reply s.batch.no r ⟨fun _ => none, handed, bad⟩) id fun c c' =>
          if c.phases < c'.phases then (true, d.afterCommit.past) else (false, d.past)
        pure (y, b.set i n (if c.phases < c'.phases then
          { s with batch.waits := false, phases := update s.phases 0 (some ⟨c.phases, d.afterCommit.past, 0, sent y⟩) }
          else { s with batch := ⟨s.batch.no, d.past, 0, sent y⟩ }) made)
      else idle
  | 0, .inr .stop, some s => (fun y => ((y, 0), b.set i n { s with batch.waits := false } [])) <$> move (.abort s.batch.no)
  | _, _, _ => idle
/-- The answer to a move of the adversary. -/
def front : (x : Threshold.Move (plain D)) → Books D → Both G (x.Reply × Books D)
  | .oracle (.inl z), b => .ask (.inl (.online (.ora z))) fun y => .ret (y, b)
  | .oracle (.inr (k, x)), b => match b.shown.find? fun p => p.2 = k ∧ p.1 = x.pair with
    | some p => .ask (.inr (.own p.1 x)) fun y => .ret (y, b)
    | none => .ask (.inr (.base k x)) fun y => .ret (y, b)
  | .step i run x, b => if ¬ b.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ b.log.Started i run t) then
      let n := run.unpair.1; let k := run.unpair.2
      (fun y => (some (D.code y.1, []), { y.2 with
        log := b.log.add (.step i run x (D.code y.1) []), first := update b.first i (update (b.first i) n (some ((b.first i n).getD k))) })) <$>
        answer b i n (slot (b.first i n) k) x
    else pure (none, b)
  | .corrupt _, b => pure (none, b)
  | .ideal _ x, _ => x.elim
/-- The pairs with a corrupt party. -/
def corruptPairs (G : Setup) : List (Party G × Party G) := (univ.filter fun p => p.1 ≤ p.2 ∧ (p.1 ∈ G.corrupt ∨ p.2 ∈ G.corrupt)).toList
/-- The reduction, with a last step that turns the output of the adversary into its own. -/
def relay (D : Form G V Y) (last : α → Books D → Both G β) : Layer ((types G V).Pub × (Party G → Option (plain D).State))
    (Threshold.Move.Reply (S := plain D)) α Unit (Move.Reply (G := G)) β where
  σ := Books D
  Z := Cell G
  V := Keyed.Cell.Ans Use.Ans
  ν := Keyed.Cell.law Use.law
  first _ := do
    let (v, keep) ← D.driver.via move
    let kept := (← move (.online .look)).2.2.filter (keep ·.2)
    let shown ← (corruptPairs G).mapM fun p => (p, ·) <$> sample (unif PairKey)
    let pub := (kept.map (·.2), v)
    pure ((pub, fun i => if i ∈ G.corrupt then some ((kept.map fun y => (y.1, y.2, 0), fun j => (shown.lookup (pairOf i j)).getD 0), fun _ => (none, {})) else none),
      ⟨⟨pub, G.corrupt.toList.map .corrupt⟩, kept, shown, [], [], fun _ _ => none, fun _ _ => none⟩)
  host := front
  last := last
/-- It names a kept share of the key of the forgery. -/
def toGame (D : Form G V Y) := relay D fun (f : Forgery (types G V)) b => do
  let l := (← move (.online .look)).2.2
  pure (Win.forged (l.findIdx fun x => decide (x.2 ∈ b.log.pub.1 ∧ f.origin.com.label = x.2.keyNo)) f.msg f.sig)

/-- The moves that start a batch. -/
def startsBatch : Move G → Bool | .start _ (.batch ..) => true | _ => false
/-- The set-up makes no such move. It makes at most n₀ calls and M₀ other moves, of which S₀ start a run. The caps of the
game leave room for M steps. -/
def Room (D : Driver G V) (n₀ M₀ S₀ M : ℕ) : Prop := Law.Calls startsBatch D 0 ∧ Law.Calls Move.isOra D n₀ ∧
  Law.Calls (!Move.isOra ·) D M₀ ∧ Law.Calls (· matches .start ..) D S₀ ∧ S₀ + min G.n 128 * M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ 32 * M ≤ G.maxAttempts
/-- Two pairs with one key, and guessed tags. -/
def slack (G : Setup) (M : ℕ) : ℝ := G.n ^ 4 / 2 ^ 513 + M * G.n / 2 ^ 256
/-- A forgery costs a forgery in the game of Model/Game, beside a search for a hidden pair key, two pairs with one key and guessed tags. -/
def ToGame : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) A (v : Gains) n₀ M₀ S₀ M, G.Ok → Room D.driver n₀ M₀ S₀ M →
  v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
  Near (forgery D A) ((game (KeyOnly.stock false false)).chance ((toGame D).run A)) (v.hideX 1 0 (1 / 2 ^ 512))
    (v.hideE 1 0 (1 / 2 ^ 512) + slack G M)
/-- The parties answer as the game does under the reduction: each event on what the adversary sees is at most as likely
here, beside the same terms. The complement of the event gives the other direction, as a difference. -/
def SameReplies : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (A : Threshold.Adversary (plain D) Bool) (v : Gains) n₀ M₀ S₀ M, G.Ok →
  Room D.driver n₀ M₀ S₀ M → v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun b _ => pure (b = true)) A)
    ((game fun b _ => pure b).chance ((relay D fun b _ => pure b).run A)) (v.hideX 1 0 (1 / 2 ^ 512)) (v.hideE 1 0 (1 / 2 ^ 512) + slack G M)
/-- The moves of the reduction. -/
def moves (M₀ M : ℕ) : ℕ := M₀ + 645 * M + 2
/-- The bound for a classical adversary with n calls of the oracles and M other moves. -/
def AgainstClassical : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (A : Threshold.Adversary (plain D) (Forgery (types G V))) (n₀ M₀ S₀ M n : ℕ),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Sizes G (moves M₀ M) → n + n₀ ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let N : ℝ := moves M₀ M + 2
  forgery D A ≤ KeyOnly.bound G false ((toGame D).run A) ((n + n₀ + 4096 * N) / 2 ^ 512) + (n + n₀ + 1024 * N) ^ 2 / 2 ^ 513 +
    n / 2 ^ 512 + slack G M
/-- The bound for an adversary with n calls in superposition, in d layers, and h classical calls. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (n₀ M₀ S₀ M n d h : ℕ)
  (A : Quantum.Attacker _ (Threshold.Move (plain D)) Threshold.Move.Reply (Forgery (types G V))),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Sizes G (moves M₀ M) → n + d + h + n₀ ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h →
  Sends Threshold.Move.isOracle A.shadow M → let N := moves M₀ M + 2; let v := Gains.quantum n d h
  Near (forgery D A.shadow) (KeyOnly.bound G false ((toGame D).run A.shadow) (v.search 1 (n₀ + 4096 * N) (1 / 2 ^ 512)) +
    v.collide 1 (n₀ + 1024 * N) (1 / 2 ^ 512)) (v.hideX 1 0 (1 / 2 ^ 512)) (v.hideE 1 0 (1 / 2 ^ 512) + slack G M)
/-- The premises of ToGame can hold with room for one step, and the set-up can end with a protected key, where the
committee has as many corrupt parties as it bears and each honest party keeps a share. -/
def KeyIsGiven : Prop := ∃ (G : Setup) (D : Form G Unit (Out G)) (n₀ M₀ S₀ : ℕ) (o : (z : Oracle G) → Oracle.Ans G z), G.Ok ∧
  Room D.driver n₀ M₀ S₀ 1 ∧ ∃ r ∈ (fixed o (setup D.driver)).support, ∃ key ∈ r.1.1,
    (model D).Protects ⟨r.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit D.level r.1.1 key) ∧ 0 < G.f key.committee ∧
    #(G.members key.committee ∩ G.corrupt) = G.f key.committee ∧ ∀ j ∈ G.members key.committee \ G.corrupt, ∃ v, (j, key, v) ∈ (r.2 j).1
/-- Also while several committees keep shares of a key, some threshold lets it count and exceeds the number of their
corrupt parties. -/
def Overlaps : Prop := ∀ (G : Setup) (V : Type) (pub : (types G V).Pub), G.Ok → ∀ key ∈ pub.1,
  (∀ k ∈ pub.1, k.keyNo = key.keyNo → k.rho = key.rho ∧ high k.t = high key.t ∧ (G.members k.committee).Nonempty) → ∃ T, ∀ level, level pub.1 key.keyNo = T →
    Given level pub (holding G V level pub.1 key) ∧ #((holding G V level pub.1 key).com.parties ∩ G.corrupt) < T
end MoulinMajority.Sessions
