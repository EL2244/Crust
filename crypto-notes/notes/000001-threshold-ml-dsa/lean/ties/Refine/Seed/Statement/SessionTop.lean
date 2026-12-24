import Refine.Seed.Statement.Session
import Refine.Seed.Statement.Top
import Seed.Statement.SessionSigned

/-!
# The session's bounds hold for the game played with the code's rounds

In the code's game an adversary hands a process the bytes of a delivery and gets the bytes or the abort that
Member::step returns. A root becomes final on the bytes of a proof that the code's test passes. The other calls are
those of Seed.Statement.SessionKem. Beside the code's members the game keeps the machine's state, which moves on the
posts that Refine.Seed.Log reads, with no filter but ML-DSA's verification. The events speak of this state, of which
the members that may still run hold a part. The
claims say that the code answers as the machine does and holds its state, that a written-out wrapper turns each
adversary into one of Seed.Statement.SessionKem with the same chance of each event, and that the bounds of that game
follow. Two terms are added: Forge, the advantage of a written-out reduction against ML-DSA for each key plus the squared number of processes times the chance
that two session keys meet, and the chance
that two inputs of the digests meet.

ML-DSA enters on bytes, as the code calls it, and not as a scheme of Seed.Statement.SessionSigned: the code signs a
post's digest, which for a dealing and a file is also its name in later posts, and a body's bytes read the state of
their reader. ML-KEM enters as the parameter kem of the model's claim.

What stays outside. (1) The oracles are the model's, on objects. Each round of each process runs under its own outside
calls, which read the bytes that it hashes as the object that they encode in the state that the machine reaches in that
round; the digest of a run ignores the context, and the draws and the root ignore the seed, context and bytes that the code passes, but that purpose 6 tells the
process's seed from the phase's. The adversary calls these
oracles on objects. H(post; ·) on other heads is one
table on bytes. That one hash on bytes serves for all of them is not claimed. All malformed parts share the digest of
no part. (2) The root is the oracle's value on the machine's whole table, so the Merkle tree, the paths and the table's
bytes are not in the game. (3) A process's keys and coins are independent draws, not expansions of one seed. The coins
of signatures and the key for the next phase are any fixed values. (4) The chain is the call fix. Votes,
memory and the carry are the model's calls, and erasure is the call erase. (5) One setup is one attempt. (6) A process
takes no more rounds after its keys fail or too few dealers count, where the code drops its dealing. (7) Lasting keys
are honest draws from G.lasting, which no premise ties to ext::lasting_pair and lasting_key (Refine.Seed.Witness.ok_met
meets Ok with them), and verifyKey gives a
lasting key expanded, not the bytes that a deployment publishes. The lasting ML-DSA and ML-KEM keys of all parties are
such draws, those of parties corrupt from the start too, where Setup::new takes any listing that passes its checks.
Forge's game takes the caller's coins, which asks more of ML-DSA than the stock game. Adversaries are classical. (8) The session's sid is
fixed before the draw, where the code hashes it from the name, the plan and the keys; a party's ML-KEM seed and its own
secret are independent draws, where the code derives both, and each process's seed, from one secret of 64 bytes.
(9) The model has no call for Member::finish: the adversary builds proofs from the replies of the last step. The call
erase closes a process, but for the round that signs the root, and hides its secrets at corruption (its carry only under the flag all), while the code's member
may still hold them; no claim ties
erase to Member::erased or to dropping the member. (10) The wrapper and the reduction draw their tables whole, and
Costs counts their calls, not the cells that they read; that lazy sampling gives the same law in time proportional to
the calls is not proved for them, unlike the model's reductions, which Seed.Statement.LazySession shows local.
(11) The game starts a member by Member::new and plays Member::step, the inner calls of Member::at and Member::round, on an identity whose secret
is zeros and plays no part. The step to the outer calls, whose test reads this secret and the hash tr of both halves of the lasting key, is the claim of Refine.Seed.Statement.SessionRound.
-/

noncomputable section
namespace Refine.Seed.SessionTop

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Common Refine.Seed.Session
open _root_.Seed (Kem Sig chance)
open _root_.Seed.Session (Plan Member Body Ctx Step Inbox Post Part Joins Dealing File Frame dom)
open _root_.Seed.Session.Real (kinds Draws State In Call KCall Secrets Tab withSecrets onSeeds)

/-! ## Bytes as finite types -/

abbrev Block (n : ℕ) := Fin n → Fin 256
def ofBlock {n : ℕ} (x : Block n) : List ℕ := List.ofFn fun i => (x i).val
def toBlock (n : ℕ) (l : List ℕ) : Block n := fun i => .ofNat 256 (l.getD i.val 0)
/-- The heads that fit in memory, and a table of H(post; ·) on them. -/
abbrev Head := Σ n : Fin (2 ^ 64), Block n.val
abbrev Posts := Dig × Fin 256 × Head → Dig
/-- The first n values of l, with zeros where there are fewer. -/
def fit (n : ℕ) (l : List F) : List F := (List.range n).map (l.getD · 0)
def vec {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
def ringOf (l : List (F × mldsa.verify.PublicKey)) : setup.Keyring := ⟨vec (l.map (word ·.1)), vec (l.map (·.2))⟩
/-- The value of a call that returns. -/
def ran {α : Type} (x : Result α) : Option α := if h : ∃ a, x = .ok a then some h.choose else none

/-! ## What is fixed before the draw -/

/-- Pure functions for ML-KEM, ML-DSA and the hashes that the games do not draw, the key generation of lasting keys,
each process's point, the coins of its signatures by step and the seed of its key for the next phase, and the code's
outside calls for each set of functions. -/
structure Given (Pr : Type) where
  base : Calls
  lasting : Key → ext.SigningKey × mldsa.verify.PublicKey
  point : Pr → F
  hedge : Pr → ℕ → Key
  phase : Pr → Key
  ext : Calls → varve.Ext

variable {Pr α : Type} (st : setup.Setup) (G : Given Pr)

/-- The length of a join's signature keys. -/
def vkLen : ℕ := if st.plan.count.val = 0 then 2592 else 5184
abbrev Ct := Option (Block 1568)
/-- ML-KEM-1024 on bytes. The ciphertext none stands for malformed bytes, and a key that fails the input check, which
no round uses, gets it. -/
def kem : Kem Wide Key (Block 1568) (List ℕ) Ct Key where
  keygen s := (toBlock _ (G.base.kemKey s), G.base.kemExpanded s)
  encaps ek c := if G.base.kemValid (ofBlock ek) then
    (some (toBlock _ (G.base.encaps (ofBlock ek) c).1), (G.base.encaps (ofBlock ek) c).2) else (none, c)
  decaps dk c := (c.map fun x => G.base.decaps dk (ofBlock x)).getD 0
abbrev Vk := mldsa.verify.PublicKey ⊕ List ℕ
abbrev Msg := List ℕ × List ℕ
/-- ML-DSA on a context and a message: for lasting keys (true), and for the session's keys (false), whose verification
key is bytes, empty if key generation fails. A signer that gives up returns none. -/
def sig (lasting : Bool) : Sig Key Vk (Option ext.SigningKey) Msg Key (Option (List ℕ)) where
  keygen s := if lasting then (.inl (G.lasting s).2, some (G.lasting s).1) else
    (.inr (((G.base.phasePair s).map (·.2)).getD []), (G.base.phasePair s).map (·.1))
  sign sk m c := sk.bind (G.base.sign · m.1 m.2 c)
  verify vk m s := ∃ k ∈ vk.elim some G.base.phaseKey, ∃ x ∈ s, G.base.verify k m.1 m.2 x

/-- The game's frame: one attempt, and the code's matrices, orders, decoders and layout. Its own secrets and KEM are
read only by the premise exact of Seed.Session.Frame.Ok, which this KEM meets: Encaps and Decaps both give the key 0. -/
def frame : Frame (model st) Pr (kinds (Block (vkLen st)) Wide Key (Block 1568) Ct) Key (Fin (dealtLen st + 35) → F)
    (Columns st) 36 where
  attempt _ := ()
  point := G.point
  seed _ := 0
  lasting _ := 0
  coins _ _ _ _ := 0
  base := { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk
            fileId := fun c h x => (c, h, x), echoed := Prod.mk, slice := id, root := id
            kem := ⟨fun s => (0, s), fun _ _ => (none, 0), fun _ _ => 0⟩, longKey := fun _ => 0, check := check st
            streamed := fun _ M i => (following st.f.val M i).toFinset, low := low, decCoin := fun _ => decCoin st
            decShown := fun _ => decShown st, decCol := fun _ => decCol st, flat := fun _ => flat st
            unflat := fun _ => unflat st }
abbrev τ := _root_.Seed.Session.Real.τ (frame st G) Dig
abbrev Z := Draws (frame st G) Dig Key

/-! ## The game's objects and the code's -/

variable (vk : Pr ⊕ Party → Vk)
/-- The signature keys that process π joins with, or none if a key generation fails. -/
def joinKey (π : Pr) : Option (List ℕ) := ((vk (.inl π)).getRight?.filter (· ≠ [])).bind fun v =>
  if st.plan.count.val = 0 then some v else (G.base.phasePair (G.phase π)).map (v ++ ·.2)
/-- A join's keys are named by the process that holds them, and else by their bytes. -/
def nameOf (u : List ℕ) : Pr ⊕ Block (vkLen st) :=
  if h : ∃ π, joinKey st G vk π = some u then .inl h.choose else .inr (toBlock _ u)
def unname (v : Pr ⊕ Block (vkLen st)) : List ℕ := v.elim (fun π => (joinKey st G vk π).getD []) ofBlock
def ctBytes (c : Ct) : List ℕ := (c.map ofBlock).getD []
def ctOf (b : List ℕ) : Ct := if b.length = 1568 then some (toBlock _ b) else none

variable {st G} (z : Z st G)
/-- The digest of no part, which the game's H(part; ·) gives all malformed parts, and that of a part that fails at a place that is
streamed or not. -/
def absent : Dig := z.hash (.part none)
def failing (streamed : Prop) : Dig := z.hash (.part (some (none, if streamed then some 0 else none)))
/-- At the other members' places of dealer i's post, these two digests trade places. -/
def turn (M : Finset F) (i : F) (d : F → Dig) : F → Dig := fun j =>
  if j ∈ M.erase i then Equiv.swap (absent z) (failing z (j ∈ following st.f.val M i)) (d j) else d j
def joinsDown (J : Joins (F := F) (τ st G)) : Joins (F := F) (types st) :=
  fun j => (J j).map fun x => (ofBlock x.1, unname st G vk x.2)
def fileDown (x : File (model st) (τ st G)) : File (model st) (types st) := fun j => (x j).map fun y => (ctBytes y.1, y.2)
def fileUp (x : File (model st) (types st)) : File (model st) (τ st G) := fun j => (x j).map fun y => (ctOf y.1, y.2)
/-- The game's member as the state of Refine.Seed.Session's machine. -/
def down (m : Member (model st) (τ st G)) : Member (model st) (types st) :=
  let M := dom (p := model st) () m.joins
  { last := m.last, joins := joinsDown vk m.joins, tally := m.tally, passed := m.passed, coin := m.coin
    shown := m.shown, held := fun i => (m.held i).map fun x => ((turn z M i x.1.1, x.1.2), x.2)
    counted := fun i => (m.counted i).map fun d => (turn z M i d.1, d.2), files := fun h => (m.files h).map fileDown
    table := m.table.map fun t =>
      ⟨t.s, (t.run, M), t.dealers, t.listed, t.coin, fun j h => (t.capsule j h).map ctBytes, t.entry⟩ }
def bodyUp (M : Finset F) (i : F) : Body (model st) (types st) → Body (model st) (τ st G)
  | .join ek v => .join (toBlock _ ek) (nameOf st G vk v) | .deal d => .deal (turn z M i d.1, d.2) | .state x => .state x
  | .answer x => .answer x | .file x => .file (fileUp x) | .echo => .echo | .coin x => .coin x | .spread x => .spread x
  | .gather x => .gather x | .show x => .show x
def bodyDown (M : Finset F) (i : F) : Body (model st) (τ st G) → Body (model st) (types st)
  | .join ek v => .join (ofBlock ek) (unname st G vk v) | .deal d => .deal (turn z M i d.1, d.2) | .state x => .state x
  | .answer x => .answer x | .file x => .file (fileDown x) | .echo => .echo | .coin x => .coin x
  | .spread x => .spread x | .gather x => .gather x | .show x => .show x
variable (G) in
def digestOf : Ctx (S := Unit) (τ st G) → Dig
  | .sid _ => dig st.sid | .run r => r | .counted c => c | .echoed c => c

/-! ## The code's hashes, read by a process in the state m -/

variable (T : Posts) (m : Member (model st) (τ st G))
/-- The dealing or the file that a head holds, as an input of the game's digest. -/
def postIn (c : Dig) (j : ℕ) (head : List ℕ) : Option (In (frame st G) Dig) :=
  let count := head.getD 1 0
  let read (s : Step) := (bodyOf { G.base with part := fun _ => absent z } st ⟨0, 0, 0⟩ { down vk z m with last := some s }
    j ⟨0, Log.digestsIn head count, head.drop (2 + 48 * count), [], none, false⟩).map
      fun y => bodyUp vk z (dom (p := model st) () m.joins) j y.1
  if 2 + 48 * count ≤ head.length ∧ head.getD 0 0 = 2 then
    match read .deal with | some (.deal d) => some (.id c j d) | _ => none
  else if 2 + 48 * count ≤ head.length ∧ head.getD 0 0 = 5 then
    match read .file with | some (.file x) => some (.fileId c j x) | _ => none
  else none
/-- The slice that bytes hold after the echo, and else the part. -/
def partIn (b : List ℕ) : In (frame st G) Dig :=
  let part := .part ((if 1568 ≤ b.length then restOf st (b.drop 1568) else none).map (ctOf (b.take 1568), ·))
  if number m.last < 7 then part else if b = [] then .slice none else
    (unpackF b (width st (dom (p := model st) () m.counted).card)).elim part fun l => .slice (some (columns st l))
def tabled (c : Dig) (j : ℕ) (head : List ℕ) : Dig :=
  if h : head.length < 2 ^ 64 then T (c, .ofNat 256 j, ⟨⟨_, h⟩, toBlock _ head⟩) else 0
/-- H(post; ·) and H(part; ·). -/
def reading : Calls := { G.base with
  post := fun c j head => ((postIn vk z m c j head).map z.hash).getD (tabled T c j head)
  part := fun b => z.hash (partIn m b) }
/-- The values at the parties that have the bytes b under enc. -/
def decoded {β : Type} (enc : (F → Option β) → List ℕ) (ok : β → Prop) (b : List ℕ) : F → Option β :=
  epsilon fun x => enc x = b ∧ (∀ j ∉ parties st, x j = none) ∧ ∀ j, ∀ y ∈ x j, ok y
/-- All of process π's calls: the digests, the oracles and the draws of the game, with the secrets x and the seeds sd of
signature keys. The process's seed is 0, and the seed that it hands to the next phase is 1. -/
def callsOf (x : Secrets (frame st G)) (sd : Pr ⊕ Party → Key) (π : Pr) : Calls :=
  let row (u : ℕ) : Session.Rows st := .ofNat _ (u - 1)
  let run : (frame st G).τ.Run := ((), m.joins)
  { reading vk z T m with
    run := fun _ b => z.hash (.run ((), decoded (st := st) (fun J => (present (parties st) (joinsDown (G := G) vk J)).flatMap
      fun y => y.1.val :: (y.2.1 ++ y.2.2)) (fun y => y.2 = nameOf st G vk (unname st G vk y.2)) b))
    counted := fun r b => z.hash (.counted r (decoded (st := st)
      (fun x => (present (parties st) x).flatMap fun y => y.1.val :: Log.bytesOf y.2) (fun _ => True) b))
    listed := fun c b => z.hash (.echoed c (decoded (st := st) (fun x => (present (parties st) x).flatMap
      (fun y => Log.bytesOf y.2) ++ setBytes ((present (parties st) x).map (·.1.val))) (fun _ => True) b))
    root := fun _ _ => (m.table.map fun t => z.hash (.root t)).getD 0
    process := fun _ _ _ _ => 0
    drawWide := fun _ _ _ _ _ => x.1 (.inl π)
    drawKey := fun s _ _ a i => if a = 1 ∨ a = 5 then x.2.2 run (G.point π) i (a = 5) else
      if a = 6 then (if s = 0 then sd (.inl π) else G.phase π) else if a = 7 then 1 else if a = 9 then G.hedge π i else 0
    drawValues := fun _ _ _ a _ n => fit n
      (if a = 4 then List.ofFn (n := 246) (z.part run (G.point π)) else List.ofFn (n := 36) (z.blind run (G.point π)))
    key := fun r u j h κ => z.key r (row u) j h κ
    pad := fun r u j h κ n => fit n (vals (padAxes st (row u) ++ maskAxes st (row u)) (z.pad r (row u) j h κ))
    stream := fun r _ i j κ n => fit n (pointList (z.stream r i j κ))
    weigh := fun r _ i ds n => fit n (List.ofFn (z.weigh r i (_root_.Seed.Session.Real.cut (p := model st) ()
      (turn z (dom (p := model st) () m.joins) i fun j => ds.getD (j.val - 1) 0)))) }

/-! ## One round as the machine reads and writes it -/

variable (π : Pr)
variable (G) in
def proc (own : Key) : Process := ⟨(G.point π).val, own, 0⟩
/-- The lasting keys of the parties. -/
def lastingRing : setup.Keyring :=
  ringOf (present (parties st) fun j => (vk (.inr ((model st).party () j))).getLeft?)
/-- The posts of the delivery b under the context c, signed with the lasting keys after the join and else with the keys
of the run. None if the framing breaks. The first round reads nothing. -/
def messages (c : Dig) (b : List ℕ) : Option (F → Option Log.Message) :=
  let ring := if m.last = some .join then lastingRing (st := st) vk else
    ringOf (present (rising (dom (p := model st) () m.joins)) fun j =>
      (joinsDown vk m.joins j).bind fun x => G.base.phaseKey (x.2.take 2592))
  if m.last = none then some fun _ => none else
    (Log.posts (reading vk z T m).toCalls st.n.val ring c (number m.last) (G.point π).val b).map (Log.inbox b)
/-- These posts as the game's inbox. A round reads no root. -/
def inboxUp (x : F → Option Log.Message) : Inbox (model st) (τ st G) := fun i =>
  ((inboxOf (reading vk z T m) st (proc G π 0) (down vk z m) x i).map fun y =>
    (bodyUp vk z (dom (p := model st) () m.joins) i y.1, y.2.1.map fun a => (ctOf a.1, a.2), y.2.2)).filter
      fun y => ¬ y.1 matches .show _
def refused (x : F → Option Log.Message) : Abort := refusal (reading vk z T m) st (proc G π 0) (down vk z m) x
/-- The parts and the head of the post y, which the process makes as it reaches the state m. -/
def partsOf (y : Post (model st) (τ st G)) : List (List ℕ) :=
  partsBytes (reading vk z T m) st (proc G π 0) (down vk z m) (.sid (), bodyDown vk z (dom (p := model st) () m.joins)
    (G.point π) y.2.1, fun j => (y.2.2.1 j).map fun a => (ctBytes a.1, a.2), y.2.2.2)
def headOf (y : Post (model st) (τ st G)) : List ℕ :=
  Log.headOf (reading vk z T m).toCalls (number m.last) (bodyBytes (reading vk z T m) st (proc G π 0) (down vk z m)
    (bodyDown vk z (dom (p := model st) () m.joins) (G.point π) y.2.1)) (partsOf vk z T m π y)
/-- Who signs the post, what, and on which coins. -/
def toSign (y : Post (model st) (τ st G)) : (Pr ⊕ Party) × Msg × Key :=
  (if y.1 matches .sid _ then .inr ((model st).party () (G.point π)) else .inl π,
    (Log.context, Log.bytesOf ((reading vk z T m).post (digestOf G y.1) (G.point π).val (headOf vk z T m π y))),
    G.hedge π (number m.last))
def sealed (y : Post (model st) (τ st G)) (s : Option (List ℕ)) : List ℕ ⊕ Abort :=
  s.elim (.inr .Signing) fun s => .inl (Log.replyOf (headOf vk z T m π y) s (partsOf vk z T m π y))
variable (G) in
/-- The calls under which a proof of a root is tested. The test draws no values. -/
def testing : Calls := { G.base with
  post := tabled T, drawValues := fun _ _ _ _ _ n => fit n [], pad := fun _ _ _ _ _ n => fit n []
  stream := fun _ _ _ _ _ n => fit n [], weigh := fun _ _ _ _ n => fit n [] }
variable (st G) in
/-- The proof b holds T signatures on the root δ. -/
def Proof (δ : Dig) (b : Slice U8) : Prop :=
  Proves (testing G T) { st with keys := lastingRing (st := st) vk } 10 δ (Rust.nats b.val)

/-! ## The code's game -/

variable (st G) in
/-- The calls of Seed.Statement.SessionKem but rounds and roots; a round on a delivery's bytes; a table with the bytes
of a proof; H(post; ·) on bytes; verification keys, and their seeds once the holder is read; and signatures of lasting
keys on messages under another context and on posts of other steps or sessions. -/
inductive CCall
  | kem (x : KCall (frame st G) Dig) | round (π : Pr) (b : Slice U8) | fix (t : Tab (frame st G) Dig) (b : Slice U8)
  | post (c : Dig) (j : ℕ) (head : List ℕ) | verifyKey (a : Pr ⊕ Party) | signSeed (a : Pr ⊕ Party)
  | sign (a : Party) (m : Msg) (coins : Key) | signPost (a : Party) (c : Dig) (j : ℕ) (head : List ℕ) (coins : Key)
abbrev CCall.Reply : CCall st G → Type
  | .kem x => Option (x.Reply Key) | .round .. => Option (List ℕ ⊕ Abort) | .fix .. => Unit | .post .. => Dig
  | .verifyKey _ => Vk | .signSeed _ => Option Key | .sign .. => Option (List ℕ) | .signPost .. => Option (List ℕ)
variable (st G) in
abbrev Adversary (α : Type) := Prog (CCall st G) CCall.Reply α
/-- What a lasting key signs outside the session's joins and roots. -/
def outside : CCall st G → Option ((Pr ⊕ Party) × Msg × Key)
  | .sign a m c => if m.1 ≠ Log.context ∧ (∀ v ∈ m.1, v < 256) ∧ (∀ v ∈ m.2, v < 256) ∧ m.1.length ≤ Usize.max ∧
      m.2.length ≤ Usize.max then some (.inr a, m, c) else none
  | .signPost a c j head r => if head.length < 2 ^ 64 ∧ (∀ x ∈ head, x < 256) ∧
      ¬ (c = dig st.sid ∧ (head.getD 0 0 = 1 ∨ head.getD 0 0 = 10)) then
      some (.inr a, (Log.context, Log.bytesOf (tabled T c j head)), r) else none
  | _ => none

variable [Fintype Pr] (x : Secrets (frame st G))
abbrev secured := withSecrets (frame st G) x (onSeeds (kem G))
/-- The game's state, the processes that take no more rounds, the messages that each holder signed, and whether two
inputs of the digests met. -/
structure Ghost where
  σ : State (secured x) Dig := {}
  spent : Finset Pr := ∅
  signed : List ((Pr ⊕ Party) × Msg) := []
  met : Prop := False
inductive Outcome (st : setup.Setup) (G : Given Pr)
  | closed | stop (e : Abort) (spent : Prop) | post (m : Member (model st) (τ st G)) (y : Post (model st) (τ st G))

variable {x} (g : Ghost x)
open _root_.Seed.Session _root_.Seed.Session.Real in
def contextAt : Dig := digestOf G (context (plan (w := secured x) (z.to _))
  (env (w := secured x) (z.to _) π (g.σ.mem π).joins) (g.σ.mem π))
open _root_.Seed.Session _root_.Seed.Session.Real in
/-- One round of the machine on the delivery b, with no filter but the signatures that Log reads. -/
def outcome (b : List ℕ) : Outcome st G :=
  let m := g.σ.mem π
  if (model st).party () (G.point π) ∈ g.σ.book.corrupt ∨ π ∈ g.spent ∨ (π ∈ g.σ.book.wiped ∧ m.last ≠ some .gather)
  then .closed else if m.last = none ∧ joinKey st G vk π = none then .stop .TooFew True else
  match messages vk z T m π (contextAt z π g) b with
  | none => .stop .Malformed False
  | some ms =>
    let i := inboxUp vk z T m π ms
    match round (plan (w := secured x) (z.to _)) (env (w := secured x) (z.to _) π
      (if m.last = some .join then joinList (w := frame st G) () i else m.joins)) m i with
    | none => .stop (refused vk z T m π ms) (m.last = some .state ∨ m.last = some .answer)
    | some (m', y) => .post m' y

/-- The holder of the key under which a process in the state m reads party j's post. -/
def holder (j : F) : Option (Pr ⊕ Party) :=
  if m.last = some .join then some (.inr ((model st).party () j)) else ((m.joins j).bind (·.2.getLeft?)).map .inl
/-- Two inputs of the digests meet in this round. At a step that reads parts, two heads of a sender have one digest. Or
a well-formed part that came, was made or was opened again has the digest of no part or of a failing one. Or a post that
its key's holder did not make has a digest that the holder signed. -/
def Meets (b : List ℕ) : Prop :=
  let m := g.σ.mem π
  ((m.last = some .deal ∨ m.last = some .spread) ∧
    ∃ j d, Log.Clash (reading vk z T m).toCalls (contextAt z π g) j b d) ∨
  ∃ ms ∈ messages vk z T m π (contextAt z π g) b, let i := inboxUp vk z T m π ms
    (∃ y : Part (model st) (τ st G), y.1.isSome ∧
      z.hash (.part (some y)) ∈ [absent z, failing z True, failing z False] ∧
      ((∃ j a c, i j = some (a, some y, c)) ∨ (∃ m' o j, outcome vk z T π g b = .post m' o ∧ o.2.2.1 j = some y) ∨
        ∃ j a c l r k, i j = some (.answer a, c) ∧ a l = some r ∧ m.joins l = some k ∧
          y = (((kem G).encaps k.1 r.1).1, r.2))) ∨
    ∃ j, ∃ y ∈ i j, ∃ s ∈ ms j, ¬ _root_.Seed.Session.Real.Counts (z.to (secured x)) g.σ π j y.1 ∧
      ∃ a ∈ holder (G := G) m j, (a, Log.context, Log.bytesOf s.id) ∈ g.signed
/-- The message that party j signs on the root δ. -/
def rootMsg (δ : Dig) (j : ℕ) : Msg := (Log.context, Log.bytesOf (tabled T (dig st.sid) j ([10, 0] ++ Log.bytesOf δ)))

/-- The signature that a call asks for. -/
def asked : CCall st G → Option ((Pr ⊕ Party) × Msg × Key)
  | .round π b => match outcome vk z T π g (Rust.nats b.val) with
    | .post m y => some (toSign vk z T m π y) | _ => none
  | c => outside T c
open _root_.Seed.Session _root_.Seed.Session.Frame _root_.Seed.Session.Real in
/-- The state after a call. cert says which proofs of a root pass. -/
def moved (cert : Dig → Slice U8 → Prop) (c : CCall st G) : Ghost x :=
  let signed := ((asked vk z T g c).map fun r => (r.1, r.2.1)).toList ++ g.signed
  match c with
  | .kem (.game y) => if KCall.Bare (.game y) then g else { g with σ := step (z.to _) g.σ Safe (y.to _) }
  | .round π b => match outcome vk z T π g (Rust.nats b.val) with
    | .closed => g
    | .stop _ s => { g with
        spent := if s then insert π g.spent else g.spent, met := g.met ∨ Meets vk z T π g (Rust.nats b.val) }
    | .post m y => { g with
        signed := signed, met := g.met ∨ Meets vk z T π g (Rust.nats b.val)
        σ := { g.σ with
          mem := Function.update g.σ.mem π m, log := (π, y.1, y.2.1) :: g.σ.log
          named := if m.last = some .join then g.σ.named else Real.name (z.to _) g.σ ((), m.joins)
          record := fun r => if m.passed ∧ r = ((), m.joins) ∧ g.σ.record r = none then
            some (m.counted, m.files) else g.σ.record r } }
  | .fix t b =>
    let δ := z.hash (.root t)
    { g with
      met := g.met ∨ ∃ j ∈ (model st).committee (), ¬ Signed g.σ () j (.show δ) ∧
        (.inr ((model st).party () j), rootMsg (st := st) T δ j.val) ∈ g.signed
      σ := if cert δ b then { g.σ with fixed := (t, Finset.card {j ∈ (model st).committee () |
        (model st).party () j ∈ g.σ.book.corrupt} ≤ st.f.val) :: g.σ.fixed } else g.σ }
  | _ => { g with signed := signed }
open _root_.Seed.Session.Real in
/-- The machine's answer, with the seeds sd and the signature s that the call asked for. -/
def answer (real : Bool) (sd : Pr ⊕ Party → Key) (s : Option (List ℕ)) : (c : CCall st G) → c.Reply
  | .kem y => if y.Bare then none else some (answerAt (secured x) real z g.σ y)
  | .round π b => match outcome vk z T π g (Rust.nats b.val) with
    | .closed => none | .stop e _ => some (.inr e) | .post m y => some (sealed vk z T m π y s)
  | .fix .. => ()
  | .post c j head => tabled T c j head
  | .verifyKey a => vk a
  | .signSeed a => if Read (secured x) g.σ.book a then some (sd a) else none
  | .sign .. => s
  | .signPost .. => s

variable (st G) in
/-- The draws: those of Seed.Statement.SessionKem, the seeds of signature keys, and the table of H(post; ·). -/
abbrev CDraws := (Secrets (frame st G) × Z st G) × (Pr ⊕ Party → Key) × Posts
instance : Finite Posts := Pi.finite
instance : Fintype (CDraws st G) := .ofFinite _
variable (G) in
def keysOf (sd : Pr ⊕ Party → Key) (a : Pr ⊕ Party) : Vk := ((sig G a.isRight).keygen (sd a)).1
variable (G) in
def signWith (sd : Pr ⊕ Party → Key) (r : (Pr ⊕ Party) × Msg × Key) : Option (List ℕ) :=
  (sig G r.1.isRight).sign ((sig G r.1.isRight).keygen (sd r.1)).2 r.2.1 r.2.2

variable (y : CDraws st G)
/-- The setup with the drawn lasting keys, and a party's identity. -/
def setupOf : setup.Setup := { st with
  keys := lastingRing (st := st) (keysOf G y.2.1)
  encapsulation := vec ((parties st).map fun j =>
    vec (Rust.unbytes (List.ofFn ((kem G).keygen (y.1.1.1 (.inr ((model st).party () j)))).1))) }
def identity (a : Party) : setup.Identity := ⟨(G.lasting (y.2.1 (.inr a))).1, Rust.arr _ 0, keyArr (y.1.1.2.1 a)⟩
/-- The machine's state beside the code's members. -/
structure World where
  ghost : Ghost y.1.1 := {}
  code : Pr → Option session.Member := fun _ => none
variable {y} (W : World y)
/-- The code's round on the delivery b, from a new member at the first call. Its hashes read bytes in the state that the
round reaches. -/
def run (b : Slice U8) : Option (core.result.Result (alloc.vec.Vec U8) Abort × session.Member) :=
  let m := match outcome (keysOf G y.2.1) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) with
    | .post m _ => m | _ => W.ghost.σ.mem π
  let X := G.ext (callsOf (keysOf G y.2.1) y.1.2 y.2.2 m y.1.1 y.2.1 π)
  let id := identity y ((model st).party () (G.point π))
  (W.code π <|> ran (@session.Member.new X (setupOf y) id (word (G.point π)) (keyArr 0))).bind fun r =>
    ran (@session.Member.step X r (setupOf y) id b)
def Open (b : Slice U8) : Prop := ¬ outcome (keysOf G y.2.1) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) matches .closed
def World.step (c : CCall st G) : World y where
  ghost := moved (keysOf G y.2.1) y.1.2 y.2.2 W.ghost (fun δ b =>
    ran (@session.certified (G.ext (testing G y.2.2)) (setupOf y) (digArr δ) b) = some true) c
  code := match c with
    | .round π b => if Open π W b then Function.update W.code π ((run π W b).map (·.2) <|> W.code π) else W.code
    | _ => W.code
def machine (real : Bool) (c : CCall st G) : c.Reply := answer (keysOf G y.2.1) y.1.2 y.2.2 W.ghost real y.2.1
  ((asked (keysOf G y.2.1) y.1.2 y.2.2 W.ghost c).map (signWith G y.2.1)).join c
/-- A round is answered by the code: its bytes or its abort, and none if it does not return. -/
def World.reply (real : Bool) : (c : CCall st G) → c.Reply
  | .round π b => if Open π W b then (run π W b).map fun o => Log.outcome octets o.1 else none
  | .kem k => machine W real (.kem k) | .fix t b => machine W real (.fix t b)
  | .post c j h => machine W real (.post c j h) | .verifyKey a => machine W real (.verifyKey a)
  | .signSeed a => machine W real (.signSeed a) | .sign a m c => machine W real (.sign a m c)
  | .signPost a c j h r => machine W real (.signPost a c j h r)
variable (y) in
def worldOf (cs : List (CCall st G)) : World y := cs.foldr (fun c W => W.step c) {}
/-- The code's game. -/
def cPlay (real : Bool) (𝒜 : Adversary st G α) (E : α → (y : CDraws st G) → World y → Prop) : ℝ :=
  chance (fun y c cs => ((worldOf y cs).reply real c, c :: cs)) [] 𝒜 fun a y cs => E a y (worldOf y cs)
/-- An event of Seed.Statement.SessionKem. -/
abbrev Event (st : setup.Setup) (Pr α : Type) := α → (w : Frame (model st) Pr (kinds (Block (vkLen st)) Wide Key (Block 1568) Ct) Key
  (Fin (dealtLen st + 35) → F) (Columns st) 36) → Draws w Dig Key → State w Dig → Prop
def onGhost (E : Event st Pr α) (a : α) (y : CDraws st G) (W : World y) : Prop := E a _ (y.1.2.to _) W.ghost.σ
variable (st G) in
/-- No two processes join with the same keys. -/
def Apart : Prop := ∀ π ρ u, joinKey st G vk π = some u → joinKey st G vk ρ = some u → π = ρ
def Collides (_ : α) (y : CDraws st G) (W : World y) : Prop := W.ghost.met ∧ Apart st G (keysOf G y.2.1)

/-! ## The wrapper -/

section Wrapper
open _root_.Seed.Session _root_.Seed.Session.Real
variable (st G) in
abbrev KProg (α : Type) := Prog (KCall (frame st G) Dig) (KCall.Reply Key) α
/-- Asks an oracle on each input in turn, and notes the answers. -/
def hashes : List (In (frame st G) Dig) → Z st G → KProg st G (Z st G)
  | [], z => pure z
  | i :: l, z => do
    let d : Dig ← askKem (.game (.hash i))
    hashes l { z with hash := Function.update z.hash i d }
def streams : List (Dig × F × F × Key) → Z st G → KProg st G (Z st G)
  | [], z => pure z
  | u :: l, z => do
    let a : Option (Point (model st) (frame st G).τ) ← askKem (.game (.hashStream u.1 u.2.1 u.2.2.1 u.2.2.2))
    streams l { z with stream := fun r i j κ => if (r, i, j, κ) = u then a.getD 0 else z.stream r i j κ }
def weighs : List (Dig × F × (F → Option Dig)) → Z st G → KProg st G (Z st G)
  | [], z => pure z
  | u :: l, z => do
    let a : Fin (dealtLen st + 35) → F ← askKem (.game (.hashWeigh u.1 u.2.1 u.2.2))
    weighs l { z with weigh := fun r i d => if (r, i, d) = u then a else z.weigh r i d }
variable (st G) in
/-- The answers so far, each process's state but for the points that it holds, its context, and the processes that take
no more rounds or have erased. -/
structure Shadow where
  z : Z st G
  mem : Pr → Member (model st) (τ st G) := fun _ => {}
  ctx : Pr → Dig := fun _ => dig st.sid
  spent : Finset Pr := ∅
  wiped : Finset Pr := ∅
/-- The state that the process with the key ek reaches on the inbox i under the context r. All but the points follows
from posts and from the digests, streams and weights of the held dealings and the answers to complaints. -/
def follow (ek : Block 1568) (r : Dig) (i : Inbox (model st) (τ st G)) :
    KProg st G (Z st G × Member (model st) (τ st G)) := do
  let held := if m.last = some .state ∨ m.last = some .answer then present (parties st) m.held else []
  let again := held.flatMap fun d => match i d.1 with
    | some (.answer a, _) => (present (parties st) a).filterMap fun c => (m.joins c.1).map fun k =>
        (d.1, c.1, (kem G).encaps k.1 c.2.1, c.2.2)
    | _ => []
  let z ← hashes (held.map (fun d => .id r d.1 d.2.1) ++ again.map fun a => .part (some (a.2.2.1.1, a.2.2.2))) z
  let z ← streams (again.map fun a => (r, a.1, a.2.1, a.2.2.1.2)) z
  let z ← weighs (held.map fun d => (r, d.1, cut (p := model st) () d.2.1.1)) z
  let w := withSecrets (frame st G) (fun _ => 0, fun _ => 0, fun _ _ _ _ => 0)
    ⟨fun s => (ek, s), (kem G).encaps, fun _ _ => 0⟩
  pure (z, ((round (plan (w := w) (z.to _)) (env (w := w) (z.to _) π
    (if m.last = some .join then joinList (w := frame st G) () i else m.joins)) m i).map (·.1)).getD m)
/-- The wrapper reads a delivery, passes its posts on, and writes and signs the post that comes back. -/
def host (sd : Pr ⊕ Party → Key) : (c : CCall st G) → Shadow st G → KProg st G (c.Reply × Shadow st G)
  | .kem k, s => if k.Bare then pure (none, s) else (fun a => (some a, match k with
      | .game (.erase π _) => { s with wiped := insert π s.wiped } | _ => s)) <$> askKem k
  | .round π b, s => do
    let vk := keysOf G sd; let b := Rust.nats b.val; let m := s.mem π; let c := s.ctx π
    let read : Option Wide ← askKem (.keySeed (.inr ((model st).party () (G.point π))))
    if read.isSome ∨ π ∈ s.spent ∨ (π ∈ s.wiped ∧ m.last ≠ some .gather) then pure (none, s) else
    if m.last = none ∧ joinKey st G vk π = none then pure (some (.inr .TooFew), { s with spent := insert π s.spent }) else
    let z ← hashes [.part none, .part (some (none, some 0)), .part (some (none, none)), .slice none] s.z
    let z ← hashes (((Log.entriesFrom b 0).getD []).flatMap fun e =>
      (postIn vk z m c (e.sender % 256) (Log.within b e.head)).toList ++ [partIn m (Log.within b e.part)]) z
    match messages vk z T m π c b with
    | none => pure (some (.inr .Malformed), { s with z := z })
    | some ms =>
      let i := inboxUp vk z T m π ms
      let o : Option (Post (model st) (τ st G)) ← askKem (.game (.round π i))
      match o with
      | none => pure (some (.inr (refused vk z T m π ms)), { s with
          z := z, spent := if m.last = some .state ∨ m.last = some .answer then insert π s.spent else s.spent })
      | some y =>
        let ek : Block 1568 ← askKem (.publicKey (.inl π))
        let (z, m) ← follow z m π ek c i
        let z := if m.last = some .deal then
          { z with hash := Function.update z.hash (.run ((), m.joins)) (digestOf G y.1) } else z
        let z ← hashes ((partsOf vk z T m π y).map (partIn m)) z
        let z ← hashes (postIn vk z m (digestOf G y.1) (G.point π).val (headOf vk z T m π y)).toList z
        pure (some (sealed vk z T m π y (signWith G sd (toSign vk z T m π y))), { s with
          z := z, mem := Function.update s.mem π m, ctx := Function.update s.ctx π (digestOf G y.1) })
  | .fix t b, s => do
    let δ : Dig ← askKem (.game (.hash (.root t)))
    if Proof st G (keysOf G sd) T δ b then (fun _ => ((), s)) <$> askKem (.game (.fix t)) else pure ((), s)
  | .post c j head, s => pure (tabled T c j head, s)
  | .verifyKey a, s => pure (keysOf G sd a, s)
  | .signSeed a, s => (fun o : Option Wide => (o.map fun _ => sd a, s)) <$> askKem (.keySeed a)
  | .sign a u r, s => pure (((outside T (.sign a u r : CCall st G)).map (signWith G sd)).join, s)
  | .signPost a c j h r, s => pure (((outside T (.signPost a c j h r : CCall st G)).map (signWith G sd)).join, s)
instance : Fintype ((Pr ⊕ Party → Key) × Posts) := .ofFinite _
/-- The wrapper draws the signing keys and the table. -/
def wrap (𝒜 : Adversary st G α) : KProg st G α := do
  let d ← sample (unif ((Pr ⊕ Party → Key) × Posts))
  let o ← 𝒜.serve (host d.2 d.1) ⟨Classical.arbitrary _, fun _ => {}, fun _ => dig st.sid, ∅, ∅⟩
  pure o.1
end Wrapper

/-! ## The reduction to ML-DSA -/

/-- The signatures under holders' keys that a call hands in. -/
def offered : CCall st G → List ((Pr ⊕ Party) × Msg × Option (List ℕ))
  | .round π b => (messages vk z T (g.σ.mem π) π (contextAt z π g) (Rust.nats b.val)).toList.flatMap fun ms =>
      (parties st).filterMap fun j => (ms j).bind fun s =>
        (holder (G := G) (g.σ.mem π) j).map (·, (Log.context, Log.bytesOf s.id), some s.sig)
  | .fix t b => (List.range st.t.val).map fun k => let j := (Rust.nats b.val).getD (3310 * k) 0
      (.inr ((model st).party () j), rootMsg (st := st) T (z.hash (.root t)) j,
        some (((Rust.nats b.val).drop (3310 * k + 1)).take 3309))
  | _ => []
abbrev Forger (α : Type) := Prog (Option (Msg × Key)) (Sig.Reply Vk (Option (List ℕ))) α
/-- One answer of the reduction for the holder a, which plays the machine on bytes with the challenge's key as a's. It
notes the first signature under this key on a message that it did not send to the signer, and then asks no more. -/
def forger (real : Bool) (a : Pr ⊕ Party) (y : CDraws st G) (key : Vk) (c : CCall st G)
    (s : Ghost y.1.1 × List Msg × Option (Msg × Option (List ℕ))) :
    Forger (c.Reply × Ghost y.1.1 × List Msg × Option (Msg × Option (List ℕ))) :=
  let vk := Function.update (keysOf G y.2.1) a key
  let found := s.2.2 <|> ((offered vk y.1.2 y.2.2 s.1 c).find? fun o =>
    o.1 = a ∧ (sig G a.isRight).verify key o.2.1 o.2.2 ∧ o.2.1 ∉ s.2.1).map (·.2)
  let reply (u : Option (List ℕ)) := answer vk y.1.2 y.2.2 s.1 real y.2.1 u c
  let g := moved vk y.1.2 y.2.2 s.1 (Proof st G vk y.2.2) c
  match asked vk y.1.2 y.2.2 s.1 c with
  | none => pure (reply none, g, s.2.1, found)
  | some r => if r.1 ≠ a then pure (reply (signWith G y.2.1 r), g, s.2.1, found)
    else if found.isSome then pure (reply none, g, s.2.1, found)
    else (fun u : Option (List ℕ) => (reply u, g, r.2.1 :: s.2.1, found)) <$>
      call (R := Sig.Reply Vk (Option (List ℕ))) (some r.2)
def toEuf (real : Bool) (a : Pr ⊕ Party) (𝒜 : Adversary st G α) : Forger (Option (Msg × Option (List ℕ))) := do
  let key : Vk ← call (R := Sig.Reply Vk (Option (List ℕ))) none
  let y ← sample (unif (CDraws st G))
  let o ← 𝒜.serve (forger real a y key) ({}, [], none)
  pure o.2.2.2
/-- The term Forge. -/
def forge (real : Bool) (𝒜 : Adversary st G α) : ℝ :=
  ∑ a : Pr ⊕ Party, (sig G a.isRight).euf (toEuf real a 𝒜) + Fintype.card Pr ^ 2 * (sig G false).meets (sig G false)

/-! ## The claims -/

/-- H has the KEM and the signatures of base, and gives as many values as a call asks for. -/
def Like (base H : Calls) : Prop :=
  H.sign = base.sign ∧ H.verify = base.verify ∧ H.kemKey = base.kemKey ∧ H.kemExpanded = base.kemExpanded ∧
  H.kemValid = base.kemValid ∧ H.encaps = base.encaps ∧ H.decaps = base.decaps ∧ H.phasePair = base.phasePair ∧
  H.phaseKey = base.phaseKey ∧ ∀ n, (∀ s j c a i, (H.drawValues s j c a i n).length = n) ∧
    (∀ r u j h s, (H.pad r u j h s n).length = n) ∧ (∀ r a i j s, (H.stream r a i j s n).length = n) ∧
    ∀ r a i d, (H.weigh r a i d n).length = n
variable (st G) in
/-- Words have 64 bits, the setup's sizes and plan are in range, base meets Laws, each process belongs to a party, the outside calls
give the values of each such H, and lasting keys are expanded keys of ML-DSA. -/
def Ok : Prop := 2 ^ 63 ≤ Usize.max ∧ SetupOk st ∧ Laws G.base ∧ (∀ π, G.point π ∈ (model st).committee ()) ∧
  (∀ H, Like G.base H → @CallsAre (G.ext H) H) ∧ ∀ s, Log.SigningOk (G.lasting s).1 ∧ Log.PublicOk (G.lasting s).2

/-- The premise on outside calls can be met: outside calls that give the values of base give, with other hashes, those of H. -/
def ExtExists : Prop := ∀ (X : varve.Ext) (base : Calls), @CallsAre X base →
  ∃ ext : Calls → varve.Ext, ∀ H, Like base H → @CallsAre (ext H) H

/-- On every draw and after any calls, unless two inputs of the digests have met or two processes share their keys: the
code answers each call as the machine does, each member that may still run holds the machine's state, and the code's
test of a proof passes exactly on T signatures. -/
def CodeIsMachine : Prop := ∀ (Pr : Type) [Fintype Pr] st (G : Given Pr), Ok st G → ∀ (y : CDraws st G) cs,
  Apart st G (keysOf G y.2.1) →
  (∀ real c, ¬ (worldOf y (c :: cs)).ghost.met → (worldOf y cs).reply real c = machine (worldOf y cs) real c) ∧
  (¬ (worldOf y cs).ghost.met → ∀ π ∉ (worldOf y cs).ghost.spent, ∀ r ∈ (worldOf y cs).code π,
    let m := (worldOf y cs).ghost.σ.mem π
    Holds (callsOf (keysOf G y.2.1) y.1.2 y.2.2 m y.1.1 y.2.1 π) st
      (proc G π (y.1.1.2.1 ((model st).party () (G.point π)))) (down (keysOf G y.2.1) y.1.2 m) r) ∧
  ∀ δ b, ran (@session.certified (G.ext (testing G y.2.2)) (setupOf y) (digArr δ) b) =
    some (decide (Proof st G (keysOf G y.2.1) y.2.2 δ b))

/-- Each event of the game with a real KEM and real digests keeps its chance in the code's game, up to Forge and the
chance that two inputs of the digests meet. -/
def Carries : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr), Ok st G →
  ∀ real (𝒜 : Adversary st G α) (E : Event st Pr α),
    |cPlay real 𝒜 (onGhost E) - _root_.Seed.Session.Real.kPlay real (kem G) (wrap 𝒜) E| ≤
      forge real 𝒜 + cPlay real 𝒜 Collides

/-- At most q calls, c rounds, and D entries in a delivery. -/
def Counted (𝒜 : Adversary st G α) (q c D : ℕ) : Prop :=
  𝒜.Calls (fun _ => true) q ∧ 𝒜.Calls (· matches .round ..) c ∧ 𝒜.Calls (fun
    | .round _ b => decide (D < ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length) | _ => false) 0
/-- A call hashes N + 2 inputs at most, and a round 9 (N + 1)^2 beside the heads and parts of its delivery. -/
def rare (N q c D : ℕ) : ℝ := ((N + 2) * q + (9 * (N + 1) ^ 2 + 2 * D + 1) * c + 5) ^ 2 / 2 ^ 384
def Rare : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr), Ok st G →
  ∀ real (𝒜 : Adversary st G α) q c D, Counted 𝒜 q c D → cPlay real 𝒜 Collides ≤ rare st.n.val q c D
/-- Two of the cases that CodeIsMachine leaves out are rare: met (heads that clash, a part with a reserved digest, a signed
digest used again), or two processes share their keys. The third, a process that takes no more rounds, is the game's
rule (6). -/
def Tied : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr), Ok st G →
  ∀ real (𝒜 : Adversary st G α) q c D, Counted 𝒜 q c D →
    cPlay real 𝒜 (fun _ y W => W.ghost.met ∨ ¬ Apart st G (keysOf G y.2.1)) ≤
      Fintype.card Pr ^ 2 * (sig G false).meets (sig G false) + rare st.n.val q c D
/-- A member that may still run fails to hold the machine's state with no more chance than that. -/
def OnCode : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr), Ok st G →
  ∀ real (𝒜 : Adversary st G α) q c D, Counted 𝒜 q c D →
    cPlay real 𝒜 (fun _ y W => ∃ π ∉ W.ghost.spent, ∃ r ∈ W.code π,
      ¬ Holds (callsOf (keysOf G y.2.1) y.1.2 y.2.2 (W.ghost.σ.mem π) y.1.1 y.2.1 π) st
        (proc G π (y.1.1.2.1 ((model st).party () (G.point π)))) (down (keysOf G y.2.1) y.1.2 (W.ghost.σ.mem π)) r) ≤
      Fintype.card Pr ^ 2 * (sig G false).meets (sig G false) + rare st.n.val q c D
/-- The wrapper's calls, and the reduction's. -/
def calls (N q c D : ℕ) : ℕ := 2 * q + (2 * D + 2 * (N + 2) ^ 2) * c
def Costs : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr), SetupOk st →
  ∀ (𝒜 : Adversary st G α) q c D, Counted 𝒜 q c D → (wrap 𝒜).Calls (fun _ => true) (calls st.n.val q c D) ∧
    ∀ real a, (toEuf real a 𝒜).Calls (fun _ => true) (q + 1)

open _root_.Seed.Session.Real in
/-- The bounds of Seed.Session.Real.KClaim hold for the code's game, with Forge and the term rare added. The wrapper
asks for N weights in a round at most. -/
def Bounds : Prop := ∀ (Pr : Type) [Fintype Pr] st (G : Given Pr) γ, Ok st G → Spread (kem G) γ →
  let N := st.n.val
  let B := N.choose (st.f.val + 2)
  let ε : ℝ := 1 / 3329 ^ 21
  let η : ℝ := 1 / 3329 ^ 36
  (∀ real (𝒜 : Adversary st G Unit) (q c D n l : ℕ), Counted 𝒜 q c D →
    𝒜.Calls (· matches .kem (.game (.hashPad ..))) n → 𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) l →
      let d := collide Dig N (calls N q c D) c + added real (kem G) N (calls N q c D) c γ (wrap 𝒜) + forge real 𝒜 +
        rare N q c D
      let s := Frame.split (Pr := Pr) N B η (l + N * c)
      cPlay real 𝒜 (onGhost fun _ _ _ σ => TwoRecords σ) ≤ d ∧
      cPlay real 𝒜 (onGhost fun _ _ z σ => Untrue z σ) ≤ s + d ∧
      cPlay real 𝒜 (onGhost fun _ _ z σ => OtherValue z σ) ≤
        (n + Fintype.card Pr * Fintype.card (Session.Rows st) * N ^ 2) * ε + s + d ∧
      cPlay real 𝒜 (onGhost fun _ _ z σ => FalseField z σ) ≤
        Fintype.card Pr * Fintype.card (Session.Rows st) * N ^ 2 * ε + s + d) ∧
  ∀ (𝒜 : Adversary st G Bool) (q c D n l m : ℕ), Counted 𝒜 q c D →
    𝒜.Calls (· matches .kem (.game (.hashPad ..))) n → 𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) l →
    𝒜.Calls (· matches .kem (.game (.hashSeed ..))) m →
      |cPlay true 𝒜 (fun b _ _ => b = true) - cPlay false 𝒜 (fun b _ _ => b = true)| ≤
        n / 2 ^ 256 + m / 3329 ^ 21 + Frame.split (Pr := Pr) N B η (l + N * c) + 2 * collide Dig N (calls N q c D) c +
          ∑ b : Bool, (added b (kem G) N (calls N q c D) c γ (wrap 𝒜) + forge b 𝒜 + rare N q c D)

/-- The two terms on digests mean something: at 128 parties, 2^64 calls, 2^40 rounds and 2^10 entries in a delivery,
their sum is below 2^-239. -/
def Small : Prop := _root_.Seed.Session.Real.collide Dig 128 (calls 128 (2 ^ 64) (2 ^ 40) (2 ^ 10)) (2 ^ 40) +
  rare 128 (2 ^ 64) (2 ^ 40) (2 ^ 10) ≤ 1 / 2 ^ 239

/-- All claims on the session's games. -/
def Claim : Prop := ExtExists ∧ CodeIsMachine ∧ Carries ∧ Rare ∧ Tied ∧ OnCode ∧ Costs ∧ Bounds ∧ Small

end Refine.Seed.SessionTop
