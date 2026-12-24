import MoulinHelped.Sealed.OnBytes.Process
/-! # The reduction from the sealed process on bytes of helped Moulin to the game of Probed/Model/Game

The reduction keeps one run of the game for each honest party and identifier, and runs each process as a shadow: the code of
`OnBytes/Process` with no secrets, which gives all verdicts but Verdict in four rounds, since steps read replies alone. A sealed message is a uniform string
until each honest party of its round has sent on the same hash. Then the reduction gives the replies to the runs of the game and
sets the streams that open the strings. It begins a six-round phase in the game when a process first passes its first reply.
It ends the runs when all honest parties have sent their tags on failed, and from then on knows the streams.

Tags, nonces and hashes come from private oracles. Run keys of honest pairs and seeds are names that calls of the adversary
meet only after their release (`Aid`, `Shelf`). When the game shows a dither, the reduction draws streams that give it, uniformly among
all that do.

In four rounds a message is a uniform string until each honest signer has sent on the same context. Then the runs of the game move
to this context, and the last message brings the sum to that of the game, but at the places of honest verdicts. A verdict fails
before that, and after it the game tests it with no change of state until a sum has moved the run of the signer on from this context. From then on a verdict
passes exactly on a sum that agrees with that one at the places of this verdict. The pads of the deposit with corrupt holders are added to
the term of a helper, and carried in the pad that the reduction names for a signer. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

/-! ## Private oracles, run keys and seeds -/
/-- The seeds of party i from the draw s on the hash th, in the session rid where it has this nonce. -/
structure Sown (G : Setup) where (i : Party G) (s : Source) (th rid nonce : Dig)
/-- The oracle as the adversary reads it, tags of honest pairs, nonces, the strings that stand for sealed messages, hashes of tags
that have not left, the names of run keys and seeds with the values under them, pads of honest pairs by context and, for the
deposit, by identifier, the strings of four rounds, and the part of a stream under a run key that no step reads. The proof alone reads
the pads of honest pairs. -/
inductive Cell (G : Setup)
  | base (x : Point G) | echo (a b : Party G) (th : Dig) (e : Tagged) | mark (l : Label) (a b : Party G) (v : Dig)
  | nonce (i : Party G) (s : Source) | cover (l : Label) (v : Dig) (i : Party G) | markHash (v : Dig) (a b : Party G)
  | key (rid : Dig) (p : Party G × Party G) | bindKey (owner rid : Dig) (p : Party G × Party G) | streams (rid : Dig) (a b : Party G)
  | seeds (i : Party G) (s : Source) (th : Dig) | bindSeed (x : Sown G) (c : Fin 64) | dither (x : Sown G) (salt : Dig) (c : Fin 64)
  | pad (v : Dig) (p : Party G × Party G) | lane (rid : Dig) (p : Party G × Party G) | string (v : Dig) (i : Party G) | spare (rid : Dig) (a b : Party G)
abbrev Cell.Ans : Cell G → Type
  | base x => x.Ans | echo .. => Mac | mark .. => Mark | cover .. => Stream | bindKey .. | bindSeed .. => Bind
  | streams .. => PairStreams | seeds .. => Fin 64 → Dig | dither .. => Eight | pad .. | lane .. | string .. | spare .. => Lane | _ => Dig
def Cell.law : (c : Cell G) → PMF c.Ans
  | base x => x.law | dither .. => unif _
  | echo .. => unif _ | mark .. => unif _ | nonce .. => unif _ | cover .. => unif _ | markHash .. => unif _ | key .. => unif _
  | bindKey .. => unif _ | streams .. => unif _ | seeds .. => unif _ | bindSeed .. => unif _
  | pad .. => unif _ | lane .. => unif _ | string .. => unif _ | spare .. => unif _
/-- Read a private oracle; answer a call of the adversary under a run key or a seed; bind, show or expand a run key of an honest pair
or a seed; add two seeds of one place; set the streams that the game has shown; and draw streams that give a dither that it has shown. -/
inductive Aid (G : Setup)
  | cell (c : Cell G) | ask (x : Point G) | bindKey (rid : Dig) (p : Party G × Party G) | showKey (rid : Dig) (p : Party G × Party G)
  | bindSeed (x : Sown G) (c : Fin 64) | showSeed (x : Sown G) (c : Fin 64) | addSeeds (x y : Sown G) (c : Fin 64)
  | dither (x : Sown G) (salt : Dig) (c : Fin 64) | setStreams (rid : Dig) (a b : Party G) (y : PairStreams)
  | setDither (x : Sown G) (salt : Dig) (c : Fin 64) (y : Pair)
abbrev Aid.Ans : Aid G → Type
  | cell c => c.Ans | ask x => x.Ans | bindKey .. | bindSeed .. => Bind | showKey .. | showSeed .. | addSeeds .. => Dig
  | dither .. => Eight | setStreams .. | setDither .. => Unit
/-- The run keys that were shown, the seeds of each draw and hash, the places whose seeds are released, and the values that were set. -/
structure Shelf (G : Setup) where
  (keys : List (Dig × (Party G × Party G) × Dig) := []) (sown : List (Sown G × (Fin 64 → Dig)) := []) (released : List (Party G × Dig × Fin 64) := [])
  (streams : List ((Dig × Party G × Party G) × PairStreams) := []) (dithers : List ((Sown G × Dig × Fin 64) × Eight) := [])
abbrev Cells (G : Setup) := Prog (Cell G) Cell.Ans
def read (c : Cell G) : Cells G c.Ans := .ask c .ret
variable (u : Shelf G)
def Shelf.dither (x : Sown G) (salt : Dig) (c : Fin 64) : Cells G Eight := (u.dithers.lookup (x, salt, c)).elim (read (.dither x salt c)) pure
/-- A released seed with the value y, of party i at place c. -/
def Shelf.seed (y : Dig) (i : Party G) (c : Fin 64) : Option (Sown G) :=
  (u.sown.find? fun z => z.1.i = i ∧ z.2 c = y ∧ (i, z.1.rid, c) ∈ u.released).map (·.1)
/-- No other session has these seeds. -/
def Shelf.Free (x : Sown G) : Prop := ∀ z ∈ u.sown, (z.1.i, z.1.s, z.1.th) = (x.i, x.s, x.th) → z.1 = x
/-- Both parties of the pair are honest. -/
def Shut (p : Party G × Party G) : Prop := p.1 ∉ G.corrupt ∧ p.2 ∉ G.corrupt
/-- A call meets the values under a name once the name is released. -/
def Shelf.ask : (x : Point G) → Cells G x.Ans
  | .streams rk a b => (u.keys.find? fun z => z.2 = (pairOf a b, rk)).elim (read (.base (.streams rk a b))) fun z =>
      (u.streams.lookup (z.1, a, b)).elim (read (.streams z.1 a b)) pure
  | .bindKey rk rid p => (u.keys.find? fun z => z.2 = (p, rk)).elim (read (.base (.bindKey rk rid p))) fun z => read (.bindKey z.1 rid p)
  | .bindSeed y n i c => (u.seed y i c).elim (read (.base (.bindSeed y n i c))) fun x => read (.bindSeed { x with nonce := n } c)
  | .dither y rid salt i c => (u.seed y i c).elim (read (.base (.dither y rid salt i c))) fun x =>
      if rid = x.rid then u.dither x salt c else read (.dither { x with rid := rid } salt c)
  | x => read (.base x)
def Aid.serve : (x : Aid G) → Shelf G → Cells G (x.Ans × Shelf G)
  | .cell c, u => (·, u) <$> read c
  | .ask x, u => (·, u) <$> u.ask x
  | .bindKey rid p, u => if Shut p then (·, u) <$> read (.bindKey rid rid p) else pure (0, u)
  | .showKey rid p, u => if Shut p then (fun k => (k, { u with keys := u.keys ++ [(rid, p, k)] })) <$> read (.key rid p) else pure (0, u)
  | .bindSeed x c, u => if u.Free x then do
      let y ← read (.seeds x.i x.s x.th); pure (← read (.bindSeed x c), { u with sown := u.sown ++ [(x, y)] }) else pure (0, u)
  | .showSeed x c, u => pure ((u.sown.lookup x).elim (0, u) fun y => (y c, { u with released := (x.i, x.rid, c) :: u.released }))
  | .addSeeds x y c, u => pure (match u.sown.lookup x, u.sown.lookup y with
      | some a, some b => if (x.i, x.rid) = (y.i, y.rid) then fun k => a c k ^^^ b c k else 0 | _, _ => 0, u)
  | .dither x salt c, u => if (u.sown.lookup x).isSome then (·, u) <$> u.dither x salt c else pure (0, u)
  | .setStreams rid a b y, u => (fun z => ((), { u with streams := ((rid, a, b), z) :: u.streams })) <$>
      if a < b then update y .online <$> read (.spare rid a b) else pure y
  | .setDither x salt c y, u => if (u.dithers.lookup (x, salt, c)).isSome then pure ((), u) else
      (fun v => ((), { u with dithers := ((x, salt, c), v) :: u.dithers })) <$> sample (given (unif Eight) (ditherAt x.i · = y))

/-! ## The books -/
/-- A move of the game comes with the seeds and the salt that its dithers stand for. The game reads neither. -/
abbrev Call (G : Setup) := (Move G × Option (Sown G × Dig)) ⊕ Aid G
abbrev Call.Ans : Call G → Type := Two (fun x => x.1.Reply) Aid.Ans
abbrev Calls (G : Setup) := Prog (Call G) Call.Ans
/-- The runs in the game of one honest party in one session: the batch, whether the party rounds in it, the load of the key, whether
the load has ended, the seeds and salt of its dithers, and the term that a helper sent. -/
structure Base (G : Setup) where
  (no : ℕ) (rounds : Bool) (load : Option ℕ := none) (ready : Bool := false) (drawn : Option (Sown G × Dig) := none) (term : Vals := 0)
/-- A process that formed a message, and the private part of the reply that it took. -/
abbrev Formed (G : Setup) := Proc G × (Bool → Party G → Vals)
structure Books (D : Form G V) where
  (log : Log (layered D)) (kept : List (Party G × KeyInfo)) (shown : List ((Party G × Party G) × Dig)) (desk : Party G → Desk G V := fun _ => {})
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ)) := []) (base : List ((Dig × Party G) × Base G) := []) (dealt : List ((Dig × Party G) × Message G) := [])
  /-- The first process of each party that sealed on a hash, what it sent, and the messages that are open. -/
  (formed : List ((Label × Dig × Party G) × Formed G) := []) (sent : List ((Dig × Party G) × Bytes) := []) (said : List ((Dig × Party G) × Message G) := [])
  (made : List (Party G × Party G × Dig × Tagged) := []) (fresh : List (Dig × Party G × Party G) := []) (left : List (Dig × Party G × Party G × Mark) := [])
  (pads : List ((Label × Mark × Dig × Party G) × Stream) := []) (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams)) := [])
  (phases : List ((Dig × Party G) × ℕ) := [])
  /-- In four rounds: the first process of each signer on a context, with its phase, the context before and what it sent; for each closed
  context what the game's messages add to the sum, and the runs that wait there; and the sums that these runs took. -/
  (spoke : List ((Dig × Party G) × Proc G × ℕ × Dig × Vals) := []) (gap : List (Dig × Vals) := []) (waiting : List ((Dig × Party G) × ℕ) := [])
  (passed : List ((Dig × Party G) × Vals) := [])
variable {D : Form G V}
abbrev Act (D : Form G V) := StateT (Books D) (Calls G)
def aid (x : Aid G) : Calls G x.Ans := .ask (.inr x) .ret
def cell (c : Cell G) : Calls G c.Ans := aid (.cell c)
def move (x : Move G) (o : Option (Sown G × Dig) := none) : Calls G x.Reply := .ask (.inl (x, o)) .ret
/-- The number of runs after the commit point. -/
def lateRuns : Calls G ℕ := (·.2.1.length) <$> move (.online .look)
variable (b : Books D)
/-- The key of a pair with a corrupt party. -/
def Books.key (i j : Party G) : Dig := (b.shown.lookup (pairOf i j)).getD 0
def Books.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (b.formed.lookup (l, v, j)).isSome
/-- Each honest party of s has sent on the hash v. -/
def Books.Whole (l : Label) (v : Dig) (s : Finset (Party G)) : Prop := ∀ j ∈ s \ G.corrupt, b.Gave l v j
def Books.mark (l : Label) (i j : Party G) (v : Dig) : Calls G Mark :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then cell (.base (.keyed (b.key i j) (.mark l i j v))) else cell (.mark l i j v)
def Books.echo (i j : Party G) (v : Dig) (e : Tagged) : Calls G Mac :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then cell (.base (.keyed (b.key i j) (.echo i j v e))) else cell (.echo i j v e)
def Books.runKey (i j : Party G) (rid : Dig) : Calls G Dig :=
  if j ∈ G.corrupt then cell (.base (.keyed (b.key i j) (.run rid (pairOf i j))))
  else if (b.failed.lookup (rid, i)).isSome then aid (.showKey rid (pairOf i j)) else pure 0
def Books.sum (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) : Calls G Mark := total <$> (others s i).mapM fun j => b.mark l j i v
/-- The part of the pad of party i that comes from corrupt parties. -/
def Books.known (i : Party G) (v : Dig) (s : Finset (Party G)) : Calls G Vals :=
  padOf i s fun j => if j ∈ G.corrupt then cell (.base (.keyed (b.key i j) (.pad v (pairOf i j)))) else pure 0
def Proc.sown (a : Proc G) (i : Party G) : Sown G := ⟨i, a.source, a.first, a.rid, a.nonce⟩
/-- The answers to a shadow. Secrets are 0, and a tag of an honest party passes only if it has left. -/
def Books.mock (i : Party G) : (x : Want G) → Calls G x.Ans
  | .ora z => move (.online (.ora z))
  | .hash x => cell (.base (.hash x.raw))
  | .nonce s => cell (.nonce i s)
  | .check j v e y => if j ∈ G.corrupt ∨ (j, i, v, e) ∈ b.made then (fun w => decide (y = w)) <$> b.echo j i v e else pure false
  | .due v s y => if b.Whole .view v (s.erase i) then (fun w => decide (y = w)) <$> b.sum .view v s i else pure false
  | .expects v j y => if j ∈ G.corrupt ∨ b.Gave .view v j then (fun w => decide (y = w)) <$> b.mark .view j i v else pure false
  | .pub (.streams ..) | .pub (.bindKey ..) | .pub (.bindSeed ..) | .pub (.dither ..) | .seeds .. | .runKey .. | .tag .. => pure 0
  | .pub x => cell (.base x)
  | .close .. => pure ([], [], [])
  | .deposit .. | .padded .. => pure 0
  | .verdict v s n _ y => match b.gap.lookup v, b.passed.lookup (v, i), b.waiting.lookup (v, i) with
    | some _, some z, _ => pure (decide (∀ k, Owns s n i k → (y k).2 = (z k).2))
    | some d, none, some c => (fun x : Step => !x matches .commit) <$> move (.online (.peek c { sum := y + d }))
    | _, _, _ => pure false
/-- The run with the message y as its last one. -/
def told {H O Q β : Type} {R : Q → Type} (y : Option (Message G)) (a : Run G H O Q R β) : Run G H O Q R β :=
  { a with log := match a.log, y with | (s, _) :: l, some y => (s, y) :: l | l, _ => l }
/-- The shadow with the open messages in place of its last ones. -/
def Books.mended (i : Party G) (a : Proc G) : Proc G := let y := b.said.lookup (a.th, i)
  { a with memory := ⟨a.memory.batch.map (told y), fun k => (a.memory.phases k).map
      (told (if k = 0 then y else b.said.lookup ((a.phase (k - 1)).2, i)))⟩ }

/-! ## The steps -/
def honest (s : Finset (Party G)) : List (Party G) := (s \ G.corrupt).sort (· ≤ ·)
def setBase (rid : Dig) (j : Party G) (p : Base G) : Act D Unit := modify fun b => { b with base := ((rid, j), p) :: b.base }
def bodyOf : Response G → Message G | .sent y => y | _ => {}
/-- Party i makes its tags on the message y of the run f and the hash v, if it is a sender of the echo, and y is open from now on. -/
def tagged (i : Party G) (v : Dig) (f : Face G) (y : Message G) : Act D (Party G → Mac) := do
  let b ← get; let e (j : Party G) := D.wire.said f i (y.entry j)
  let tags ← if i ∈ f.echo then (each G.n fun j => b.echo i j v (e j) : Calls G _) else pure 0
  set { b with said := ((v, i), y) :: b.said, made := (if i ∈ f.echo then (List.finRange G.n).map fun j => (i, j, v, e j) else []) ++ b.made }
  pure tags
/-- Round 2. The first process under an identifier starts the runs of all honest parties, and the first one of each party gives its run
the reply to round 1 with the streams that it shares with corrupt parties, but with 0 for the pads after the commit point. -/
def dealing (i : Party G) (a : Proc G) : Act D (Word G) := do
  if ((← get).roots.lookup a.rid).isNone then
    let l ← (honest a.t.parties).mapM fun j => (do
      let c ← move .look; let _ ← move (.start j a.t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G _)
    modify fun b => { b with roots := (a.rid, a.t, fun j => (l.lookup j).getD (.inr 0)) :: b.roots }
  let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
  match b.dealt.lookup (a.rid, i), root i with
  | none, .inl no => do
    let named ← (each G.n fun j => if j ∈ G.corrupt then do
      let k ← b.runKey i j a.rid
      pure (some (update (← cell (.base (.streams k i j))) .online 0, update (← cell (.base (.streams k j i))) .online 0)) else pure none : Calls G _)
    let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
    modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders, none, false, none, 0⟩) :: b.base }
  | _, _ => pure ()
  let y := ((← get).dealt.lookup (a.rid, i)).getD {}
  let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
  let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
    else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
  pure (.deal y u v)
/-- Party i sends its tags on the hash v among s. The hashes of tags that have not left are private until these leave. -/
def marking (i : Party G) (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (x : Formed G) : Act D (List Mark × List Dig) := do
  let b ← get
  let give ← (others s i).mapM fun j => (b.mark l i j v : Calls G _)
  if ¬ b.Gave l v i then
    let new := ((others s i).filter fun j => j ∉ G.corrupt ∧ ¬ b.Gave l v j).map (v, ·, i)
    let out := (((others s i).zip give).filter fun y => (v, i, y.1) ∈ b.fresh).map fun y => (v, i, y.1, y.2)
    set { b with formed := ((l, v, i), x) :: b.formed, fresh := new ++ b.fresh, left := out ++ b.left }
  let b ← get
  let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
    cell (.base (.markHash v j i (← b.mark l j i v))) : Calls G _) else pure []
  pure (give, hashes)
/-- The stream s with the bytes m added. -/
def shifted (s : Stream) (m : Bytes) : Stream := fun k => s k ^^^ m.getD k 0
/-- The stream of party j opens the string that stood for its message to the bytes m. -/
def opening (l : Label) (v : Dig) (s : Finset (Party G)) (j : Party G) (m : Bytes) : Act D Unit := do
  let b ← get; let y ← b.sum l v s j; let c ← cell (.cover l v j)
  set { b with pads := ((l, y, v, j), shifted c (List.replicate 48 0 ++ m)) :: b.pads }
/-- The stream of party i, once its key is out. -/
def Books.pad (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) : Calls G Stream := do
  let y ← b.sum l v s i; (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v i))) pure
/-- The senders of the echo in the last step of the batch or of the load. -/
def echoOf (m : Memory G) : Finset (Party G) := match m.phases 0, m.batch with
  | some a, _ => a.log.head?.elim ∅ (·.1.echo) | none, some a => a.log.head?.elim ∅ (·.1.echo) | none, none => ∅
/-- The load of party j takes its last reply, once. -/
def readying (j : Party G) (a : Proc G) : Act D (Option (ℕ × Vals)) := do
  let some p := (← get).base.lookup (a.rid, j) | pure none
  let some c := p.load | pure none
  if p.ready then pure (some (c, p.term)) else do
  let y ← (move (.online (.next c (a.past.headD {}) ⟨fun _ => none, 0, ∅⟩)) : Calls G _)
  setBase a.rid j { p with ready := true, term := (bodyOf y).sum }
  pure (some (c, (bodyOf y).sum))
/-- The part of the term of party j that the pads with corrupt holders give. -/
def Books.owed (j : Party G) (a : Proc G) : Calls G Vals := (pool a.memory).elim (pure 0) fun x => do
  let v ← cell (.base (.hash (.deposit a.rid (slotted x.2.maskedKey))))
  pure (depositShare x.1.transcript.task j x.2 (Pi.single .pad (← b.known j v a.t.holders)))
/-- The message of party j from its run in the game or, once the session has failed, from the streams that were shown. It comes with
the seeds and the salt under which the game drew the dithers, with none after a failure, and with nothing after the commit point. -/
def message (j : Party G) (x : Formed G) : Act D (Message G × Option (Option (Sown G × Dig))) := do
  let a := x.1; let b ← get; let r := a.past.headD {}; let salt := (a.past.getLastD {}).sid
  if ready a.memory then do
    let y ← readying j a
    if j ∈ a.t.signers then pure ({}, none) else pure ({ sum := y.elim 0 (·.2) + (← (b.owed j a : Calls G _)) }, none)
  else match b.failed.lookup (a.rid, j), b.base.lookup (a.rid, j) with
  | some keys, _ => do
    let d ← (if j ∈ a.t.rounders then nth <$> each 64 fun c => ditherAt j <$> aid (.dither (a.sown j) salt c) else pure 0 : Calls G _)
    pure (a.memory.batch.elim {} fun y => y.log.head?.elim {} (·.1.body ⟨keys, y.own.received, d⟩), some none)
  | none, some p => match p.load with
    | some c => (bodyOf ·, none) <$> (move (.online (.next c r ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)
    | none => do
      let _ ← aid (.bindSeed (a.sown j) 0)
      let (n, y, n') ← (do pure (← lateRuns, ← move (.reply p.no r ⟨fun _ => none, x.2, ∅⟩) (some (a.sown j, salt)), ← lateRuns) : Calls G _)
      let drawn := p.drawn.getD (a.sown j, salt)
      setBase a.rid j { p with load := if n < n' then some n else none, drawn := some drawn }
      pure (bodyOf y, some (some drawn))
  | none, none => pure ({}, none)
/-- The bytes of that message, with its tags and the seeds of its audited dithers. -/
def plain (j : Party G) (x : Formed G) : Act D Bytes := do
  let a := x.1; let (y, o) ← message j x; let tags ← tagged j a.th (if ready a.memory then {} else faceOf a.memory 0) y
  let seeds ← (each 64 fun c => match y.seeds c, o with
    | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
    | some _, some none => aid (.showSeed (a.sown j) c)
    | _, _ => pure 0 : Calls G _)
  pure (a.bytes j D y seeds tags)
/-- A sealed round. The last honest party on a hash opens the round. -/
def sealing (i : Party G) (x : Formed G) : Act D (Word G) := do
  let a := x.1; let v := a.th; let s := taggers a.t a.depth; let again := (← get).Gave .view v i
  let (give, hashes) ← marking i .view v s (¬ a.live ∨ ready a.memory) x
  if ¬ again then
    let b ← get
    let body ← if b.Whole .view v s then do
        for j in (honest s).erase i do opening .view v s j (← plain j ((b.formed.lookup (.view, v, j)).getD x))
        let m ← plain i x
        pure (under (← (← get).pad .view v s i) (List.replicate 48 0 ++ m))
      else (fun c => under c (List.replicate (48 + D.wire.size a.t i a.past) 0)) <$> (cell (.cover .view v i) : Calls G _)
    modify fun b => { b with sent := ((v, i), body) :: b.sent }
  pure (.sealed (give, hashes, ((← get).sent.lookup (v, i)).getD []))
/-- The disclosure of a process, with its seeds and run keys shown. -/
def shownBy (j : Party G) (a : Proc G) : Act D Bytes := do
  let b ← get
  let seeds ← (places a.t j).mapM fun c => (if (b.failed.lookup (a.rid, j)).isSome then aid (.showSeed (a.sown j) c) else pure 0 : Calls G _)
  pure (disclosure seeds (← (partners a.t j).mapM fun k => (b.runKey j k a.rid : Calls G _)))
/-- The run of party j in the game ends and shows its streams and dithers. -/
def ending (rid : Dig) (j : Party G) : Act D Unit := do
  let some p := (← get).base.lookup (rid, j) | pure ()
  let Response.disclosed keys d ← (move (.abort p.no) : Calls G (Response G)) | pure ()
  let _ ← (each G.n fun k => do aid (.setStreams rid j k (keys k).1); aid (.setStreams rid k j (keys k).2) : Calls G _)
  let _ ← ((p.drawn.filter fun _ => p.rounds).elim (pure 0) fun x => each 64 fun c => aid (.setDither x.1 x.2 c (d c)) : Calls G _)
  modify fun b => { b with failed := ((rid, j), keys) :: b.failed }
/-- End. Until all honest parties have sent their tags on failed, the disclosures of copies differ by sums of seeds. -/
def stopping (i : Party G) (a : Proc G) : Act D (Word G) := do
  let s := a.t.parties; let again := (← get).Gave .failed a.rid i
  let (give, hashes) ← marking i .failed a.rid s true (a, 0)
  let b ← get
  if b.Whole .failed a.rid s then
    if ¬ again then
      for j in honest s do ending a.rid j
      for j in (honest s).erase i do opening .failed a.rid s j (← shownBy j ((b.formed.lookup (.failed, a.rid, j)).getD (a, 0)).1)
    let m ← shownBy i a
    pure (.sealed (give, hashes, under (← (← get).pad .failed a.rid s i) (List.replicate 48 0 ++ m)))
  else
    let a₀ := ((b.formed.lookup (.failed, a.rid, i)).getD (a, 0)).1
    let d ← (places a.t i).mapM fun c => (aid (.addSeeds (a.sown i) (a₀.sown i) c) : Calls G _)
    let c ← cell (.cover .failed a.rid i)
    pure (.sealed (give, hashes, under c (List.replicate 48 0 ++ disclosure d ((partners a.t i).map fun _ => 0))))
/-- The online phase with the first hash v begins in the game, at each honest holder, whose load first takes its last reply. -/
def beginning (a : Proc G) (v : Dig) (request : List ℕ × Bytes) : Act D Unit :=
  for j in honest a.t.holders do
    let some (c, _) ← readying j a | pure ()
    let n ← (do let n ← lateRuns; let _ ← move (.online (.sign c request.1 request.2)); pure n : Calls G _)
    modify fun b => { b with phases := ((v, j), n) :: b.phases }
/-- A message of online phase k after its first round. -/
def speaking (i : Party G) (a : Proc G) (k : ℕ) (x : Broadcast G × (Bool → Party G → Vals)) : Act D (Word G) := do
  let some run := a.memory.phases (k + 1) | pure .nothing
  let (v, th) := a.phase k
  if ((← get).phases.lookup (v, i)).isNone then beginning a v (run.transcript.past.getD 1 {}).request
  let b ← get
  let y ← (b.said.lookup (th, i)).elim (bodyOf <$> (move (.online (.next ((b.phases.lookup (v, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
  pure (.clear y (← tagged i th (faceAt run) y))
/-- The run of signer j in the game moves to the context on which the process a of its phase k stands, from the context prev. -/
def feeding (j : Party G) (a : Proc G) (k : ℕ) (prev : Dig) : Act D Vals := do
  let some run := a.memory.phases (k + 1) | pure 0
  let some (f, _) := run.log.head? | pure 0
  let (start, v) := a.phase k; let t := run.transcript.task; let b ← get; let r := run.transcript.past.headD {}
  let x ← (do pure ((← b.known j v a.t.signers) + (f.body (additiveShares t j (Pi.single .part (← b.owed j a)))).sum -
    (f.body (additiveShares t j 0)).sum) : Calls G _)
  if run.log.length = 1 then do
    let some (c, _) ← readying j a | pure 0
    let (n, y) ← (do pure (← lateRuns, ← move (.online (.fastSign c r.request.1 r.request.2 x))) : Calls G _)
    modify fun b => { b with phases := ((start, j), n) :: b.phases, waiting := ((v, j), n) :: b.waiting }
    pure (bodyOf y).sum
  else do
    let n := (b.phases.lookup (start, j)).getD 0
    let y ← (move (.online (.fastNext n { sum := r.sum + (b.gap.lookup prev).getD 0 } x)) : Calls G _)
    modify fun b => { b with waiting := ((v, j), n) :: b.waiting, passed := ((prev, j), r.sum) :: b.passed }
    pure (bodyOf y).sum
/-- A message of four-round phase k. The last honest signer on a context closes it. -/
def summing (i : Party G) (a : Proc G) (k : ℕ) (prev : Dig) : Act D (Word G) := do
  let some run := a.memory.phases (k + 1) | pure .nothing
  let (some _, some (f, _)) := (run.wait, run.log.head?) | pure (.summed 0)
  let v := (a.phase k).2; let s := a.t.signers; let n := sizeOf a.t (attemptsOf run) f.step; let own : Bool := f.step matches .accept _
  let b ← get; let rest := (honest s).erase i
  let none := b.spoke.lookup (v, i) | pure (.summed ((b.spoke.lookup (v, i)).elim 0 (·.2.2.2)))
  let u ← (cell (.string v i) : Calls G _)
  let y ← if ∀ j ∈ rest, (b.spoke.lookup (v, j)).isSome then do
      let all ← List.sum <$> (honest s).mapM fun j => let z := (b.spoke.lookup (v, j)).getD (a, k, prev, 0); feeding j z.1 z.2.1 z.2.2.1
      let left := all - (rest.map fun j => (b.spoke.lookup (v, j)).elim 0 (·.2.2.2)).sum
      let y := leaves s n own i fun c => ((left c).1, if own ∧ ∃ j ∈ rest, Owns s n j c then (nth u c).2 else (left c).2)
      modify fun b => { b with gap := (v, left - y) :: b.gap }
      pure y
    else pure (leaves s n own i (nth u))
  modify fun b => { b with spoke := ((v, i), a, k, prev, y) :: b.spoke }
  pure (.summed y)
/-- The true word for the word w of a shadow, which took the input x and went from a to a'. -/
def truly (i : Party G) (a a' : Proc G) : Input G V → Word G → Act D (Word G)
  | .first .., .deal .. => do
    let w ← dealing i a'
    modify fun b => { b with said := ((a'.th, i), (b.dealt.lookup (a'.rid, i)).getD {}) :: b.said }
    pure w
  | .reply _ handed .., .sealed _ => sealing i (a', handed)
  | .stop, .sealed _ => stopping i a
  | .sign k _, .clear .. => (.clear {} ·) <$> tagged i (a'.phase k).1 (faceOf a'.memory (k + 1)) {}
  | .online k x _, .clear .. => speaking i a' k ((a.memory.phases (k + 1)).elim ({}, 0) fun b => formed D (faceAt b) (only a.t.holders x))
  | .fast k _, .summed _ => summing i a' k 0
  | .sum k _, .summed _ => summing i a' k (a.phase k).2
  | _, w => pure w
/-- One step of honest machine i on an input that is read. -/
def giving (i : Party G) (x : Command (types G V) ⊕ Order G V) : Act D (Said G) := do
  let b ← get; let d := b.desk i
  let d := { d with procs := fun p => (d.procs p).map (b.mended i) }
  let (y, d') ← ((d.step i D (b.kept.map fun z => (z.1, z.2, 0)) x).via (b.mock i) : Calls G _)
  set { b with desk := update b.desk i d' }
  match x with
  | .inr (.give p z) => match d.procs p, d'.procs p with
    | some a, some a' => (·, y.2) <$> truly i a a' z y.1
    | _, _ => pure y
  | _ => pure y
/-- One step of honest machine i. The shadow reads the bytes, and its run gives the forms of the answer. -/
def stepping (i : Party G) : Command (types G V) ⊕ Order G V → Act D (Said G)
  | .inr (.feed p y) => do
    let b ← get
    let x ← ((((b.desk i).procs p).elim (pure .pass) fun a => (b.mended i a).reads i D (b.kept.map fun z => (z.1, z.2, 0)) y).via (b.mock i) : Calls G _)
    let z ← giving i (.inr (.give p x))
    let w := printed i D (((← get).desk i).face p y) z.1
    if ((b.desk i).procs p).any fun a => (b.mended i a).falls i D x z.1 then modify fun b => { b with desk := update b.desk i ((b.desk i).erase p) }
    pure (w, z.2)
  | x => giving i x
/-- A call of the adversary meets the streams that were set and the hashes of tags that have left. -/
def Books.ask : (x : Point G) → Calls G x.Ans
  | .cover l y v i => (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v i))) pure
  | .markHash v j i y => if (v, j, i, y) ∈ b.left then cell (.markHash v j i) else cell (.base (.markHash v j i y))
  | x => aid (.ask x)
def front : (x : Threshold.Move (layered D)) → Books D → Calls G (x.Reply × Books D)
  | .oracle (.inl z), b => (·, b) <$> move (.online (.ora z))
  | .oracle (.inr x), b => (·, b) <$> b.ask x
  | .step i run x, b => if ¬ b.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ b.log.Started i run t) then
      (fun y => (some (y.1, []), { y.2 with log := b.log.add (.step i run x y.1 []) })) <$> (stepping i x).run b
    else pure (none, b)
  | .corrupt _, b => pure (none, b)
  | .ideal _ x, _ => x.elim
abbrev Start (D : Form G V) := (types G V).Pub × (Party G → Option (layered D).State)
/-- The set-up runs in the game. The reduction draws the pair keys and the hedges of corrupt parties. -/
def first (D : Form G V) : Calls G (Start D × Books D) := do
  let (v, keep) ← D.driver.via (move ·)
  let kept := (← move (.online .look)).2.2.filter (keep ·.2)
  let shown ← (corruptPairs G).mapM fun p => (p, ·) <$> sample (unif Dig)
  let hedge ← sample (unif (Party G → Dig))
  let pub := (kept.map (·.2), v)
  pure ((pub, fun i => if i ∈ G.corrupt then some ((kept.map fun y => (y.1, y.2, 0), fun j => (shown.lookup (pairOf i j)).getD 0, hedge i), {}) else none),
    { log := ⟨pub, G.corrupt.toList.map .corrupt⟩, kept := kept, shown := shown })
/-- It names a kept share of the key of the forgery. -/
def last (f : Forgery (types G V)) (b : Books D) : Calls G Win := do
  let l := (← move (.online .look)).2.2
  pure (Win.forged (l.findIdx fun x => decide (x.2 ∈ b.log.pub.1 ∧ f.origin.com.label = x.2.keyNo)) f.msg f.sig)
/-- Moves go to the game, and the shelf answers the rest. -/
def route : (x : Call G) → Shelf G → Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans) (x.Ans × Shelf G)
  | .inl x, u => .ask (.inl x.1) fun y => .ret (y, u)
  | .inr x, u => (x.serve u).via fun c => .ask (.inr c) .ret
/-- The reduction. -/
def unlayer (D : Form G V) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) (Forgery (types G V)) Unit (Move.Reply (G := G)) Win where
  σ := Books D × Shelf G
  Z := Cell G
  V := Cell.Ans
  ν := Cell.law
  first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
  last f s := Prod.fst <$> (last f s.1).serve route s.2
end MoulinHelped.Sealed.OnBytes
