import MoulinMajority.Sealed.Adaptive.OnBytes.Process
/-! # The reduction from the sealed process on bytes with falls to the game with falls

The reduction is that of `Sealed/Adaptive/Reduction` for the process of `OnBytes/Process`. It keeps one run of the game for each standing party and identifier,
and runs each process as a shadow with no secrets, which reads the bytes of each input. It never learns which party stays good.

Tags, run keys, nonces, draws and seeds come from private oracles for all parties. A key that a fall has shown leads the adversary's calls to
these oracles (`Vault`). The run keys of the pairs of a task that stand when its runs start are listed, and hidden until a disclosure or a fall.

When party j falls (`falling`), it falls in the game first. The reduction sets the streams under the listed run keys of j and the streams behind its
dithers to what the game shows. It shows the keys. It runs the code of j again on each recorded branch whose message is shut, and sets the stream
that opens the string to this message. Then it opens the messages and disclosures of standing parties whose last missing tag was that of j.
It answers with the store of j. An outer layer (`replayer`) then forms the memory of each process of j, by the code of j on the recorded inputs, with
calls of the oracles as the adversary could make them.

The streams behind a dither are drawn under the condition that they give the dither which the game shows (`setDither`). No sampler for this draw is joined. The definition `echoOf` serves the proofs alone. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

/-! ## Private oracles, run keys and seeds -/
/-- The seeds of party i from the draw s on the hash th, in the session rid where it has this nonce. -/
structure Sown (G : Setup) where (i : Party G) (s : Source) (th rid nonce : Dig)
/-- The oracle as the adversary reads it, tags, nonces, the strings that stand for sealed messages, hashes of tags that have not left,
the names of run keys and seeds with the values under them, draws, secrets, and other points under a draw or a secret that was shown. -/
inductive Cell (G : Setup)
  | base (x : Point G) | echo (a b : Party G) (th : Dig) (e : Tagged) | mark (l : Label) (a b : Party G) (v : Dig)
  | nonce (i : Party G) (s : Source) | cover (l : Label) (v : Dig) (i : Party G) | markHash (v : Dig) (a b : Party G)
  | key (rid : Dig) (p : Party G × Party G) | bindKey (owner rid : Dig) (p : Party G × Party G) | streams (rid : Dig) (a b : Party G)
  | seeds (i : Party G) (s : Source) (th : Dig) | bindSeed (x : Sown G) (c : Fin 64) | dither (x : Sown G) (salt : Dig) (c : Fin 64)
  | drawn (i : Party G) (s : Source) | secret (i : Party G) (s : Source) | beside (i : Party G) (s : Source) (x : Point G)
abbrev Cell.Ans : Cell G → Type
  | base x | beside _ _ x => x.Ans | echo .. => Mac | mark .. => Mark | cover .. => Stream | bindKey .. | bindSeed .. => Bind
  | streams .. => PairStreams | seeds .. => Fin 64 → Dig | dither .. => Eight | _ => Dig
def Cell.law : (c : Cell G) → PMF c.Ans
  | base x => x.law | beside _ _ x => x.law | dither .. => unif _ | drawn .. => unif _ | secret .. => unif _
  | echo .. => unif _ | mark .. => unif _ | nonce .. => unif _ | cover .. => unif _ | markHash .. => unif _ | key .. => unif _
  | bindKey .. => unif _ | streams .. => unif _ | seeds .. => unif _ | bindSeed .. => unif _
/-- The pair keys and the hedges. -/
abbrev Keys (G : Setup) := (Party G × Party G → Dig) × (Party G → Dig)
/-- The draw and the secret of party i on the source s. -/
structure Drawn (G : Setup) where (i : Party G) (s : Source) (draw secret : Dig)
/-- The keys, the parties that have fallen, in order, the sources on which parties drew, and the draws of fallen parties. -/
structure Vault (G : Setup) where (keys : Keys G) (fallen : List (Party G) := []) (sources : List (Party G × Source) := []) (draws : List (Drawn G) := [])
def Keyed.pair : Keyed G → Party G × Party G | .run _ p => p | .echo a b .. | .mark _ a b _ => pairOf a b
/-- A party of the pair is in F. -/
def Opened (F : List (Party G)) (p : Party G × Party G) : Prop := p.1 ∈ F ∨ p.2 ∈ F
/-- What party i stores beside its shares. -/
def Vault.ring (k : Vault G) (i : Party G) : (Party G → Dig) × Dig := (fun j => k.keys.1 (pairOf i j), k.keys.2 i)
section
variable {m : Type → Type 1} [Monad m] (k : Vault G) (rd : (c : Cell G) → m c.Ans)
/-- A call under a key, a draw or a secret that a fall has shown reads the private oracles by rd. All other calls go to rest. -/
def Vault.ask (rest : (x : Point G) → m x.Ans) : (x : Point G) → m x.Ans
  | .keyed y u => if u.pair.1 ≤ u.pair.2 ∧ Opened k.fallen u.pair ∧ y = k.keys.1 u.pair then match u with
      | .run rid p => rd (.key rid p) | .echo a b v e => rd (.echo a b v e) | .mark l a b v => rd (.mark l a b v)
    else rest (.keyed y u)
  | .draw h s => (k.fallen.find? (k.keys.2 · = h)).elim (rest (.draw h s)) fun i => rd (.drawn i s)
  | .nonce y i n => (k.draws.find? (·.draw = y)).elim (rest (.nonce y i n)) fun z =>
      if (i, n) = (z.i, z.s.1 % 2 ^ 64) then rd (.nonce z.i z.s) else rd (.beside z.i z.s (.nonce y i n))
  | .secret y i n => (k.draws.find? (·.draw = y)).elim (rest (.secret y i n)) fun z =>
      if (i, n) = (z.i, z.s.1 % 2 ^ 64) then rd (.secret z.i z.s) else rd (.beside z.i z.s (.secret y i n))
  | .seeds y th i => (k.draws.find? (·.secret = y)).elim (rest (.seeds y th i)) fun z =>
      if i = z.i then rd (.seeds z.i z.s th) else rd (.beside z.i z.s (.seeds y th i))
  | x => rest x
/-- Party j falls, and its draws and secrets show. -/
def Vault.fell (j : Party G) : m (Vault G) := do
  let l ← (k.sources.filter (·.1 = j)).mapM fun x => do pure (⟨j, x.2, ← rd (.drawn j x.2), ← rd (.secret j x.2)⟩ : Drawn G)
  pure { k with fallen := k.fallen ++ [j], draws := k.draws ++ l }
end
/-- Read a private oracle; answer a call of the adversary under a run key or a seed; list the run keys among the parties s; bind or show a
listed key, or read a key with a fallen end; bind, show or expand a seed, add two seeds of one place, or read the seeds of a fallen party; set the
streams that the game has shown; draw streams that give a dither that it has shown; and note a fall. -/
inductive Aid (G : Setup)
  | cell (c : Cell G) | ask (x : Point G) | list (rid : Dig) (s : Finset (Party G)) | bindKey (rid : Dig) (p : Party G × Party G)
  | showKey (rid : Dig) (p : Party G × Party G) | runKey (rid : Dig) (p : Party G × Party G)
  | bindSeed (x : Sown G) (c : Fin 64) | showSeed (x : Sown G) (c : Fin 64) | addSeeds (x y : Sown G) (c : Fin 64)
  | seedsOf (i : Party G) (s : Source) (th : Dig) | dither (x : Sown G) (salt : Dig) (c : Fin 64)
  | setStreams (rid : Dig) (a b : Party G) (y : PairStreams) | setDither (x : Sown G) (salt : Dig) (c : Fin 64) (y : Pair) | fall (j : Party G)
abbrev Aid.Ans : Aid G → Type
  | cell c => c.Ans | ask x => x.Ans | bindKey .. | bindSeed .. => Bind | showKey .. | runKey .. | showSeed .. | addSeeds .. => Dig
  | seedsOf .. => Fin 64 → Dig | dither .. => Eight | list .. | setStreams .. | setDither .. | fall _ => Unit
/-- The run keys that were shown, the seeds of each draw and hash, the places whose seeds are released, the values that were set, the parties
whose run keys are listed under each identifier, and the parties that have fallen. -/
structure Shelf (G : Setup) where
  (keys : List (Dig × (Party G × Party G) × Dig) := []) (sown : List (Sown G × (Fin 64 → Dig)) := []) (released : List (Party G × Dig × Fin 64) := [])
  (streams : List ((Dig × Party G × Party G) × PairStreams) := []) (dithers : List ((Sown G × Dig × Fin 64) × Eight) := [])
  (listed : List (Dig × Finset (Party G)) := []) (fallen : List (Party G) := [])
abbrev Cells (G : Setup) := Prog (Cell G) Cell.Ans
def read (c : Cell G) : Cells G c.Ans := .ask c .ret
variable (u : Shelf G)
def Shelf.dither (x : Sown G) (salt : Dig) (c : Fin 64) : Cells G Eight := (u.dithers.lookup (x, salt, c)).elim (read (.dither x salt c)) pure
/-- A released seed with the value y, of party i at place c. -/
def Shelf.seed (y : Dig) (i : Party G) (c : Fin 64) : Option (Sown G) :=
  (u.sown.find? fun z => z.1.i = i ∧ z.2 c = y ∧ ((i, z.1.rid, c) ∈ u.released ∨ i ∈ u.fallen)).map (·.1)
/-- No other session has these seeds. -/
def Shelf.Free (x : Sown G) : Prop := ∀ z ∈ u.sown, (z.1.i, z.1.s, z.1.th) = (x.i, x.s, x.th) → z.1 = x
/-- The run key of the pair is listed under rid. -/
def Shelf.Listed (rid : Dig) (p : Party G × Party G) : Prop := ∃ s ∈ u.listed.lookup rid, p.1 ∈ s ∧ p.2 ∈ s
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
  | .list rid s, u => pure ((), if (u.listed.lookup rid).isSome then u else { u with listed := (rid, s \ u.fallen.toFinset) :: u.listed })
  | .bindKey rid p, u => if u.Listed rid p then (·, u) <$> read (.bindKey rid rid p) else pure (0, u)
  | .showKey rid p, u => if u.Listed rid p then (fun k => (k, { u with keys := u.keys ++ [(rid, p, k)] })) <$> read (.key rid p) else pure (0, u)
  | .runKey rid p, u => if u.Listed rid p then pure ((u.keys.find? fun z => (z.1, z.2.1) = (rid, p)).elim 0 (·.2.2), u)
      else if Opened u.fallen p then (·, u) <$> read (.key rid p) else pure (0, u)
  | .seedsOf i s th, u => if i ∈ u.fallen then (·, u) <$> read (.seeds i s th) else pure (0, u)
  | .fall j, u => pure ((), { u with fallen := u.fallen ++ [j] })
  | .bindSeed x c, u => if u.Free x ∧ x.i ∉ u.fallen then do
      let y ← read (.seeds x.i x.s x.th); pure (← read (.bindSeed x c), { u with sown := u.sown ++ [(x, y)] }) else pure (0, u)
  | .showSeed x c, u => pure ((u.sown.lookup x).elim (0, u) fun y => (y c, { u with released := (x.i, x.rid, c) :: u.released }))
  | .addSeeds x y c, u => pure (match u.sown.lookup x, u.sown.lookup y with
      | some a, some b => if (x.i, x.rid) = (y.i, y.rid) then fun k => a c k ^^^ b c k else 0 | _, _ => 0, u)
  | .dither x salt c, u => if (u.sown.lookup x).isSome then (·, u) <$> u.dither x salt c else pure (0, u)
  | .setStreams rid a b y, u => pure ((), { u with streams := ((rid, a, b), y) :: u.streams })
  | .setDither x salt c y, u => if (u.dithers.lookup (x, salt, c)).isSome then pure ((), u) else
      (fun v => ((), { u with dithers := ((x, salt, c), v) :: u.dithers })) <$> sample (given (unif Eight) (ditherAt x.i · = y))

/-! ## The books -/
/-- A move or a fall in the game comes with the seeds and the salt that its dithers stand for. The game reads neither. -/
abbrev Call (G : Setup) := (Act G × Option (Sown G × Dig)) ⊕ Aid G
abbrev Call.Ans : Call G → Type := Two (fun x => x.1.Reply) Aid.Ans
abbrev Calls (G : Setup) := Prog (Call G) Call.Ans
/-- The runs in the game of one honest party in one session: the batch, whether the party rounds in it, the load of the key, whether
the load has ended, and the seeds and salt of its dithers. -/
structure Base (G : Setup) where (no : ℕ) (rounds : Bool) (load : Option ℕ := none) (ready : Bool := false) (drawn : Option (Sown G × Dig) := none)
/-- The replies from round 2 on with their private parts, newest first. -/
abbrev Hist (G : Setup) := List (Broadcast G × (Bool → Party G → Vals))
/-- A process that formed a message, the private part of the reply that it took, and all its replies. -/
abbrev Formed (G : Setup) := Proc G × (Bool → Party G → Vals) × Hist G
structure Books (D : Form G V) where
  (log : Log (layered D)) (kept : List (Party G × KeyInfo)) (vault : Vault G) (desk : Party G → Desk G V := fun _ => {})
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ)) := []) (base : List ((Dig × Party G) × Base G) := []) (dealt : List ((Dig × Party G) × Message G) := [])
  /-- The first process of each party that sealed on a hash, what it sent, and the messages that are open. -/
  (formed : List ((Label × Dig × Party G) × Formed G) := []) (sent : List ((Dig × Party G) × Bytes) := []) (said : List ((Dig × Party G) × Message G) := [])
  (made : List (Party G × Party G × Dig × Tagged) := []) (fresh : List (Dig × Party G × Party G) := []) (left : List (Dig × Party G × Party G × Mark) := [])
  (pads : List ((Label × Mark × Dig × Party G) × Stream) := []) (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams)) := [])
  (phases : List ((Dig × Party G) × ℕ) := [])
variable {D : Form G V}
abbrev Deed (D : Form G V) := StateT (Books D) (Calls G)
def aid (x : Aid G) : Calls G x.Ans := .ask (.inr x) .ret
def cell (c : Cell G) : Calls G c.Ans := aid (.cell c)
def move (x : Move G) (o : Option (Sown G × Dig) := none) : Calls G x.Reply := .ask (.inl (.move x, o)) .ret
def fell (j : Party G) : Calls G (Option (Shown G)) := .ask (.inl (.fall j, none)) .ret
/-- The number of runs after the commit point. -/
def lateRuns : Calls G ℕ := (·.2.1.length) <$> move (.online .look)
variable (b : Books D)
def Books.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (b.formed.lookup (l, v, j)).isSome
def Books.mark (_ : Books D) (l : Label) (i j : Party G) (v : Dig) : Calls G Mark := cell (.mark l i j v)
def Books.echo (_ : Books D) (i j : Party G) (v : Dig) (e : Tagged) : Calls G Mac := cell (.echo i j v e)
/-- A call of the adversary meets the keys that falls have shown, the streams that were set and the hashes of tags that have left. -/
def Books.ask : (x : Point G) → Calls G x.Ans := b.vault.ask
  (fun | .key rid p => aid (.runKey rid p) | .seeds i s th => aid (.seedsOf i s th) | c => cell c) fun
  | .cover l y v i => (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v i))) pure
  | .markHash v j i y => if (v, j, i, y) ∈ b.left then cell (.markHash v j i) else cell (.base (.markHash v j i y))
  | x => aid (.ask x)
def Books.sum (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) : Calls G Mark := total <$> (others s i).mapM fun j => b.mark l j i v
def Proc.sown (a : Proc G) (i : Party G) : Sown G := ⟨i, a.source, a.first, a.rid, a.nonce⟩
section
variable [Bad]
/-- Each standing party of s has sent on the hash v. -/
def Books.Whole (l : Label) (v : Dig) (s : Finset (Party G)) : Prop := ∀ j ∈ s \ G.corrupt, b.Gave l v j
def Books.runKey (i j : Party G) (rid : Dig) : Calls G Dig :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then aid (.runKey rid (pairOf i j))
  else if (b.failed.lookup (rid, i)).isSome then aid (.showKey rid (pairOf i j)) else pure 0
/-- The answers to a shadow. Secrets are 0, and a tag of a standing party passes only if it has left. -/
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
/-- The run with the message y as its last one. -/
def told {H O Q β : Type} {R : Q → Type} (y : Option (Message G)) (a : Run G H O Q R β) : Run G H O Q R β :=
  { a with log := match a.log, y with | (s, _) :: l, some y => (s, y) :: l | l, _ => l }
/-- The shadow with the open messages in place of its last ones. -/
def Books.mended (i : Party G) (a : Proc G) : Proc G := let y := b.said.lookup (a.th, i)
  { a with memory := ⟨a.memory.batch.map (told y), fun k => (a.memory.phases k).map
      (told (if k = 0 then y else b.said.lookup ((a.phase (k - 1)).2, i)))⟩ }

/-! ## The steps -/
def honest (s : Finset (Party G)) : List (Party G) := (s \ G.corrupt).sort (· ≤ ·)
def setBase (rid : Dig) (j : Party G) (p : Base G) : Deed D Unit := modify fun b => { b with base := ((rid, j), p) :: b.base }
def bodyOf : Response G → Message G | .sent y => y | _ => {}
/-- Party i makes its tags on the message y of the run f and the hash v, if it is a sender of the echo, and y is open from now on. -/
def tagged (i : Party G) (v : Dig) (f : Face G) (y : Message G) : Deed D (Party G → Mac) := do
  let b ← get; let e (j : Party G) := D.wire.said f i (y.entry j)
  let tags ← if i ∈ f.echo then (each G.n fun j => b.echo i j v (e j) : Calls G _) else pure 0
  set { b with said := ((v, i), y) :: b.said, made := (if i ∈ f.echo then (List.finRange G.n).map fun j => (i, j, v, e j) else []) ++ b.made }
  pure tags
/-- Round 2. The first process under an identifier lists the run keys and starts the runs of all standing parties, and the first one of each
party gives its run the reply to round 1 with the streams that it shares with fallen parties. -/
def dealing (i : Party G) (a : Proc G) : Deed D (Word G) := do
  if ((← get).roots.lookup a.rid).isNone then
    (aid (.list a.rid a.t.parties) : Calls G _)
    let l ← (honest a.t.parties).mapM fun j => (do
      let c ← move .look; let _ ← move (.start j a.t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G _)
    modify fun b => { b with roots := (a.rid, a.t, fun j => (l.lookup j).getD (.inr 0)) :: b.roots }
  let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
  match b.dealt.lookup (a.rid, i), root i with
  | none, .inl no => do
    let named ← (each G.n fun j => if j ∈ G.corrupt then do
      let k ← b.runKey i j a.rid; pure (some (← aid (.ask (.streams k i j)), ← aid (.ask (.streams k j i)))) else pure none : Calls G _)
    let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
    modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders ∧ t.attempts ≠ 0, none, false, none⟩) :: b.base }
  | _, _ => pure ()
  let y := ((← get).dealt.lookup (a.rid, i)).getD {}
  let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
  let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do aid (.ask (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
    else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
  pure (.deal y u v)
/-- Party i sends its tags on the hash v among s. The hashes of tags that have not left are private until these leave. -/
def marking (i : Party G) (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (x : Formed G) : Deed D (List Mark × List Dig) := do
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
def opening (l : Label) (v : Dig) (s : Finset (Party G)) (j : Party G) (m : Bytes) : Deed D Unit := do
  let b ← get; let y ← b.sum l v s j; let c ← cell (.cover l v j)
  set { b with pads := ((l, y, v, j), shifted c (List.replicate 48 0 ++ m)) :: b.pads }
/-- The stream of party i, once its key is out. -/
def Books.pad (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) : Calls G Stream := do
  let y ← b.sum l v s i; (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v i))) pure
/-- The senders of the echo in the last step of the batch or of the load. -/
def echoOf (m : Memory G) : Finset (Party G) := match m.phases 0, m.batch with
  | some a, _ => a.log.head?.elim ∅ (·.1.echo) | none, some a => a.log.head?.elim ∅ (·.1.echo) | none, none => ∅
/-- The message of party j from its run in the game or, once the session has failed, from the streams that were shown. It comes with
the seeds and the salt under which the game drew the dithers, with none after a failure, and with nothing after the commit point. -/
def message (j : Party G) (x : Formed G) : Deed D (Message G × Option (Option (Sown G × Dig))) := do
  let a := x.1; let b ← get; let r := a.past.headD {}; let salt := (a.past.getLastD {}).sid
  match b.failed.lookup (a.rid, j), b.base.lookup (a.rid, j) with
  | some keys, _ => do
    let d ← (if j ∈ a.t.rounders then nth <$> each 64 fun c => ditherAt j <$> aid (.dither (a.sown j) salt c) else pure 0 : Calls G _)
    pure (a.memory.batch.elim {} fun y => y.log.head?.elim {} (·.1.body ⟨keys, y.own.received, d⟩), some none)
  | none, some p => match p.load with
    | some c => (bodyOf ·, none) <$> (move (.online (.next c r ⟨fun _ => none, x.2.1, ∅⟩)) : Calls G _)
    | none => do
      let _ ← aid (.bindSeed (a.sown j) 0)
      let (n, y, n') ← (do pure (← lateRuns, ← move (.reply p.no r ⟨fun _ => none, x.2.1, ∅⟩) (some (a.sown j, salt)), ← lateRuns) : Calls G _)
      let drawn := p.drawn.getD (a.sown j, salt)
      setBase a.rid j { p with load := if n < n' then some n else none, drawn := if y matches .sent _ then some drawn else p.drawn }
      pure (bodyOf y, some (some drawn))
  | none, none => pure ({}, none)
/-- The bytes of that message, with its tags and the seeds of its audited dithers. -/
def plain (j : Party G) (x : Formed G) : Deed D Bytes := do
  let a := x.1; let (y, o) ← message j x; let tags ← tagged j a.th (faceOf a.memory 0) y
  let seeds ← (each 64 fun c => match y.seeds c, o with
    | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
    | some _, some none => aid (.showSeed (a.sown j) c)
    | _, _ => pure 0 : Calls G _)
  pure (a.bytes j D y seeds tags)
/-- A sealed round. The last honest party on a hash opens the round. -/
def sealing (i : Party G) (x : Formed G) : Deed D (Word G) := do
  let a := x.1; let v := a.th; let s := taggers a.t a.depth; let again := (← get).Gave .view v i
  let (give, hashes) ← marking i .view v s (¬ a.live) x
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
def shownBy (j : Party G) (a : Proc G) : Deed D Bytes := do
  let b ← get
  let seeds ← (places a.t j).mapM fun c => (if (b.failed.lookup (a.rid, j)).isSome then aid (.showSeed (a.sown j) c) else pure 0 : Calls G _)
  pure (disclosure seeds (← (partners a.t j).mapM fun k => (b.runKey j k a.rid : Calls G _)))
/-- The run of party j in the game ends and shows its streams and dithers. -/
def ending (rid : Dig) (j : Party G) : Deed D Unit := do
  let some p := (← get).base.lookup (rid, j) | pure ()
  let Response.disclosed keys d ← (move (.abort p.no) : Calls G (Response G)) | pure ()
  let _ ← (each G.n fun k => if k ∈ G.corrupt then pure () else do
    aid (.setStreams rid j k (keys k).1); aid (.setStreams rid k j (keys k).2) : Calls G _)
  let _ ← ((p.drawn.filter fun _ => p.rounds).elim (pure 0) fun x => each 64 fun c => aid (.setDither x.1 x.2 c (d c)) : Calls G _)
  modify fun b => { b with failed := ((rid, j), keys) :: b.failed }
/-- End. Until all honest parties have sent their tags on failed, the disclosures of copies differ by sums of seeds. -/
def stopping (i : Party G) (a : Proc G) : Deed D (Word G) := do
  let s := a.t.parties; let again := (← get).Gave .failed a.rid i
  let (give, hashes) ← marking i .failed a.rid s true (a, 0, [])
  let b ← get
  if b.Whole .failed a.rid s then
    if ¬ again then
      for j in honest s do ending a.rid j
      for j in (honest s).erase i do opening .failed a.rid s j (← shownBy j ((b.formed.lookup (.failed, a.rid, j)).getD (a, 0, [])).1)
    let m ← shownBy i a
    pure (.sealed (give, hashes, under (← (← get).pad .failed a.rid s i) (List.replicate 48 0 ++ m)))
  else
    let a₀ := ((b.formed.lookup (.failed, a.rid, i)).getD (a, 0, [])).1
    let d ← (places a.t i).mapM fun c => (aid (.addSeeds (a.sown i) (a₀.sown i) c) : Calls G _)
    let c ← cell (.cover .failed a.rid i)
    pure (.sealed (give, hashes, under c (List.replicate 48 0 ++ disclosure d ((partners a.t i).map fun _ => 0))))
/-- The online phase with the first hash v begins in the game, at each honest signer, whose load first takes its last reply. -/
def beginning (a : Proc G) (v : Dig) (request : List ℕ × Bytes) : Deed D Unit :=
  for j in honest a.t.signers do
    let some p := (← get).base.lookup (a.rid, j) | pure ()
    let some c := p.load | pure ()
    if ¬ p.ready then
      let _ ← (move (.online (.next c (a.past.headD {}) ⟨fun _ => none, 0, ∅⟩)) : Calls G _); setBase a.rid j { p with ready := true }
    let n ← (do let n ← lateRuns; let _ ← move (.online (.sign c request.1 request.2)); pure n : Calls G _)
    modify fun b => { b with phases := ((v, j), n) :: b.phases }
/-- A message of online phase k after its first round. -/
def speaking (i : Party G) (a : Proc G) (k : ℕ) (x : Broadcast G × (Bool → Party G → Vals)) : Deed D (Word G) := do
  let some run := a.memory.phases (k + 1) | pure .nothing
  let (v, th) := a.phase k
  if ((← get).phases.lookup (v, i)).isNone then beginning a v (run.transcript.past.getD 1 {}).request
  let b ← get
  let y ← (b.said.lookup (th, i)).elim (bodyOf <$> (move (.online (.next ((b.phases.lookup (v, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
  pure (.clear y (← tagged i th (faceAt run) y))
/-- The true word for the word w of a shadow, which took the input x and went from a to a'. -/
def truly (i : Party G) (a a' : Proc G) : Input G V → Word G → Deed D (Word G)
  | .first .., .deal .. => do
    let w ← dealing i a'
    modify fun b => { b with said := ((a'.th, i), (b.dealt.lookup (a'.rid, i)).getD {}) :: b.said }
    pure w
  | .reply r handed .., .sealed _ => do
    sealing i (a', handed, (r, handed) :: ((← get).formed.lookup (.view, a.th, i)).elim [] (·.2.2))
  | .stop, .sealed _ => stopping i a
  | .sign k _, .clear .. => (.clear {} ·) <$> tagged i (a'.phase k).1 (faceOf a'.memory (k + 1)) {}
  | .online k x _, .clear .. => speaking i a' k ((a.memory.phases (k + 1)).elim ({}, 0) fun b => formed D (faceAt b) (only a.t.signers x))
  | _, w => pure w
/-- One step of standing machine i on an input that is read. -/
def giving (i : Party G) (x : Command (types G V) ⊕ Order G V) : Deed D (Said G) := do
  let b ← get; let d := b.desk i
  let d := { d with procs := fun p => (d.procs p).map (b.mended i) }
  let (y, d') ← ((d.step i D (b.kept.map fun z => (z.1, z.2, 0)) x).via (b.mock i) : Calls G _)
  let drew := match x, y.1 with | .inr (.start _ _ s _), .nonce _ => [(i, s)] | _, _ => []
  set { b with desk := update b.desk i d', vault.sources := drew ++ b.vault.sources }
  match x with
  | .inr (.give p z) => match d.procs p, d'.procs p with
    | some a, some a' => (·, y.2) <$> truly i a a' z y.1
    | _, _ => pure y
  | _ => pure y
/-- One step of standing machine i. The shadow reads the bytes, and its run gives the forms of the answer. -/
def stepping (i : Party G) : Command (types G V) ⊕ Order G V → Deed D (Said G)
  | .inr (.feed p y) => do
    let b ← get
    let x ← ((((b.desk i).procs p).elim (pure .pass) fun a => (b.mended i a).reads i D (b.kept.map fun z => (z.1, z.2, 0)) y).via (b.mock i) : Calls G _)
    let z ← giving i (.inr (.give p x))
    pure (printed i D (((← get).desk i).face p y) z.1, z.2)
  | x => giving i x
end

/-! ## A fall -/
def sidOf (t : Task G) (root : Party G → ℕ ⊕ ℕ) (rid : Dig) : SessionId G :=
  (t, fun j => if j ∈ t.parties ∪ t.receivers then some (root j) else none, rid)
/-- The streams and dithers that the fall of j shows are set, and its listed run keys toward standing parties are shown. The last runs of j in the
game are those that the books started. -/
def settling [Bad] (j : Party G) (y : Shown G) : Calls G Unit := do
  for (rid, t, root) in b.roots.filter (j ∈ ·.2.1.parties) do
    let some row := y.rows.lookup (sidOf t root rid) | pure ()
    for k in honest t.parties do
      aid (.setStreams rid j k (row k).1); aid (.setStreams rid k j (row k).2); let _ ← aid (.showKey rid (pairOf j k))
  for (r, own) in (b.roots.filter fun r => (r.2.2 j).isLeft).zip y.prep.reverse do
    let some p := b.base.lookup (r.1, j) | pure ()
    let _ ← (p.drawn.filter fun _ => p.rounds).elim (pure 0) fun x => each 64 fun c => aid (.setDither x.1 x.2 c (own.2 c))
/-- The list of kept shares, with the values v at the places of party j. -/
def refill (j : Party G) : List (Party G × KeyInfo) → List Vals → Shares G
  | [], _ => []
  | y :: l, v => if y.1 = j then (y.1, y.2, v.headD 0) :: refill j l v.tail else (y.1, y.2, 0) :: refill j l v
/-- The answers to inner steps that run again: the streams κ, no tags, and tests that pass. -/
def calmly (κ : Party G → PairStreams × PairStreams) : (x : Need G) → Calls G x.Ans
  | .ora z => move (.online (.ora z)) | .stream _ j out => pure (if out then (κ j).1 else (κ j).2) | .tag .. => pure 0 | .check .. => pure true
/-- The inner steps of party j on the replies H, with its shares l, streams κ and dithers d. -/
def rerun (D : Form G V) (j : Party G) (l : Shares G) (κ : Party G → PairStreams × PairStreams) (d : Sessions.Coins G) (t : Task G) :
    Hist G → Calls G (Out G × Memory G)
  | [] => (step (V := V) D.level j l 0 {} 0 (.inl (.other (.task t)))).via (calmly κ)
  | e :: H => if e.1.request.1 ≠ [] then pure ((.quiet, 0), {}) else do
      (step (V := V) D.level j l (if H = [] then d else 0) (← rerun D j l κ d t H).2 0 (.inr (.reply e.1 e.2 0))).via (calmly κ)
/-- The bytes that fallen party j, with the shares l, sealed in the record x. -/
def truth (j : Party G) (l : Shares G) (x : Formed G) : Label → Calls G Bytes
  | .failed => do
    let a := x.1; let seeds ← aid (.seedsOf j a.source a.first)
    pure (disclosure ((places a.t j).map seeds) (← (partners a.t j).mapM fun k => aid (.runKey a.rid (pairOf j k))))
  | .view => do
    let a := x.1; let seeds ← aid (.seedsOf j a.source a.first); let salt := (a.past.getLastD {}).sid
    let κ ← each G.n fun k => do let y ← aid (.runKey a.rid (pairOf j k)); pure (← aid (.ask (.streams y j k)), ← aid (.ask (.streams y k j)))
    let d : Sessions.Coins G ← if j ∈ a.t.rounders then (fun v _ => v) <$> each 64 fun c => ditherAt j <$> aid (.ask (.dither (seeds c) a.rid salt j c)) else pure 0
    let y ← rerun D j l κ d a.t (x.2.2.take 32); let m := bodyOf y.1.1
    let f := faceOf y.2 0
    pure (a.bytes j D m seeds (← if j ∈ f.echo then each G.n fun k => b.echo j k a.th (D.wire.said f j (m.entry k)) else pure 0))
/-- The parties among which the record x was sealed. -/
def among (x : Formed G) : Label → Finset (Party G) | .view => taggers x.1.t x.1.depth | .failed => x.1.t.parties
/-- Party j falls. The steps read the fallen parties before the fall (old) and after it (new). -/
def falling (j : Party G) : Deed D (Option (Store G)) := do
  let b ← get; let old := Bad.of b.vault.fallen.toFinset
  let some y ← (fell j : Calls G _) | pure none
  (@settling G V D b old j y : Calls G _); (aid (.fall j) : Calls G _)
  let k ← (b.vault.fell cell j : Calls G _); let new := Bad.of k.fallen.toFinset
  let out ← ((b.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).mapM fun z => (b.formed.find? (·.1.2 = (z.1, z.2.2))).elim (pure []) fun x =>
    (fun w => [(z.1, z.2.1, z.2.2, w)]) <$> b.mark x.1.1 z.2.1 z.2.2 z.1 : Calls G _)
  set { b with vault := k, left := out.flatten ++ b.left }
  let l := refill j b.kept ((y.stored.filter (·.1 ∈ b.log.pub.1)).map (·.2))
  let shut := b.formed.filter fun z => ¬ @Books.Whole G V D b old z.1.1 z.1.2.1 (among z.2 z.1.1)
  for z in shut.filter (·.1.2.2 = j) do opening z.1.1 z.1.2.1 (among z.2 z.1.1) j (← (truth b j l z.2 z.1.1 : Calls G _))
  let ripe := shut.filter fun z => z.1.2.2 ∉ k.fallen ∧ @Books.Whole G V D b new z.1.1 z.1.2.1 (among z.2 z.1.1)
  for z in ripe.filter (·.1.1 matches .failed) do @ending G V D new z.1.2.1 z.1.2.2
  for z in ripe do opening z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 (← match z.1.1 with
    | .view => plain z.1.2.2 z.2 | .failed => @shownBy G V D new z.1.2.2 z.2.1)
  pure (some (l, k.ring j))

/-! ## The layers -/
/-- The answer to a move. A fall shows the store alone. -/
def front : (x : Threshold.Move (layered D)) → Books D → Calls G (x.Reply × Books D)
  | .oracle (.inl z), b => (·, b) <$> move (.online (.ora z))
  | .oracle (.inr x), b => (·, b) <$> b.ask x
  | .step i run x, b => letI := Bad.of b.vault.fallen.toFinset
    if ¬ b.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ b.log.Started i run t) then
      (fun y => (some (y.1, []), { y.2 with log := b.log.add (.step i run x y.1 []) })) <$> (stepping i x).run b
    else pure (none, b)
  | .corrupt j, b => if b.log.Corrupt j then pure (none, b) else
      (fun y => (y.1.map (·, {}), { y.2 with log := b.log.add (.corrupt j) })) <$> (falling j).run b
  | .ideal _ x, _ => x.elim
abbrev Start (D : Form G V) := (types G V).Pub × (Party G → Option (layered D).State)
/-- An act of the set-up, with a note of each fall. -/
def noting : (x : Act G) → List (Party G) → Calls G (x.Reply × List (Party G))
  | .move x, l => (·, l) <$> move x
  | .fall j, l => (fun y => (y, if y.isSome then l ++ [j] else l)) <$> fell j
/-- The set-up runs in the game. The reduction draws all pair keys and hedges. -/
def first (D : Form G V) : Calls G (Start D × Books D) := do
  let ((v, keep), F) ← D.driver.serve noting []
  let kept := (← move (.online .look)).2.2.filter (keep ·.2)
  let k : Vault G := { keys := ← sample (unif (Keys G)), fallen := F }
  let _ ← F.mapM fun j => aid (.fall j)
  let pub := (kept.map (·.2), v)
  pure ((pub, fun i => if i ∈ F then some ((kept.map fun y => (y.1, y.2, 0), k.ring i), {}) else none),
    { log := ⟨pub, F.map .corrupt⟩, kept := kept, vault := k })
/-- It names a share of the key of the forgery that a standing party keeps. -/
def last (f : Forgery (types G V)) (b : Books D) : Calls G Win := do
  let l := (← move (.online .look)).2.2
  pure (Win.forged (l.findIdx fun x => decide (x.2 ∈ b.log.pub.1 ∧ f.origin.com.label = x.2.keyNo ∧ x.1 ∉ b.vault.fallen)) f.msg f.sig)
/-- Moves and falls go to the game, and the shelf answers the rest. -/
def route : (x : Call G) → Shelf G → Prog (Act G ⊕ Cell G) (Two Act.Reply Cell.Ans) (x.Ans × Shelf G)
  | .inl x, u => .ask (.inl x.1) fun y => .ret (y, u)
  | .inr x, u => (x.serve u).via fun c => .ask (.inr c) .ret
/-- The reduction for an adversary to which a fall shows the store alone. -/
def bare (D : Form G V) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) (Forgery (types G V)) Unit (Act.Reply (G := G)) Win where
  σ := Books D × Shelf G
  Z := Cell G
  V := Cell.Ans
  ν := Cell.law
  first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
  last f s := Prod.fst <$> (last f s.1).serve route s.2
abbrev Played (D : Form G V) := Prog (Threshold.Move (layered D) ⊕ Empty) (Two Threshold.Move.Reply Nothing)
/-- The processes of machine i with the store s, after the inputs l, newest first. -/
def redo (D : Form G V) (i : Party G) (s : Store G) : List (Command (types G V) ⊕ Order G V) → Played D (Desk G V)
  | [] => pure {}
  | x :: l => do Prod.snd <$> (((← redo D i s l).step i D s.1 x).via (Want.real i s.2.1 s.2.2)).via fun z => .ask (.inl (.oracle z)) .ret
/-- The outer layer notes the steps, and forms the processes of a machine that falls from its store. -/
def replayer (D : Form G V) (α : Type) :
    Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α (Start D) (Threshold.Move.Reply (S := layered D)) α where
  σ := List (Party G × (Command (types G V) ⊕ Order G V))
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, [])
  host
    | .step i run x, s => .ask (.inl (.step i run x)) fun y => .ret (y, if y.isSome then (i, x) :: s else s)
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => y.elim (.ret (none, s)) fun y =>
        (fun d => (some (y.1, d), s.filter (·.1 ≠ i))) <$> redo D i y.1 ((s.filter (·.1 = i)).map (·.2))
    | x, s => .ask (.inl x) fun y => .ret (y, s)
  last a _ := pure a
/-- The reduction. -/
def unlayer (D : Form G V) := (replayer D _).comp (bare D)
end MoulinMajority.Adaptive.Sealed.OnBytes
