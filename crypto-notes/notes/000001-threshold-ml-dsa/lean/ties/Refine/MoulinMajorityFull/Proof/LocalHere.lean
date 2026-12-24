import Refine.MoulinMajorityFull.Proof.LocalBase
/-! # What a run holds as bytes, and its messages

Here is what one run of an honest party holds. Its field l is the game's Link. The fields of the link that name a
secret by its place in the game's safe (keys, runs, seeds and the numbers in sent) are not read, and the bytes of
these secrets stand beside the link. A pair key comes from the PRF under the two ML-KEM secrets of a pair, a run key
from the PRF under a pair key, streams from G under a run key or from the PRF under a pair key, and dithers from G
under a seed.

The definitions follow those of MoulinMajority.Model.Bytes.Wire and Game. For a party's run they differ in three ways. A
listed nonce of an honest run stands as its bytes, where the game names the run. No list of links, committees or
stored shares is read. Keys are formed after the test of tags, in the code's order (Proof.LocalFlow). With bare set,
the same definitions give the coordinator's replay of a party. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup}

/-- The hash under the label w on the encoded parts, as bytes. -/
def hashAt (w : String) (parts : List Bytes) : Prg Bytes := List.ofFn <$> query (.fn (.hash (encode (label w :: parts))))
/-- G under the label w, on the encoded parts. -/
def gAt (w : String) (parts : List Bytes) : Prg MoulinMajority.Stream := query (.fn (.g (label w) (encode parts)))
/-- The PRF under a key and the label w, on the encoded parts. -/
def prfAt (key : Bytes) (w : String) (parts : List Bytes) : Prg MoulinMajority.Stream := query (.fn (.prf key (label w) (encode parts)))
/-- All draws of a stream, mod q if h is set and else mod P. -/
def drawnOf (h : Bool) (u : MoulinMajority.Stream) : MoulinMajority.Drawn := fun i => u.draw (modulus h) i

/-- What one run of a party holds. -/
structure Here (G : Setup) where
  /-- The game's link of the run, with its task, nonce, run identifier (sid), transcript hash and counts. -/
  (l : Link G)
  /-- keys holds the pair key with each party, and runs the run key with each party that shares one, as bytes. -/
  (keys runs : Party G → Bytes := fun _ => [])
  /-- The dither seeds of a rounding party, one for each candidate. -/
  (seeds : List Bytes := [])
  /-- The ciphertext sent to each party, with its secret. -/
  (sent : Party G → Bytes × Coins := fun _ => ([], 0))
  /-- The streams shared with each other party, in both orders, which the first reply fixes. -/
  (streams : Party G → Option (PairStreams × PairStreams) := fun _ => none)
  /-- What private parts gave before the commit point: the entries of the deals, or the sums and shares of a packed batch. -/
  (received : Bool → Party G → Vals := 0)
  /-- The dithers of a rounding party, by candidate. -/
  (dither : ℕ → Pair := 0)
  /-- The parties whose tags count in the reply to the last message sent. -/
  (echo : Finset (Party G) := ∅)
  /-- lists says that the party has an entry of its own in the round of the last message, and spread that this round is
  the first of a batched opening. -/
  (lists spread : Bool := false)
  /-- The broadcast parts of the replies so far, newest first. -/
  (past : List (Broadcast G) := [])
  /-- The wide masks of a key generation. -/
  (wide : Vals := 0)
  /-- The report of the share that the run has stored. -/
  (report : Bytes := [])
  /-- Marks the coordinator's replay of a party (Link::replaying), which forms and tests no tag, takes no private piece of
  an echo, forms no key and fails at End. It is false in a party's run. -/
  (bare : Bool := false)
namespace Here
variable (H : Here G)
/-- The game's state of the party, from its streams, private parts and dithers. -/
def own : PartyState G := ⟨fun j => (H.streams j).getD 0, H.received, H.dither⟩
/-- All streams from i to j, under the keys shared with the other party o. The pads after the commit point come from the
pair key. The other streams come from the run key, and are 0 where the two parties share none or the use has no stream
mod q. -/
def arc (o i j : Party G) : Prg PairStreams := do
  let l := H.l
  let one (u : Use) (h : Bool) : Prg MoulinMajority.Drawn :=
    if u = .online then drawnOf h <$> prfAt (H.keys o) "pad" ([l.sid, l.task.part i, l.task.part j] ++ [le 8 (modulus h)])
    else if o ∈ l.task.partners l.party then match (l.streamId i j u h).input with
      | some y => drawnOf h <$> gAt y.1 (H.runs o :: y.2)
      | none => pure 0
    else pure 0
  let v ← uses.mapM fun u => (fun x y n => ((x n : Moulin.Fp), (y n : Fq))) <$> one u false <*> one u true
  pure fun u => v.getD (uses.idxOf u) 0
/-- The party's entry in a field, less tags. -/
def entry (b : Message G) : MoulinMajority.Field G → Prg Bytes
  | .nonces => pure H.l.nonce
  | f@(.ciphertexts ..) => pure ((f.targets H.l.task H.l.party).flatMap fun j => (H.sent j).1)
  | f@(.deal d) => pure ((f.targets H.l.task H.l.party).flatMap fun j => MoulinMajority.pack (dealForm H.l.task d) (b.deal d j))
  | .packed n => pure ((packing H.l.task H.l.party n b).flatMap fun x => MoulinMajority.pack [x.1] x.2)
  | .sum _ f => pure (MoulinMajority.pack f b.sum) | .toCoordinator _ f => pure (MoulinMajority.pack f b.toCoordinator) | .batched _ x => pure (MoulinMajority.pack [x] b.toCoordinator)
  | .octets _ => match H.l.n with
    | 0 => List.flatten <$> H.seeds.zipIdx.mapM fun (x, c) =>
        (·.read 0 192) <$> gAt "seed" (x :: [H.l.nonce, le 2 (H.l.task.number H.l.party), le 2 c])
    | 1 => List.flatten <$> (H.l.task.partners H.l.party).mapM fun j =>
        (·.read 0 192) <$> gAt "key" (H.runs j :: H.l.sid :: (H.l.ends j).map (le 2 ∘ H.l.task.number))
    | _ => pure ((H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c [])
  | f => pure (MoulinMajority.pack (f.entry H.l.task H.l.party) (b.entry H.l.party))
/-- The tag of 32 bytes from i to j on x under the label w, formed with the pair key shared with the other party o. -/
def tag (o : Party G) (w : String) (i j : Party G) (x : Bytes) : Prg Bytes :=
  (·.read 0 32) <$> prfAt (H.keys o) "echo" (H.l.tagged w i j x)
/-- The body b as bytes: the entry of each field that the party sends in the current round, with its tags unless the run
is a replay. -/
def message (b : Message G) : Prg Bytes := List.flatten <$> (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).mapM fun f => do
  let x ← H.entry b f
  let tags (w : String) (y : Party G → Bytes) : Prg Bytes :=
    (x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)
  match f with
  | .echo w .. => if H.bare then pure x else tags w fun _ => x
  | .batched w _ => if H.bare then pure x else tags w fun j => MoulinMajority.pack (f.piece H.l.task).1 (b.entry j)
  | _ => pure x
/-- Parses a reply into pieces as the game's Link.cut does, and fails unless the bytes fit the forms. A replay (bare)
expects no private piece of an echo. -/
def _root_.Refine.MoulinMajorityFull.cutAt (bare : Bool) (l : Link G) (common private' : Bytes) : Option (Cut G) := do
  let fs := if bare then l.fields.filter (fun f => !(f matches .echo ..)) else l.fields
  let cs := l.fields.flatMap fun f => ((f.senders l.task).map some ++ [none]).zip (f.common l.task) |>.map (f, ·)
  let ps := fs.flatMap fun f => (f.sources l.task l.party).map (f, ·)
  pure ⟨(cs.map fun x => (x.1, x.2.1)).zip (← cutBy (cs.map (·.2.2)) common), ps.zip (← cutBy (ps.map fun x => x.1.pieceAt l.task x.2) private')⟩
theorem _root_.Refine.MoulinMajorityFull.cutAt_false (l : Link G) (common private' : Bytes) : cutAt false l common private' = l.cut common private' := rfl
/-- The party sends some field of the current round. -/
def Sends : Prop := ∃ f ∈ H.l.fields, H.l.party ∈ f.senders H.l.task
/-- The senders whose tags fail. -/
def spoiled (x : Cut G) : Prg (Finset (Party G)) := (fun b => (b.map (·.1.2)).toFinset) <$> x.ps.filterM fun ((f, j), y) =>
  let test (w : String) (e τ : Bytes) : Prg Bool := (fun u => !decide (τ = u)) <$> H.tag j w j H.l.party e
  match f with
  | .echo w .. => test w (x.bytes j) y
  | .batched w _ => test w (y.take (y.length - 32)) (y.drop (y.length - 32))
  | _ => pure false
/-- The pair keys from the ciphertexts sent and received, and then the run keys, once the run identifier stands. It fails
at a ciphertext that fails the test of K. A pair key stays as it is where the reply hands on no ciphertext, as in a
batch. -/
def keyed (K : Kem) (x : Cut G) : Prg (Here G) := do
  let l := H.l; let t := l.task; let i := l.party
  let y ← if t.receivers = ∅ then pure (l.parts.getD 3 []) else hashAt "task" l.parts
  let got ← x.ps.mapM fun ((_, j), ct) => do
    need (K.ct ct)
    let c := if t.number i < t.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
    let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([t.part i, t.part j, y] ++ c)
    let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([t.part j, t.part i, y] ++ c)
    pure (j, xor64 u v)
  let keys (j : Party G) := (got.lookup j).getD (H.keys j)
  let runs ← (t.partners i).mapM fun j => (j, ·.read 0 64) <$> prfAt (keys j) "run" (l.sid :: (l.ends j).map t.part)
  pure { H with keys := keys, runs := fun j => (runs.lookup j).getD [] }
end Here
end Refine.MoulinMajorityFull
