import Refine.MoulinHelped.Statement.Step
import MoulinHelped.Model.Bytes.Game
open Moulin MoulinMajority MoulinHelped
/-! # What a party holds in a session, and its messages on bytes

The definitions follow the game on bytes, for one party. The game names each secret by a number, and here its
bytes stand beside the link. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup}

/-! ## Calls of the oracles -/
def hashAt (w : String) (parts : List Bytes) : Prg Bytes := List.ofFn <$> query (.fn (.hash (encode (label w :: parts))))
def gAt (w : String) (parts : List Bytes) : Prg MoulinHelped.Stream := query (.fn (.g (label w) (encode parts)))
def prfAt (key : Bytes) (w : String) (parts : List Bytes) : Prg MoulinHelped.Stream := query (.fn (.prf key (label w) (encode parts)))
/-- The draws of a stream below the modulus of a field. -/
def drawnOf (h : Bool) (u : MoulinHelped.Stream) : MoulinHelped.Drawn := fun i => u.draw (modulus h) i

/-! ## What a run holds -/
/-- l is the game's link, but for what the pads of a deposit and of a four-round phase read. batchRun forms the first in place, and the second is what the last three fields
hold. keys, runs and seeds hold pair keys, session keys and dither seeds, and sent each ciphertext with
its secret. named holds the streams that the first reply fixes, handed the entries of the deals, and dith the dithers. echo,
lists and spread describe the last message, past holds the common parts of the replies, newest first, wide the wide masks
of key generation, full the last message of a four-round phase with the values that the signer holds back, and passed whether
its test on that message passed. In such a phase context is what the last pad read, asked names the attempts, and masked is the
key less its mask. -/
structure Here (G : Setup) where
  (l : Link G) (keys runs : Party G → Bytes := fun _ => []) (seeds : List Bytes := []) (sent : Party G → Bytes × Coins := fun _ => ([], 0))
  (named : Party G → Option (PairStreams × PairStreams) := fun _ => none) (handed : Bool → Party G → Vals := 0) (dith : ℕ → Pair := 0)
  (echo : Finset (Party G) := ∅) (lists spread : Bool := false) (past : List (Broadcast G) := []) (wide : Vals := 0)
  (full : Vals := 0) (passed : Bool := true) (context asked : Bytes := []) (masked : ℕ → Fp := 0)
namespace Here
variable (H : Here G)
/-- The game's state of the party in this run. -/
def own : PartyState G := ⟨fun j => (H.named j).getD 0, H.handed, H.dith⟩
/-- All streams that name i and then j, for the other party o. -/
def arc (o i j : Party G) : Prg PairStreams := do
  let l := H.l
  let one (u : Use) (h : Bool) : Prg MoulinHelped.Drawn :=
    if u = .online then drawnOf h <$> prfAt (H.keys o) "pad" ([l.sid, l.task.part i, l.task.part j] ++ [le 8 (modulus h)])
    else if o ∈ l.task.partners l.party then match (l.streamId i j u h).input with
      | some y => drawnOf h <$> gAt y.1 (H.runs o :: y.2)
      | none => pure 0
    else pure 0
  let v ← uses.mapM fun u => (fun x y n => ((x n : Fp), (y n : Fq))) <$> one u false <*> one u true
  pure fun u => v.getD (uses.idxOf u) 0
/-- The party's entry in a field, less tags. -/
def entry (b : Message G) : MoulinHelped.Field G → Prg Bytes
  | .nonces => pure H.l.nonce
  | f@(.ciphertexts ..) => pure ((f.targets H.l.task H.l.party).flatMap fun j => (H.sent j).1)
  | f@(.deal d) => pure ((f.targets H.l.task H.l.party).flatMap fun j => MoulinHelped.pack (dealForm H.l.task d) (b.deal d j))
  | .packed n => pure ((packing H.l.task H.l.party n b).flatMap fun x => MoulinHelped.pack [x.1] x.2)
  | .sum _ f => pure (if H.l.task.receivers = ∅ then MoulinHelped.pack f b.sum else if H.l.party ∈ H.l.task.parties then MoulinHelped.pack (f.take 2) b.sum
      else MoulinHelped.pack (f.drop 2) (skip (5912, 2608) b.sum))
  | .toCoordinator _ f => pure (MoulinHelped.pack f b.toCoordinator) | .batched _ x => pure (MoulinHelped.pack [x] b.toCoordinator)
  | .octets _ => match H.l.n with
    | 0 => List.flatten <$> H.seeds.zipIdx.mapM fun (x, c) =>
        (·.read 0 192) <$> gAt "seed" (x :: [H.l.nonce, le 2 (H.l.task.number H.l.party), le 2 c])
    | 1 => List.flatten <$> (H.l.task.partners H.l.party).mapM fun j =>
        (·.read 0 192) <$> gAt "key" (H.runs j :: H.l.sid :: (H.l.ends j).map (le 2 ∘ H.l.task.number))
    | _ => pure ((H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c [])
  | f => pure (MoulinHelped.pack (f.entry H.l.task H.l.party) (b.entry H.l.party))
/-- The pad among the parties S on the context y: for each other party j of S, the streams under the pair key with j on y and
the two parties, with the sign of their order. -/
def padsOn (S : Finset (Party G)) (y : Bytes) : Prg Vals := let l := H.l
  List.sum <$> (((S.erase l.party).sort (· ≤ ·)).filter fun _ => l.party ∈ S).mapM fun j => do
    let one (h : Bool) : Prg MoulinHelped.Drawn :=
      drawnOf h <$> prfAt (H.keys j) "pad" (y :: (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part ++ [le 8 (modulus h)])
    (fun (x y : MoulinHelped.Drawn) n => (if l.party < j then 1 else -1 : Twin) * (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq))) <$> one false <*> one true
/-- The pad of a round of a four-round phase. -/
abbrev pads : Prg Vals := H.padsOn H.l.task.signers H.context
/-- The tag from party i to party j on x, under the pair key that the run holds with the other party o. -/
def tag (o : Party G) (w : String) (i j : Party G) (x : Bytes) : Prg Bytes :=
  (·.read 0 32) <$> prfAt (H.keys o) "echo" (H.l.tagged w i j x)
/-- The message that the party forms. -/
def message (b : Message G) : Prg Bytes := List.flatten <$> (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).mapM fun f => do
  let x ← H.entry b f
  let tags (w : String) (y : Party G → Bytes) : Prg Bytes :=
    (x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)
  match f with
  | .echo w .. => tags w fun _ => x
  | .batched w _ => tags w fun j => MoulinHelped.pack (f.piece H.l.task).1 (b.entry j)
  | _ => pure x
/-- Whether the party sends in the round that its link stands at. -/
def Sends : Prop := ∃ f ∈ H.l.fields, H.l.party ∈ f.senders H.l.task
/-- The senders whose tags fail. -/
def spoiled (x : Cut G) : Prg (Finset (Party G)) := (fun b => (b.map (·.1.2)).toFinset) <$> x.ps.filterM fun ((f, j), y) =>
  let test (w : String) (e τ : Bytes) : Prg Bool := (fun u => !decide (τ = u)) <$> H.tag j w j H.l.party e
  match f with
  | .echo w .. => test w (x.bytes j) y
  | .batched w _ => test w (y.take (y.length - 32)) (y.drop (y.length - 32))
  | _ => pure false
/-- The pair keys and the session keys, once the session identifier stands, with the ciphertexts that the reply hands on. It
fails where a ciphertext fails K's test. -/
def keyed (K : Kem) (x : Cut G) : Prg (Here G) := do
  let l := H.l; let t := l.task; let i := l.party
  let y ← if t.receivers = ∅ then pure (l.parts.getD 3 []) else hashAt "task" l.parts
  let got ← x.ps.mapM fun ((_, j), ct) => do
    need (K.ct ct) .malformed
    let c := if t.number i < t.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
    let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([t.part i, t.part j, y] ++ c)
    let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([t.part j, t.part i, y] ++ c)
    pure (j, xor64 u v)
  let keys (j : Party G) := (got.lookup j).getD (H.keys j)
  let runs ← (t.partners i).mapM fun j => (j, ·.read 0 64) <$> prfAt (keys j) "run" (l.sid :: (l.ends j).map t.part)
  pure { H with keys := keys, runs := fun j => (runs.lookup j).getD [] }
end Here
end Refine.Helped
