import MoulinMajority.Adaptive.OnBytes.Model.Fields
/-! # The wire with falls: honest parties on bytes

This is the wire and the vault of `Model/Bytes/Wire`, for a game in which all machines start honest and fall while it runs. The wire holds what
a party holds in the open. It names each secret by its place in the safe. The vault hands the steps below their streams, dithers and wide masks. With
ideal unset the vault is the protocol. With ideal set it is part of the reduction to the game over ideal channels.

A host is a machine with one ML-KEM key. It may have places in many committees, and a fall takes all of them at once. The fall ends their runs and
shows the seed of the host's ML-KEM key, the 64 bytes of each call of its randomness source, its pair keys, run keys and seeds, its points after each
commit point and its stored shares. All else that it held is a value of the public functions on these bytes and on the messages.

Changes against the static wire, beside the fall. The corrupt set is the set of places that have fallen so far. The source names its host. The key
of the wide masks is a seed like the others. One refusal is new: in a resharing, a party ends its run at the first reply unless each ciphertext from a
peer that still stands is the one that this peer sent in the run that the reply lists. A real party would send its deal first and fail at the echo,
or pass it once the peer has fallen. So this restricts the network. The cause is that the game over ideal channels does not play unequal keys of two
standing parties in a resharing.

The other limits of the static wire hold here too: the form without the sealed layer, tasks of one version, a failed step that looks like an empty
message, and its refusals, where a host counts as honest until it falls. -/
open Moulin
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The moves of the steps. A reply also gives dithers and wide masks, which the game over ideal channels draws itself. -/
inductive StepCall (G : Setup)
  | move (x : Move G) | reply (c : ℕ) (r : Broadcast G) (p : Private G) (dith : ℕ → Pair) (wide : Vals) | next (c : ℕ) (r : Broadcast G) (p : Private G)
  | fall (j : Party G)
/-- What the steps hold of a party that falls: the streams of its sessions where the steps drew them, its dithers and wide masks by the numbers of its
runs before and after the commit point, its points and its stored shares. -/
structure Held (G : Setup) where
  (rows : List (SessionId G × (Party G → PairStreams × PairStreams)) := []) (dither : ℕ → ℕ → Pair := 0) (wide : ℕ → Vals := 0)
  (online : List (ℕ × OutputShares) := []) (stored : List (KeyInfo × Vals) := [])
/-- The reply to a move, what the party says, or what it held. -/
abbrev StepCall.Reply : StepCall G → Type | move x => x.Reply | fall _ => Held G | _ => Response G
/-- The KEM, the host of each party (named by a party), the ordered pairs of a sending host and a host whose key it may use, and the cap on
ciphertexts for one such pair. The game refuses Encaps between hosts that stand outside these pairs and at the cap, a count that no party keeps. -/
structure Kit (G : Setup) where (K : Kem) (host : Party G → Party G) (pairs : Finset (Party G × Party G)) (r : ℕ)
/-- The places of host h. -/
def Kit.places (k : Kit G) (h : Party G) : Finset (Party G) := {j | k.host j = h}
/-- A stream under a run key: its use, its modulus (q if set) and the numbers of the two parties. -/
abbrev StreamId := Use × Bool × Fin (2 ^ 16) × Fin (2 ^ 16)
/-- The label of G and the parts after the key. -/
def StreamId.input : StreamId → Option (String × List Bytes)
  | (u, h, i, j) => let two := [le 2 i, le 2 j]
    let dealt (s : String) (b : Bool) := some (s, two ++ [text (if b then "kept" else "plain"), le 8 (modulus h)])
    match u, h with
    | .point b, _ => dealt "point" b | .deal b, _ => dealt "deal" b | .opening n, false => some ("show pad", two ++ [le 2 n])
    | .rounding, h => some (if h then "field pad" else "round pad", two ++ [le 2 0]) | _, _ => none
/-- What a disclosure tells the safe of the reduction: the draws of a stream, the dither of a seed, or the wide masks of a seed. -/
inductive Disclosure | draws (x : StreamId) (v : Drawn) | dither (y : List Bytes) (r : Row) (d : Pair) | wide (v : Vals)
/-- What a fall tells the safe of the reduction on a pad: the place of the pair key, the input, the modulus and the draws. -/
abbrev Pad := ℕ × List Bytes × Bool × Drawn
/-- The secrets of a host: the seed of its ML-KEM key, the bytes of each call of its source with the hedge and the counter, its pair keys, and its run
keys and seeds. -/
structure Leak where (seed : Dig) (coins : List (Bytes × Bytes × ℕ)) (pairs names : List Bytes)
/-- The calls of the safe. A number k is the place of a secret in the list of its kind: KEM keys, pair keys, or names (run
keys and seeds). enc, pair, run and seed add a secret and give its place. commitHash commits to a run key or a seed.
refused tells which words a draw rejects. source names the host that draws, and fall shows the secrets of a host. -/
inductive SecretCall (G : Setup)
  | ask (f : Fun) | hash (y : Bytes) | hedge (y : Bytes) (n : ℕ) | source (h : Party G) | nonce | seed | enc (h : Party G ⊕ Bytes)
  | pair (h : Party G) (ct : Bytes) (k : ℕ) (x y : List Bytes) | outside (h : Party G) (ct : Bytes) (y : List Bytes)
  | run (k : ℕ) (y : List Bytes) | tag (k : ℕ) (y : List Bytes) | check (k : ℕ) (y : List Bytes) (τ : Bytes)
  | commitHash (k : ℕ) (key : Bool) (y : List Bytes) | onlinePad (k : ℕ) (y : List Bytes) (h : Bool) | draws (k : ℕ) (x : StreamId)
  | dither (k : ℕ) (y : List Bytes) (r : Row) | wide (k : ℕ) | disclose (k : ℕ) (set : List Disclosure) | refused (k : ℕ) (x : StreamId ⊕ List Bytes × Bool)
  | fall (h : Party G) (set : List (ℕ × Disclosure)) (pads : List Pad)
/-- The safe's replies: bytes, places of secrets, verdicts on tags, draws, dithers, wide masks or the secrets of a host. -/
abbrev SecretCall.Reply : SecretCall G → Type
  | ask f => f.Ans | hash _ | nonce | outside .. | tag .. | commitHash .. | disclose .. | refused .. => Bytes | hedge .. | source _ => Unit
  | seed | pair .. | run .. => ℕ | enc _ => Option (Bytes × ℕ) | check .. => Bool | onlinePad .. | draws .. => Drawn
  | dither .. => Pair | wide _ => Vals | fall .. => Leak
/-- The calls that the vault alone makes. -/
def SecretCall.kept : SecretCall G → Bool | onlinePad .. | draws .. | dither .. | wide _ | disclose .. | fall .. => true | _ => false
/-- The replies of the steps and of the safe. -/
abbrev Beneath (G : Setup) := Two (StepCall.Reply (G := G)) (SecretCall.Reply (G := G))

/-- A run or session on the wire, with its number below, its keys, hashes and counters. apart lists the peers that had fallen at the first reply, or
whose ciphertext was changed. rid is the session identifier of the steps, and wide holds the place of the seed of the wide masks. -/
structure Link (G : Setup) where
  (party : Party G) (task : Task G) (parts : List Bytes) (runBelow : ℕ ⊕ ℕ) (first : ℕ) (keys : Party G → ℕ)
  (nonce sid digest ditherSalt : Bytes := []) (seeds : List ℕ := []) (sent : Party G → Bytes × ℕ := fun _ => ([], 0)) (runs : Party G → ℕ := 0)
  (apart : List (Party G) := []) (n start attempts live taken : ℕ := 0) (last : Message G := {}) (audited : Finset ℕ := ∅) (isOpen : Bool := true)
  (picks : Bytes := []) (rid : Option (SessionId G) := none) (wide : Option ℕ := none)
/-- The calls of the vault. -/
inductive Vault (G : Setup)
  | ora (z : Ora) | count | look | start (j : Party G) (t : Task G) | sign (c : ℕ) (ts : List ℕ) (msg : Bytes)
  | step (l : Link G) (r : Broadcast G) (p : Private G) | abort (l : Link G) | audit (l : Link G) (b : Message G)
  | sec (x : SecretCall G) (free : x.kept = false := by rfl)
  | fall (h : Party G) (places : List (Party G)) (before : Finset (Party G)) (links : List (Link G))
/-- What a fall shows: the secrets of the host, and for each of its places the points after each commit point and the stored shares. -/
abbrev Exposed (G : Setup) := Leak × List (Party G × List (ℕ × OutputShares) × List (KeyInfo × Vals))
/-- The vault's replies. -/
abbrev Vault.Reply : Vault G → Type
  | ora z => z.Ans | count => ℕ | look => List Step × List (Party G × KeyInfo) | start .. | sign .. | step .. => Response G
  | abort _ => Option Bytes | audit .. => Bytes | sec x _ => x.Reply | fall .. => Exposed G
/-- The code of the vault, which calls the steps and the safe. -/
abbrev Low (G : Setup) := Prog (StepCall G ⊕ SecretCall G) (Beneath G)
/-- A move of the steps. -/
def bare (x : StepCall G) : Low G x.Reply := .ask (.inl x) .ret
/-- A call of the safe. -/
def safely (x : SecretCall G) : Low G x.Reply := .ask (.inr x) .ret
/-- All uses of streams, as a list. -/
def uses : List Use := Finset.univ.toList
variable (k : Kit G) (ideal : Bool) (l : Link G)
/-- The stream of the parties i and j for the use u. -/
def Link.streamId (i j : Party G) (u : Use) (h : Bool) : StreamId := (u, h, .ofNat _ (l.task.number i), .ofNat _ (l.task.number j))
/-- All streams from i to j, under the key shared with the other party o. -/
def Link.streamsFor (o i j : Party G) : Low G PairStreams := do
  let one (u : Use) (h : Bool) : Low G Drawn := if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
    else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0
  let v ← uses.mapM fun u => (fun x y n => ((x n : Fp), (y n : Fq))) <$> one u false <*> one u true
  pure fun u => v.getD (uses.idxOf u) 0
/-- The names of these streams, each with the place of its key. -/
def Link.streamIds (o : Party G) : List (ℕ × (StreamId ⊕ List Bytes × Bool)) :=
  [(l.party, o), (o, l.party)].flatMap fun (i, j) => [false, true].flatMap fun h => (l.keys o, .inr ([l.sid, l.task.part i, l.task.part j], h)) ::
    if o ∈ l.task.partners l.party then (.point false :: .point true :: .deal false :: .deal true :: .rounding :: (List.finRange 32).map .opening : List Use).map
      fun u => (l.runs o, .inl (l.streamId i j u h)) else []
/-- The input of G for the dither number c of this party. -/
def Link.dither (c : ℕ) : List Bytes := [l.sid, l.ditherSalt, le 2 (l.task.number l.party), le 2 c]
/-- Discloses the seeds c, whose dithers are d. -/
def Link.discloseSeeds (c : List ℕ) (d : ℕ → Pair) : Low G Bytes := List.flatten <$> c.mapM fun c =>
  safely (.disclose (l.seeds.getD c 0) (if ideal ∧ l.ditherSalt ≠ [] then [.dither (l.dither c) l.task.roundingRow (d c)] else []))
/-- The draws of the streams a from i to j under a run key. -/
def Link.told (i j : Party G) (a : PairStreams) : List Disclosure := uses.flatMap fun u =>
  [.draws (l.streamId i j u false) fun n => (a u n).1.val, .draws (l.streamId i j u true) fun n => (a u n).2.val]
/-- Discloses the run keys. -/
def Link.discloseKeys (keys : Party G → PairStreams × PairStreams) : Low G Bytes :=
  List.flatten <$> (l.task.partners l.party).mapM fun j =>
    safely (.disclose (l.runs j) (if ideal then l.told l.party j (keys j).1 ++ l.told j l.party (keys j).2 else []))
/-- The other parties of the run. -/
def Link.others : List (Party G) := (l.task.partyList ++ l.task.receiverList).erase l.party
/-- The peers whose streams with this link the game over ideal channels drew, and shows as the places P fall, each with these streams. F holds the
places that fell before. -/
def Link.rows (I : SessionId G) (F : Finset (Party G)) (P : List (Party G × Held G)) : List (Party G × PairStreams × PairStreams) :=
  let row (i j : Party G) := (P.lookup i).map fun y => (y.rows.lookup I).getD 0 j
  (l.others.filter fun o => o ∉ l.apart ∧ o ∉ F ∧ l.party ∉ F).filterMap fun o => ((row l.party o).or ((row o l.party).map .swap)).map (o, ·)
/-- What the fall of the places P fixes under the run keys and seeds of this link, and under its pair keys. -/
def Link.fixes (F : Finset (Party G)) (P : List (Party G × Held G)) : List (ℕ × Disclosure) × List Pad := l.rid.elim ([], []) fun I =>
  let at' := l.runBelow; let l := { l with task := I.1 }; let i := l.party; let rows := l.rows I F P
  let pad (o a b : Party G) (x : PairStreams) : List Pad := let y := [l.sid, l.task.part a, l.task.part b]
    [(l.keys o, y, false, fun n => (x .online n).1.val), (l.keys o, y, true, fun n => (x .online n).2.val)]
  ((rows.filter (·.1 ∈ l.task.partners i)).flatMap (fun (o, x, y) => (l.told i o x ++ l.told o i y).map (l.runs o, ·)) ++ (P.lookup i).elim [] fun y =>
      (if l.ditherSalt = [] then [] else l.seeds.zipIdx.map fun (x, c) => (x, .dither (l.dither c) l.task.roundingRow (y.dither l.first c))) ++
      (l.wide.bind fun x => at'.getRight?.map fun e => (x, .wide (y.wide e))).toList,
    rows.flatMap fun (o, x, y) => pad o i o x ++ pad o o i y)
/-- The step that reads the wide masks of seed number x. The game over ideal channels draws them if the party passes its commit point, and else the
reduction does. -/
def wideStep (x : ℕ) (e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) : Low G (Response G) :=
  if ideal then do
    let before ← bare (.move (.online .look)); let said ← bare (.reply e r p d 0); let now ← bare (.move (.online .look))
    if before.2.1.length < now.2.1.length then pure said else (fun _ => said) <$> safely (.wide x)
  else do bare (.reply e r p d (← safely (.wide x)))
/-- The vault's answer to each call. -/
def Vault.answer : (x : Vault G) → Low G x.Reply
  | .ora z => bare (.move (.online (.ora z)))
  | .count => (·.2) <$> bare (.move .look)
  | .look => (·.2) <$> bare (.move (.online .look))
  | .start j t => bare (.move (.start j t))
  | .sign c ts msg => bare (.move (.online (.sign c ts msg)))
  | .sec x _ => safely x
  | .step l r p => l.runBelow.elim (fun e => do
      let other := l.others.filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ l.apart)
      let named ← other.mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party
      let d ← if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow) else pure []
      let p := { p with named := (named.lookup ·) }
      match l.wide with
      | none => bare (.reply e r p (d.getD · 0) 0)
      | some x => wideStep ideal x e r p (d.getD · 0)) fun e => bare (.next e r p)
  | .abort l => do
    let .inl e := l.runBelow | pure none
    let .disclosed keys d ← bare (.move (.abort e)) | pure none
    (fun x y => some (x ++ y)) <$> l.discloseSeeds ideal (List.range l.seeds.length) d <*> l.discloseKeys ideal keys
  | .audit l b => l.discloseSeeds ideal (l.audited.sort (· ≤ ·)) fun c => (b.seeds c).getD 0
  | .fall h places before links => do
    let P ← places.mapM fun j => (j, ·) <$> bare (.fall j)
    let set := if ideal then links.map (·.fixes before P) else []
    (·, P.map fun y => (y.1, y.2.online, y.2.stored)) <$> safely (.fall h (set.flatMap (·.1)) (set.flatMap (·.2)))
/-- The vault as a layer. It has no state and no oracle of its own. -/
def vault (I α : Type) : Layer I (Vault.Reply (G := G)) α I (Beneath G) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x s := (·, s) <$> (x.answer ideal).via fun y => .ask (.inl y) .ret
  last a _ := pure a

/-- The open state: host keys, links, committees with their bytes and hashes, hashes that served other committees,
stored shares with their names and pair keys, and the places that have fallen. -/
structure Wires (G : Setup) where
  (pk : Party G → Bytes) (links : List (Link G) := []) (committees : List (ℕ × Bytes × Bytes) := []) (barred : List Bytes := [])
  (stored : List (Party G × Bytes × KeyInfo × (Party G → ℕ)) := []) (fallen : Finset (Party G) := ∅)
/-- The code of the wire: it keeps the open state, calls the vault and may refuse. -/
abbrev W (G : Setup) := OptionT (StateT (Wires G) (Prog (Vault G) Vault.Reply))
/-- A call of the vault. -/
def down (x : Vault G) : W G x.Reply := fun s => .ask x fun y => .ret (some y, s)
/-- Refuses unless p holds. -/
def need' (p : Prop) : W G Unit := if p then pure () else failure
/-- The hash under the label s, on the encoded parts. -/
def Hash (s : String) (parts : List Bytes) : W G Bytes := down (.sec (.hash (encode (label s :: parts))))
/-- The fields of the current round. -/
def Link.fields : List (Field G) :=
  if l.attempts = 0 then l.task.rounds.getD l.n [] else (onlineRounds l.task l.attempts l.live l.taken).getD (l.n - l.start) []
/-- This party and j, in the order of their numbers. -/
def Link.ends (j : Party G) : List (Party G) := if l.task.number l.party < l.task.number j then [l.party, j] else [j, l.party]
/-- The input of the tag from i to j on x. It binds the transcript hash, and the challenges while v opens. -/
def Link.tagged (name : String) (i j : Party G) (x : Bytes) : List Bytes := [text name ++ l.picks, l.task.part i, l.task.part j, l.digest, x]

/-- The party's entry in a field, less tags. -/
def Link.entry (b : Message G) : Field G → W G Bytes
  | .nonces => pure l.nonce
  | f@(.ciphertexts ..) => pure ((f.targets l.task l.party).flatMap fun j => (l.sent j).1)
  | f@(.deal d) => pure ((f.targets l.task l.party).flatMap fun j => pack (dealForm l.task d) (b.deal d j))
  | .packed n => pure ((packing l.task l.party n b).flatMap fun x => pack [x.1] x.2)
  | .sum _ f => pure (pack f b.sum) | .toCoordinator _ f => pure (pack f b.toCoordinator) | .batched _ x => pure (pack [x] b.toCoordinator)
  | .octets _ => match l.n with
    | 0 => List.flatten <$> l.seeds.zipIdx.mapM fun (x, c) => down (.sec (.commitHash x false [l.nonce, le 2 (l.task.number l.party), le 2 c]))
    | 1 => List.flatten <$> (l.task.partners l.party).mapM fun j =>
        down (.sec (.commitHash (l.runs j) true (l.sid :: (l.ends j).map (le 2 ∘ l.task.number))))
    | _ => down (.audit l b)
  | f => pure (pack (f.entry l.task l.party) (b.entry l.party))
/-- A message as bytes. -/
def Link.message (b : Message G) : W G Bytes := List.flatten <$> (l.fields.filter (l.party ∈ ·.senders l.task)).mapM fun f => do
  let x ← l.entry b f
  let tags (name : String) (y : Party G → Bytes) : W G Bytes :=
    (x ++ ·.flatten) <$> (f.targets l.task l.party).mapM fun j => down (.sec (.tag (l.keys j) (l.tagged name l.party j (y j))))
  match f with
  | .echo name .. => tags name fun _ => x
  | .batched name _ => tags name fun j => pack (f.piece l.task).1 (b.entry j)
  | _ => pure x
/-- Keeps link number c by what the steps said, and gives the bytes for the coordinator. A complaint is the number of the
party in one byte. -/
def Link.put (c : ℕ) : Response G → W G Bytes
  | .sent b => do
    let last := l.fields.any fun | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0 | _ => false
    modify fun s => { s with links := s.links.set c { l with last := b, isOpen := !last } }
    l.message b
  | x => do
    modify fun s => { s with links := s.links.set c { l with isOpen := false } }
    pure (match x with | .complaint j => le 1 (l.task.number j) | _ => [])
/-- A parsed reply: the pieces of the broadcast and of the private part, with their fields and senders. -/
structure Cut (G : Setup) where (cs : List ((Field G × Option (Party G)) × Bytes)) (ps : List ((Field G × Party G) × Bytes))
/-- Parses a reply into pieces, and fails if a length does not fit, a packed value is at or above its modulus or a padding bit is not zero. -/
def Link.cut (common private' : Bytes) : Option (Cut G) := do
  let cs := l.fields.flatMap fun f => ((f.senders l.task).map some ++ [none]).zip (f.common l.task) |>.map (f, ·)
  let ps := l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)
  pure ⟨(cs.map fun x => (x.1, x.2.1)).zip (← cutBy (cs.map (·.2.2)) common), ps.zip (← cutBy (ps.map fun x => x.1.pieceAt l.task x.2) private')⟩
/-- The first piece of the broadcast part whose field p accepts. -/
def Cut.find (x : Cut G) (p : Field G → Option β) : Option (β × Bytes) := x.cs.findSome? fun y => (p y.1.1).map (·, y.2)
/-- The first piece that party j wrote alone. -/
def Cut.listed (x : Cut G) (j : Party G) : Option (Field G × Bytes) :=
  (x.cs.find? fun y => y.1.2 = some j ∧ ¬ y.1.1 matches .sum ..).map fun y => (y.1.1, y.2)
/-- The bytes of that piece. -/
def Cut.bytes (x : Cut G) (j : Party G) : Bytes := (x.listed j).elim [] (·.2)
/-- The coordinator's own words. -/
def Cut.word (x : Cut G) : Bytes := (x.find fun | .word n => some n | _ => none).elim [] (·.2)
/-- The senders whose tags fail. -/
def Link.spoiled (x : Cut G) : W G (Finset (Party G)) := (fun b => (b.map (·.1.2)).toFinset) <$> x.ps.filterM fun ((f, j), y) =>
  let test (name : String) (e τ : Bytes) : W G Bool := (!·) <$> down (.sec (.check (l.keys j) (l.tagged name j l.party e) τ))
  match f with
  | .echo name .. => test name (x.bytes j) y
  | .batched name _ => test name (y.take (y.length - 32)) (y.drop (y.length - 32))
  | _ => pure false
/-- The link of party j whose nonce the reply lists. -/
def Cut.peerLink (x : Cut G) (s : Wires G) (j : Party G) : Option (Link G) := s.links.find? fun b => b.party = j ∧ x.bytes j = b.nonce
/-- Pair keys from two ML-KEM ciphertexts, and run keys, once the session identifier stands. In a resharing the party refuses a changed ciphertext
from a peer that stands. -/
def Link.keyed (x : Cut G) (s : Wires G) : W G (Link G) := do
  let t := l.task; let i := l.party; let y ← if t.receivers = ∅ then pure (l.parts.getD 3 []) else Hash "task" l.parts
  let changed := (x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent i).1 = ct).map (·.1.2)
  need' (t.receivers = ∅ ∨ ∀ j ∈ changed, j ∈ s.fallen)
  let got ← x.ps.mapM fun ((_, j), ct) => do
    need' (k.K.ct ct)
    let c := if t.number i < t.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
    (j, ·) <$> down (.sec (.pair (k.host i) ct (l.sent j).2 ([t.part i, t.part j, y] ++ c) ([t.part j, t.part i, y] ++ c)))
  let keys (j : Party G) := (got.lookup j).getD (l.keys j)
  let runs ← (t.partners i).mapM fun j => (j, ·) <$> down (.sec (.run (keys j) (l.sid :: (l.ends j).map t.part)))
  pure { l with keys := keys, runs := fun j => (runs.lookup j).getD 0, apart := changed ++ l.others.filter (· ∈ s.fallen) }
/-- The broadcast part as the steps read it, where a is the stream of the audit. -/
def Link.common (x : Cut G) (s : Wires G) (a : Stream) (common : Bytes) : Broadcast G :=
  let t := l.task; let drawn := MoulinMajority.audited a t.audits (List.range t.candidates) 0
  { sum := (x.find fun | .sum _ f => some f | _ => none).elim 0 fun y => unpack y.1 y.2
    word := (x.find fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none).elim 0 fun y => unpack [y.1] y.2
    list := fun j => (x.listed j).elim 0 fun y => unpack (y.1.entry t j) y.2
    nonces := fun j => match (if l.n = 1 then x.peerLink s j else none) with
      | some b => .inl b.first | none => .inr (integer (x.bytes j))
    sid := fun n => l.sid.getD n 0, audited := drawn.1, aux := common.map (·.val)
    rows := fun g n => (nth a (drawn.2 + (2816 * t.audits * g + n) / 8)).val.testBit (n % 8) }
/-- The values of deal b in the piece y of the packed field of round n, each at its place. -/
def placed (t : Task G) (j : Party G) (n : ℕ) (y : Bytes) (b : Bool) : Vals := let V := vectors t n
  (List.zipWith (fun x y => let l := gotAt t j n x; fun g => if x.1 = b ∧ g ∈ l then unpack [(x.2.1, l.length)] y (l.idxOf g) else 0) V
    (pieces (V.map fun x => Form.size [(x.2.1, (gotAt t j n x).length)]) y)).sum
/-- The values that the reply hands to this party from party j. -/
def Link.received (x : Cut G) (b : Bool) (j : Party G) : Vals := if l.task.slots ≠ 0 then
  (x.ps.findSome? fun | ((.packed n, _), y) => some (placed l.task l.party n y b) | _ => none).getD 0 else if j = l.party then l.last.entry j else
  (x.ps.find? fun y => y.1.2 = j ∧ (y.1.1 matches .batched .. ∨ y.1.1 = .deal b)).elim 0 fun y => unpack (y.1.1.piece l.task).1 y.2
/-- One round at a party on link number c. A failed test ends the link. -/
def Link.reply (c : ℕ) (common private' : Bytes) : W G Bytes := do
  let t := l.task; let s ← get
  need' l.isOpen
  modify fun s => { s with links := s.links.set c { l with isOpen := false } }
  let some x := l.cut common private' | failure
  if let some y := x.listed l.party then need' (y.2 = (← l.entry l.last y.1))
  let bad ← l.spoiled x
  let sid ← if l.n = 0 then Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let l := { l with sid := sid, n := l.n + 1, digest := ← Hash "view" [if l.n = 0 then sid else l.digest, common] }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  let r := l.common x s a common
  let wide ← if l.n = 23 ∧ t matches .keygen _ then do down (.sec (.source (k.host l.party))); some <$> down (.sec .seed) else pure l.wide
  let l := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
                    rid := if l.n = 1 then (⟨t, [r]⟩ : Transcript G).sid else l.rid, wide := wide }
  let before ← down .look
  let said ← down (.step l r ⟨fun _ => none, l.received x, bad⟩)
  let now ← down .look
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said

/-- The hash that names a key: ρ, t and the hash of an image under A. -/
def keyHash (key : KeyInfo) : W G Bytes := do
  let A ← down (.ora (.a key.rho)); let T := ofQ (nth key.t)
  Hash "key" [List.ofFn key.rho, pack [(true, 1536)] T, ← Hash "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))]]
/-- The tests on a task and the first message. A receiver of a resharing starts only on a key that some honest party has
stored. -/
def startRun (j : Party G) (data : Bytes) : W G Bytes := do
  let s ← get
  let some parts@(version :: [kind] :: [K] :: committee :: listed :: name :: more) := decodeParts data | failure
  let home (y : Bytes) := (s.committees.find? (·.2.2 = y)).map (·.1)
  let some ρ := home committee | failure
  let S := (G.members ρ).filter fun i => listed.tail.contains (.ofNat 256 (G.point i)); let numbers := (S.sort (· ≤ ·)).map G.point
  let held := s.stored.find? fun y => y.2.1 = name ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
  let (t, keys) : Task G × (Party G → ℕ) ← match kind.val, more, held with
    | 1, [], _ => do need' (K = 0 ∧ name = [] ∧ S = G.members ρ ∧ listed = counted numbers); pure (.keygen ρ, 0)
    | 2, [y], some x => do need' (listed = counted numbers ∧ y = (← keyHash x.2.2.1)); pure (.batch S x.2.2.1 ⟨K, 0, 0⟩, x.2.2.2)
    | 4, [[slots, w], y], some x => do
      need' (slots ≠ 0 ∧ listed = counted numbers ∧ y = (← keyHash x.2.2.1)); pure (.batch S x.2.2.1 ⟨K, slots, w⟩, x.2.2.2)
    | 3, [new, y], some x => do
      let some ρ' := home new | failure
      need' (K = 0 ∧ listed = le 1 #S ++ numbers.flatMap (le 2) ∧ y = (← keyHash x.2.2.1))
      pure (.reshare S x.2.2.1 ρ', if j ∈ S then x.2.2.2 else 0)
    | _, _, _ => failure
  need' (version = text "moulin-m-1")
  let c ← down .count
  let .sent b ← down (.start j t) | failure
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  down (.sec (.source (k.host j)))
  let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
    let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (3 + 1568 * (G.point i - 1))).take 1568
    need' (k.K.key key)
    let some y ← down (.sec (.enc (if i ∈ s.fallen then .inr key else .inl (k.host i)))) | failure
    pure (i, y)
  if t.attempts = 0 then down (.sec (.source (k.host j)))
  let nonce ← down (.sec .nonce)
  let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => down (.sec .seed)
  let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  modify fun s => { s with links := s.links ++ [l] }
  l.put s.links.length (.sent b)
/-- The adversary's moves on bytes: oracles, the bytes of a committee, the use of a host key for a committee outside the
game, start, reply, abort, a signing request, the hedge of the randomness source, the words that a draw rejects, and the fall of a host. -/
inductive ByteMove (G : Setup)
  | ora (z : Ora) | fn (f : Fun) | committee (ρ : ℕ) (data : Bytes) | outside (h : Party G) (ct : Bytes) (y : Bytes ⊕ List Bytes) (i j low high : Bytes)
  | start (j : Party G) (task : Bytes) | reply (c : ℕ) (common private' : Bytes) | abort (c : ℕ) | sign (c : ℕ) (opening : Bytes)
  | hedge (y : Bytes) (n : ℕ) | refused (c : ℕ) (o : Party G) | fall (h : Party G)
/-- An oracle's answer, what a fall shows, or bytes, unless the wire refuses. -/
abbrev ByteMove.Reply : ByteMove G → Type | ora z => z.Ans | fn f => f.Ans | fall _ => Option (Exposed G) | _ => Option Bytes
/-- The oracle calls. -/
def ByteMove.isOra : ByteMove G → Bool | ora _ | fn _ => true | _ => false
/-- A call of the hash, G or the PRF. G at the label of the tie weights starts with the row of the ideal signer's table. -/
def callFun : (f : Fun) → Prog (Vault G) Vault.Reply f.Ans
  | .g s y => .ask (.sec (.ask (.g s y))) fun z =>
    if h : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2] then
      let x := h.2.choose; .ask (.ora (.tie x.1 x.2.1)) fun g => .ret fun n => if n.val < 1280 then nth (g x.2.2) n else z n
    else .ret z
  | f => call (Vault.sec (.ask f))
/-- What the wire does on each move. -/
def act : ByteMove G → W G Bytes
  | .committee ρ data => do
    let s ← get; let y ← Hash "cohort" [data]; let n := #(G.members ρ); let key (p : ℕ) := (data.drop (3 + 1568 * p)).take 1568
    need' (data.take 3 = [G.threshold ρ, n, Up.most (G.params ρ) + 65].map (.ofNat 256) ∧ data.length = 3 + 1568 * n + 96 ∧
      ((List.range n).map key).Nodup ∧ y ∉ s.barred ∧ (∀ x ∈ s.committees, x.1 ≠ ρ ∧ x.2.1 ≠ data) ∧ ∀ j ∈ G.members ρ,
        if j ∈ s.fallen then ∀ i ∉ s.fallen, key (G.point j - 1) ≠ s.pk (k.host i) else key (G.point j - 1) = s.pk (k.host j))
    set { s with committees := (ρ, data, y) :: s.committees }; pure []
  | .outside h ct y i j low high => do
    let s ← get; let x ← y.elim (Hash "cohort" [·]) (Hash "task")
    let bar := (y.elim (fun _ => [x]) fun p => [p.getD 3 [], p.getD 6 []]).filter (· ∉ s.committees.map (·.2.2))
    need' (k.host h = h ∧ bar ≠ [] ∧ low.length = 1568 ∧ high.length = 1568 ∧ (ct = low ∨ ct = high)); set { s with barred := bar ++ s.barred }
    down (.sec (.outside h ct [i, j, x, low, high]))
  | .hedge y n => do down (.sec (.hedge y n)); pure []
  | .refused c o => do
    let some l := (← get).links[c]? | failure
    need' (1 ≤ l.n ∧ o ∈ l.others)
    List.flatten <$> (l.streamIds o).mapM fun x => down (.sec (.refused x.1 x.2))
  | .start j data => startRun k j data
  | .reply c common private' => do let some l := (← get).links[c]? | failure
                                   l.reply k c common private'
  | .abort c => do
    let some l := (← get).links[c]? | failure
    need' l.isOpen
    modify fun s => { s with links := s.links.set c { l with isOpen := false } }
    let some y ← down (.abort l) | failure
    pure y
  | .sign c data => do
    let s ← get
    let some l := s.links[c]? | failure
    let (some [sid, ts, msg], .inr e) := (decodeParts data, l.runBelow) | failure
    need' (sid = l.sid ∧ ts = counted (ts.tail.map (·.val)))
    let at' := (← down .look).1.length
    let .sent b ← down (.sign e (ts.tail.map (·.val)) msg) | failure
    let l := { l with runBelow := .inr at', digest := ← Hash "sign" [l.digest, ts, msg], start := l.n, attempts := ts.tail.length, live := 0, picks := [] }
    set { s with links := s.links ++ [l] }
    l.put s.links.length (.sent b)
  | _ => failure
/-- Host h falls with all its places, if each committee bears it. Its links end. -/
def fallHost (h : Party G) : W G (Exposed G) := do
  let s ← get; let P := k.places h
  need' (k.host h = h ∧ h ∉ s.fallen ∧ G.Bears (s.fallen ∪ P))
  set { s with fallen := s.fallen ∪ P, links := s.links.map fun l : Link G => if l.party ∈ P then { l with isOpen := false } else l }
  down (.fall h (P.sort (· ≤ ·)) s.fallen (s.links.filter (·.attempts = 0)))
/-- Oracle calls are forwarded, and each other move runs act or the fall. -/
def Wires.answer : (x : ByteMove G) → Wires G → Prog (Vault G) Vault.Reply (x.Reply × Wires G)
  | .ora z, s => .ask (.ora z) fun y => .ret (y, s)
  | .fn f, s => (·, s) <$> callFun f
  | .fall h, s => fallHost k h s
  | x@(.committee ..), s | x@(.outside ..), s | x@(.start ..), s | x@(.reply ..), s | x@(.abort _), s | x@(.sign ..), s | x@(.hedge ..), s
  | x@(.refused ..), s => act k x s
/-- The wire as a layer. Its input is the list of host keys. -/
def wire (α : Type) : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) α where
  σ := Wires G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, { pk := pk })
  host x s := (Wires.answer k x s).via fun y => .ask (.inl y) .ret
  last a _ := pure a
end MoulinMajority.Adaptive.OnBytes
