-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepInv`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepChain
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} (k : Kit G) (g : Fix') (s : Wires G) (σ : Mach G)

def Belongs (c : ℕ) (i j : Party G) : Prop := ∃ o ∈ origins s, ∃ j₀ ∈ targets o, (sh σ).kems[(o.sent j₀).2]? = some (.inl c) ∧
  (o.party = i ∧ j₀ = j ∨ o.party = j ∧ j₀ = i)
def EdgeOk (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) : Prop := ∃ o ∈ origins s, ∃ j ∈ targets o,
  (sh σ).kems[(o.sent j).2]? = some (.inl e.1.1) ∧ Replied s o.first ∧ ∃ y ct, Ctx σ o y ∧ ct.length = 1568 ∧
    e.1.2 = encode (xOf o j y ct) ∧ e.2.2 = encode (yOf o j y ct) ∧ (∀ a, e.2.1 = .inl a → (sh σ).cts[a]? = some (k.host o.party, ct)) ∧
    (e.2.1.isRight → ((k.host o.party).val, ct) ∈ (lg σ).tried)
def OpenOut (x : ℕ × Bytes) : Prop := (∃ i j y lo hi, x.2 = encode [i, j, y, lo, hi] ∧ Foreign s σ y) ∨
  ∃ o ∈ origins s, ∃ j ∈ targets o, j ∈ fl σ ∧ ∃ y ct, Ctx σ o y ∧ ct.length = 1568 ∧ x.2 = encode (yOf o j y ct)
def OpenOk (x : ℕ × Bytes) : Prop := OpenOut s σ x ∨ ∃ e ∈ (sh σ).edges, e.2 = (.inl x.1, x.2)
def KeyedBy (l : Link G) (j : Party G) (v : ℕ ⊕ ℕ) (c : ℕ) : Prop := ∃ y ct a, Ctx σ l y ∧ ct.length = 1568 ∧
  (sh σ).kems[(l.sent j).2]? = some (.inl a) ∧
  (c = a ∧ (∃ b, ((a, encode (xOf l j y ct)), b, encode (yOf l j y ct)) ∈ (sh σ).edges ∧ (j ∉ l.apart → b.isLeft)) ∨
    ((c, encode (yOf l j y ct)), .inl a, encode (xOf l j y ct)) ∈ (sh σ).edges) ∧
  (j ∈ l.apart ↔ ¬ ∃ b ∈ origins s, v = .inl b.first ∧ b.party = j ∧ b.parts = l.parts ∧ (b.sent l.party).1 = ct)
/-- The peer j had fallen at the first reply. -/
def KeysLost (l : Link G) (j : Party G) : Prop := j ∈ fl σ ∧ j ∈ l.apart ∧ (∃ e, pairOf (sh σ) l j = some e ∧ ∀ c, e = .inl c → Belongs s σ c l.party j) ∧
  (j ∈ l.task.partners l.party → ∃ b, runOf (sh σ) l j = some (.inr b))
/-- The peer j stood at the first reply. -/
def KeysHidden (l : Link G) (r : Broadcast G) (j : Party G) : Prop := ∃ c, pairOf (sh σ) l j = some (.inl c) ∧ Belongs s σ c l.party j ∧
  (j ∈ targets l → KeyedBy s σ l j (r.nonces j) c) ∧ (j ∉ targets l → j ∉ l.apart) ∧
  (j ∈ l.task.partners l.party → ∃ c', runOf (sh σ) l j = some (.inl c') ∧ ((c, encode (l.sid :: (l.ends j).map l.task.part)), c') ∈ (sh σ).made)
def Keys (l : Link G) (r : Broadcast G) : Prop := l.apart ⊆ others l ∧ ∀ j ∈ others l, KeysLost s σ l j ∨ KeysHidden s σ l r j
structure Ready (l : Link G) (r : Broadcast G) : Prop where
  origin : stat l ∈ origins s
  inherits : Inherits s l
  keys : Keys s σ l r
  chain : ∃ nb y, Chain g s σ l.task l.parts nb l.sid y 1 0 0 [r]
  own : r.nonces l.party = .inl l.first
def FirstOk (y : ℕ × SessionId G × Link G) : Prop := y.2.2.first = y.1 ∧ Replied s y.1 ∧
  (∃ r, y.2.1 = ridOf y.2.2.task r ∧ Ready g s σ y.2.2 r) ∧ ∃ a ∈ (wd σ).runs[y.1]?, a.transcript.sid = some y.2.1
def Turn (t : Task G) (l : Link G) : Prop := l.task = t ∨ t.slots ≠ 0 ∧ l.task = t.afterCommit ∧ l.task.Ok ∧ l.party ∈ t.holders ∧ l.runBelow.isRight
def Snap (l : Link G) : Prop := ∃ y ∈ σ.2.firsts, y.1 = l.first ∧ stat y.2.2 = stat { l with task := y.2.2.task } ∧ y.2.2.sid = l.sid ∧
  y.2.2.keys = l.keys ∧ y.2.2.runs = l.runs ∧ y.2.2.apart = l.apart ∧ Turn y.2.2.task l
def Agreed (l : Link G) : Prop := ∀ j ∈ others l, j ∉ fl σ → ∃ y ∈ σ.2.firsts, y.2.2.party = j ∧ y.2.2.sid = l.sid ∧
  pairOf (sh σ) l j = pairOf (sh σ) y.2.2 l.party

abbrev Brief (l : Link G) : Prop := l.picks.length ≤ 8192
def nameOf' : Field G → String | .echo name .. | .batched name _ => name | _ => ""
def formOf (t : Task G) (i : Party G) (f : Field G) : Form := if f matches .batched .. then (f.piece t).1 else f.entry t i
def tagsAt (d : Transcript G) : List (Tag G) := if d.past.length < passAt d.task then (wd σ).tags else (lt σ).tags
def TagOk (x : ℕ × Bytes) : Prop := ∃ (l : Link G) (d : Transcript G) (f : Field G) (j : Party G) (y : Bytes) (entry : Party G → MoulinMajority.Vals),
  Snap σ l ∧ Digests g s σ l d ∧ l.fields.find? Field.Tags = some f ∧ j ∈ f.targets l.task l.party ∧
  x.2 = encode (l.tagged (nameOf' f) l.party j y) ∧ pairOf (sh σ) l j = some (.inl x.1) ∧ (l.party, d, entry) ∈ tagsAt σ d ∧
  y.length = (formOf l.task l.party f).size ∧ unpack (formOf l.task l.party f) y = entry j ∧ Brief l
def Numbers (w : World G) (d : Transcript G) (key : KeyInfo) : Prop := ∃ I ∈ d.sid, I ∈ w.committed.map (·.1) ∧
  key.runNo = (w.committed.map (·.1)).idxOf I ∧ match d.task with
    | .keygen ρ => key.keyNo = (w.committed.take key.runNo).countP (·.1.1 matches .keygen _) ∧ key.committee = ρ
    | .reshare _ old ρ => key = { old with runNo := key.runNo, committee := ρ }
    | .batch .. => False
def RecOk (x : Party G × Bytes × KeyInfo × (Party G → ℕ)) : Prop := ∃ (l : Link G) (d : Transcript G), Snap σ l ∧ Digests g s σ l d ∧
  Agreed σ l ∧ l.party = x.1 ∧ l.digest = x.2.1 ∧ l.keys = x.2.2.2 ∧ Numbers (wd σ) d x.2.2.1

def okEarly (t : Task G) (i : Party G) (past : List (Broadcast G)) (_ : ℕ) (m : Outgoing G (PartyState G)) : Prop :=
  past.length < passAt t ∧ Shaped t i (fun _ => True) (t.rounds.getD past.length []) m ∧ (past.length ≤ 1 → m.lists = false) ∧
    (past.length = 3 → t.attempts ≠ 0 → i ∈ t.rounders → ∀ r ∈ past.head?, ∀ c ∈ r.audited, c < t.candidates ∧ ∀ o, (m.body o).seeds c = some (o.dither c))
def okLate (l : Link G) (now : List (Broadcast G)) (live : ℕ) (m : Outgoing G OutputShares) : Prop := ∀ taken, Shaped l.task l.party Tidy
  (fieldsAt l.task (if l.attempts = 0 then now.length else now.length - 1) l.attempts l.start live taken l.fast) m
def WaitsEarly (l : Link G) (a : PrepRun G) : Prop := a.transcript.task = l.task ∧ a.party = l.party ∧ a.transcript.past.length = l.n ∧ l.attempts = 0 ∧
  l.start = 0 ∧ ∃ m f, a.wait = some f ∧ a.log.head? = some (m, l.last) ∧ (∃ o, l.last = m.body o ∧ o.dither = a.own.2) ∧
  Follows (okEarly l.task l.party) (fun _ => True) (fun _ _ => True) (fun past κ => past.length = passAt l.task ∧
    (∀ o, Tidy (κ.out l.party o) ∧ (l.task matches .keygen _ → κ.out l.party o .wideMask = 0)) ∧ ¬ Leaver l.task l.party) (.send m f) a.transcript.past 0
def WaitsLate (w : World G) (l : Link G) (a : OnlineRun G) : Prop := ∃ m f live, a.wait = some f ∧ a.log.head? = some (m, l.last) ∧
  l.last = m.body a.own.2 ∧ liveAt m live = l.live ∧ Follows (okLate l) (Stores (Numbers w a.transcript)) Picks
    (fun now b => b.isSome → l.attempts = 0 ∧ l.task.receivers = ∅ ∧ now.length = 19 ∧ l.task.attempts ≠ 0) (.send m f) a.transcript.past live
def Hears (l : Link G) : Prop := ∀ name by' to' f more, Field.echo name by' to' f more ∈ l.fields → l.party ∈ to' ∨ l.task.slots ≠ 0 ∧ name ≠ "locked"
def Rides (l : Link G) : Prop := (l.isOpen → Hears l ∧ (∀ by' f, Field.toCoordinator by' f ∈ l.fields → l.attempts = 0) ∧ l.party ∉ fl σ) ∧ l.runBelow.elim
  (fun e => e = l.first ∧ ((l.live = 0 ∧ l.fast = false) ∧ orig l = l.task) ∧ (l.isOpen → ∃ a ∈ (wd σ).runs[e]?, WaitsEarly l a ∧ l.n < passAt l.task ∧ (l.n = 0 → Inherits s l ∧ l.ditherSalt = [] ∧ l.ctx = []) ∧
    (1 ≤ l.n → Snap σ l ∧ Digests g s σ l a.transcript) ∧ (3 ≤ l.n → ¬ Leaver l.task l.party → Agreed σ l) ∧
    l.ditherSalt = (σ.2.seconds.lookup e).elim [] (·.ditherSalt) ∧ ((σ.2.seconds.lookup e).isSome ↔ 2 ≤ l.n) ∧
    l.wide = none ∧ σ.2.wides.lookup e = none ∧ l.past = a.transcript.past ∧ (1 ≤ l.n → ∃ I, l.rid = some I ∧ I.1 = l.task)))
  fun e => ∃ a ∈ (lt σ).runs[e]?, a.party = l.party ∧ Snap σ l ∧ Digests g s σ l a.transcript ∧ Agreed σ l ∧ (passAt l.task ≤ l.n ∧ l.task.slots = 0) ∧ Tidy a.own.2 ∧
    ((∃ p, a.result = some (some p)) → l.attempts = 0 ∧ l.task.receivers = ∅ ∧ l.isOpen = false ∧ l.party ∉ fl σ) ∧
    (if l.attempts = 0 then ∃ I, l.rid = some I ∧ (⟨I.1, l.past⟩ : Transcript G).afterCommit = a.transcript else l.past = a.transcript.past) ∧
    (l.isOpen → if l.fast then (Waiting (lt σ) e ∧ a.result = none) ∧ l.party ∈ l.task.signers else WaitsLate (wd σ) l a)

def SealOk (l : Link G) : Prop := l.sid.length = 64 ∧ (∃ y : Bytes, y.length < 2 ^ 100 ∧ Hashed σ "mask" [l.sid, y] l.ctx) ∧ Snap σ l ∧ l.task.slots = 0

/-- Host h is an end of encapsulation c. -/
def Ends (t : HiddenStore G) (c : ℕ) (h : Party G) : Prop := (∃ x ∈ t.caps[c]?, x.1 = h) ∨ ∃ x ∈ t.cts[c]?, x.1 = h
/-- What falls have shown, and who owns each secret. -/
structure Fell : Prop where
  wire : s.fallen = fl σ
  bears : G.Bears (fl σ)
  down : ∀ j, k.host j ∈ (sh σ).down ↔ j ∈ fl σ
  lens : (sh σ).caps.length = (sh σ).cts.length ∧ (sh σ).pairsOf.length = (sh σ).pairs.length ∧ (sh σ).namesOf.length = (sh σ).names.length
  shown : ∀ c, c ∈ (sh σ).shownKems ↔ ∃ h ∈ (sh σ).down, Ends (sh σ) c h
  told : ∀ c, c ∈ (sh σ).shownPairs.map (·.1) ↔ c ∈ (sh σ).shownKems ∧ c ∈ (sh σ).edges.map (·.1.1)
  pairs : ∀ (n c : ℕ), (sh σ).pairs[n]? = some (.inl c) → c ∈ (sh σ).edges.map (·.1.1) ∧ ∀ h, (sh σ).pairsOf[n]? = some (some h) → Ends (sh σ) c h
  names : ∀ (n c : ℕ) h, (sh σ).names[n]? = some (.inl c) → (sh σ).namesOf[n]? = some (some h) →
    c ∈ σ.2.seeded ∧ n = c ∨ ∃ x ∈ (sh σ).made, x.2 = c ∧ Ends (sh σ) x.1.1 h
  out : ∀ c ∈ σ.2.out, c < (sh σ).names.length ∧ (c ∈ σ.2.seeded → ∃ h ∈ (sh σ).down, (sh σ).namesOf[c]? = some (some h)) ∧
    ∀ x ∈ (sh σ).made, x.2 = c → x.1.1 ∈ (sh σ).shownKems
  wides : ∀ w ∈ σ.2.wides, w.2.1 ∈ σ.2.seeded ∧ (∀ o ∈ origins s, w.2.1 ∉ o.seeds) ∧
    ∃ y ∈ σ.2.firsts, y.1 = w.1 ∧ (sh σ).namesOf[w.2.1]? = some (some (k.host y.2.2.party))
/-- The parts of the store that Fell reads. -/
def part (t : HiddenStore G) := (t.down, t.caps, t.cts, t.pairsOf, t.pairs, t.namesOf, t.names, t.shownKems, t.shownPairs, t.edges, t.made)
/-- A step that changes nothing that Fell reads. -/
structure Quiet (s' : Wires G) (σ' : Mach G) : Prop where
  (wire : s'.fallen = s.fallen) (fallen : fl σ' = fl σ) (store : part (sh σ') = part (sh σ)) (seeded : σ'.2.seeded = σ.2.seeded)
  (out : σ'.2.out = σ.2.out) (wides : σ'.2.wides = σ.2.wides) (origins : ∀ o ∈ origins s', o ∈ origins s)
structure Firm : Prop where
  calm : Calm σ
  hashes : ∀ x ∈ (lg σ).hashes, x.2 = List.ofFn (n := 64) (g (.inr (.pub (.hash x.1))))
  rosters : ∀ x ∈ s.committees, Hashed σ "cohort" [x.2.1] x.2.2 ∧ x.2.1.length < 2 ^ 100 ∧ x.2.2 ∉ s.barred ∧
    ∀ x' ∈ s.committees, x.2.1 = x'.2.1 → x.1 = x'.1
  made : ∀ l ∈ origins s, Made k s σ l ∧ ∀ l' ∈ origins s, if l.first = l'.first then l = l' else Unlike l l'
  kems : ∀ (n n' a : ℕ), (sh σ).kems[n]? = some (.inl a) → (sh σ).kems[n']? = some (.inl a) → n = n' ∧ a < (sh σ).cts.length
  edges : ((sh σ).edges.map (·.1.1)).Nodup ∧ ∀ e ∈ (sh σ).edges, EdgeOk k s σ e
  once : ∀ a x c y, ((a, x), .inl c, y) ∈ (sh σ).edges → ((c, y), .inl a, x) ∉ (sh σ).edges
  opened : ∀ x ∈ (lg σ).opened, OpenOk s σ x
  names : (∀ x ∈ (sh σ).made, x.2 < (sh σ).names.length ∧ x.2 ∉ σ.2.seeded ∧ ∀ x' ∈ (sh σ).made, x.1 = x'.1 ↔ x.2 = x'.2) ∧
    ∀ c ∈ σ.2.seeded, c < (sh σ).names.length
  firsts : (∀ y ∈ σ.2.firsts, FirstOk g s σ y) ∧ ∀ y ∈ σ.2.firsts, ∀ y' ∈ σ.2.firsts, y.1 = y'.1 → y = y'
  seconds : ∀ y ∈ σ.2.seconds, y.1 < (wd σ).runs.length
  tagged : ∀ x ∈ (sh σ).tagged, TagOk g s σ x
  recs : ∀ x ∈ s.stored, RecOk g s σ x ∧ ∀ x' ∈ s.stored, x.2.1 = x'.2.1 → x.2.2.1.runNo = x'.2.2.1.runNo ∧ x.2.2.1.keyNo = x'.2.2.1.keyNo
  zero : ∀ y ∈ (wd σ).committed, y.2 = 0
  places : ∀ (c c' : ℕ) (l l' : Link G), s.links[c]? = some l → s.links[c']? = some l' → l.runBelow = l'.runBelow → c = c'
  pads : ∀ y ∈ σ.2.pads, Snap σ y.1 ∧ Digests g s σ y.1 y.2 ∧ Agreed σ y.1 ∧ y.1.attempts ≠ 0 ∧ y.1.task.slots = 0
  brief : ∀ l ∈ s.links, Brief l
  fell : Fell k s σ
  seals : ∀ l ∈ σ.2.seals, SealOk σ l
  sealed : ∀ L₀ ∈ σ.2.seals, ∃ y ∈ σ.2.firsts, y.1 = L₀.first
def Inv : Prop := Firm k g s σ ∧ ∀ l ∈ s.links, Rides g s σ l
/-- Between two moves, the links before signing are the links of the first replies. -/
def Lat : Prop := s.rounds = σ.2.pads.map (·.1) ∧ (∀ l' ∈ σ.2.seals, ∀ l ∈ s.links, l.attempts = 0 → l.first = l'.first → 19 ≤ l.n) ∧ (∀ y ∈ σ.2.firsts, ∃ l ∈ s.links, l.attempts = 0 ∧ σ.2.Later y l) ∧
  (∀ l ∈ s.links, l.attempts = 0 → l.rid.isSome → ∃ y ∈ σ.2.firsts, σ.2.Later y l) ∧
  ∀ (c c' : ℕ) (l l' : Link G), s.links[c]? = some l → s.links[c']? = some l' → l.attempts = 0 → l'.attempts = 0 → l.first = l'.first → c = c'
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
