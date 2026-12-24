import MoulinMajority.Sealed.Adaptive.Reduction
import MoulinMajority.Sealed.Adaptive.Keys.Layer
import MoulinMajority.Sealed.Adaptive.Late.Game
import MoulinMajority.Adaptive.OnBytes.Model.Game
/-! # The reduction for key runs, batches and online phases to the game with falls and late names

The books are those of `Sealed/Keys/Reduction`, read at the parties that have fallen so far, with the rules of `Adaptive/Reduction` at a fall. They draw the seeds of all keys of the KEM.

The secret of a ciphertext between two standing parties leads to a private table once one of them has fallen, and is not used before. A pair key whose first use finds both ends
standing is hidden: its tags and run keys come from private oracles under its name, and it gets its value at the fall of an end. In a key run a shadow holds the difference of its streams to a
reference: the stream of the game, shown at the fall of the partner (a fresh stream if the game has not drawn for this run, or an end lies outside it), or 0 if
no party had read it by then. The run in the game deals on the reference, and takes the sum as its late name.

At a fall the books also set the streams under the run keys of key runs and the streams behind the wide integers, and run key runs again for their shut messages. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Adaptive.Late (Names)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- Further private oracles: the further points as the adversary reads them, tags and run keys under the name of a key, the coins of ciphertexts,
the table of each ciphertext between standing parties, the true streams of a key run, the differences to them and streams that no party reads, the streams of wide
integers, streams that give shown wide integers, and other points under a secret that was shown. -/
inductive Extra (G : Setup)
  | base (x : More G) | echo (h : Option (Handle G)) (a b : Party G) (v : Dig) (e : Vals)
  | mark (h : Option (Handle G)) (l : Label) (a b : Party G) (v : Dig) | run (h : Option (Handle G)) (rid : Dig) (p : Party G × Party G)
  | coins (i : Party G) (s : Source) (t : Task G) (j : Party G) | table (n : ℕ) (y : Bytes)
  | flow (rid : Dig) (a b : Party G) | off (h : Option (Handle G)) (rid : Dig) (a b : Party G) | idle (rid : Dig) (a b : Party G)
  | wide (i : Party G) (s : Source) (th : Dig) | given (i : Party G) (s : Source) (th : Dig) (w : Vals) | beside (i : Party G) (s : Source) (x : More G)
abbrev Extra.Ans : Extra G → Type
  | base x | beside _ _ x => x.Ans | echo .. => Mac | mark .. => Mark | run .. => Dig | coins .. => Short | table .. => Stream
  | flow .. | off .. | idle .. => PairStreams | wide .. | given .. => Fin 4 → Stream
def Extra.law : (c : Extra G) → PMF c.Ans
  | base x => x.law | beside _ _ x => x.law | echo .. => unif _ | mark .. => unif _ | run .. => unif _ | coins .. => unif _ | table .. => unif _
  | flow .. => unif _ | off .. => unif _ | idle .. => unif _ | wide .. => unif _ | given _ _ _ w => Common.given (unif _) (wideOf · = w)

/-! ## Ciphertexts, names of keys, and what falls have shown -/
/-- The first use of the name h by party i toward j: whether both stood, and the two points whose values give the key. -/
structure Named (G : Setup) where (i j : Party G) (h : Handle G) (hidden : Bool) (mine theirs : PairPoint)
abbrev Seen (G : Setup) := List ((Hashed G ⊕ (Party G × Source) ⊕ (Party G → Ct)) × Dig)
/-- The spare keys, hedges, falls and draws; the seeds of the KEM with the ciphertexts between standing parties; the ciphertext of each draw, and the number or the secret
that its sender keeps; the names in use, and the keys that falls have shown; the log of hashes and nonces; the first name under which a run key of a batch was
read, and the true and the changed names in key runs, among standing parties; the calls for wide integers; and the streams that falls have set. -/
structure Chest (G : Setup) where
  (vault : Vault G) (ring : OnBytes.Ring G) (sends : List ((Party G × Source × Task G × Party G) × Ct) := [])
  (kept : List ((Party G × Party G × Ct) × (ℕ ⊕ Bytes)) := []) (named : List (Named G) := []) (opened : List (((Party G × Party G) × Handle G) × Dig) := [])
  (seen : Seen G := []) (names truth : List ((Dig × Party G × Party G) × Option (Handle G)) := []) (offs : List (Dig × (Party G × Party G) × Option (Handle G)) := [])
  (asked : List (Party G × Source × Dig) := []) (flows : List ((Dig × Party G × Party G) × PairStreams) := []) (wides : List (Dig × (Fin 4 → Stream)) := [])
namespace Chest
variable {m : Type → Type 1} [Monad m] (W : Gear G) (s : Chest G) (rd : (c : Cell G) → m c.Ans) (rx : (c : Extra G) → m c.Ans)
/-- Party i uses the name h toward j. The first use fixes the points of the key. -/
def enter (i j : Party G) : Option (Handle G) → Chest G
  | none => s
  | some h => if ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h) then s else
    let y := W.input i j h; let y' := W.input j i h; let c := List.ofFn (h.from j i)
    let mine := ((s.kept.lookup (i, j, h.from i j)).getD (.inr (List.ofFn (0 : Short)))).elim (s.ring.under true · y) (s.ring.point true · y)
    let n := s.ring.made.findIdx? fun x => x.host = i ∧ x.ct = c
    let theirs := n.elim (s.ring.point true (List.ofFn (decaps W (s.ring.seeds i) (h.from j i))) y') (s.ring.under true · y')
    { s with named := s.named ++ [⟨i, j, h, i ∉ s.vault.fallen ∧ j ∉ s.vault.fallen, mine, theirs⟩]
             ring.tried := s.ring.tried ++ if n.isSome then [] else [(i, c)] }
def read (x : PairPoint) : m Stream := x.1.elim (fun k => rx (.base (.half k x.2))) fun n => rx (.table n x.2)
/-- The key behind a name. -/
def value (z : Named G) : m Dig := do pure (joined (← read rx z.mine) (← read rx z.theirs))
/-- The private value under the name o. With hid, the first name of a run key of a batch leads to the cell of its identifier. -/
def own (hid : Bool) (o : Option (Handle G)) : (u : Keyed G) → m u.Ans
  | .run rid p => if hid ∧ s.names.lookup (rid, p) = some o then rd (.key rid p) else rx (.run o rid p)
  | .echo a b v e => rx (.echo o a b v e) | .mark l a b v => rx (.mark o l a b v)
/-- A call under a key or a run key that a fall has shown reads the private values. All other calls go to rest. -/
def ask (hid : Bool) (rest : (x : Point G) → m x.Ans) : (x : Point G) → m x.Ans := s.vault.ask
  (fun | .key rid p => s.own rd rx hid none (.run rid p) | .echo a b v e => rx (.echo none a b v e) | .mark l a b v => rx (.mark none l a b v) | c => rd c) fun
  | .keyed y u => (s.opened.find? fun z => z.1.1 = u.pair ∧ z.2 = y).elim (rest (.keyed y u)) fun z => s.own rd rx hid (some z.1.2) u
  | .streams y a b => (s.flows.lookup (y, a, b)).elim (rest (.streams y a b)) pure
  | x => rest x
/-- The same for the further points. -/
def more : (x : More G) → m x.Ans
  | .half k y => read rx (s.ring.point true k y)
  | .coins y t i j => (s.vault.draws.find? (·.secret = y)).elim (rx (.base (.coins y t i j))) fun z =>
      if i = z.i then rx (.coins z.i z.s t j) else rx (.beside z.i z.s (.coins y t i j))
  | .wide y => (s.wides.lookup y).elim (rx (.base (.wide y))) pure
  | x => rx (.base x)
/-- The value under the key of i toward j with the name o: a private one if the name is hidden, and else the answer of pub under the key. -/
def under (hid : Bool) (pub : (x : Point G) → m x.Ans) (i j : Party G) (o : Option (Handle G)) (u : Keyed G) : m u.Ans :=
  match o.bind fun h => (s.enter W i j o).named.find? fun z => (z.i, z.j, z.h) = (i, j, h) with
  | some z => if z.hidden then s.own rd rx hid o u else do pub (.keyed (← value rx z) u)
  | none => s.own rd rx hid o u
/-- The ciphertext of i to j on the draw u. A new one to a standing party gets a number. -/
def send (i : Party G) (u : Source) (t : Task G) (j : Party G) : m (Ct × Chest G) := (s.sends.lookup (i, u, t, j)).elim ((fun c =>
  let y := encaps W (publicKeys W s.ring.seeds j) c; let k := List.ofFn y.2; let s := { s with sends := ((i, u, t, j), y.1) :: s.sends }
  (y.1, if j ∈ s.vault.fallen then { s with kept := s.kept ++ [((i, j, y.1), .inr k)] } else { s with
    kept := s.kept ++ [((i, j, y.1), .inl s.ring.made.length)], ring.made := s.ring.made ++ [⟨i, j, List.ofFn y.1, k, List.ofFn c⟩] })) <$> rx (.coins i u t j))
  fun c => pure (c, s)
/-- The name h is that of a stored or spare key, or holds the ciphertext of the draw behind the nonce that rid lists for j. -/
def Hint (i j : Party G) (h : Option (Handle G)) (rid : Dig) : Prop := ∃ t nonces, (.inl (.rid t nonces), rid) ∈ s.seen ∧
  (j ∉ mates i t ∨ ∃ h' ∈ h, ∃ u, (.inr (.inl (j, u)), nonces j) ∈ s.seen ∧ ((j, u, t, i), h'.from j i) ∈ s.sends)
/-- The name h was read under rid while both ends stood, and party i first used it while both stood. -/
def Noted (i j : Party G) (h : Option (Handle G)) (rid : Dig) : Prop := (s.truth.lookup (rid, pairOf i j) = some h ∨ (rid, pairOf i j, h) ∈ s.offs) ∧
  ∀ h' ∈ h, ∃ z ∈ s.named.find? (fun z => (z.i, z.j, z.h) = (i, j, h')), z.hidden
/-- In a key run, whether the name h of i toward j is the true one, where j stands or the name is noted. -/
def judge (i j : Party G) (h : Option (Handle G)) (rid : Dig) : Bool × Chest G := let p := pairOf i j
  if s.truth.lookup (rid, p) = some h ∨ s.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ s.offs ∧ s.Hint i j h rid then
    (true, { s with truth := s.truth ++ [((rid, p), h)] }) else (false, { s with offs := (rid, p, h) :: s.offs })
/-- The other end of the pair p, if j is an end and both stand. -/
def mate (j : Party G) (p : Party G × Party G) : Option (Party G) :=
  if Opened s.vault.fallen p then none else if p.1 = j then some p.2 else if p.2 = j then some p.1 else none
/-- The names in key runs that the fall of j shows: the identifier, the other end, the name, and whether it is true. -/
def flowing (j : Party G) : List (Dig × Party G × Option (Handle G) × Bool) :=
  s.truth.filterMap (fun z => (s.mate j z.1.2).map (z.1.1, ·, z.2, true)) ++ s.offs.filterMap fun z => (s.mate j z.2.1).map (z.1, ·, z.2.2, false)
/-- Party j falls. Its hidden keys get their values. The true streams of key runs come from ref, and the streams of wide integers from wide. -/
def fell (hid : Bool) (j : Party G) (ref : Dig → Party G → m (PairStreams × PairStreams)) (wide : Source → Dig → m (Fin 4 → Stream)) : m (Chest G) := do
  let keys ← (s.named.filter fun z => z.hidden ∧ (s.mate j (pairOf z.i z.j)).isSome).mapM fun z => ((pairOf z.i z.j, z.h), ·) <$> value rx z
  let flows ← (s.flowing j).mapM fun (rid, k, h, sure) => do
    let y ← rx (.run h rid (pairOf j k)); let r ← ref rid k
    let d ← if sure then pure 0 else do pure (← rx (.off h rid j k), ← rx (.off h rid k j))
    pure [((y, j, k), r.1 + d.1), ((y, k, j), r.2 + d.2)]
  let wides ← if hid then (s.asked.filter (·.1 = j)).mapM fun x => do pure ((← rd (.seeds j x.2.1 x.2.2)) 0, ← wide x.2.1 x.2.2) else pure []
  let new := (List.range s.ring.made.length).filter fun n => n ∉ s.ring.shown ∧ ∃ c ∈ s.ring.made[n]?, c.sender = j ∨ c.host = j
  pure { s with vault := ← s.vault.fell rd j, ring := { s.ring with down := s.ring.down ++ [j], shown := s.ring.shown ++ new }
                opened := s.opened ++ keys, flows := s.flows ++ flows.flatten, wides := s.wides ++ wides }
/-- What machine i stores at the start. -/
def store (i : Party G) : Store G := (s.vault.ring i, { seed := s.ring.seeds i, pk := publicKeys W s.ring.seeds })
end Chest
/-- What the draws of a move stand for: in a batch the seeds and the salt, and in a key run (true) the draw and the present hash, with the identifier in place
of the salt or the hash at the reply to round 1. -/
abbrev Context (G : Setup) := Option (Sown G × Dig × Bool)
abbrev Call (G : Setup) := (Act G × Context G) ⊕ Aid G ⊕ Extra G
abbrev Call.Ans : Call G → Type := Two (fun x => x.1.Reply) (Two Aid.Ans Extra.Ans)
abbrev Calls (G : Setup) := Prog (Call G) Call.Ans
def move (x : Move G) (o : Context G := none) : Calls G x.Reply := .ask (.inl (.move x, o)) .ret
def lateRuns : Calls G ℕ := (·.2.1.length) <$> move (.online .look)
def stores : Calls G (List (Party G × KeyInfo)) := (·.2.2) <$> move (.online .look)

/-! ## Moves with the numbers of this scheme -/
/-- Call an oracle, start a run, give a reply before or after the commit point, open an online phase, end a batch, or let a party fall. -/
inductive Step (G : Setup)
  | ora (z : Ora) | start (j : Party G) (t : Task G) | reply (c : ℕ) (r : Broadcast G) (p : Private G) (o : Context G)
  | next (c : ℕ) (r : Broadcast G) (h : Bool → Party G → Vals) | sign (c : ℕ) (ts : List ℕ) (msg : Bytes) | abort (c : ℕ) | fall (j : Party G)
/-- What a fall shows: rows of streams by identifiers, dithers by the numbers of runs, wide integers by draws and hashes, and shares by their public parts. -/
structure Held (G : Setup) where
  (rows : Dig → Option (Party G → PairStreams × PairStreams)) (dither : ℕ → ℕ → Pair) (wide : Source → Dig → Option Vals) (share : KeyInfo → Vals)
/-- A start and a reply give the number of the run that they open, if any. -/
abbrev Step.Ans : Step G → Type
  | ora z => z.Ans | start .. => Option ℕ | reply .. => Response G × Option ℕ | sign .. => ℕ | fall _ => Option (Held G) | _ => Response G
abbrev Deed (G : Setup) := Step G ⊕ Aid G ⊕ Extra G
abbrev Deed.Ans : Deed G → Type := Two Step.Ans (Two Aid.Ans Extra.Ans)
abbrev Deeds (G : Setup) := Prog (Deed G) Deed.Ans
/-- The task and the identifier of each run, the task and nonces of each identifier, the two numbers that a later run stores under, the
public parts stored so far, the game's numbers for them, the parties of the runs before and after the commit point, and the draws and hashes of replies in
key runs, oldest first, each with the later run of a key generation that the reply opened. -/
structure Dict (G : Setup) where
  (tasks : List (ℕ × Task G) := []) (rids : List (ℕ × Dig) := []) (sids : List (Dig × Task G × (Party G → ℕ ⊕ ℕ)) := [])
  (late : List (ℕ × ℕ × ℕ) := []) (stored : List KeyInfo := []) (runs keys : List (ℕ × ℕ) := []) (early later : List (Party G) := [])
  (wides : List ((Party G × Source × Dig) × Option ℕ) := [])
/-- The public part as the game names it. With same the numbers stay. -/
def Dict.key (d : Dict G) (same : Bool) (k : KeyInfo) : KeyInfo :=
  if same then k else { k with runNo := (d.runs.lookup k.runNo).getD 0, keyNo := (d.keys.lookup k.keyNo).getD 0 }
def Dict.task (d : Dict G) (same : Bool) : Task G → Task G
  | .batch S key K => .batch S (d.key same key) K | .reshare S key ρ => .reshare S (d.key same key) ρ | t => t
/-- What the fall of j shows, in the words of the scheme. -/
def Dict.held (d : Dict G) (same : Bool) (j : Party G) (y : Shown G) : Held G :=
  let at' {β : Type} (l : List (Party G)) (v : List β) (c : ℕ) := if l[c]? = some j then v[(l.take c).count j]? else none
  { rows := fun rid => (d.sids.lookup rid).bind fun x => y.rows.lookup (sidOf (d.task same x.1) x.2 rid)
    dither := fun c => (at' d.early y.prep c).elim 0 (·.2)
    wide := fun u th => (d.wides.lookup (j, u, th)).join.map fun c => (at' d.later y.online c).elim 0 (·.2 .wideMask)
    share := fun k => if k ∈ d.stored then (y.stored.lookup (d.key same k)).getD 0 else 0 }
/-- A run starts only on a stored sharing, and an identifier serves one task and one list of nonces. -/
def Step.translate (same : Bool) : (x : Step G) → Dict G → Calls G (x.Ans × Dict G)
  | .ora z, d => (·, d) <$> move (.online (.ora z))
  | .start j t, d => if ∀ k ∈ keyIn t, k ∈ d.stored then do
      let c ← move .look; let _ ← move (.start j (d.task same t)); let c' ← move .look
      pure (if c.2 < c'.2 then (some c.2, { d with tasks := (c.2, t) :: d.tasks, early := d.early ++ [j] }) else (none, d))
    else pure (none, d)
  | .reply c r p o, d => do
    let some t := d.tasks.lookup c | pure ((.quiet, none), d)
    if (d.rids.lookup c).isNone ∧ ∃ x ∈ d.sids.lookup r.sid, x ≠ (t, r.nonces) then pure ((.quiet, none), d) else
    let d := if (d.rids.lookup c).isNone then { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, t, r.nonces) :: d.sids } else d
    let n ← lateRuns; let y ← move (.reply c r p) o; let n' ← lateRuns
    let opened := if n < n' ∧ t matches .keygen _ then some n else none
    let d := { d with wides := d.wides ++ ((o.filter (·.2.2)).map fun o => ((o.1.i, o.1.s, o.2.1), opened)).toList }
    let no := code ((d.rids.lookup c).getD 0)
    pure (if n < n' then ((y, some n), { d with late := (n, no, (keyIn t).elim no (·.keyNo)) :: d.late, later := d.later ++ d.early[c]?.toList }) else ((y, none), d))
  | .next c r h, d => do
    let l ← stores; let y ← move (.online (.next c r ⟨fun _ => none, h, ∅⟩)); let l' ← stores
    pure (y, match l'.head?, d.late.lookup c with
      | some k, some x => if l.length < l'.length then { d with
          stored := { k.2 with runNo := x.1, keyNo := x.2 } :: d.stored, runs := d.runs ++ [(x.1, k.2.runNo)], keys := d.keys ++ [(x.2, k.2.keyNo)] } else d
      | _, _ => d)
  | .sign c ts msg, d => do
    let n ← lateRuns; let _ ← move (.online (.sign c ts msg)); let n' ← lateRuns
    pure (n, if n < n' then { d with later := d.later ++ d.later[c]?.toList } else d)
  | .abort c, d => (·, d) <$> move (.abort c)
  | .fall j, d => .ask (.inl (.fall j, none)) fun y => .ret (y.map (d.held same j), d)
def translate (same : Bool) : (x : Deed G) → Dict G → Calls G (x.Ans × Dict G)
  | .inl x, d => x.translate same d
  | .inr x, d => .ask (.inr x) fun y => .ret (y, d)
/-- The place in the game's list l of a share that stands for the sharing k, held by party i if one is named, and by a party outside F. -/
def Dict.place (d : Dict G) (same : Bool) (F : List (Party G)) (l : List (Party G × KeyInfo)) (i : Option (Party G)) (k : KeyInfo) : ℕ :=
  if k ∈ d.stored then l.findIdx fun x => decide (x.2 = d.key same k ∧ x.1 ∉ F ∧ ∀ j ∈ i, x.1 = j) else l.length

/-! ## The books -/
/-- The replies from round 2 on with their private parts and the hashes after them, newest first. -/
abbrev Path (G : Setup) := List (Broadcast G × (Bool → Party G → Vals) × Dig)
/-- A process that formed a message, the private part of the reply that it took, whether it stored a share, and all its replies. -/
structure Formed (G : Setup) where (seat : Seat G) (handed : Bool → Party G → Vals := 0) (wrote : Bool := false) (path : Path G := [])
structure Books (W : Gear G) where
  (log : Log (layered W)) (chest : Chest G) (desk : Party G → Desk G := fun _ => {})
  /-- The references of streams in key runs. -/
  (refs : List ((Dig × Party G × Party G) × PairStreams) := [])
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ)) := []) (base : List ((Dig × Party G) × Base G) := []) (dealt : List ((Dig × Party G) × Message G) := [])
  (formed : List ((Label × Dig × Party G) × Formed G) := []) (sent : List ((Dig × Party G) × Bytes) := []) (said : List ((Dig × Party G) × Message G) := [])
  (made : List (Option (Handle G) × Party G × Party G × Dig × Vals) := []) (fresh : List (Dig × Party G × Party G) := [])
  (left : List (Dig × Party G × Party G × Mark) := []) (pads : List ((Label × Mark × Dig × Party G) × Stream) := [])
  (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams)) := []) (phases : List ((Dig × Party G) × ℕ) := []) (stored : List Dig := [])
variable {W : Gear G}
abbrev Work (W : Gear G) := StateT (Books W) (Deeds G)
def aid (x : Aid G) : Deeds G x.Ans := .ask (.inr (.inl x)) .ret
def cell (c : Cell G) : Deeds G c.Ans := aid (.cell c)
def extra (c : Extra G) : Deeds G c.Ans := .ask (.inr (.inr c)) .ret
def deed (x : Step G) : Deeds G x.Ans := .ask (.inl x) .ret
variable (b : Books W)
/-- Run keys and seeds are read through the shelf. -/
def shelved : (c : Cell G) → Deeds G c.Ans | .key rid p => aid (.runKey rid p) | .seeds i s th => aid (.seedsOf i s th) | c => cell c
/-- A call of the adversary meets the keys that falls have shown, the streams that were set and the hashes of tags that have left. -/
def Books.ask : (x : Point G) → Deeds G x.Ans := b.chest.ask shelved extra true fun
  | .cover l y v i => (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v i))) pure
  | .markHash v j i y => if (v, j, i, y) ∈ b.left then cell (.markHash v j i) else cell (.base (.markHash v j i y))
  | x => aid (.ask x)
def Books.under (i j : Party G) (o : Option (Handle G)) (u : Keyed G) : Deeds G u.Ans := b.chest.under W shelved extra true b.ask i j o u
/-- The references of the streams between i and j. -/
def Books.ref (rid : Dig) (i j : Party G) : PairStreams × PairStreams := ((b.refs.lookup (rid, i, j)).getD 0, (b.refs.lookup (rid, j, i)).getD 0)
def Books.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (b.formed.lookup (l, v, j)).isSome
/-- Party j has sent on the hash v, with the name h for its key toward i. -/
def Books.Met (l : Label) (v : Dig) (j i : Party G) (h : Option (Handle G)) : Prop := ∃ x ∈ b.formed.lookup (l, v, j), x.seat.ring i = h
/-- The tag between i, which holds κ, and j: from i if out holds, and else to i. -/
def Books.mark (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Deeds G Mark :=
  let x := if out then (i, j) else (j, i); b.under i j (κ j) (.mark l x.1 x.2 v)
def Books.echo (i : Party G) (κ : Ring G) (j : Party G) (out : Bool) (v : Dig) (e : Vals) : Deeds G Mac :=
  let x := if out then (i, j) else (j, i); b.under i j (κ j) (.echo x.1 x.2 v e)
def Books.sum (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (s : Finset (Party G)) : Deeds G Mark :=
  total <$> (others s i).mapM fun j => b.mark i κ l j false v
section
variable [Bad]
/-- Each tag that i expects from a standing party of s under the names κ has left. -/
def Books.Out (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop := ∀ j ∈ s.erase i \ G.corrupt, b.Met l v j i (κ j)
def Books.Whole (l : Label) (v : Dig) (s : Finset (Party G)) : Prop :=
  ∀ j ∈ s \ G.corrupt, ∃ x ∈ b.formed.lookup (l, v, j), b.Out l v s j x.seat.ring
def Books.runKey (i : Party G) (κ : Ring G) (j : Party G) (rid : Dig) : Deeds G Dig :=
  if i ∈ G.corrupt ∨ j ∈ G.corrupt then b.under i j (κ j) (.run rid (pairOf i j))
  else if (b.failed.lookup (rid, i)).isSome then aid (.showKey rid (pairOf i j)) else pure 0
/-- The answers to a shadow, with the notes that the machines' calls leave. In a key run it holds the differences to the references. -/
def Books.mock (i : Party G) : (x : Wish G) → Chest G → Deeds G (x.Ans × Chest G)
  | .old _ (.ora z), s => (·, s) <$> deed (.ora z)
  | .old _ (.hash x), s => (fun y => (y, { s with seen := (.inl x, y) :: s.seen })) <$> cell (.base (.hash x))
  | .old _ (.nonce u), s => (fun y => (y, { s with seen := (.inr (.inl (i, u)), y) :: s.seen, vault := { s.vault with sources := (i, u) :: s.vault.sources } })) <$>
      cell (.nonce i u)
  | .old κ (.check j v e y), s => (·, s) <$>
      if j ∈ G.corrupt ∨ (κ j, j, i, v, e) ∈ b.made then (fun w => decide (y = w)) <$> b.echo i κ j false v e else pure false
  | .old κ (.due v S y), s => (·, s) <$> if b.Out .view v S i κ then (fun w => decide (y = w)) <$> b.sum i κ .view v S else pure false
  | .old κ (.expects v j y), s => (·, s) <$>
      if j ∈ G.corrupt ∨ b.Met .view v j i (κ j) then (fun w => decide (y = w)) <$> b.mark i κ .view j false v else pure false
  | .old κ (.runKey j rid), s => pure (0, if j ∈ G.corrupt then s else { s with names := s.names ++ [((rid, pairOf i j), κ j)] })
  | .old _ (.pub (.streams ..)), s | .old _ (.pub (.bindKey ..)), s | .old _ (.pub (.bindSeed ..)), s | .old _ (.pub (.dither ..)), s
  | .old _ (.seeds ..), s | .old _ (.tag ..), s => pure (0, s)
  | .old _ (.pub x), s => (·, s) <$> cell (.base x)
  | .old _ (.close ..), s => pure (([], [], []), s)
  | .wide u th, s => pure (0, { s with asked := (i, u, th) :: s.asked })
  | .cts c, s => (fun y => (y, { s with seen := (.inr (.inr c), y) :: s.seen })) <$> extra (.base (.cts c))
  | .send u t j, s => s.send W extra i u t j
  | .flow j h rid out, s => let x := if out then (i, j) else (j, i); let s := s.enter W i j h
    if j ∈ G.corrupt ∧ ¬ s.Noted i j h rid then do
      pure ((← b.ask (.streams (← b.under i j h (.run rid (pairOf i j))) x.1 x.2)) - (b.refs.lookup (rid, x)).getD 0, s)
    else let y := s.judge i j h rid; (·, y.2) <$> if y.1 then pure 0 else extra (.off h rid x.1 x.2)
def Books.mended (i : Party G) (a : Seat G) : Seat G := let p := a.proc; let y := b.said.lookup (p.th, i)
  { a with proc.memory := ⟨p.memory.batch.map (told y), fun k => (p.memory.phases k).map
      (told (if k = 0 then y else b.said.lookup ((p.phase (k - 1)).2, i)))⟩ }

/-! ## The steps -/
def setBase (rid : Dig) (j : Party G) (p : Base G) : Work W Unit := modify fun b => { b with base := ((rid, j), p) :: b.base }
def tagged (i : Party G) (κ : Ring G) (v : Dig) (echo : Finset (Party G)) (y : Message G) : Work W (Party G → Mac) := do
  let b ← get
  let tags ← if i ∈ echo then (each G.n fun j => b.echo i κ j true v (y.entry j) : Deeds G _) else pure 0
  set { b with said := ((v, i), y) :: b.said, made := (if i ∈ echo then (List.finRange G.n).map fun j => (κ j, i, j, v, y.entry j) else []) ++ b.made }
  pure tags
/-- The first process under an identifier that holds the key, or makes it, starts the runs of all parties. -/
def starting (a : Proc G) : Work W Unit := do
  let b ← get
  if (b.roots.lookup a.rid).isNone then
    (aid (.list a.rid (everyone a.t)) : Deeds G _)
    let l ← (honest (everyone a.t)).mapM fun j => ((fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j a.t) : Deeds G _)
    set { b with roots := (a.rid, a.t, fun j => (l.lookup j).getD (.inr 0)) :: b.roots }
/-- The run of party i takes the reply to round 1, once, with these streams. -/
def firstReply (i : Party G) (a : Proc G) (named : Names G) : Work W Unit := do
  let b ← get
  let some (t, root) := b.roots.lookup a.rid | pure ()
  let (none, .inl no) := (b.dealt.lookup (a.rid, i), root i) | pure ()
  let keyRun : Bool := ¬ t matches .batch ..
  let (y, _) ← (deed (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩ (some (a.sown i, a.rid, keyRun))) : Deeds G _)
  set { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders ∧ t.attempts ≠ 0, none, false, none⟩) :: b.base }
/-- Round 2 of a batch. -/
def dealing (i : Party G) (a : Seat G) : Work W (Word G) := do
  let p := a.proc; starting p; let b ← get
  let named ← (each G.n fun j => if j ∈ G.corrupt then do
    let k ← b.runKey i a.ring j p.rid; pure (some (← b.ask (.streams k i j), ← b.ask (.streams k j i))) else pure none : Deeds G _)
  firstReply i p named
  let y := ((← get).dealt.lookup (p.rid, i)).getD {}
  let u ← (places p.t i).mapM fun c => (aid (.bindSeed (p.sown i) c) : Deeds G _)
  let v ← (partners p.t i).mapM fun j => (if j ∈ G.corrupt then do aid (.ask (.bindKey (← b.runKey i a.ring j p.rid) p.rid (pairOf i j)))
    else aid (.bindKey p.rid (pairOf i j)) : Deeds G _)
  modify fun b => { b with said := ((p.th, i), y) :: b.said }
  pure (.deal y u v)
/-- The references toward fallen parties. -/
def Books.early (rid : Dig) (i : Party G) : Names G := fun k => if k ∈ G.corrupt then some (b.ref rid i k) else none
/-- Round 2 of a key run: the deal of the game plus the deal d of the shadow. -/
def greeting (i : Party G) (p : Proc G) (d : Message G) : Work W (Word G) := do
  if i ∈ p.t.parties then starting p; firstReply i p ((← get).early p.rid i)
  let y : Message G := { deal := (((← get).dealt.lookup (p.rid, i)).getD {}).deal + d.deal }
  modify fun b => { b with said := ((p.th, i), y) :: b.said }
  pure (.deal y [] [])
def marking (i : Party G) (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (x : Formed G) : Work W (List Mark × List Dig) := do
  let b ← get; let κ := x.seat.ring
  let give ← (others s i).mapM fun j => (b.mark i κ l j true v : Deeds G _)
  if ¬ b.Gave l v i then
    let new := ((others s i).filter fun j => j ∉ G.corrupt ∧ ¬ b.Met l v j i (κ j)).map (v, ·, i)
    let out := (((others s i).zip give).filter fun y => y.1 ∉ G.corrupt ∧ (v, i, y.1) ∈ b.fresh ∧ b.Met l v y.1 i (κ y.1)).map fun y => (v, i, y.1, y.2)
    set { b with formed := ((l, v, i), x) :: b.formed, fresh := new ++ b.fresh, left := out ++ b.left }
  let b ← get
  let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
    cell (.base (.markHash v j i (← b.mark i κ l j false v))) : Deeds G _) else pure []
  pure (give, hashes)
def opening (l : Label) (v : Dig) (s : Finset (Party G)) (j : Party G) (κ : Ring G) (m : Bytes) : Work W Unit := do
  let b ← get; let y ← b.sum j κ l v s; let c ← cell (.cover l v j)
  set { b with pads := ((l, y, v, j), shifted c (List.replicate 48 0 ++ m)) :: b.pads }
def Books.pad (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) (κ : Ring G) : Deeds G Stream := do
  let y ← b.sum i κ l v s; (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v i))) pure
/-- The message of party j in a key run. The echo after a write is empty. -/
def keyMessage (j : Party G) (x : Formed G) : Work W (Message G) := if x.wrote then pure {} else do
  let a := x.seat.proc; let r := a.past.headD {}
  firstReply j a ((← get).early a.rid j)
  let some p := (← get).base.lookup (a.rid, j) | pure {}
  if p.rounds then pure {} else
  match p.load with
  | some c => bodyOf <$> (deed (.next c r x.handed) : Deeds G _)
  | none => do
    let b ← get
    let named (k : Party G) := if k ∈ G.corrupt then a.memory.batch.map (·.own.streams k + b.ref a.rid j k) else none
    let (y, n) ← (deed (.reply p.no r ⟨named, x.handed, ∅⟩ (some (a.sown j, a.th, true))) : Deeds G _)
    setBase a.rid j { p with load := n }
    pure (bodyOf y)
/-- The message of party j, as in Sealed/Adaptive/Reduction for a batch. -/
def message (j : Party G) (x : Formed G) : Work W (Message G × Option (Option (Sown G × Dig))) := do
  let a := x.seat.proc; let b ← get; let r := a.past.headD {}; let salt := (a.past.getLastD {}).sid
  if ¬ a.t matches .batch .. then (·, none) <$> keyMessage j x else
  match b.failed.lookup (a.rid, j), b.base.lookup (a.rid, j) with
  | some keys, _ => do
    let d ← (if j ∈ a.t.rounders then nth <$> each 64 fun c => ditherAt j <$> aid (.dither (a.sown j) salt c) else pure 0 : Deeds G _)
    pure (a.memory.batch.elim {} fun y => y.log.head?.elim {} (·.1.body ⟨keys, y.own.received, d⟩), some none)
  | none, some p => match p.load with
    | some c => (bodyOf ·, none) <$> (deed (.next c r x.handed) : Deeds G _)
    | none => do
      let _ ← aid (.bindSeed (a.sown j) 0)
      let (y, n) ← (deed (.reply p.no r ⟨fun _ => none, x.handed, ∅⟩ (some (a.sown j, salt, false))) : Deeds G _)
      let drawn := p.drawn.getD (a.sown j, salt)
      setBase a.rid j { p with load := n, drawn := if y matches .sent _ then some drawn else p.drawn }
      pure (bodyOf y, some (some drawn))
  | none, none => pure ({}, none)
def plain (j : Party G) (x : Formed G) : Work W Bytes := do
  let a := x.seat.proc; let (y, o) ← message j x; let tags ← tagged j x.seat.ring a.th (echoOf a.memory) y
  let seeds ← (each 64 fun c => match y.seeds c, o with
    | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
    | some _, some none => aid (.showSeed (a.sown j) c)
    | _, _ => pure 0 : Deeds G _)
  pure (a.bytes j (formOf W) y seeds tags)
/-- The first write under an identifier. All honest parties that store take the reply in the game. -/
def storing (a : Proc G) (key : KeyInfo) : Work W Unit := do
  if a.rid ∉ (← get).stored then
    for j in honest (G.members key.committee) do
      let some c := ((← get).base.lookup (a.rid, j)).bind (·.load) | pure ()
      let _ ← (deed (.next c (a.past.headD {}) 0) : Deeds G _)
    modify fun b => { b with stored := a.rid :: b.stored }
/-- A sealed round. Each message whose key is now out opens. The tags of round 3 of a key run lie on empty entries, so they count from
the sending on. -/
def sealing (i : Party G) (x : Formed G) : Work W (Word G) := do
  let a := x.seat.proc; let v := a.th; let s := tagging a.t a.depth; let again := (← get).Gave .view v i
  let (give, hashes) ← marking i .view v s (¬ a.live) x
  if ¬ again then
    if ¬ a.t matches .batch .. ∧ a.depth = 2 then
      modify fun b => { b with made := (List.finRange G.n).map (fun j => (x.seat.ring j, i, j, v, 0)) ++ b.made }
    let b ← get
    for j in (honest s).erase i do
      let some y := b.formed.lookup (.view, v, j) | pure ()
      if b.Out .view v s j y.seat.ring ∧ (b.said.lookup (v, j)).isNone then opening .view v s j y.seat.ring (← plain j y)
    let body ← if b.Out .view v s i x.seat.ring then do
        let m ← plain i x
        pure (under (← (← get).pad .view v s i x.seat.ring) (List.replicate 48 0 ++ m))
      else (fun c => under c (List.replicate (48 + W.size a.t i a.past) 0)) <$> (cell (.cover .view v i) : Deeds G _)
    modify fun b => { b with sent := ((v, i), body) :: b.sent }
  pure (.sealed (give, hashes, ((← get).sent.lookup (v, i)).getD []))
def shownBy (j : Party G) (x : Seat G) : Work W Bytes := do
  let b ← get; let a := x.proc
  let seeds ← (places a.t j).mapM fun c => (if (b.failed.lookup (a.rid, j)).isSome then aid (.showSeed (a.sown j) c) else pure 0 : Deeds G _)
  pure (disclosure seeds (← (partners a.t j).mapM fun k => (b.runKey j x.ring k a.rid : Deeds G _)))
def ending (rid : Dig) (j : Party G) : Work W Unit := do
  let some p := (← get).base.lookup (rid, j) | pure ()
  let Response.disclosed keys d ← (deed (.abort p.no) : Deeds G (Response G)) | pure ()
  let _ ← (each G.n fun k => if k ∈ G.corrupt then pure () else do
    aid (.setStreams rid j k (keys k).1); aid (.setStreams rid k j (keys k).2) : Deeds G _)
  let _ ← ((p.drawn.filter fun _ => p.rounds).elim (pure 0) fun x => each 64 fun c => aid (.setDither x.1 x.2 c (d c)) : Deeds G _)
  modify fun b => { b with failed := ((rid, j), keys) :: b.failed }
def stopping (i : Party G) (x : Seat G) : Work W (Word G) := do
  let a := x.proc; let s := a.t.parties; let again := (← get).Gave .failed a.rid i
  let (give, hashes) ← marking i .failed a.rid s true { seat := x }
  let b ← get; let seat (j : Party G) := ((b.formed.lookup (.failed, a.rid, j)).map (·.seat)).getD x
  if b.Whole .failed a.rid s then
    if ¬ again then
      for j in honest s do ending a.rid j
      for j in (honest s).erase i do opening .failed a.rid s j (seat j).ring (← shownBy j (seat j))
    let m ← shownBy i x
    pure (.sealed (give, hashes, under (← (← get).pad .failed a.rid s i x.ring) (List.replicate 48 0 ++ m)))
  else
    let d ← (places a.t i).mapM fun c => (aid (.addSeeds (a.sown i) ((seat i).proc.sown i) c) : Deeds G _)
    let c ← cell (.cover .failed a.rid i)
    pure (.sealed (give, hashes, under c (List.replicate 48 0 ++ disclosure d ((partners a.t i).map fun _ => 0))))
def beginning (a : Proc G) (v : Dig) (request : List ℕ × Bytes) : Work W Unit :=
  for j in honest a.t.signers do
    let some p := (← get).base.lookup (a.rid, j) | pure ()
    let some c := p.load | pure ()
    if ¬ p.ready then
      let _ ← (deed (.next c (a.past.headD {}) 0) : Deeds G _); setBase a.rid j { p with ready := true }
    let n ← (deed (.sign c request.1 request.2) : Deeds G _)
    modify fun b => { b with phases := ((v, j), n) :: b.phases }
def speaking (i : Party G) (x : Seat G) (k : ℕ) (y : Broadcast G × (Bool → Party G → Vals)) : Work W (Word G) := do
  let a := x.proc
  let some run := a.memory.phases (k + 1) | pure .nothing
  let (v, th) := a.phase k
  if ((← get).phases.lookup (v, i)).isNone then beginning a v (run.transcript.past.getD 1 {}).request
  let b ← get
  let z ← (b.said.lookup (th, i)).elim (bodyOf <$> (deed (.next ((b.phases.lookup (v, i)).getD 0) y.1 y.2) : Deeds G _)) pure
  pure (.clear z (← tagged i x.ring th (run.log.head?.elim ∅ (·.1.echo)) z))
/-- The true word for the word of a shadow, which went from a to a' and stored under the public part key, if any. -/
def truly (i : Party G) (a a' : Seat G) (key : Option KeyInfo) : Given G → Word G → Work W (Word G)
  | .greet .., .deal d .. => greeting i a'.proc d
  | .layer (.first ..), .deal .. => dealing i a'
  | .layer (.reply r handed ..), .sealed _ => do
    key.elim (pure ()) (storing a'.proc)
    sealing i ⟨a', handed, key.isSome, (r, handed, a'.proc.th) :: ((← get).formed.lookup (.view, a.proc.th, i)).elim [] (·.path)⟩
  | .layer .stop, .sealed _ => stopping i a
  | .layer (.sign k _), .clear .. => (.clear {} ·) <$> tagged i a.ring (a'.proc.phase k).1 a.proc.t.signers {}
  | .layer (.online k x _), .clear .. => speaking i a' k
      (((a.proc.memory.phases (k + 1)).bind (·.log.head?)).elim ({}, 0) fun s => formed s.1 (only a.proc.t.signers x))
  | _, w => pure w
def stepping (i : Party G) (x : Command (types G Unit) ⊕ Order G) : Work W (Said G) := do
  let b ← get; let d := b.desk i
  let d := { d with procs := fun p => (d.procs p).map (b.mended i) }
  let ((y, d'), s) ← ((d.step W i x).serve (b.mock i) b.chest : Deeds G _)
  set { b with desk := update b.desk i d', chest := s }
  match x, y.word with
  | .inr (.give p z), w => match d.procs p, d'.procs p with
    | some a, some a' => (fun w => { y with word := w }) <$> truly i a a' y.stored z w
    | _, _ => pure y
  | _, _ => pure y

/-! ## A fall -/
/-- The streams and dithers of batches that the fall of j shows are set, and its listed run keys toward standing parties are shown. -/
def settling (j : Party G) (y : Held G) : Deeds G Unit := do
  for (rid, t, _) in b.roots.filter fun r => j ∈ r.2.1.parties ∧ r.2.1 matches .batch .. do
    let some row := y.rows rid | pure ()
    for k in honest t.parties do
      aid (.setStreams rid j k (row k).1); aid (.setStreams rid k j (row k).2); let _ ← aid (.showKey rid (pairOf j k))
    let some p := b.base.lookup (rid, j) | pure ()
    let _ ← (p.drawn.filter fun _ => p.rounds).elim (pure 0) fun x => each 64 fun c => aid (.setDither x.1 x.2 c (y.dither p.no c))
end
/-- The true streams between j and k in a key run: those of the game if it has drawn them for two parties of the run. -/
def Books.shown (j : Party G) (y : Held G) (rid : Dig) (k : Party G) : Deeds G (PairStreams × PairStreams) :=
  match (y.rows rid).filter fun _ => ∃ r ∈ b.roots.lookup rid, k ∈ everyone r.1 with
  | some row => pure (row k) | none => do pure (← extra (.flow rid j k), ← extra (.flow rid k j))
def calmly (κ : Party G → PairStreams × PairStreams) : (x : Need G) → Deeds G x.Ans
  | .ora z => deed (.ora z) | .stream _ j out => pure (if out then (κ j).1 else (κ j).2) | .tag .. => pure 0 | .check .. => pure true
/-- The inner steps of a batch, again. -/
def rerun (W : Gear G) (j : Party G) (l : Shares G) (κ : Party G → PairStreams × PairStreams) (d : Sessions.Coins G) (t : Task G) :
    Path G → Deeds G (Out G × Memory G)
  | [] => (step (V := Unit) (formOf W).level j l 0 {} 0 (.inl (.other (.task t)))).via (calmly κ)
  | e :: H => if e.1.request.1 ≠ [] then pure ((.quiet, 0), {}) else do
      (step (V := Unit) (formOf W).level j l (if H = [] then d else 0) (← rerun W j l κ d t H).2 0 (.inr (.reply e.1 e.2.1 0))).via (calmly κ)
/-- The inner steps of a key run, again. -/
def rerunKey (j : Party G) (a : Proc G) (share : Vals) (κ : Party G → PairStreams × PairStreams) (wide : Dig → Deeds G (Fin 4 → Stream)) : Path G → Deeds G (Moved G)
  | [] => (fun y => (y.1, y.2, none)) <$> (dealt j a.t).via (calmly κ)
  | e :: H => do
    let y ← rerunKey j a share κ wide H
    if ∀ m, y.1.1 ≠ .sent m then pure ((.quiet, 0), {}, none) else
    let w ← if a.t matches .keygen _ ∧ commits y.2.1 then wideOf <$> wide e.2.2 else pure 0
    (replied j a.t y.2.1 share a.rid w e.1 e.2.1 0).via (calmly κ)
/-- The streams behind the wide integers of fallen party j: they give the integers that the game has shown, if it drew them. -/
def Held.behind (y : Held G) (j : Party G) (u : Source) (th : Dig) : Deeds G (Fin 4 → Stream) :=
  (y.wide u th).elim (extra (.wide j u th)) fun w => extra (.given j u th w)
/-- The bytes that fallen party j sealed in the record x, where shown is what its fall showed. -/
def truth (j : Party G) (shown : Held G) (x : Formed G) (l : Label) : Deeds G Bytes := do
  let a := x.seat.proc; let batch : Bool := a.t matches .batch ..; let key (k : Party G) := b.under j k (x.seat.ring k) (.run a.rid (pairOf j k))
  let seeds ← if batch then aid (.seedsOf j a.source a.first) else pure 0
  if l matches .failed then pure (disclosure ((places a.t j).map seeds) (← (partners a.t j).mapM key)) else
  let κ ← each G.n fun k => let h := x.seat.ring k
    if ¬ batch ∧ b.chest.Noted j k h a.rid then (b.ref a.rid j k + ·) <$> if b.chest.truth.lookup (a.rid, pairOf j k) = some h then pure 0 else do
      pure (← extra (.off h a.rid j k), ← extra (.off h a.rid k j))
    else do let y ← key k; pure (← b.ask (.streams y j k), ← b.ask (.streams y k j))
  let v := (keyIn a.t).elim 0 fun k => if j ∈ a.t.parties then shown.share k else 0
  let y ← if batch then do
      let salt := (a.past.getLastD {}).sid
      let d : Sessions.Coins G ← if j ∈ a.t.rounders then (fun v _ => v) <$> each 64 fun c => ditherAt j <$> aid (.ask (.dither (seeds c) a.rid salt j c)) else pure 0
      rerun W j ((keyIn a.t).toList.map (j, ·, v)) κ d a.t (x.path.take 32)
    else (fun y => (y.1, y.2.1)) <$> rerunKey j a v κ (shown.behind j a.source) (x.path.take 32)
  let m := bodyOf y.1.1
  pure (a.bytes j (formOf W) m seeds (← if j ∈ echoOf y.2 then each G.n fun k => b.echo j x.seat.ring k true a.th (m.entry k) else pure 0))
/-- The parties among which the record x was sealed. -/
def among (x : Formed G) : Label → Finset (Party G) | .view => tagging x.seat.proc.t x.seat.proc.depth | .failed => x.seat.proc.t.parties
/-- The key of the record z is out, and for a disclosure the keys of all standing parties are. -/
def Books.Free [Bad] (z : (Label × Dig × Party G) × Formed G) : Prop := match z.1.1 with
  | .view => b.Out .view z.1.2.1 (among z.2 .view) z.1.2.2 z.2.seat.ring | .failed => b.Whole .failed z.1.2.1 (among z.2 .failed)
/-- Party j falls. The steps read the fallen parties before the fall (old) and after it (new). -/
def falling (j : Party G) : Work W (Option (Store G)) := do
  let b ← get; let old := Bad.of b.chest.vault.fallen.toFinset
  let some y ← (deed (.fall j) : Deeds G _) | pure none
  (@settling G W b old j y : Deeds G _); (aid (.fall j) : Deeds G _)
  let refs ← ((b.chest.flowing j).mapM fun x => (fun r => [((x.1, j, x.2.1), r.1), ((x.1, x.2.1, j), r.2)]) <$> b.shown j y x.1 x.2.1 : Deeds G _)
  let s ← (b.chest.fell shelved extra true j (b.shown j y) (y.behind j) : Deeds G _)
  let new := Bad.of s.vault.fallen.toFinset; let b := { b with chest := s, refs := b.refs ++ refs.flatten }
  let out ← ((b.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).mapM fun z => (b.formed.find? (·.1.2 = (z.1, z.2.2))).elim (pure []) fun x =>
    (fun w => [(z.1, z.2.1, z.2.2, w)]) <$> b.mark z.2.2 x.2.seat.ring x.1.1 z.2.1 false z.1 : Deeds G _)
  set { b with left := out.flatten ++ b.left }
  let shut := b.formed.filter fun z => ¬ @Books.Free G W b old z
  for z in shut.filter (·.1.2.2 = j) do opening z.1.1 z.1.2.1 (among z.2 z.1.1) j z.2.seat.ring (← (truth b j y z.2 z.1.1 : Deeds G _))
  let ripe := shut.filter fun z => z.1.2.2 ∉ s.vault.fallen ∧ @Books.Free G W b new z
  for z in ripe.filter (·.1.1 matches .failed) do @ending G W new z.1.2.1 z.1.2.2
  for z in ripe do opening z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 z.2.seat.ring (← match z.1.1 with
    | .view => @plain G W new z.1.2.2 z.2 | .failed => @shownBy G W new z.1.2.2 z.2.seat)
  pure (some (s.store W j))

/-! ## The layers -/
/-- The answer to a move. A fall shows the store of the start alone. -/
def inFront : (x : Threshold.Move (layered W)) → Books W → Deeds G (x.Reply × Books W)
  | .oracle (.inl (.inl z)), b => (·, b) <$> deed (.ora z)
  | .oracle (.inl (.inr x)), b => (·, b) <$> b.ask x
  | .oracle (.inr x), b => (·, b) <$> b.chest.more extra x
  | .step i run x, b => letI := Bad.of b.chest.vault.fallen.toFinset
    if ¬ b.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ b.log.Started i run t) then
      (fun y => (some (y.1, []), { y.2 with log := b.log.add (.step i run x y.1 []) })) <$> (stepping i x).run b
    else pure (none, b)
  | .corrupt j, b => if b.log.Corrupt j then pure (none, b) else
      (fun y => (y.1.map (·, {}), { y.2 with log := b.log.add (.corrupt j) })) <$> (falling j).run b
  | .ideal c j, b => pure (if ∀ i ∈ c, b.log.Corrupt i then some (publicKeys W b.chest.ring.seeds j) else none, b)
abbrev Start (W : Gear G) := (types G Unit).Pub × (Party G → Option (layered W).State)
def atFirst (W : Gear G) : Deeds G (Start W × Books W) := do
  let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
  pure ((([], ()), fun _ => none), { log := ⟨([], ()), []⟩, chest := { vault := { keys := k }, ring := { seeds := x } } })
/-- The books, with their moves in the words of the game. -/
def first (W : Gear G) (same : Bool := false) : Calls G (Start W × Books W × Dict G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve (translate same) {}
def front (x : Threshold.Move (layered W)) (s : Books W × Dict G) (same : Bool := false) : Calls G (x.Reply × Books W × Dict G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (inFront x s.1).serve (translate same) s.2
def route : (x : Call G) → Shelf G → Prog (Act G ⊕ Cell G ⊕ Extra G) (Two Act.Reply (Two Cell.Ans Extra.Ans)) (x.Ans × Shelf G)
  | .inl x, u => .ask (.inl x.1) fun y => .ret (y, u)
  | .inr (.inl x), u => (x.serve u).via fun c => .ask (.inr (.inl c)) .ret
  | .inr (.inr c), u => .ask (.inr (.inr c)) fun y => .ret (y, u)
/-- The output in the game, from the adversary's output and the places of shares. -/
abbrev Pick (G : Setup) (α : Type) := α → (Option (Party G) → KeyInfo → ℕ) → Win
def forging (G : Setup) : Pick G Claim := fun f place => .forged (place none f.1) f.2.1 f.2.2
def naming (G : Setup) : Pick G (Guess G) := fun
  | .key k s, place => .key (place none k) s | .modP i k x, place => .shareModP (place (some i) k) x | .modQ i k y, place => .shareModQ (place (some i) k) y
def last (pick : Pick G α) (a : α) (s : Books W × Dict G) (same : Bool := false) : Calls G Win :=
  (fun l => pick a (s.2.place same s.1.chest.vault.fallen l)) <$> stores
/-- The reduction for an adversary to which a fall shows the store of the start alone. -/
def bare (W : Gear G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Act.Reply (G := G)) Win where
  σ := (Books W × Dict G) × Shelf G
  Z := Cell G ⊕ Extra G
  V := Two Cell.Ans Extra.Ans
  ν := laws Cell.law Extra.law
  first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (first W).serve route {}
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
  last a s := Prod.fst <$> (last pick a s.1).serve route s.2
/-- The state of machine i that started with the store s, after the inputs l, newest first. -/
def redo (W : Gear G) (i : Party G) (s : Store G) : List (Command (types G Unit) ⊕ Order G) →
    Prog (Threshold.Move (layered W) ⊕ Empty) (Two Threshold.Move.Reply Nothing) (Store G × Desk G)
  | [] => pure (s, {})
  | x :: l => do Prod.snd <$> (running W i (← redo W i s l) x).via fun z => .ask (.inl (.oracle z)) .ret
/-- The outer layer notes the steps, and forms the state of a machine that falls. -/
def replayer (W : Gear G) (α : Type) :
    Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α (Start W) (Threshold.Move.Reply (S := layered W)) α where
  σ := List (Party G × (Command (types G Unit) ⊕ Order G))
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, [])
  host
    | .step i run x, s => .ask (.inl (.step i run x)) fun y => .ret (y, if y.isSome then (i, x) :: s else s)
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => y.elim (.ret (none, s)) fun y =>
        (fun d => (some d, s.filter (·.1 ≠ i))) <$> redo W i y.1 ((s.filter (·.1 = i)).map (·.2))
    | x, s => .ask (.inl x) fun y => .ret (y, s)
  last a _ := pure a
/-- The reduction. -/
def unlayer (W : Gear G) (pick : Pick G α) := (replayer W α).comp (bare W pick)
end MoulinMajority.Adaptive.Sealed.Keys
