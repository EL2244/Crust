import MoulinHelped.Sealed.OnBytes.Reduction
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Process
import MoulinHelped.LateNames.Model.Game
/-! # The reduction for key runs, batches and online phases to the game with late names

The books work as in `OnBytes/Reduction`, with six additions. Tags lie under the name of their key, so the message of a party opens
once each other honest party of the round has sent on the same hash under the same name. In a key run the game deals on streams 0 with
corrupt parties. A shadow holds the true streams with corrupt parties and a uniform difference under each changed ciphertext, so its
deal is added to the game's, and its streams are named when its message of round 3 opens. When a process first passes the reply
before a write, all honest parties that store take this reply in the game. A last layer (`translate`) maps the numbers in public
parts of shares to those of the game. Toward a corrupt party a shadow gets coins, encapsulates under the key that its start lists, and reads its half of the pair key under that secret.
The deposit and the phases of four rounds work as in `OnBytes/Reduction`, with the pads toward corrupt
parties under the names of their keys. An old party of a resharing makes no move in the game after its message of round 4.
From the reply to round 6 of a resharing on, no old party tags, so copies of new parties can pass on several hashes. The game then takes the
entries of new parties alone, once for each party and round, and the books repeat the message on the other hashes. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The oracle as the adversary reads it, nonces, the strings that stand for sealed messages, hashes of tags
that have not left, the names of run keys and seeds with the values under them, pads of honest pairs by context and, for the
deposit, by identifier, the strings of four rounds, and the part of a stream under a run key that no step reads. -/
inductive Cell (G : Setup)
  | base (x : Spot G) | nonce (i : Party G) (s : Source) | cover (l : Label) (v : Dig) (i : Party G) | markHash (v : Dig) (a b : Party G)
  | key (rid : Dig) (p : Party G × Party G) | bindKey (owner rid : Dig) (p : Party G × Party G) | streams (rid : Dig) (a b : Party G)
  | seeds (i : Party G) (s : Source) (th : Dig) | bindSeed (x : Sown G) (c : Fin 64) | dither (x : Sown G) (salt : Dig) (c : Fin 64)
  | pad (v : Dig) (p : Party G × Party G) | lane (rid : Dig) (p : Party G × Party G) | string (v : Dig) (i : Party G) | spare (rid : Dig) (a b : Party G)
abbrev Cell.Ans : Cell G → Type
  | base x => x.Ans | cover .. => Stream | bindKey .. | bindSeed .. => Bind
  | streams .. => PairStreams | seeds .. => Fin 64 → Dig | dither .. => Eight | pad .. | lane .. | string .. | spare .. => Lane | _ => Dig
def Cell.law : (c : Cell G) → PMF c.Ans
  | base x => x.law | dither .. => unif _
  | nonce .. => unif _ | cover .. => unif _ | markHash .. => unif _ | key .. => unif _
  | bindKey .. => unif _ | streams .. => unif _ | seeds .. => unif _ | bindSeed .. => unif _
  | pad .. => unif _ | lane .. => unif _ | string .. => unif _ | spare .. => unif _
/-- Read a private oracle; answer a call of the adversary under a run key or a seed; bind, show or expand a run key of an honest pair
or a seed; add two seeds of one place; set the streams that the game has shown; and draw streams that give a dither that it has shown. -/
inductive Aid (G : Setup)
  | cell (c : Cell G) | ask (x : Spot G) | bindKey (rid : Dig) (p : Party G × Party G) | showKey (rid : Dig) (p : Party G × Party G)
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
/-- A released seed with the value y, of a party with the index n at place c. -/
def Shelf.seed (y : Dig) (n : ℕ) (c : Fin 64) : Option (Sown G) :=
  (u.sown.find? fun z => G.point z.1.i = n ∧ z.2 c = y ∧ (z.1.i, z.1.rid, c) ∈ u.released).map (·.1)
/-- No other session has these seeds. -/
def Shelf.Free (x : Sown G) : Prop := ∀ z ∈ u.sown, (z.1.i, z.1.s, z.1.th) = (x.i, x.s, x.th) → z.1 = x
/-- A call meets the values under a name once the name is released. -/
def Shelf.ask : (x : Spot G) → Cells G x.Ans
  | .streams rk n => (u.keys.find? fun z => z.2.2 = rk ∧ z.2.1 = pairOf z.2.1.1 z.2.1.2 ∧ (n = nums none ∅ z.2.1.1 z.2.1.2 ∨ n = nums none ∅ z.2.1.2 z.2.1.1)).elim
      (read (.base (.streams rk n))) fun z => let y := if n = nums none ∅ z.2.1.1 z.2.1.2 then z.2.1 else z.2.1.swap
      (u.streams.lookup (z.1, y)).elim (read (.streams z.1 y.1 y.2)) pure
  | .bindKey rk rid n => (u.keys.find? fun z => z.2.2 = rk ∧ n = nums none ∅ z.2.1.1 z.2.1.2).elim (read (.base (.bindKey rk rid n))) fun z => read (.bindKey z.1 rid z.2.1)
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

/-- Further private oracles: the further points as the adversary reads them, tags under the name of a key, the ciphertexts of honest
parties (their coins, toward a corrupt party) and of the KEM, its secrets, the true streams of a key run and the differences to them, the streams of wide integers, run keys
under the name of a key, the halves of pair keys, pads under the name of a key with the differences to the first pad of a context, and the keys of wide integers. The
proof alone reads the true streams, the streams of wide integers, the run keys and the pads under names. -/
inductive Extra (G : Setup)
  | base (x : More G) | echo (h : Option (Handle G)) (a b : Party G) (n : Labels G) (v : Dig) (e : Tagged)
  | mark (h : Option (Handle G)) (l : Label) (a b : Party G) (n : Labels G) (v : Dig) | sent (i : Party G) (s : Source) (t : Deal G) (j : Party G)
  | made (j : Party G) (coins : Short) | secret (j : Party G) (c : Ct) | flow (rid : Dig) (a b : Party G)
  | off (h : Option (Handle G)) (rid : Dig) (a b : Party G) | wide (i : Party G) (s : Source) (th : Dig)
  | run (h : Option (Handle G)) (rid : Dig) (p : Party G × Party G) (n : Labels G) | half (a b : Party G) (h : Handle G)
  | pad (h : Option (Handle G)) (v : Dig) (p : Party G × Party G) (n : Labels G) | slip (h : Option (Handle G)) (v : Dig) (p : Party G × Party G)
  | source (i : Party G) (s : Source) (th : Dig)
abbrev Extra.Ans : Extra G → Type
  | base x => x.Ans | echo .. => Mac | mark .. => Mark | sent .. | made .. => Ct | secret .. => Short | flow .. | off .. => PairStreams
  | wide .. => Fin 4 → Stream | run .. | half .. | source .. => Dig | pad .. | slip .. => Lane
def Extra.law : (c : Extra G) → PMF c.Ans
  | base x => x.law | echo .. => unif _ | mark .. => unif _ | sent .. => unif _ | made .. => unif _ | secret .. => unif _
  | flow .. => unif _ | off .. => unif _ | wide .. => unif _ | run .. => unif _ | half .. => unif _ | source .. => unif _
  | pad .. => unif _ | slip .. => unif _
/-- What the draws of a move stand for: in a batch the seeds and the salt, and in a key run (true) the draw and the present hash, with the identifier in place
of the salt or the hash at the reply to round 1. The game reads
neither, and the proof does. -/
abbrev Context (G : Setup) := Option (Sown G × Dig × Bool)
abbrev Call (G : Setup) := (Move G × Context G) ⊕ Aid G ⊕ Extra G
abbrev Call.Ans : Call G → Type := Two (fun x => x.1.Reply) (Two Aid.Ans Extra.Ans)
abbrev Calls (G : Setup) := Prog (Call G) Call.Ans
def move (x : Move G) (o : Context G := none) : Calls G x.Reply := .ask (.inl (x, o)) .ret
def lateRuns : Calls G ℕ := (·.2.1.length) <$> move (.online .look)
def stores : Calls G (List (Party G × KeyInfo)) := (·.2.2) <$> move (.online .look)

/-! ## Moves with the numbers of this scheme -/
/-- Call an oracle, start a run, give a reply before or after the commit point, open a phase of six rounds, end a batch, open a phase of four
rounds, give it a reply, or test a verdict. -/
inductive Step (G : Setup)
  | ora (z : Ora) | start (j : Party G) (t : Task G) | reply (c : ℕ) (r : Broadcast G) (p : Private G) (o : Context G)
  | next (c : ℕ) (r : Broadcast G) (h : Bool → Party G → Vals) | sign (c : ℕ) (ts : List ℕ) (msg : Bytes) | abort (c : ℕ)
  | fast (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) | onward (c : ℕ) (r : Broadcast G) (x : Vals) | test (c : ℕ) (r : Broadcast G)
/-- A start and a reply give the number of the run that they open, if any. -/
abbrev Step.Ans : Step G → Type
  | ora z => z.Ans | start .. => Option ℕ | reply .. => Response G × Option ℕ | sign .. => ℕ | fast .. => ℕ × Response G | test .. => Bool
  | _ => Response G
abbrev Deed (G : Setup) := Step G ⊕ Aid G ⊕ Extra G
abbrev Deed.Ans : Deed G → Type := Two Step.Ans (Two Aid.Ans Extra.Ans)
abbrev Deeds (G : Setup) := Prog (Deed G) Deed.Ans
/-- The task and the identifier of each run, the task and nonces of each identifier, the two numbers that a later run stores under, the
public parts stored so far, and the game's numbers for them. -/
structure Dict (G : Setup) where
  (tasks : List (ℕ × Task G) := []) (rids : List (ℕ × Dig) := []) (sids : List (Dig × Task G × (Party G → ℕ ⊕ ℕ)) := [])
  (late : List (ℕ × ℕ × ℕ) := []) (stored : List KeyInfo := []) (runs keys : List (ℕ × ℕ) := [])
/-- The public part as the game names it. With same the numbers stay, which serves the proof alone. -/
def Dict.key (d : Dict G) (same : Bool) (k : KeyInfo) : KeyInfo :=
  if same then k else { k with runNo := (d.runs.lookup k.runNo).getD 0, keyNo := (d.keys.lookup k.keyNo).getD 0 }
def Dict.task (d : Dict G) (same : Bool) : Task G → Task G
  | .batch S key K => .batch S (d.key same key) K | .reshare S key ρ => .reshare S (d.key same key) ρ | t => t
/-- A run starts only on a stored sharing, and an identifier serves one task and one list of nonces. -/
def Step.translate (same : Bool) : (x : Step G) → Dict G → Calls G (x.Ans × Dict G)
  | .ora z, d => (·, d) <$> move (.online (.ora z))
  | .start j t, d => if ∀ k ∈ keyIn t, k ∈ d.stored then do
      let c ← move .look; let _ ← move (.start j (d.task same t)); let c' ← move .look
      pure (if c.2 < c'.2 then (some c.2, { d with tasks := (c.2, t) :: d.tasks }) else (none, d))
    else pure (none, d)
  | .reply c r p o, d => do
    let some t := d.tasks.lookup c | pure ((.quiet, none), d)
    if (d.rids.lookup c).isNone ∧ ∃ x ∈ d.sids.lookup r.sid, x ≠ (t, r.nonces) then pure ((.quiet, none), d) else
    let d := if (d.rids.lookup c).isNone then { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, t, r.nonces) :: d.sids } else d
    let n ← lateRuns; let y ← move (.reply c r p) o; let n' ← lateRuns
    let no := code ((d.rids.lookup c).getD 0)
    pure (if n < n' then ((y, some n), { d with late := (n, no, (keyIn t).elim no (·.keyNo)) :: d.late }) else ((y, none), d))
  | .next c r h, d => do
    let l ← stores; let y ← move (.online (.next c r ⟨fun _ => none, h, ∅⟩)); let l' ← stores
    pure (y, match l'.head?, d.late.lookup c with
      | some k, some x => if l.length < l'.length then { d with
          stored := { k.2 with runNo := x.1, keyNo := x.2 } :: d.stored, runs := d.runs ++ [(x.1, k.2.runNo)], keys := d.keys ++ [(x.2, k.2.keyNo)] } else d
      | _, _ => d)
  | .sign c ts msg, d => do let n ← lateRuns; let _ ← move (.online (.sign c ts msg)); pure (n, d)
  | .abort c, d => (·, d) <$> move (.abort c)
  | .fast c ts msg x, d => do let n ← lateRuns; let y ← move (.online (.fastSign c ts msg x)); pure ((n, y), d)
  | .onward c r x, d => (·, d) <$> move (.online (.fastNext c r x))
  | .test c r, d => (fun x : MoulinHelped.Step => (!x matches .commit, d)) <$> move (.online (.peek c r))
def translate (same : Bool) : (x : Deed G) → Dict G → Calls G (x.Ans × Dict G)
  | .inl x, d => x.translate same d
  | .inr x, d => .ask (.inr x) fun y => .ret (y, d)
/-- It names a share in the game that stands for the sharing of the forgery. -/
def Dict.last (d : Dict G) (same : Bool) (f : Claim) : Calls G Win := (fun l => Win.forged
  (if f.1 ∈ d.stored then l.findIdx fun x => decide (x.2 = d.key same f.1) else l.length) f.2.1 f.2.2) <$> stores

/-! ## The books -/
/-- A process that formed a message, the private part of the reply that it took, and whether it stored a share. -/
structure Formed (G : Setup) where (seat : Seat G) (handed : Bool → Party G → Vals := 0) (wrote : Bool := false)
structure Books (W : Wire G) where
  (log : Log (layered W)) (shown : List ((Party G × Party G) × Dig)) (desk : Party G → Desk G := fun _ => {})
  /-- Who made which ciphertext, the secrets that the adversary got, and the nonces drawn. -/
  (knows : List (Option (Party G) × Party G × Ct) := []) (learnt : List ((Party G × Ct) × Short) := []) (drawn : List ((Party G × Dig × Task G × List Bytes) × Source × Bytes × Bytes) := [])
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ)) := []) (base : List ((Dig × Party G) × Base G) := []) (dealt : List ((Dig × Party G) × Message G) := [])
  (formed : List ((Label × Dig × Party G) × Formed G) := []) (sent : List ((Dig × Party G) × Bytes) := []) (said : List ((Dig × Party G) × Message G) := [])
  (made : List (Option (Handle G) × Party G × Party G × Dig × Tagged) := []) (fresh : List (Dig × Party G × Party G) := [])
  (left : List (Dig × Party G × Party G × Mark) := []) (pads : List ((Label × Mark × Dig × Party G) × Stream) := [])
  (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams)) := []) (phases : List ((Dig × Party G) × ℕ) := []) (stored : List Dig := [])
  /-- In four rounds, as in Sealed/Reduction. -/
  (spoke : List ((Dig × Party G) × Seat G × ℕ × Dig × Vals) := []) (gap : List (Dig × Vals) := []) (waiting : List ((Dig × Party G) × ℕ) := [])
  (passed : List ((Dig × Party G) × Vals) := [])
  /-- The messages of rounds 7 and 8 of a resharing, by identifier, party and number of replies. -/
  (tail : List ((Dig × Party G × ℕ) × Message G) := [])
variable {W : Wire G}
abbrev Act (W : Wire G) := StateT (Books W) (Deeds G)
def aid (x : Aid G) : Deeds G x.Ans := .ask (.inr (.inl x)) .ret
def cell (c : Cell G) : Deeds G c.Ans := aid (.cell c)
def extra (c : Extra G) : Deeds G c.Ans := .ask (.inr (.inr c)) .ret
def deed (x : Step G) : Deeds G x.Ans := .ask (.inl x) .ret
variable (b : Books W)
/-- The key of honest party i toward corrupt party j. -/
def Books.key (i j : Party G) : Option (Handle G) → Deeds G Dig
  | none => pure ((b.shown.lookup (pairOf i j)).getD 0)
  | some h => do
    let u ← extra (.base (.half h.1.2 i j h.bare)); let v ← extra (.half j i h.bare)
    pure fun k => u k ^^^ v k
def Books.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (b.formed.lookup (l, v, j)).isSome
/-- Party j has sent on the hash v, with the name h for its key toward i. -/
def Books.Met (l : Label) (v : Dig) (j i : Party G) (h : Option (Handle G)) : Prop := ∃ x ∈ b.formed.lookup (l, v, j), x.seat.ring i = h
/-- Each tag that i expects from an honest party of s under the names κ has left. -/
def Books.Out (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop := ∀ j ∈ s.erase i \ G.corrupt, b.Met l v j i (κ j)
def Books.Whole (l : Label) (v : Dig) (s : Finset (Party G)) : Prop :=
  ∀ j ∈ s \ G.corrupt, ∃ x ∈ b.formed.lookup (l, v, j), b.Out l v s j x.seat.ring
/-- The tag between i, which holds κ, and j: from i if out holds, and else to i. -/
def Books.mark (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Deeds G Mark :=
  let x := if out then (i, j) else (j, i)
  if j ∈ G.corrupt then do cell (.base (.keyed (← b.key i j (κ j)) (.mark l (nums (κ j) κ.new x.1 x.2) v)))
  else extra (.mark (κ j) l x.1 x.2 (nums (κ j) κ.new x.1 x.2) v)
def Books.echo (i : Party G) (κ : Ring G) (j : Party G) (out : Bool) (v : Dig) (e : Tagged) : Deeds G Mac :=
  let x := if out then (i, j) else (j, i)
  if j ∈ G.corrupt then do cell (.base (.keyed (← b.key i j (κ j)) (.echo (marks (κ j) κ.new x.1 x.2) v e)))
  else extra (.echo (κ j) x.1 x.2 (marks (κ j) κ.new x.1 x.2) v e)
def Books.runKey (i : Party G) (κ : Ring G) (j : Party G) (rid : Dig) : Deeds G Dig :=
  if j ∈ G.corrupt then do cell (.base (.keyed (← b.key i j (κ j)) (.run rid (rising (κ j) κ.new (pairOf i j)))))
  else if (b.failed.lookup (rid, i)).isSome then aid (.showKey rid (pairOf i j)) else pure 0
def Books.sum (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (s : Finset (Party G)) : Deeds G Mark :=
  total <$> (others s i).mapM fun j => b.mark i κ l j false v
/-- The part of the pad of party i that comes from corrupt parties. -/
def Books.known (i : Party G) (κ : Ring G) (v : Dig) (s : Finset (Party G)) : Deeds G Vals :=
  padOf i s fun j => if j ∈ G.corrupt then do cell (.base (.keyed (← b.key i j (κ j)) (.pad v (marks none ∅ (pairOf i j).1 (pairOf i j).2)))) else pure 0
/-- The name h of the key of i toward honest j is the true one: a stored or spare key, or one on the ciphertext of the draw behind j's nonce. -/
def Books.truth (i j : Party G) (t : Task G × List Bytes) (nonces : Party G → Dig) (h : Option (Handle G)) : Deeds G Bool :=
  if j ∉ mates i t.1 then pure true else match h, b.drawn.lookup (j, nonces j, t) with
    | some h, some s => (fun c => decide (c = h.from j i)) <$> extra (.sent j s.1 ⟨t.1, t.2, W.keyIn (listing t.1 s.2 i) i⟩ i)
    | _, _ => pure false
/-- The answers to a shadow. In a key run on the task t with these nonces, it holds the differences to the streams of the game. -/
def Books.mock (i : Party G) (t : Task G × List Bytes) (nonces : Party G → Dig) : (x : Wish G) → Deeds G x.Ans
  | .old _ (.ora z) => deed (.ora z)
  | .old _ (.hash x) => cell (.base (.hash x.raw))
  | .old _ (.nonce s) => cell (.nonce i s)
  | .old κ (.check j v e y) => if j ∈ G.corrupt ∨ (κ j, j, i, v, e) ∈ b.made then (fun w => decide (y = w)) <$> b.echo i κ j false v e else pure false
  | .old κ (.due v s y) => if b.Out .view v s i κ then (fun w => decide (y = w)) <$> b.sum i κ .view v s else pure false
  | .old κ (.expects v j y) => if j ∈ G.corrupt ∨ b.Met .view v j i (κ j) then (fun w => decide (y = w)) <$> b.mark i κ .view j false v else pure false
  | .old _ (.pub (.streams ..)) | .old _ (.pub (.bindKey ..)) | .old _ (.pub (.bindSeed ..)) | .old _ (.pub (.dither ..))
  | .old _ (.seeds ..) | .old _ (.runKey ..) | .old _ (.tag ..) | .wide .. => pure 0
  | .old κ (.pub x) => unspot i κ x <$> cell (.base (spot i κ x))
  | .old _ (.close ..) => pure ([], [], [])
  | .old _ (.deposit ..) | .old _ (.padded ..) => pure 0
  | .old _ (.verdict v s n _ y) => match b.gap.lookup v, b.passed.lookup (v, i), b.waiting.lookup (v, i) with
    | some _, some z, _ => pure (decide (∀ k, Owns s n i k → (y k).2 = (z k).2))
    | some d, none, some c => deed (.test c { sum := y + d })
    | _, _, _ => pure false
  | .cts c => cell (.base (.hash (.part c.bytes)))
  | .send s t j => extra (.sent i s t j)
  | .cohort y ρ => extra (.base (.cohort y ρ))
  | .context parts ρ ρ' => extra (.base (.context parts ρ ρ'))
  | .flow j h rid out R => let x := if out then (i, j) else (j, i)
    if j ∈ G.corrupt then do
      pure (update (← aid (.ask (.streams (← b.runKey i ⟨fun _ => h, R⟩ j rid) (nums h R x.1 x.2)))) .online
        (← cell (.base (.keyed (← b.key i j h) (.pad rid (marks h R x.1 x.2))))))
    else do if ← b.truth i j t nonces h then pure 0 else extra (.off h rid x.1 x.2)
def Books.mended (i : Party G) (a : Seat G) : Seat G := let p := a.proc; let y := b.said.lookup (p.th, i)
  { a with proc.memory := ⟨p.memory.batch.map (told y), fun k => (p.memory.phases k).map
      (told (if k = 0 then y else b.said.lookup ((p.phase (k - 1)).2, i)))⟩ }

/-! ## The steps -/
def setBase (rid : Dig) (j : Party G) (p : Base G) : Act W Unit := modify fun b => { b with base := ((rid, j), p) :: b.base }
def tagged (i : Party G) (κ : Ring G) (v : Dig) (f : Face G) (y : Message G) : Act W (Party G → Mac) := do
  let b ← get; let e (j : Party G) := W.said f i (y.entry j)
  let tags ← if i ∈ f.echo then (each G.n fun j => b.echo i κ j true v (e j) : Deeds G _) else pure 0
  set { b with said := ((v, i), y) :: b.said, made := (if i ∈ f.echo then (List.finRange G.n).map fun j => (κ j, i, j, v, e j) else []) ++ b.made }
  pure tags
/-- The first process under an identifier that holds the key, or makes it, starts the runs of all parties. -/
def starting (a : Proc G) : Act W Unit := do
  let b ← get
  if (b.roots.lookup a.rid).isNone then
    let l ← (honest (everyone a.t)).mapM fun j => ((fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j a.t) : Deeds G _)
    set { b with roots := (a.rid, a.t, fun j => (l.lookup j).getD (.inr 0)) :: b.roots }
/-- The run of party i takes the reply to round 1, once, with these streams. -/
def firstReply (i : Party G) (a : Proc G) (named : Names G) : Act W Unit := do
  let b ← get
  let some (t, root) := b.roots.lookup a.rid | pure ()
  let (none, .inl no) := (b.dealt.lookup (a.rid, i), root i) | pure ()
  let keyRun : Bool := ¬ t matches .batch ..
  let (y, _) ← (deed (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩ (some (a.sown i, a.rid, keyRun))) : Deeds G _)
  set { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders ∧ ¬ keyRun, none, false, none, 0⟩) :: b.base }
/-- Round 2 of a batch. -/
def dealing (i : Party G) (a : Seat G) : Act W (Word G) := do
  let p := a.proc; starting p; let b ← get
  let named ← (each G.n fun j => if j ∈ G.corrupt then do
    let k ← b.runKey i a.ring j p.rid
    pure (some (update (← aid (.ask (.streams k (nums none ∅ i j)))) .online 0, update (← aid (.ask (.streams k (nums none ∅ j i)))) .online 0)) else pure none : Deeds G _)
  firstReply i p named
  let y := ((← get).dealt.lookup (p.rid, i)).getD {}
  let u ← (places p.t i).mapM fun c => (aid (.bindSeed (p.sown i) c) : Deeds G _)
  let v ← (partners p.t i).mapM fun j => (if j ∈ G.corrupt then do aid (.ask (.bindKey (← b.runKey i a.ring j p.rid) p.rid (nums none ∅ (pairOf i j).1 (pairOf i j).2)))
    else aid (.bindKey p.rid (pairOf i j)) : Deeds G _)
  modify fun b => { b with said := ((p.th, i), y) :: b.said }
  pure (.deal y u v)
/-- Round 2 of a key run: the deal of the game plus the deal d of the shadow. -/
def greeting (i : Party G) (p : Proc G) (d : Message G) : Act W (Word G) := do
  if i ∈ p.t.parties then starting p; firstReply i p fun _ => none
  let y : Message G := { deal := (((← get).dealt.lookup (p.rid, i)).getD {}).deal + d.deal }
  modify fun b => { b with said := ((p.th, i), y) :: b.said }
  pure (.deal y [] [])
def marking (i : Party G) (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (x : Formed G) : Act W (List Mark × List Dig) := do
  let b ← get; let κ := x.seat.ring
  let give ← (others s i).mapM fun j => (b.mark i κ l j true v : Deeds G _)
  if ¬ b.Gave l v i then
    let new := ((others s i).filter fun j => j ∉ G.corrupt ∧ ¬ b.Met l v j i (κ j)).map (v, ·, i)
    let out := (((others s i).zip give).filter fun y => (v, i, y.1) ∈ b.fresh ∧ b.Met l v y.1 i (κ y.1)).map fun y => (v, i, y.1, y.2)
    set { b with formed := ((l, v, i), x) :: b.formed, fresh := new ++ b.fresh, left := out ++ b.left }
  let b ← get
  let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
    cell (.base (.markHash v (number κ.new j) (number κ.new i) (← b.mark i κ l j false v))) : Deeds G _) else pure []
  pure (give, hashes)
def opening (l : Label) (v : Dig) (s : Finset (Party G)) (j : Party G) (κ : Ring G) (m : Bytes) : Act W Unit := do
  let b ← get; let y ← b.sum j κ l v s; let c ← cell (.cover l v j)
  set { b with pads := ((l, y, v, j), shifted c (List.replicate 48 0 ++ m)) :: b.pads }
def Books.pad (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) (κ : Ring G) : Deeds G Stream := do
  let y ← b.sum i κ l v s; (b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v (number κ.new i)))) pure
/-- Reply number d of a resharing goes to new parties, and no old party tags after it. -/
def Trails (t : Task G) (d : ℕ) : Prop := t matches .reshare .. ∧ 6 ≤ d
/-- Reply number d as the game takes it. From reply 6 of a resharing on, it holds the entries of new parties alone. -/
def pared (t : Task G) (d : ℕ) (r : Broadcast G) : Broadcast G := if Trails t d then { list := only t.receivers r.list } else r
/-- The run c of party j takes such a reply once, and copies on other hashes repeat its message. -/
def repeating (j : Party G) (a : Proc G) (c : ℕ) : Act W (Message G) := do
  let none := (← get).tail.lookup (a.rid, j, a.depth) | pure (((← get).tail.lookup (a.rid, j, a.depth)).getD {})
  let y ← bodyOf <$> (deed (.next c (pared a.t a.depth (a.past.headD {})) 0) : Deeds G _)
  modify fun b => { b with tail := ((a.rid, j, a.depth), y) :: b.tail }
  pure y
/-- The message of party j in a key run. The echo after a write is empty, and so are the last two messages of an old party. -/
def keyMessage (j : Party G) (x : Formed G) : Act W (Message G) := if x.wrote ∨ Departs j x.seat.proc.t ∧ 4 ≤ x.seat.proc.depth then pure {} else do
  let a := x.seat.proc; let r := a.past.headD {}
  firstReply j a fun _ => none
  let some p := (← get).base.lookup (a.rid, j) | pure {}
  if p.rounds then pure {} else
  match p.load with
  | some c => if Trails a.t a.depth then repeating j a c else bodyOf <$> (deed (.next c r x.handed) : Deeds G _)
  | none => do
    let named (k : Party G) := if k ∈ G.corrupt then a.memory.batch.map (·.own.streams k) else none
    let (y, n) ← (deed (.reply p.no r ⟨named, x.handed, ∅⟩ (some (a.sown j, a.th, true))) : Deeds G _)
    setBase a.rid j { p with load := n }
    pure (bodyOf y)
/-- The load of party j takes its last reply, once. -/
def readying (j : Party G) (a : Proc G) : Act W (Option (ℕ × Vals)) := do
  let some p := (← get).base.lookup (a.rid, j) | pure none
  let some c := p.load | pure none
  if p.ready then pure (some (c, p.term)) else do
  let y ← (deed (.next c (a.past.headD {}) 0) : Deeds G _)
  setBase a.rid j { p with ready := true, term := (bodyOf y).sum }
  pure (some (c, (bodyOf y).sum))
/-- The part of the term of party j that the pads with corrupt holders give. -/
def Books.owed (j : Party G) (x : Seat G) : Deeds G Vals := (pool x.proc.memory).elim (pure 0) fun y => do
  let v ← cell (.base (.hash (.deposit x.proc.rid (slotted y.2.maskedKey))))
  pure (depositShare y.1.transcript.task j y.2 (Pi.single .pad (← b.known j x.ring v x.proc.t.holders)))
/-- The message of party j, as in Sealed/Reduction for a batch. -/
def message (j : Party G) (x : Formed G) : Act W (Message G × Option (Option (Sown G × Dig))) := do
  let a := x.seat.proc; let b ← get; let r := a.past.headD {}; let salt := (a.past.getLastD {}).sid
  if ¬ a.t matches .batch .. then (·, none) <$> keyMessage j x else
  if ready a.memory then do
    let y ← readying j a
    if j ∈ a.t.signers then pure ({}, none) else pure ({ sum := y.elim 0 (·.2) + (← (b.owed j x.seat : Deeds G _)) }, none)
  else match b.failed.lookup (a.rid, j), b.base.lookup (a.rid, j) with
  | some keys, _ => do
    let d ← (if j ∈ a.t.rounders then nth <$> each 64 fun c => ditherAt j <$> aid (.dither (a.sown j) salt c) else pure 0 : Deeds G _)
    pure (a.memory.batch.elim {} fun y => y.log.head?.elim {} (·.1.body ⟨keys, y.own.received, d⟩), some none)
  | none, some p => match p.load with
    | some c => (bodyOf ·, none) <$> (deed (.next c r x.handed) : Deeds G _)
    | none => do
      let _ ← aid (.bindSeed (a.sown j) 0)
      let (y, n) ← (deed (.reply p.no r ⟨fun _ => none, x.handed, ∅⟩ (some (a.sown j, salt, false))) : Deeds G _)
      let drawn := p.drawn.getD (a.sown j, salt)
      setBase a.rid j { p with load := n, drawn := some drawn }
      pure (bodyOf y, some (some drawn))
  | none, none => pure ({}, none)
def plain (j : Party G) (x : Formed G) : Act W Bytes := do
  let a := x.seat.proc; let (y, o) ← message j x; let tags ← tagged j x.seat.ring a.th (if ready a.memory then {} else faceOf a.memory 0) y
  let seeds ← (each 64 fun c => match y.seeds c, o with
    | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
    | some _, some none => aid (.showSeed (a.sown j) c)
    | _, _ => pure 0 : Deeds G _)
  pure (a.bytes j (formOf W) y seeds tags)
/-- The first write under an identifier. All honest parties that store take the reply in the game. -/
def storing (a : Proc G) (key : KeyInfo) : Act W Unit := do
  if a.rid ∉ (← get).stored then
    for j in honest (G.members key.committee) do
      let some c := ((← get).base.lookup (a.rid, j)).bind (·.load) | pure ()
      let _ ← (deed (.next c (pared a.t a.depth (a.past.headD {})) 0) : Deeds G _)
    modify fun b => { b with stored := a.rid :: b.stored }
/-- A sealed round. Each message whose key is now out opens. The tags of round 3 of a key run lie on empty entries, so they count from
the sending on. -/
def sealing (i : Party G) (x : Formed G) : Act W (Word G) := do
  let a := x.seat.proc; let v := a.th; let s := tagging a.t a.depth; let again := (← get).Gave .view v i
  let (give, hashes) ← marking i .view v s (¬ a.live ∨ ready a.memory) x
  if ¬ again then
    if ¬ a.t matches .batch .. ∧ a.depth = 2 then
      modify fun b => { b with made := (List.finRange G.n).map (fun j => (x.seat.ring j, i, j, v, W.said (faceOf a.memory 0) i 0)) ++ b.made }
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
def shownBy (j : Party G) (x : Seat G) : Act W Bytes := do
  let b ← get; let a := x.proc
  let seeds ← (places a.t j).mapM fun c => (if (b.failed.lookup (a.rid, j)).isSome then aid (.showSeed (a.sown j) c) else pure 0 : Deeds G _)
  pure (disclosure seeds (← (partners a.t j).mapM fun k => (b.runKey j x.ring k a.rid : Deeds G _)))
def ending (rid : Dig) (j : Party G) : Act W Unit := do
  let some p := (← get).base.lookup (rid, j) | pure ()
  let Response.disclosed keys d ← (deed (.abort p.no) : Deeds G (Response G)) | pure ()
  let _ ← (each G.n fun k => do aid (.setStreams rid j k (keys k).1); aid (.setStreams rid k j (keys k).2) : Deeds G _)
  let _ ← ((p.drawn.filter fun _ => p.rounds).elim (pure 0) fun x => each 64 fun c => aid (.setDither x.1 x.2 c (d c)) : Deeds G _)
  modify fun b => { b with failed := ((rid, j), keys) :: b.failed }
def stopping (i : Party G) (x : Seat G) : Act W (Word G) := do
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
def beginning (a : Proc G) (v : Dig) (request : List ℕ × Bytes) : Act W Unit :=
  for j in honest a.t.holders do
    let some (c, _) ← readying j a | pure ()
    let n ← (deed (.sign c request.1 request.2) : Deeds G _)
    modify fun b => { b with phases := ((v, j), n) :: b.phases }
def speaking (i : Party G) (x : Seat G) (k : ℕ) (y : Broadcast G × (Bool → Party G → Vals)) : Act W (Word G) := do
  let a := x.proc
  let some run := a.memory.phases (k + 1) | pure .nothing
  let (v, th) := a.phase k
  if ((← get).phases.lookup (v, i)).isNone then beginning a v (run.transcript.past.getD 1 {}).request
  let b ← get
  let z ← (b.said.lookup (th, i)).elim (bodyOf <$> (deed (.next ((b.phases.lookup (v, i)).getD 0) y.1 y.2) : Deeds G _)) pure
  pure (.clear z (← tagged i x.ring th (faceAt run) z))
/-- The run of signer j in the game moves to the context on which the process x of its phase k stands, from the context prev. -/
def feeding (j : Party G) (x : Seat G) (k : ℕ) (prev : Dig) : Act W Vals := do
  let a := x.proc
  let some run := a.memory.phases (k + 1) | pure 0
  let some (f, _) := run.log.head? | pure 0
  let (start, v) := a.phase k; let t := run.transcript.task; let b ← get; let r := run.transcript.past.headD {}
  let pad ← (do pure ((← b.known j x.ring v a.t.signers) + (f.body (additiveShares t j (Pi.single .part (← b.owed j x)))).sum -
    (f.body (additiveShares t j 0)).sum) : Deeds G _)
  if run.log.length = 1 then do
    let some (c, _) ← readying j a | pure 0
    let (n, y) ← (deed (.fast c r.request.1 r.request.2 pad) : Deeds G _)
    modify fun b => { b with phases := ((start, j), n) :: b.phases, waiting := ((v, j), n) :: b.waiting }
    pure (bodyOf y).sum
  else do
    let n := (b.phases.lookup (start, j)).getD 0
    let y ← (deed (.onward n { sum := r.sum + (b.gap.lookup prev).getD 0 } pad) : Deeds G _)
    modify fun b => { b with waiting := ((v, j), n) :: b.waiting, passed := ((prev, j), r.sum) :: b.passed }
    pure (bodyOf y).sum
/-- A message of four-round phase k. The last honest signer on a context closes it. -/
def summing (i : Party G) (x : Seat G) (k : ℕ) (prev : Dig) : Act W (Word G) := do
  let a := x.proc
  let some run := a.memory.phases (k + 1) | pure .nothing
  let (some _, some (f, _)) := (run.wait, run.log.head?) | pure (.summed 0)
  let v := (a.phase k).2; let s := a.t.signers; let n := sizeOf a.t (attemptsOf run) f.step; let own : Bool := f.step matches .accept _
  let b ← get; let rest := (honest s).erase i
  let none := b.spoke.lookup (v, i) | pure (.summed ((b.spoke.lookup (v, i)).elim 0 (·.2.2.2)))
  let u ← (cell (.string v i) : Deeds G _)
  let y ← if ∀ j ∈ rest, (b.spoke.lookup (v, j)).isSome then do
      let all ← List.sum <$> (honest s).mapM fun j => let z := (b.spoke.lookup (v, j)).getD (x, k, prev, 0); feeding j z.1 z.2.1 z.2.2.1
      let left := all - (rest.map fun j => (b.spoke.lookup (v, j)).elim 0 (·.2.2.2)).sum
      let y := leaves s n own i fun c => ((left c).1, if own ∧ ∃ j ∈ rest, Owns s n j c then (nth u c).2 else (left c).2)
      modify fun b => { b with gap := (v, left - y) :: b.gap }
      pure y
    else pure (leaves s n own i (nth u))
  modify fun b => { b with spoke := ((v, i), x, k, prev, y) :: b.spoke }
  pure (.summed y)
/-- The true word for the word of a shadow, which went from a to a' and stored under the public part key, if any. -/
def truly (i : Party G) (a a' : Seat G) (key : Option KeyInfo) : Given G → Word G → Act W (Word G)
  | .greet .., .deal d .. => greeting i a'.proc d
  | .layer (.first ..), .deal .. => dealing i a'
  | .layer (.reply _ handed ..), .sealed _ => do key.elim (pure ()) (storing a'.proc); sealing i ⟨a', handed, key.isSome⟩
  | .layer .stop, .sealed _ => stopping i a
  | .layer (.sign k _), .clear .. => (.clear {} ·) <$> tagged i a.ring (a'.proc.phase k).1 (faceOf a'.proc.memory (k + 1)) {}
  | .layer (.online k x _), .clear .. => speaking i a' k
      ((a.proc.memory.phases (k + 1)).elim ({}, 0) fun b => formed (formOf W) (faceAt b) (only a.proc.t.holders x))
  | .layer (.fast k _), .summed _ => summing i a' k 0
  | .layer (.sum k _), .summed _ => summing i a' k (a.proc.phase k).2
  | _, w => pure w
def giving (i : Party G) (x : Command (types G Unit) ⊕ Order G) : Act W (Said G) := do
  let b ← get; let d := b.desk i
  let d := { d with procs := fun p => (d.procs p).map (b.mended i) }
  let c : (Task G × List Bytes) × (Party G → Dig) := match x with
    | .inr (.give p (.greet nonces ..)) => ((d.procs p).elim (.keygen 0, []) fun a => (bare a.proc.t, a.proc.parts), nonces) | _ => ((.keygen 0, []), 0)
  let (y, d') ← ((d.step i W x).via (b.mock i c.1 c.2) : Deeds G _)
  set { b with desk := update b.desk i d' }
  match x, y.word with
  | .inr (.start _ t s parts about), .nonce u => do modify fun b => { b with drawn := b.drawn ++ [((i, u, bare t, parts), s, about)] }; pure y
  | .inr (.give p z), w => match d.procs p, d'.procs p with
    | some a, some a' => (fun w => { y with word := w }) <$> truly i a a' y.stored z w
    | _, _ => pure y
  | _, _ => pure y
/-- One step of honest machine i. The shadow reads the bytes, and its run gives the forms of the answer. -/
def stepping (i : Party G) : Command (types G Unit) ⊕ Order G → Act W (Said G)
  | .inr (.feed p y) => do
    let b ← get
    let x ← ((((b.desk i).procs p).elim (pure (.layer .pass)) fun a => (b.mended i a).reads i W y).via (b.mock i (.keygen 0, []) 0) : Deeds G _)
    let z ← giving i (.inr (.give p x))
    let w := printed i (formOf W) (((← get).desk i).face p y) (((← get).desk i).byPlace i p z.word)
    if ((b.desk i).procs p).any fun a => (b.mended i a).falls i W x z.word then modify fun b => { b with desk := update b.desk i ((b.desk i).erase p) }
    pure { z with word := w }
  | x => giving i x
/-- The party with the number n among those that seal on the hash v. -/
def Books.who (v : Dig) (n : ℕ) : Option (Party G) := (b.formed.find? (·.1.2.1 = v)).bind fun z => let a := z.2.seat
  ((if z.1.1 = .failed then a.proc.t.parties else tagging a.proc.t a.proc.depth).filter (number a.ring.new · = n)).min
def Books.ask : (x : Spot G) → Deeds G x.Ans
  | .cover l y v n => ((b.who v n).bind fun i => b.pads.lookup (l, y, v, i)).elim (cell (.base (.cover l y v n))) pure
  | .markHash v m n y => match b.who v m, b.who v n with
    | some j, some i => if (v, j, i, y) ∈ b.left then cell (.markHash v j i) else cell (.base (.markHash v m n y))
    | _, _ => cell (.base (.markHash v m n y))
  | x => aid (.ask x)
/-- The adversary's calls of the KEM. -/
def Books.kem (c : Option (Party G)) : (x : Kem G) → Deeds G (x.Ans × Books W)
  | .encaps j m => (fun y => (y, { b with knows := (c, j, y) :: b.knows })) <$> extra (.made j m)
  | .secret j y => if c = some j ∨ (c, j, y) ∈ b.knows then (fun k => (k, { b with learnt := ((j, y), k) :: b.learnt })) <$> extra (.secret j y)
    else pure (0, b)
/-- A call under a secret that the adversary got meets the half of a pair key. -/
def Books.more : (x : More G) → Deeds G x.Ans
  | .half k i j h => if j ∉ G.corrupt ∧ ((j, h.from i j), k) ∈ b.learnt then extra (.half i j h) else extra (.base (.half k i j h))
  | x => extra (.base x)
def inFront : (x : Threshold.Move (layered W)) → Books W → Deeds G (x.Reply × Books W)
  | .oracle (.inl (.inl z)), b => (·, b) <$> deed (.ora z)
  | .oracle (.inl (.inr x)), b => (·, b) <$> b.ask x
  | .oracle (.inr x), b => (·, b) <$> b.more x
  | .step i run x, b => if ¬ b.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ b.log.Started i run t) then
      (fun y => (some (y.1, []), { y.2 with log := b.log.add (.step i run x y.1 []) })) <$> (stepping i x).run b
    else pure (none, b)
  | .corrupt _, b => pure (none, b)
  | .ideal c x, b => if ∀ i ∈ c, b.log.Corrupt i then (fun y => (some y.1, y.2)) <$> b.kem c x else pure (none, b)
abbrev Start (W : Wire G) := (types G Unit).Pub × (Party G → Option (layered W).State)
def atFirst (W : Wire G) : Deeds G (Start W × Books W) := do
  let shown ← (corruptPairs G).mapM fun p => (p, ·) <$> sample (unif Dig)
  let hedge ← sample (unif (Party G → Dig))
  pure ((([], ()), fun i => if i ∈ G.corrupt then some ((fun j => (shown.lookup (pairOf i j)).getD 0, hedge i), {}) else none),
    { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := shown })
/-- The books, with their moves in the words of the game. -/
def first (W : Wire G) (same : Bool := false) : Calls G (Start W × Books W × Dict G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve (translate same) {}
def front (x : Threshold.Move (layered W)) (s : Books W × Dict G) (same : Bool := false) : Calls G (x.Reply × Books W × Dict G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (inFront x s.1).serve (translate same) s.2
def last (f : Claim) (s : Books W × Dict G) (same : Bool := false) : Calls G Win := s.2.last same f
def route : (x : Call G) → Shelf G → Prog (Move G ⊕ Cell G ⊕ Extra G) (Two Move.Reply (Two Cell.Ans Extra.Ans)) (x.Ans × Shelf G)
  | .inl x, u => .ask (.inl x.1) fun y => .ret (y, u)
  | .inr (.inl x), u => (x.serve u).via fun c => .ask (.inr (.inl c)) .ret
  | .inr (.inr c), u => .ask (.inr (.inr c)) fun y => .ret (y, u)
/-- The reduction. -/
def unlayer (W : Wire G) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) Claim Unit (Move.Reply (G := G)) Win where
  σ := (Books W × Dict G) × Shelf G
  Z := Cell G ⊕ Extra G
  V := Two Cell.Ans Extra.Ans
  ν := laws Cell.law Extra.law
  first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (first W).serve route {}
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
  last f s := Prod.fst <$> (last f s.1).serve route s.2
end MoulinHelped.Sealed.OnBytes.ChosenMoves
