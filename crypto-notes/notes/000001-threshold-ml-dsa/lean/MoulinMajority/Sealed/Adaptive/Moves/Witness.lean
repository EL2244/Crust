import MoulinMajority.Sealed.Adaptive.Moves.Statement
import MoulinMajority.Adaptive.Witness.Spec
/-! # Witnesses and controls for key runs on bytes under the sealed layer with falls

The words are those of `Moves/Game`: a fall is an adaptive corruption, and a machine stands until it falls. All claims are on the game on bytes, but for `Lasts`, which is on the record and the goals of the process,
as this game reads them. A fall shows the seed of the KEM, the hedge, the secrets of all ciphertexts and all
processes and shares of a machine. A network reads the bytes that the parties send, opens the seals by calls of XOF, cuts the messages by their formats and forms the replies. It runs the code of each fallen machine on the state that
the fall showed, so the standing parties get the tags that they test. It makes a key in one committee and moves it to a second one, across f falls in each, within the budget, the caps and the trust. Each party that stores and still
stands answers the last reply with the byte 1. The first store of the new sharing in the record comes after five steps of each member of both committees that has not fallen by then (`Handover`). This holds for all committees with
3 ≤ T ≤ N ≤ 128 and the small parameter set. The premises of the claims can be met at two committees of 128. There a list of moves inside them moves a key in the same sense, and the goals can be reached. The controls show that
f + 1 falls give the key, in the new committee and in the old one, that the hash of a private part, the sum of tags and different keys are tested, that one untrusted start voids the trust and four steps at each member void the budget
with no fall, that a void lasts, and that the new committee excuses a message at its own threshold. `Witness/ShownStatement` adds a KEM that shows its secrets, and tags on bytes. `Witness/SignsStatement` goes on to a signature
after such a move, at three and three machines.

*Limits of the run.* The witnesses choose the oracles, so they bound no chance from below, beyond 0. For the key generation the table fixes the identifier 0, the wide integers 0 under all keys, and the values that the streams and
late pads draw under the true keys of the members. The points and the pads of openings are any values, shifted to the key. So the key is no secret at these tables, no claim shows that f falls are too few, and no claim says that
a share differs from the key. In the proof the late pads and the values of the masks and coins of the plain deal are 0, and the mask of the public vector is 2^19 at each place. Nonces, coins, pair keys, tags, seals, the other hashes
and all streams of the resharing are free, as long as keys and hashes of committees are apart, no ciphertext fails and the resharing has an identifier other than 0. Beside H, ExpandA and the tie weights, each table can be
changed into a chosen one at the labels of late pads and wide integers and at the streams and identifiers of the key generation alone. This may change the late pads of the resharing too. Equal keys at both ends are stated for pairs within a committee. For
an old and a new party they show only in the tests that pass. All members of the old committee take part in the move, there is one key and one move, and the period and the source bytes are 0. The schedule of falls is fixed before the
run, no fall comes inside a turn or after the last turn, and fallen machines keep to their code. The steps, falls and reads of the network are counted, and its calls of oracles are not. The run holds at all spare tables, but no
claim says that its words are the same at all of them. `Handover` is a fact on the paths of these witnesses. No claim bounds the chance of a store without these steps, and a table with known tags allows one (by reading). No batch and no online phase is played in this file. The one run that signs has fixed replies and lies outside the caps of the premises, so no claim shows that shares sign in larger committees.

*Limits of the other claims.* `Met` bounds the error of the check, the terms of the layer and of the relay, the terms for fixed points and collisions for one key, and the classical terms of the KEM beside its advantages. It does not bound
the advantages, the quantum terms of the KEM, or 2^-133 and 2^-171 for each of the 2^23 keys, which sum to 2^-110. It counts calls and not work: at the prices of `Moves/Algorithm/Statement` the sum over 2^23 keys says nothing at 2^128
calls on streams, and the code as written voids each key. Its KEM is a stand-in whose ciphertext shows the secret, so it gives no security. The number r bounds the key runs that are opened at one machine. No machine enforces it, so
only the figure at r = 2^59 holds for each adversary. `CanBeWon` and its quantum form ask for a list of moves with the steps of `Handover`, and do not tie the replies to the words sent. In the proof the list is the path of the run, and
the guess is right at a constant H, the matrix 0 and the table of `ChosenExists`, where nonces, keys and tags are 0 and all coins are equal. They do not read what the falls show, and the call in superposition is idle, so they test the goals and not the layer. Of the premises of `Moves/Quantum/Statement` only the sizes, the counts and the pace are met
here. `PastBound` and `NewExcuses` start from the end of a run with no fall, and the excuse needs no session. After a void a ciphertext with two secrets for one
party still counts as a win. No claim says that the premise of `NeedsSum` on names holds inside the run. A packed batch
needs more members than 128 at threshold 128, so none can start in the setting of `Met`. No control shows a failed or a changed ciphertext, a ciphertext with two secrets, a fork beside a good party, the caps or a key file. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} (T : Site) (K : MoulinMajority.Kem)

/-- A choice of all answers of H, ExpandA, the hash of the tie weights, Hash, XOF, PRF and the spare tables. -/
abbrev Tables (G : Setup) := (z : Octet G) → Octet.Ans G z
/-- A state of the game. -/
abbrev Board (G : Setup) := Config (onBytes T K G)
/-- A program of the network. -/
abbrev Net (G : Setup) := Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply
/-- The state of a machine. -/
abbrev Machine (G : Setup) := Store G × Desk G
/-- Machine i falls. -/
def fall (i : Party G) : Net T K G (Option (Machine G)) := .ask (.corrupt i) .ret
/-- The machines that have fallen. -/
def fallen {T : Site} {K : MoulinMajority.Kem} (z : Board T K G) : Finset (Party G) := {j | z.log.Corrupt j}
/-- The public keys for the seeds x. -/
abbrev keysOf (x : Party G → Dig) : Party G → Bytes := publicKeys (gear K G) x
/-- The state after the set-up, with the spare keys S, the hedges h and the seeds x. -/
def opening (S : Party G × Party G → Dig) (h x : Party G → Dig) : Board T K G :=
  ⟨⟨([], ()), []⟩, fun i => (((fun j => S (pairOf i j), h i), { seed := x i, pk := keysOf K x }), {}), keysOf K x⟩
/-- The results of the network p from the state z. -/
def outcomes {T : Site} {K : MoulinMajority.Kem} (o : Tables G) (p : Net T K G α) (z : Board T K G) : Set (α × Board T K G) :=
  (fixed o (p.serve (modelOnBytes T K G).answer z)).support
/-- The step of machine i in the state s, as a program over the oracles alone. -/
def machine (i : Party G) (s : Machine G) (x : Command (types G Unit) ⊕ Bid) : Octets G (Said G × Machine G) :=
  (fun y => (y.1.1, y.2)) <$> ((onBytes T K G).step i 0 x () s).via fun | .inl z => .ask z .ret | .inr j => pure (s.1.2.pk j)
/-- A goal on the record of a run. The goals call H and ExpandA alone. -/
def judge (win : Goal (layered (gear K G)) α) (a : α) (z : Board T K G) : Octets G Prop := (win a (asRead z)).via (T.oracle (fun _ => []) fun _ => [])
/-- The first n bytes of the answer at the input f. -/
def lead (o : Tables G) (n : ℕ) (f : Fun) : Fin n → Fin 256 := fun k => bytesOf f (o (.inr (.inl f))) k
/-- The key that machine i, with the store s, forms toward j under the name e. -/
def pairKey (o : Tables G) (i : Party G) (s : Store G) (j : Party G) (e : Handle G) : PMF Dig :=
  fixed o ((Prod.fst <$> (keyOf i s.1.1 j (some e)).serve (Purse.use (gear K G) i) s.2).via (T.oracle (fun _ => []) fun _ => []))

/-! ## What a fall shows -/
/-- The commands and bids that machine i took, oldest first. -/
def inputs {T : Site} {K : MoulinMajority.Kem} (z : Board T K G) (i : Party G) : List (Command (types G Unit) ⊕ Bid) :=
  z.log.events.reverse.filterMap fun | .step j _ x _ _ => if j = i then some x else none | _ => none
/-- The code of machine i on the inputs l, from the seed, the hedge and the spare keys in s. -/
def rerun (i : Party G) (s : Store G) (l : List (Command (types G Unit) ⊕ Bid)) : Octets G (Machine G) :=
  l.foldlM (fun z x => Prod.snd <$> machine T K i z x) ((s.1, { s.2 with made := [] }), {})
/-- By definition, each machine that stands can fall, the fall shows its store and all its processes, and it takes no step after that. On each path the state of a machine holds the seed of its
listed key. Seed, hedge, spare keys and the recorded inputs give the whole state again. Each ciphertext that the machine sent is an encapsulation to a listed key, and its secret is kept. Each share
that it stored is kept under its name. A shown share wins nothing. -/
def FallShows : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem),
  (∀ g i, ¬ g.log.Corrupt i → (modelOnBytes T K G).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) })) ∧
  (∀ g i run x, g.log.Corrupt i → (modelOnBytes T K G).answer (.step i run x) g = pure (none, g)) ∧
  ∀ α o (A : Threshold.Adversary (onBytes T K G) α), ∀ y ∈ (fixed o ((modelOnBytes T K G).play ∅ A)).support, ∀ i, let s := y.2.state i
    (y.2.shared i = (K.gen s.1.2.seed).1 ∧ s.1.2.pk = y.2.shared) ∧ fixed o (rerun T K i s.1 (inputs y.2 i)) = .pure s ∧
    (∀ run x z n, .step i run x z n ∈ y.2.log.events → (∀ c ∈ z.cts, ∃ j m k, encaps (gear K G) (y.2.shared j) m = (c, k) ∧ ((j, c), k) ∈ s.1.2.made) ∧
      ∀ key ∈ z.stored, ∃ r ∈ s.2.named, r.1 = z.name ∧ r.2.1 = key) ∧
    (y.2.log.Corrupt i → ∀ key P, ¬ Keeps (asRead y.2) i key P)

/-! ## A network on bytes -/
/-- A word for each machine. -/
abbrev Words (G : Setup) := Party G → Said G
/-- The hash on which the parties stand, and their last words. -/
abbrev Round (G : Setup) := Dig × Words G
def tell (i : Party G) (b : Bid) : Net T K G (Said G) := .ask (.step i 0 (.inr b)) fun y => .ret (y.elim {} (·.1))
/-- The machines of s take their bids in rising order. -/
def toEach (s : Finset (Party G)) (x : Party G → Bid) : Net T K G (Words G) := each G.n fun i => if i ∈ s then tell T K i (x i) else pure {}
def look (p : Octets G α) : Net T K G α := p.via fun z => .ask (.oracle z) .ret
/-- The hash of committee ρ, from the directory. -/
def cohortOf (ρ : ℕ) : Net T K G Bytes := do
  let pk ← each G.n fun j => (.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes)
  List.ofFn <$> look T K (fn (hashIn "cohort" [T.bytes pk ρ]))
/-- The key generation of committee 0, and the move of its key to committee 1 by all members. -/
abbrev born (G : Setup) : Task G := .keygen 0
abbrev handed (G : Setup) (key : KeyInfo) : Task G := .reshare (G.members 0) key 1
/-- The indices of committee 0. -/
def points (G : Setup) : List ℕ := ((G.members 0).sort (· ≤ ·)).map G.point
/-- The parts of the two tasks, with the hashes u and v of the committees, the name of the sharing and the hash w of its key. -/
def bornParts (G : Setup) (u : Bytes) : List Bytes := [text "moulin-m-1", [1], [0], u, counted (points G), [], text "sealed"]
def handedParts (G : Setup) (u name v w : Bytes) : List Bytes := [text "moulin-m-1", [3], [0], u, le 1 (points G).length ++ (points G).flatMap (le 2), name, v, w, text "sealed"]
/-- The bytes of a word. -/
def bytesIn (y : Said G) : Bytes := match y.word with | .nonce u => List.ofFn u | .octets m => m | _ => []
variable (p : ℕ) (t : Task G) (d : ℕ)
/-- The fields of the messages that follow d replies. -/
abbrev fieldsAt : List (Field G) := t.rounds.getD d []
/-- The parties s of process p get the common part, their private parts and the hashes of all private parts. This gives the next hash and the words. -/
def replying (s : Finset (Party G)) (th : Dig) (common : Bytes) (own : Party G → Bytes) : Net T K G (Round G) := do
  let row ← List.flatten <$> (placed t (everyone t)).mapM fun i => (·.read 0 64) <$> look T K (fn (xofIn "private" [own i]))
  pure (← look T K (fn (hashIn "view" [List.ofFn th, common, row])), ← toEach T K s fun i => .feed p (.reply (le 4 common.length ++ common ++ own i ++ row)))
/-- The ciphertext of j for i in the words w of round 1. -/
def sentTo (w : Words G) (i j : Party G) : Ct := (((placed t (mates j t)).zip (w j).cts).lookup i).getD 0
/-- The reply to the words w of round 1, on a task with the parts y: the nonces, and for each party its ciphertexts. -/
def greeting (y : List Bytes) (w : Words G) : Net T K G (Round G) := do
  let u := (placed t (everyone t)).map fun i => bytesIn (w i)
  replying T K p t (everyone t) (← look T K (fn (hashIn "rid" (y ++ u)))) u.flatten fun i =>
    (fieldsAt t 0).flatMap fun f => (f.sources t i).flatMap fun j => List.ofFn (sentTo t w i j)
/-- The sum of the view tags for i in the sealed words w. Each word starts with its tags, by place. -/
def sumIn (w : Words G) (i : Party G) : Mark := let s := tagging t d
  total ((others s i).map fun j => block 48 (bytesIn (w j)) (((placed t s).filter (· ≠ j)).idxOf i))
/-- The inner message of j. The deal comes in the clear. A sealed message counts only if its zero bytes come out. A last message holds a hash for each tag too. -/
def opened (x : Round G) (j : Party G) : Octets G Bytes := if d = 1 then pure (bytesIn (x.2 j)) else
  (fun s => let m := under s ((bytesIn (x.2 j)).drop ((if j ∈ tagging t (d + 1) then 48 else 112) * (#(tagging t d) - 1))); if m.take 48 = List.replicate 48 0 then m.drop 48 else []) <$>
    fn (xofIn "view stream" [List.ofFn (sumIn t d x.2 j), List.ofFn x.1, le 2 (number t.receivers j)])
/-- The pieces of an inner message of j: the field, the party for which a piece is meant, if any, its form and its further bytes. -/
def slots (j : Party G) : List ((Field G × Option (Party G)) × MoulinMajority.Form × ℕ) := ((fieldsAt t d).filter (j ∈ ·.senders t)).flatMap fun f =>
  let tags := (f.targets t j).map fun i => ((f, some i), ([] : MoulinMajority.Form), 32)
  match f with
  | .deal b => (f.targets t j).map fun i => ((f, some i), dealForm t b, 0)
  | .sum _ x => [((f, none), x, 0)]
  | .batched _ x => ((f, none), [x], 0) :: tags
  | _ => ((f, none), f.entry t j, 0) :: tags
/-- A piece of the inner message of j among the messages m. -/
def piece (m : Party G → Bytes) (j : Party G) (f : Field G) (i : Option (Party G)) : Bytes := let l := slots t d j
  (((l.map (·.1)).zip ((cutBy (l.map (·.2)) (m j)).getD [])).lookup (f, i)).getD []
/-- The common part: sums of values, and lists of entries. -/
def commonIn (m : Party G → Bytes) : Bytes := (fieldsAt t d).flatMap fun f => match f with
  | .sum s x => pack x (∑ j ∈ s.toFinset, unpack x (piece t d m j f none))
  | .list _ | .echo .. => (f.senders t).flatMap fun j => piece t d m j f none
  | _ => []
/-- The private part of i: entries of deals, tags, and in a batched opening the symbol for i of the codeword of each sender. -/
def ownIn (m : Party G → Bytes) (i : Party G) : Bytes := (fieldsAt t d).flatMap fun f => (f.sources t i).flatMap fun j => match f with
  | .batched _ x => pack (f.piece t).1 (codeword t.f (unpack [x] (piece t d m j f none)) (G.point i)) ++ piece t d m j f (some i)
  | _ => piece t d m j f (some i)
/-- Turn n of the run of process p on the task t with the parts y. Turn 0 starts it, on the period 0 and the source bytes 0, and turn n gives reply n. -/
def turn (y : List Bytes) (n : ℕ) (x : Round G) : Net T K G (Round G) := match n with
  | 0 => (0, ·) <$> toEach T K (everyone t) fun i => .open p (encode y) 0 0 (if i ∈ t.receivers then keyIn t else none)
  | 1 => greeting T K p t y x.2
  | d + 1 => do
    let m ← look T K (each G.n (opened t d x))
    replying T K p t (tagging t (d + 1)) x.1 (commonIn t d m) fun i => ownIn t d m i ++ if d = 1 then [] else List.ofFn (sumIn t d x.2 i)
/-- The machines i with F i = n fall. -/
def falls (F : Party G → Option ℕ) (n : ℕ) : Net T K G Unit := discard (each G.n fun i => if F i = some n then discard (fall T K i) else pure ())
/-- The first n turns of a run, after n₀ earlier turns. Machine i falls before turn F i of all turns. -/
def turns (y : List Bytes) (F : Party G → Option ℕ) (n₀ : ℕ) : ℕ → Net T K G (Round G)
  | 0 => pure (0, fun _ => {})
  | n + 1 => do let x ← turns y F n₀ n; falls T K F (n₀ + n); turn T K p t y n x
/-- The machines that the network runs. -/
abbrev Taken (G : Setup) := Party G → Option (Machine G)
/-- The network keeps what each fall shows, and from then on runs the code of this machine itself. -/
def acting : (z : Threshold.Move (onBytes T K G)) → Taken G → Net T K G (z.Reply × Taken G)
  | .corrupt i, e => (fun y => (y, if y.isSome then update e i y else e)) <$> fall T K i
  | .step i run x, e => (e i).elim (.ask (.step i run x) fun y => .ret (y, e)) fun s => (fun y => (some (y.1, []), update e i (some y.2))) <$> look T K (machine T K i s x)
  | z, e => .ask z fun y => .ret (y, e)
/-- The key generation has the turns 0 to 28. The members store in turn 27, and the network reads the public part and the name of the sharing there. -/
def making (F : Party G → Option ℕ) : Net T K G ((KeyInfo × Bytes) × Taken G) := (do
  let y := bornParts G (← cohortOf T K 0); let x ← turns T K 0 (born G) y F 0 28
  falls T K F 28; let _ ← turn T K 0 (born G) y 28 x
  pure (((List.finRange G.n).findSome? fun i => (x.2 i).stored).getD ⟨0, 0, 0, 0, 0⟩, List.ofFn x.1) : Net T K G _).serve (acting T K) fun _ => none
/-- The resharing has the turns 29 to 36. The old parties end in turn 34, and the new parties store in turn 35. -/
def moving (F : Party G → Option ℕ) (x : (KeyInfo × Bytes) × Taken G) : Net T K G Unit := discard ((do
  turns T K 1 (handed G x.1.1) (handedParts G (← cohortOf T K 0) x.1.2 (← cohortOf T K 1) (← look T K (keyHash x.1.1))) F 29 8 : Net T K G _).serve (acting T K) x.2)

/-! ## A key is made and moved across falls -/
/-- Committees 0 and 1 have members, and the caps allow a key generation and a resharing. -/
def Ready (G : Setup) : Prop := G.Fit ∧ (G.members 0).Nonempty ∧ (G.members 1).Nonempty ∧ 0 < G.maxKeys ∧ 0 < G.maxReshares
section
variable (o : Tables G) (h x : Party G → Dig) (y : List Bytes)
/-- The hash of committee ρ at the table. -/
def hashAt (ρ : ℕ) : Bytes := List.ofFn (lead o 64 (hashIn "cohort" [T.bytes (keysOf K x) ρ]))
/-- The members of the two committees have different keys, and no other committee has the hash of committee 1. -/
def Apart : Prop := Set.InjOn (keysOf K x) (G.members 0 ∪ G.members 1 : Finset _) ∧ ∀ j, hashAt T K o x (G.committee j) = hashAt T K o x 1 → G.committee j = 1
/-- The draw of i in the run on the parts y, from its hedge, the kind of the run and its role. -/
def drawOf (i : Party G) : Dig := lead o 64 (prfIn (h i) "sealed draw" [[(y.getD 1 []).headD 0, if i ∈ t.receivers then 1 else 0], le 8 0, List.ofFn (0 : Dig)])
/-- The identifier of the run, from its parts and the nonces. -/
def ridOf : Dig := lead o 64 (hashIn "rid" (y ++ (placed t (everyone t)).map fun i => List.ofFn (lead o 64 (prfIn (drawOf t o h y i) "sealed nonce" [keysOf K x i, le 8 0]))))
/-- The ciphertext from i to j, and its secret. -/
def capsule (i j : Party G) : Ct × Short := let pk := keysOf K x; let draw := drawOf t o h y i
  encaps (gear K G) (pk j) (lead o 32 (prfIn (lead o 64 (prfIn draw "sealed secret" [pk i, le 8 0])) "sealed coins" [encode y, le 2 (number t.receivers i), le 2 (number t.receivers j), pk j]))
/-- Each ciphertext of the run decapsulates to its secret. -/
def Unfailing : Prop := ∀ i ∈ everyone t, ∀ j ∈ mates i t, decaps (gear K G) (x j) (capsule K t o h x y i j).1 = (capsule K t o h x y i j).2
/-- The name of the key of i and j. -/
def nameOf (i j : Party G) : Handle G := let c := (capsule K t o h x y i j).1; let c' := (capsule K t o h x y j i).1
  (⟨if t matches .reshare .. then lead o 64 (hashIn "task" y) else block 64 (y.getD 3 []) 0, t.committee, target t⟩, if i < j then (c, c') else (c', c))
/-- The key of i and j is the sum of the halves under their two secrets. -/
def trueKey (i j : Party G) : Dig := let half (a b : Party G) : Stream := o (.inr (.inl (.prf (List.ofFn (capsule K t o h x y a b).2) (label "pair") ((nameOf K t o h x y i j).input a b))))
  joined (half i j) (half j i)
/-- The run key of i and j in the key generation, under the identifier 0. -/
def runKey (i j : Party G) : Dig := lead o 64 (prfIn (trueKey K (born G) o h x y i j) "run" [List.ofFn (0 : Dig), le 1 (min (G.point i) (G.point j)), le 1 (max (G.point i) (G.point j))])
/-- The stream at the input f, if there is one, draws the values v modulo P, or modulo q if b is set. -/
def Draws (f : Option Fun) (b : Bool) (v : Pad) : Prop := ∀ a ∈ f, ∀ n : Fin (2 ^ 21), let m := Stream.draw (lead o _ a) (modulus b) n; if b then (m : Fq) = (v n).2 else (m : Moulin.Fp) = (v n).1
/-- The table has g for H, ExpandA and the tie weights, the identifier 0 for the key generation, and wide integers 0. It draws the values A under the true keys and run keys of this run. It is free on all
other inputs of Hash, XOF and PRF, and on the spare tables. -/
def Chosen (g : (z : Ora) → z.Ans) (A : Table G) : Prop := let y := bornParts G (hashAt T K o x 0)
  (∀ z, o (.inl z) = g z) ∧ (∀ u, lead o 64 (hashIn "rid" (y ++ u)) = 0) ∧ (∀ k, wideOf (fun j => o (.inr (.inl (wideIn k j)))) = 0) ∧
  ∀ i ∈ G.members 0, ∀ j ∈ (G.members 0).erase i, let k := trueKey K (born G) o h x y i j; let n : Labels G := (.inl (G.point i), .inl (G.point j))
    let rk := runKey K o h x y i j
    ∀ b, (∀ u, Draws o (streamIn rk n u b) b (A i j u)) ∧ Draws o (padIn k 0 n b) b (A i j .online)
/-- The points that member i holds of the dealt values, after the deal on the values A. -/
def pointsOn (A : Table G) (i : Party G) (b : Bool) : Vals := let t := born G
  t.plan.points t i ⟨fun j => (A i j, A j i), fun b j => t.plan.entry t j ⟨fun k => (A j k, A k j), 0, 0⟩ b i, 0⟩ b
/-- The values A have the pads of B for all openings, and the points under A are those under B, moved by one vector for each deal. -/
def Shifted (B A : Table G) : Prop := (∀ i j n, A i j (.opening n) = B i j (.opening n)) ∧ ∀ b, ∃ v, ∀ i ∈ (born G).holders b, pointsOn A i b = pointsOn B i b + v
variable {T K}
/-- Machine i stands. It has stored one share, the value v under the name and the public part, and it has answered the last reply of its run on t with the byte 1. With the share it has stored the names of its keys toward
the other members. The key under such a name is the true key, and the partner forms it too, also from what its fall shows, unless it fell before its start. -/
def Holds (late : Party G → Prop) (name : Bytes) (key : KeyInfo) (v : Vals) (z : Board T K G) (i : Party G) : Prop :=
  (∃ b w n, .step i 0 b w [] ∈ z.log.events ∧ w.word = .octets [1] ∧ w.mark = some (t, ridOf K t o h x y, n)) ∧ ∃ κ, (z.state i).2.named = [(name, key, v, κ)] ∧
    ∀ j ∈ (G.members key.committee).erase i, let e := nameOf K t o h x y i j; let k := trueKey K t o h x y i j
      κ j = some e ∧ pairKey T K o i (z.state i).1 j e = .pure k ∧ (late j → pairKey T K o j (z.state j).1 i e = .pure k)
end
variable {T K}
/-- Process p of the state s runs the task t, is live, has taken n - 1 replies and waits for the next one. -/
def Inside (n : ℕ) (s : Machine G) : Prop := ∃ a ∈ s.2.procs p, a.proc.t = t ∧ a.proc.live ∧ a.proc.depth + 1 = n ∧ (a.proc.depth = 0 ∨ a.proc.waits)
/-- The run z is within the budget, the caps and the trust. No machine has made one ciphertext with two secrets for one party, the sharing is stored, and no message is excused. -/
def Within (key : KeyInfo) (z : Board T K G) : Prop := let w := (asRead z).log
  Budget w ∧ Capped w ∧ ¬ Twice (asRead z) ∧ Stored w key ∧ ∀ msg, ¬ Excused w key msg
/-- Among the events l, machine j said bytes in its step number k on the task t under the identifier rid. A step that fails a test says none. -/
def Took {W : Gear G} (l : List (Event (layered W))) (j : Party G) (t : Task G) (rid : Dig) (k : ℕ) : Prop :=
  ∃ run x y notes m, .step j run x y notes ∈ l ∧ y.mark = some (t, rid, k) ∧ y.word = .octets m
/-- The sharing key' comes from the move of key under the identifier rid. Its first store in the record is a step of a member of committee 1 in this move. Before it, each member of both committees that had not
fallen by then took its steps 0 to 4 in this move. For an old party these are all its steps after the start. -/
def Handover {W : Gear G} (w : Log (layered W)) (key key' : KeyInfo) (rid : Dig) : Prop := key' = { key with runNo := code rid, committee := 1 } ∧
  ∃ l i run x y notes l' n, w.events = l ++ .step i run x y notes :: l' ∧ y.stored = some key' ∧ y.mark = some (handed G key, rid, n) ∧ i ∈ G.members 1 ∧
    (¬ ∃ j run x y notes, .step j run x y notes ∈ l' ∧ y.stored = some key') ∧ ∀ j ∈ G.members 0 ∪ G.members 1, .corrupt j ∉ l' → ∀ k < 5, Took l' j (handed G key) rid k
/-- The end of the key generation. Each member that stands holds a point of the polynomials c of degree f through the secret s. The machines of the schedule have fallen, and no others. Each fall
of a member after the start showed a live process of this run, and a share from turn 28 on. -/
structure KeyMade (o : Tables G) (h x : Party G → Dig) (F : Party G → Option ℕ) (s : Pair) (key : KeyInfo) (name : Bytes) (c : ℕ → Vals) (z : Board T K G) : Prop where
  within : Within key z
  secret : key.committee = 0 ∧ Finds (o (.inl (.a key.rho))) key.t s ∧ c 0 = keyAndGram (G.params 0).row s
  stored : ∀ i ∈ G.members 0 \ fallen z, Holds (born G) o h x (bornParts G (hashAt T K o x 0)) (F · ≠ some 0) name key (curve (G.f 0) c (G.point i)) z i
  fell : ∀ i, (z.log.Corrupt i ↔ ∃ n ∈ F i, n < 29) ∧ ∀ n ∈ F i, i ∈ G.members 0 → 1 ≤ n → n < 29 → Inside 0 (born G) n (z.state i) ∧ ((z.state i).2.named = [] ↔ n < 28)
/-- The end of the resharing on the parts y. The two runs are the only sessions, no process was forked, and no machine took a command. The new sharing key' keeps the number, the seed and the vector t of the key, and it is stored after the steps of both committees in this run. Each old party that stands keeps its share. Each new party that stands has started on the
name and the public part of the key, and holds a point of the polynomials c', of the degree of its committee, with the value of c at 0. The machines of the schedule have fallen, and no others. Each fall
after the start showed a live process of this run, unless an old party had ended, and the fall of a new party showed a share from turn 36 on. -/
structure KeyMoved (o : Tables G) (h x : Party G → Dig) (y : List Bytes) (F : Party G → Option ℕ) (key key' : KeyInfo) (name name' : Bytes) (c c' : ℕ → Vals) (z : Board T K G) : Prop where
  within : Within key z ∧ Within key' z
  plain : (∀ t rid, Ran (asRead z).log t rid → (t = born G ∨ t = handed G key) ∧ ∀ j, (ages (asRead z).log j rid).Nodup) ∧ ∀ i run r, ¬ z.log.Started i run r
  same : key'.committee = 1 ∧ (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ c' 0 = c 0
  handover : Handover (asRead z).log key key' (ridOf K (handed G key) o h x y)
  old : ∀ i ∈ G.members 0 \ fallen z, ∃ κ, (z.state i).2.named = [(name, key, curve (G.f 0) c (G.point i), κ)]
  new : ∀ i ∈ G.members 1 \ fallen z, (∃ b w, .step i 0 b w [] ∈ z.log.events ∧ w.trusts = some (name, key)) ∧
    Holds (handed G key) o h x y (fun j => ∀ n ∈ F j, 30 ≤ n) name' key' (curve (G.f 1) c' (G.point i)) z i
  fell : ∀ i, (z.log.Corrupt i ↔ ∃ n ∈ F i, n < 37) ∧ ∀ n ∈ F i, 30 ≤ n → n < 37 → (i ∈ G.members 1 ∨ i ∈ G.members 0 ∧ n < 35 → Inside 1 (handed G key) (n - 29) (z.state i)) ∧
    (i ∈ G.members 1 → ((z.state i).2.named = [] ↔ n < 36))
/-- Take any two committees, table for H, key that passes the key test and values B. For some values A that are shifted from B the network makes this key and moves it, whichever f machines of each committee fall and before whatever turns. This holds for each KEM with keys of
1,568 bytes, all contexts, seeds, hedges and spare keys, and at all chosen tables under which keys and hashes are apart, no ciphertext fails and the resharing has an identifier other than 0. The network makes at most 77 steps,
falls and reads of the directory for each machine, and starts at most two key runs at each. -/
def MovesAcrossFalls : Prop := ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (A : Table G) (key : KeyInfo) (c : _), Shifted B A ∧ ∀ (T : Site) (K : MoulinMajority.Kem), T.Even K →
  (∀ F, Paced (G := G) (fun _ => making T K F >>= moving T K F) (77 * G.n) 2) ∧
  ∀ (o : Tables G) S h x F, Chosen T K o h x g A → Apart T K o x → Unfailing K (born G) o h x (bornParts G (hashAt T K o x 0)) → G.Bears {i | (F i).isSome} →
    ∃ name e z, (((key, name), e), z) ∈ outcomes o (making T K F) (opening T K S h x) ∧ KeyMade o h x F s key name c z ∧
      ∀ w, fixed o (keyHash key) = .pure w → let y := handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w
        Unfailing K (handed G key) o h x y → ridOf K (handed G key) o h x y ≠ 0 →
        ∃ key' name' c' z', ((), z') ∈ outcomes o (moving T K F ((key, name), e)) z ∧ KeyMoved o h x y F key key' name name' c c' z'
/-- Where all machines have different keys and some coins fail under none of them, each g and A have a table that meets these premises. -/
def ChosenExists : Prop := ∀ G, Ready G → ∀ (T : Site) (K : MoulinMajority.Kem) (h x : Party G → Dig) g A m, T.Even K → Injective (keysOf K x) →
  (∀ j, let c := encaps (gear K G) (keysOf K x j) m; decaps (gear K G) (x j) c.1 = c.2) →
  ∃ o : Tables G, Chosen T K o h x g A ∧ Apart T K o x ∧ (∀ t y, Unfailing K t o h x y) ∧ ∀ key u name v w, ridOf K (handed G key) o h x (handedParts G u name v w) ≠ 0
/-- Each table o₀ can be changed into a chosen one at few kinds of inputs. PRF changes only at the label pad, under any key and identifier, and XOF only at the label draw and under the true run keys of the key generation. Hash changes only at the
identifiers for the parts of this run. So nonces, coins, pair keys, run keys, tags, seals, the other hashes and the spare tables may have any values, and the other premises carry over. -/
def ChosenNear : Prop := ∀ G, Ready G → ∀ (T : Site) (K : MoulinMajority.Kem) (o₀ : Tables G) (h x : Party G → Dig) g A, T.Even K → let y := bornParts G (hashAt T K o₀ x 0)
  ∃ o : Tables G, Chosen T K o h x g A ∧ (∀ k w u, w ≠ label "pad" → o (.inr (.inl (.prf k w u))) = o₀ (.inr (.inl (.prf k w u)))) ∧
    (∀ w u, w ≠ label "draw" → (∀ i ∈ G.members 0, ∀ j ∈ (G.members 0).erase i, ∀ l, u ≠ encode (List.ofFn (runKey K o₀ h x y i j) :: l)) → o (.inr (.inl (.g w u))) = o₀ (.inr (.inl (.g w u)))) ∧
    (∀ u, (∀ l, u ≠ encode (label "rid" :: (y ++ l))) → o (.inr (.inl (.hash u))) = o₀ (.inr (.inl (.hash u)))) ∧ (∀ z, o (.inr (.inr z)) = o₀ (.inr (.inr z))) ∧
    (∀ ρ, hashAt T K o x ρ = hashAt T K o₀ x ρ) ∧ (∀ t y i j, capsule K t o h x y i j = capsule K t o₀ h x y i j) ∧
    ∀ key u name v w, ridOf K (handed G key) o h x (handedParts G u name v w) = ridOf K (handed G key) o₀ h x (handedParts G u name v w)

/-! ## The premises, and the goals -/
/-- Two committees of 128 machines at threshold 128, so that f = 63, with 2^23 keys and room for 2^59 steps. -/
def twin : Setup := ⟨256, 2 ^ 67, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 128, fun _ => .c32⟩
/-- At these 256 machines the premises hold for 2^59 - 256 steps, falls and reads of the directory, under a KEM that never fails, whose Decaps ignores its key, and whose keys and ciphertexts repeat with the least
chances. Some key passes the key test. Each adversary meets the pace at r = M. The error of the check and the terms of the layer and of the relay are small, against 2^128 classical calls, and against 2^128 calls in superposition in 2^32 layers with 2^128 classical calls.
So are the term for a fixed point, for one key, and the term for two messages with one μ, against both kinds of calls. For a failure rate of
2^-174, a rate of equal ciphertexts of 2^-255 and a rate of equal keys of 2^-256, the terms of the KEM beside its advantages are small too, over all 256 · 255 ordered pairs. -/
def Met : Prop := let M := 2 ^ 59 - 256; let m := M + twin.n; let n := 2 ^ 128 + 4 * M + twin.n; let c := n + own twin m
  let v := (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128)).under (· + 1) (4 * M + twin.n)
  (Ready twin ∧ twin.f 0 = 63 ∧ twin.f 1 = 63 ∧ #(pairs twin) = 256 * 255 ∧ ∃ s, InRange s ∧ bits (twin.params 0).row s = (true, true)) ∧
  (∃ (T : Site) (K : MoulinMajority.Kem), T.Even K ∧ Fits (gear K twin) n m ∧ Fits (gear K twin) (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * M + twin.n) m ∧ K.fail = 0 ∧ K.clash ≤ 1 / 2 ^ 256 ∧
    byteTerm K twin ≤ 1 / 2 ^ 494 ∧ (∃ x : Party twin → Dig, Injective (keysOf K x)) ∧ (∀ a b c, K.dec a c = K.dec b c) ∧
    ∀ x pk m, decaps (gear K twin) x (encaps (gear K twin) pk m).1 = m ∧ (encaps (gear K twin) pk m).2 = m) ∧
  (∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (A : Threshold.Adversary (onBytes T K G) α) M, Sends Threshold.Move.isOracle A M → Paced A M M) ∧
  fallError twin ≤ 1 / 2 ^ 135 ∧ fixedPoint c (moves m) + collision c (moves m) ≤ 1 / 2 ^ 256 ∧ addedTerm (.counted n) twin (own twin m) m ≤ 1 / 2 ^ 188 ∧
  rootTerm v twin (own twin m) m ≤ 1 / 2 ^ 97 ∧ addedTerm v twin (own twin m) m ≤ 1 / 2 ^ 117 ∧ v.search 1 (own twin m + 4096 * (moves m + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 348 ∧
  v.collide 1 (own twin m + 1024 * (moves m + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 119 ∧ ∑ _p ∈ pairs twin, (4 * c / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 110 ∧
  ∀ (K : MoulinMajority.Kem) r, K.fail ≤ 1 / 2 ^ 174 → K.clash ≤ 1 / 2 ^ 255 → sameKey K ≤ 1 / 2 ^ 256 → byteTerm K twin ≤ 1 / 2 ^ 239 ∧
    let u := Adaptive.OnBytes.placeTerms (kit (gear K twin) (pairs twin) r) + #(pairs twin) * r ^ 2 * K.clash
    (r ≤ 2 ^ 23 → u ≤ 1 / 2 ^ 135) ∧ (r ≤ 2 ^ 59 → u ≤ 1 / 2 ^ 98)
/-- The adversary makes the moves xs, whatever the replies, and outputs a. -/
def script (xs : List (Threshold.Move (onBytes T K G))) (a : α) : Threshold.Adversary (onBytes T K G) α := fun _ => xs.foldr (fun x p => .ask x fun _ => p) (.ret a)
variable (T K) in
/-- The chance that the goal is reached and P holds. A ciphertext with two secrets counts for nothing here, so this is at most the chance in the claims. -/
def outright (win : Goal (layered (gear K G)) α) (P : Board T K G → Prop) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (modelOnBytes T K G).adv (.random (Octet.law G)) ∅ (fun a z => (· ∧ P z) <$> judge T K win a z) A
/-- The sharing key comes from the move of a stored sharing of committee 0, after the steps of both committees. The machines of F have fallen, the members of committee 0 inside the key generation and the others
inside this resharing, each before it stored. -/
def Amid (F : Finset (Party G)) (key : KeyInfo) (z : Board T K G) : Prop := ∃ k rid, k.committee = 0 ∧ Stored (asRead z).log k ∧ Handover (asRead z).log k key rid ∧ fallen z = F ∧
  ∀ i ∈ F, (z.state i).2.named = [] ∧ if i ∈ G.members 0 then Inside 0 (born G) 2 (z.state i) else Inside 1 (handed G k) 2 (z.state i)
/-- Under these premises any 63 or fewer machines of each committee fall inside the two runs, with no call of an oracle by the adversary. Then a forgery under the moved key, the key, and a share of a new party modulo P and
modulo q are each right with a chance above 0. -/
def CanBeWon : Prop := ∃ (T : Site) (K : MoulinMajority.Kem), T.Even K ∧ Fits (gear K twin) (2 ^ 128 + 4 * 2 ^ 58 + twin.n) (2 ^ 58 + twin.n) ∧ ∀ F, twin.Bears F →
  ∃ (xs : List (Threshold.Move (onBytes T K twin))) (f : Claim) (s : Pair) (i : _) (u : _) (v : _),
    (∀ (α : Type) (a : α), (∀ y, Law.Calls Threshold.Move.isOracle (script xs a y) 0) ∧ Paced (script xs a) (2 ^ 58) 2) ∧ s.1 ≠ 0 ∧
    (0 < outright T K forged (Amid F f.1) (script xs f) ∧ 0 < reach T K forged (script xs f)) ∧
    ∀ a ∈ [Guess.key f.1 s, .modP i f.1 u, .modQ i f.1 v], 0 < outright T K exposed (Amid F f.1) (script xs a) ∧ 0 < reach T K exposed (script xs a)
/-- A forgery under the moved key by a quantum adversary with at most one call in superposition. In the proof it ignores the answer. -/
def CanBeWonQuantum : Prop := ∃ (T : Site) (K : MoulinMajority.Kem), T.Even K ∧ Fits (gear K twin) (2 * (1 + 1 + 0) + 4 * 2 ^ 58 + twin.n) (2 ^ 58 + twin.n) ∧ ∀ F, twin.Bears F →
  ∃ (A : Quantum.Attacker _ _ (Threshold.Move.Reply (S := onBytes T K twin)) Claim) (key : KeyInfo),
    A.Caps Threshold.Move.isOracle 1 1 1 0 ∧ Paced A.shadow (2 ^ 58) 2 ∧ 0 < outright T K (fun f z => (· ∧ f.1 = key) <$> forged f z) (Amid F key) A.shadow

/-! ## Controls -/
variable (T K) in
/-- The machines of C fall. The thief reads the first share that each fall shows, and interpolates at 0. -/
def thief (C : Finset (Party G)) : Net T K G Pair := do
  let s ← each G.n fun i => if i ∈ C then fall T K i else pure none
  pure (both fun k => (MoulinMajority.through G.point C (fun i => ((s i).bind (·.2.records.head?)).elim 0 (·.2.1)) 0 k).1.valMinAbs)
/-- By definition, one committee with more than f falls voids the budget. The bound is needed in both committees: after a move with no fall, f + 1 falls in the new committee give the key, and so do f + 1 falls in the old
one. The count of falls is then the one test that fails: the caps and the trust hold, each session has a good party, and the other members keep their shares. -/
def PastBound : Prop := (∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (z : Board T K G) ρ, G.f ρ < #(G.members ρ ∩ fallen z) → ¬ Budget (asRead z).log) ∧
  ∀ G, Ready G → ∀ (T : Site) (K : MoulinMajority.Kem) (o : Tables G) h x y s key key' name name' c c' (z z' : Board T K G), KeyMade o h x (fun _ => none) s key name c z →
    KeyMoved o h x y (fun _ => none) key key' name name' c c' z' → ∀ ρ ≤ 1, ∀ C ⊆ G.members ρ, #C = G.f ρ + 1 →
      ∃ z'', (s, z'') ∈ outcomes o (thief T K C) z' ∧ fallen z'' = C ∧ ¬ Budget (asRead z'').log ∧ fixed o (judge T K found (.key key' s) z'') = .pure True ∧ Capped (asRead z'').log ∧
        (∀ t rid, Ran (asRead z'').log t rid → ∃ i ∈ everyone t, Good (asRead z'').log i rid) ∧ (G.members ρ \ C).Nonempty ∧ ∀ i ∈ G.members ρ \ C, Keeps (asRead z'') i (if ρ = 0 then key else key') fun _ => True
/-- At the table o, process p of machine i says nothing to the reply y, stores nothing and ends. -/
def Drops (T : Site) (K : MoulinMajority.Kem) (o : Tables G) (i : Party G) (s : Machine G) (p : ℕ) (y : Bytes) : Prop :=
  ∃ w s', fixed o (machine T K i s (.inr (.feed p (.reply y)))) = .pure (w, s') ∧ w.word matches .nothing ∧ s'.2.named = s.2.named ∧ ∃ b ∈ s'.2.procs p, ¬ b.proc.live
/-- At each table, a reply in a key run ends the process unless its list holds, at the place of the party, the first 64 bytes of XOF at the label private on the private part with its sum. -/
def NeedsHash : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : Tables G) i (s : Machine G) p (y : Bytes), ∀ a ∈ s.2.procs p, let t := a.proc.t; let l := placed t (everyone t)
  let m := if a.proc.depth ≤ 1 then 0 else 48; let n := y.length - 64 * l.length - m
  a.proc.live → ¬ t matches .batch .. → a.proc.depth = 0 ∨ a.proc.waits → i ∈ everyone t → y.length < 2 ^ 64 →
  block 64 (y.drop (n + m)) (l.idxOf i) ≠ lead o 64 (xofIn "private" [(unframe (y.take n)).2 ++ (y.drop n).take m]) → Drops T K o i s p y
/-- From round 3 on, at each table, a reply in a key run ends the process unless the 48 bytes before its list are the sum of the view tags that PRF gives under the pair keys k. -/
def NeedsSum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : Tables G) i (s : Machine G) p (y : Bytes) (k : Party G → Dig), ∀ a ∈ s.2.procs p, let t := a.proc.t
  let l := others (tagging t a.proc.depth) i; let R := a.ring.new
  G.Fit → a.proc.live → ¬ t matches .batch .. → 2 ≤ a.proc.depth → a.proc.waits → (∀ j ∈ l, ∃ e ∈ a.ring j, Proper (some e) R j i ∧ pairKey T K o i s.1 j e = .pure (k j)) →
  block 48 (y.drop (y.length - 64 * #(everyone t) - 48)) 0 ≠ total (l.map fun j => lead o 48 (prfIn (k j) "view tag" [le 2 (number R j), le 2 (number R i), List.ofFn a.proc.th])) → Drops T K o i s p y
/-- If two members of the committees of a run have one key, the start is refused. -/
def NeedsKeys : Prop := ∀ (G : Setup) (pk : Party G → Bytes) i p parts s key joins ρ ρ', (∃ a ∈ G.members ρ ∪ G.members ρ', ∃ b ∈ G.members ρ ∪ G.members ρ', a ≠ b ∧ pk a = pk b) →
  startOn pk i p parts s key joins ρ ρ' = pure (.copy p p)
/-- No machine tests the trust. At each table where keys and hashes are apart, a new party starts on any public part for committee 0 and any name of 64 bytes. As the first step of a game, this leaves the budget and the caps whole and voids the trust. -/
def Untrusted : Prop := ∀ G, Ready G → ∀ (T : Site) (K : MoulinMajority.Kem) (o : Tables G) S h x key (name w : Bytes), T.Even K → Apart T K o x → key.committee = 0 → name.length = 64 → fixed o (keyHash key) = .pure w →
  ∀ i ∈ G.members 1, ∃ y z, (y, z) ∈ outcomes o (tell T K i (.open 1 (encode (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w)) 0 0 (some key))) (opening T K S h x) ∧
    y.word matches .nonce _ ∧ Budget (asRead z).log ∧ Caps (asRead z).log ∧ ¬ Trusted (asRead z).log
variable (T K) in
/-- The members start a key generation and are copied, and both processes take the same first reply. -/
def spoiling : Net T K G Unit := do
  let y := bornParts G (← cohortOf T K 0); let x ← turn T K 0 (born G) y 0 (0, fun _ => {})
  let _ ← toEach T K (G.members 0) fun _ => .copy 0 1
  let _ ← turn T K 0 (born G) y 1 x; discard (turn T K 1 (born G) y 1 x)
/-- At each table where keys and hashes are apart, four steps at each member of one committee void the budget, with no fall and no approval, within the caps and the trust. -/
def Spoilt : Prop := ∀ G, Ready G → ∀ (T : Site) (K : MoulinMajority.Kem) (o : Tables G) S h x, T.Even K → Apart T K o x →
  ∃ z, ((), z) ∈ outcomes o (spoiling T K) (opening T K S h x) ∧ z.log.events.length = 4 * #(G.members 0) ∧ fallen z = ∅ ∧ Capped (asRead z).log ∧ ¬ Budget (asRead z).log
/-- A void lasts. Once the budget, the caps or the trust fail, they fail after each further event, and both goals are false for each output at each table. -/
def Lasts : Prop := ∀ (G : Setup) (W : Gear G) (g : Config (layered W)), ¬ (Budget g.log ∧ Caps g.log ∧ Trusted g.log) →
  (∀ l (w : Log (layered W)), w.events = l ++ g.log.events → ¬ (Budget w ∧ Caps w ∧ Trusted w)) ∧
  ∀ o, (∀ f, ∀ y ∈ (fixed o (forged f g)).support, ¬ y) ∧ ∀ a, ∀ y ∈ (fixed o (exposed a g)).support, ¬ y
variable (T K) in
/-- The machines of S outside C approve the request r, and those of C fall. -/
def excusing (S C : Finset (Party G)) (r : Request (types G Unit)) : Net T K G Unit := discard (each G.n fun i =>
  if i ∈ C then discard (fall T K i) else if i ∈ S then .ask (.step i 1 (.inl (.sign r))) fun _ => .ret () else pure ())
/-- A key is no safer than the weakest committee that holds it. After a move with no fall, T - f approvals and f falls in the new committee, at its own T and f, excuse a message under the old sharing too, within the budget,
the caps and the trust. -/
def NewExcuses : Prop := ∀ G, Ready G → ∀ (T : Site) (K : MoulinMajority.Kem) (o : Tables G) h x y key key' name name' c c' (z : Board T K G) msg, KeyMoved o h x y (fun _ => none) key key' name name' c c' z →
  ∀ S ⊆ G.members 1, ∀ C ⊆ S, #S = G.threshold 1 → #C = G.f 1 → ∃ r z', ((), z') ∈ outcomes o (excusing T K S C r) z ∧ fallen z' = C ∧
    Budget (asRead z').log ∧ Capped (asRead z').log ∧ Excused (asRead z').log key msg
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
