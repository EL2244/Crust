import MoulinMajority.Sealed.Adaptive.Keys.Statement
import MoulinMajority.Adaptive.Witness.Spec
/-! # Witnesses and controls for key runs under the sealed layer with falls

A fall is an adaptive corruption, and a standing machine has not fallen. A good party stands and its steps lie on one line. A branch is one line of replies that the network gives to a run. A fall shows the
seed of the KEM, the hedge, the secrets of all ciphertexts and all processes and shares of a machine. A network that reads the words of the parties, calls the public oracles and runs fallen machines on what
their falls showed carries a key generation to stored shares within the budget and the caps, across f falls, each before a turn of a schedule. The premises can be met at 128 machines, and the goals can
be reached under them. The controls show that the shares of f + 1 fallen machines give the key, that the fall of a sender opens the branch on a changed ciphertext and lets it end in stored shares, that the
later fall of the good parties opens the second of two branches, and that a KEM that shows its secrets opens it with no fall. `Keys/WitnessSigns` and `Keys/WitnessHands` go on to a signature and to a resharing, and `Keys/WitnessVoids` shows how little voids the claims or excuses a message.

*Limits of the runs.* The witnesses choose the oracles, so they bound no chance from below, beyond 0. The run is one key generation in one committee, under the identifier 0. The schedule of falls is fixed
before the run, no fall comes inside a turn, and in `StoresAcrossFalls` none comes after the store. Fallen machines keep to their code, no ciphertext fails, and the reply to the last message is not played.
One table of streams fixes the key, and wide integers are 0, so the key is no secret at these tables, and no claim here shows that f falls are too few. The streams are any streams, moved to the key,
but no claim says that a share differs from the key. In `Mended` they are the same under all pair keys, so the deal of the fallen sender stands as it was sent. In the proofs the pads after the commit
point and the values of the masks and coins of the plain deal are 0, and the mask of the public vector is 2^19 at each place. A code that decodes is shown among at most 128 machines in all. Among some
hundreds more no code has room for all slim messages, and the claims on runs are then empty. The steps and falls of the network are counted, and its calls of oracles are not: a shown state is
run with no cap on its calls.

*Limits of the other claims.* `Met` bounds the terms of the layer, the error of the check and the classical terms of the KEM beside its advantages, and no other term: not the quantum terms of the KEM, not the terms for fixed points
and collisions, and not 2^-133 and 2^-171 for each of the 2^23 keys. Its KEM is a stand-in whose ciphertext shows the secret, so it gives no security, and no witness bounds the advantage against a KEM where a key is made.
Once work is priced, the sum over the 2^23 keys of its setup is void at both of its settings if the 2^128 calls go to streams, at the quantum setting for calls of any kind, and at both for the code as written, by 2^165.6 own steps at 2^56 steps
(by hand, from `Keys/Algorithm/Statement`). `CanBeWon` and its quantum form replay one path as a list of moves
and guess at a constant H and the matrix 0. They do not read what the falls show, and the call in superposition is idle, so they test the goals and not the layer. Of the premises of
`Keys/Quantum/Statement` only the sizes, the counts and the pace are met here. In `Changed` and `GoodFalls` a message stays shut at one table for each given one, under sums of tags that were sent, and no claim bounds what
the network knows before the fall. `GoodFalls` and `BrokenKem` end with points on the sources of signs, and do not go on to the key. At f = 1 the plain deal has no private part, so no point moves. The caps, the hash of the
handed ciphertexts, the pace and the terms for failed and repeated ciphertexts have no control here. No resharing fits at 128 machines in one committee, so `Keys/WitnessHands` meets the premises at two committees of 64. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Adaptive.Witness (large)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} (W : Gear G)

/-- A choice of all answers of the oracles. -/
abbrev Tables (G : Setup) := (z : Oracle G) → Oracle.Ans G z
/-- A program of the network. -/
abbrev Net := Prog (Threshold.Move (layered W)) Threshold.Move.Reply
/-- Machine i falls. -/
def fall (i : Party G) : Net W (Option (Store G × Desk G)) := .ask (.corrupt i) .ret
/-- The machines that have fallen. -/
def fallen {W : Gear G} (w : Log (layered W)) : Finset (Party G) := {j | w.Corrupt j}
/-- The state after the set-up, with the spare keys K, the hedges h and the seeds x. -/
def opening (K : Party G × Party G → Dig) (h x : Party G → Dig) : Config (layered W) :=
  ⟨⟨([], ()), []⟩, fun i => (((fun j => K (pairOf i j), h i), { seed := x i, pk := publicKeys W x }), {}), publicKeys W x⟩
/-- The results of the network p from the state z. -/
def outcomes {W : Gear G} (o : Tables G) (p : Net W α) (z : Config (layered W)) : Set (α × Config (layered W)) := (fixed o (p.serve (model W).answer z)).support
/-- The coins of the ciphertext from i to j, under the hedge h and the draw u. -/
def coinsAt (o : Tables G) (h : Dig) (u : Source) (t : Task G) (i j : Party G) : Short :=
  o (.inr (.coins (o (.inl (.inr (.secret (o (.inl (.inr (.draw h u)))) i u.1)))) t i j))
/-- The key that machine i, with the store s, forms toward j under the name h. -/
def pairKey (o : Tables G) (i : Party G) (s : Store G) (j : Party G) (h : Handle G) : PMF Dig :=
  fixed o (Prod.fst <$> (keyOf W i s.1.1 j (some h)).serve (Purse.use W i) s.2)

/-! ## What a fall shows -/
/-- The inputs that machine i took, oldest first. -/
def inputs {W : Gear G} (w : Log (layered W)) (i : Party G) : List (Command (types G Unit) ⊕ Order G) :=
  w.events.reverse.filterMap fun | .step j _ x _ _ => if j = i then some x else none | _ => none
/-- The code of machine i on the inputs l, from the seed, the hedge and the spare keys in s, with calls of the oracles. -/
def rerun (i : Party G) (s : Store G) (l : List (Command (types G Unit) ⊕ Order G)) : Prog (Oracle G) (Oracle.Ans G) (Store G × Desk G) :=
  l.foldlM (fun z x => Prod.snd <$> running W i z x) ((s.1, { s.2 with made := [] }), {})
/-- By definition, each machine that stands can fall, the fall shows its store and all its processes, it takes no step after that, and a guess that names it does not win. On each path the state of a machine
holds the seed of its listed key. Seed, hedge, spare keys and the recorded inputs give the whole state again. Each ciphertext that the machine sent is an encapsulation on coins
that follow from the hedge, and its secret is kept. Each share that it stored is kept. -/
def FallShows : Prop := ∀ (G : Setup) (W : Gear G),
  (∀ g i, ¬ g.log.Corrupt i → (model W).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) })) ∧
  (∀ g i, g.log.Corrupt i → (∀ run x, (model W).answer (.step i run x) g = pure (none, g)) ∧ ∀ key P, ¬ Keeps g i key P) ∧
  ∀ α o (A : Threshold.Adversary (layered W) α), ∀ y ∈ (fixed o ((model W).play ∅ A)).support, ∀ i, let s := y.2.state i
    (y.2.shared i = (W.K.gen s.1.2.seed).1 ∧ s.1.2.pk = y.2.shared) ∧ fixed o (rerun W i s.1 (inputs y.2.log i)) = .pure s ∧
    (∀ run p t u z n, .step i run (.inr (.start p t u)) z n ∈ y.2.log.events → ∀ c ∈ ((mates i t).sort (· ≤ ·)).zip z.cts,
      ∃ k, encaps W (y.2.shared c.1) (coinsAt o s.1.1.2 u t i c.1) = (c.2, k) ∧ (c, k) ∈ s.1.2.made) ∧
    ∀ run x z n, .step i run x z n ∈ y.2.log.events → ∀ key ∈ z.stored, ∃ r ∈ s.2.records, r.1 = key

/-! ## A network -/
/-- The message has values at the places that a sealed round of a key run fills, and at no others. -/
def Slim (b : Message G) : Prop := cut (2 ^ 21, 2 ^ 11) b.sum = b.sum ∧ cut (2 ^ 18, 2 ^ 18) b.toCoordinator = b.toCoordinator ∧
  (∀ j, cut (2 ^ 12, 2 ^ 12) (b.entry j) = b.entry j) ∧ b.deal = 0 ∧ b.covered = 0
/-- dec undoes the code on slim messages. -/
def Undoes (dec : Bytes → Inner G) : Prop := ∀ t i past (x : Inner G), Slim x.1 → x.1.seeds = (fun _ => none) → dec (List.ofFn (W.code t i past x)) = x
/-- A word for each machine. -/
abbrev Words (G : Setup) := Party G → Said G
def tell (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G) : Net W (Said G) := .ask (.step i run x) fun y => .ret (y.elim {} (·.1))
/-- The machines of s take their orders in rising order. -/
def toEach (s : Finset (Party G)) (x : Party G → Order G) : Net W (Words G) := each G.n fun i => if i ∈ s then tell W i 0 (.inr (x i)) else pure {}
def look (z : Oracle G) : Net W (Oracle.Ans G z) := .ask (.oracle z) .ret
def hashed (x : Hashed G) : Net W Dig := look W (.inl (.inr (.hash x)))
/-- The ciphertext of j for i in the words y of round 1. -/
def sentTo (t : Task G) (y : Words G) (i j : Party G) : Ct := ((((mates j t).sort (· ≤ ·)).zip (y j).cts).lookup i).getD 0
/-- The reply to the words y of round 1 of process p, where party i is handed the ciphertexts c i. It gives the hash and the words of round 2. -/
def greeting (p : ℕ) (t : Task G) (y : Words G) (c : Party G → Party G → Ct) : Net W (Dig × Words G) := do
  let s := everyone t; let u (i : Party G) : Dig := match (y i).word with | .nonce u => u | _ => 0
  let list ← each G.n fun i => (look W (.inr (.cts (only (mates i t) (c i)))) : Net W Dig)
  pure (← hashed W (.view (← hashed W (.rid t (only s u))) {} (only s list)), ← toEach W s fun i => .give p (.greet u (c i) list))
/-- The tag of j for i in the sealed words w of the parties s. -/
def tagIn (s : Finset (Party G)) (w : Words G) (i j : Party G) : Mark := match (w j).word with | .sealed y => (((others s j).zip y.1).lookup i).getD 0 | _ => 0
def sumIn (s : Finset (Party G)) (w : Words G) (i : Party G) : Mark := total ((others s i).map (tagIn s w i))
/-- The inner message in the word y of party i on the hash th, read under a sum of tags. A sealed one counts only if its zero bytes come out. -/
def openBy (dec : Bytes → Inner G) (th : Dig) (y : Said G) (i : Party G) (sum : Mark) : Net W (Inner G) := match y.word with
  | .deal b .. => pure (b, fun _ => none, 0)
  | .sealed y => (fun v => let m := under v y.2.2; if m.take 48 = List.replicate 48 0 then dec (m.drop 48) else ({}, fun _ => none, 0)) <$>
      look W (.inl (.inr (.cover .view sum th i)))
  | _ => pure ({}, fun _ => none, 0)
/-- The inner messages under the tags that were sent. -/
def openAll (dec : Bytes → Inner G) (s : Finset (Party G)) (x : Dig × Words G) : Net W (Party G → Inner G) :=
  each G.n fun i => openBy W dec x.1 (x.2 i) i (sumIn s x.2 i)
/-- The common part: the sum over the parties of the task, and the entries of the senders s. -/
def joint (t : Task G) (s : Finset (Party G)) (spread : Bool) (b : Party G → Message G) : Broadcast G :=
  { sum := ∑ j ∈ t.parties, (b j).sum, list := fun j => if j ∈ s ∧ ¬ spread then (b j).entry j else 0 }
/-- The private part for party j. -/
def handedTo (t : Task G) (spread : Bool) (b : Party G → Message G) (j : Party G) (k : Bool) (i : Party G) : Vals :=
  if spread then codeword t.f (b i).toCoordinator (G.point j) else (b i).deal k j
/-- The next hash and the reply for each party, from the words of the senders s. The network may change the private parts. -/
def replyOn (dec : Bytes → Inner G) (t : Task G) (s : Finset (Party G)) (spread : Bool) (x : Dig × Words G)
    (change : Party G → (Bool → Party G → Vals) → Bool → Party G → Vals := fun _ v => v) : Net W (Dig × (Party G → Given G)) := do
  let m ← openAll W dec s x
  let sum (i : Party G) := if (x.2 i).word matches .sealed _ then some (sumIn s x.2 i) else none
  let part (i : Party G) := change i (handedTo t spread (m · |>.1) i)
  let list ← each G.n fun i => hashed W (.part (part i) (fun j => (m j).2.2 i) (sum i))
  let r := joint t s spread (m · |>.1)
  pure (← hashed W (.view x.1 r (only s list)), fun i => .layer (.reply r (part i) (fun j => (m j).2.2 i) (sum i) list))
/-- One round of process p among all parties of the task. -/
def roundOn (dec : Bytes → Inner G) (p : ℕ) (t : Task G) (spread : Bool) (x : Dig × Words G) : Net W (Dig × Words G) := do
  let z ← replyOn W dec t (everyone t) spread x
  pure (z.1, ← toEach W (everyone t) fun i => .give p (z.2 i))
/-- The key generation of committee 0. -/
abbrev born (G : Setup) : Task G := .keygen 0
/-- Its members start process 0, all on the same period and source bytes. -/
def starting : Net W (Words G) := toEach W (everyone (born G)) fun _ => .start 0 (born G) (0, 0)
variable (dec : Bytes → Inner G) (N : ℕ)
/-- Turn n of the key generation. Turn 0 starts it, turns 1 to N give the replies up to the commit point, and in turn N + 4 the members store. -/
def turn (n : ℕ) (x : Dig × Words G) : Net W (Dig × Words G) :=
  if n = 0 then (0, ·) <$> starting W else if n = 1 then greeting W 0 (born G) x.2 (sentTo (born G) x.2) else roundOn W dec 0 (born G) (n = N + 3) x
/-- The first n turns, where machine i falls before turn T i. -/
def turns (T : Party G → Option ℕ) : ℕ → Net W (Dig × Words G)
  | 0 => pure (0, fun _ => {})
  | n + 1 => do let x ← turns T n; let _ ← each G.n fun i => if T i = some n then discard (fall W i) else pure (); turn W dec N n x
/-- The network keeps what each fall shows, and from then on runs the code of this machine itself. -/
def acting : (z : Threshold.Move (layered W)) → (Party G → Option (Store G × Desk G)) → Net W (z.Reply × (Party G → Option (Store G × Desk G)))
  | .corrupt i, d => (fun y => (y, if y.isSome then update d i y else d)) <$> fall W i
  | .step i run x, d => (d i).elim (.ask (.step i run x) fun y => .ret (y, d)) fun s =>
      (fun y => (some (y.1, []), update d i (some y.2))) <$> (running W i s x).via (look W)
  | z, d => .ask z fun y => .ret (y, d)
/-- A key generation across falls. -/
def making (T : Party G → Option ℕ) : Net W Unit := discard ((turns W dec N T (N + 5)).serve (acting W) fun _ => none)

/-! ## A key generation with falls inside it -/
/-- Committee 0 has members, and the caps allow a key generation. -/
def Ready (G : Setup) : Prop := G.Fit ∧ (G.members 0).Nonempty ∧ 0 < G.maxKeys
/-- The table has g for H, ExpandA and the tie weights, the identifier 0 for the key generation, and wide integers 0. It has the streams T under the run keys of this identifier, for all pair keys or for
those that k admits. It is free on nonces, coins, halves of pair keys, run keys, tags, all other hashes, all other streams and the streams under seals. -/
def Chosen (g : (z : Ora) → z.Ans) (T : Table G) (o : Tables G) (k : Party G × Party G → Dig → Prop := fun _ _ => True) : Prop :=
  (∀ z, o (.inl (.inl z)) = g z) ∧ (∀ u, o (.inl (.inr (.hash (.rid (born G) u)))) = (0 : Dig)) ∧
  (∀ y p a b, k p y → o (.inl (.inr (.streams (o (.inl (.inr (.keyed y (.run 0 p))))) a b))) = T a b) ∧ ∀ y, wideOf (o (.inr (.wide y))) = 0
/-- Among at most 128 machines each KEM goes with a code that decodes, and each g and T have a chosen table. -/
def Decodes : Prop := ∀ G : Setup, (G.n ≤ 128 → ∀ K, ∃ (W : Gear G) (dec : _), W.K = K ∧ Undoes W dec) ∧ ∀ g T, ∃ o : Tables G, Chosen g T o
/-- The ciphertext from i to j in the key generation, and its secret. -/
def made (o : Tables G) (h x : Party G → Dig) (i j : Party G) : Ct × Short := encaps W (publicKeys W x j) (coinsAt o (h i) (0, 0) (born G) i j)
/-- Each of these ciphertexts decapsulates to its secret. -/
def Unfailing (o : Tables G) (h x : Party G → Dig) : Prop := ∀ i j, decaps W (x j) (made W o h x i j).1 = (made W o h x i j).2
/-- The name of the key of i and j, for the ciphertext c from i to j and c' from j to i. -/
def named (i j : Party G) (c c' : Ct) : Handle G := if i < j then (born G, c, c') else (born G, c', c)
/-- The key of two members is the sum of the halves under their two secrets. Each other pair keeps its spare key. -/
def trueKey (o : Tables G) (K : Party G × Party G → Dig) (h x : Party G → Dig) (i j : Party G) : Dig := let y := made W o h x i j; let y' := made W o h x j i; let e := named i j y.1 y'.1
  if i ∈ G.members 0 ∧ j ∈ (G.members 0).erase i then joined (o (.inr (.half (List.ofFn y.2) (W.input i j e)))) (o (.inr (.half (List.ofFn y'.2) (W.input j i e)))) else K (pairOf i j)
/-- The points that member i holds of the dealt values, after the deal on the streams T. -/
def pointsOn (T : Table G) (i : Party G) (b : Bool) : Vals := let t := born G
  t.plan.points t i ⟨fun j => (T i j, T j i), fun b j => t.plan.entry t j ⟨fun k => (T j k, T k j), 0, 0⟩ b i, 0⟩ b
/-- The streams T have the pads of B for all openings, and the points under T are those under B, moved by one vector for each deal. -/
def Moved (B T : Table G) : Prop := (∀ i j n, T i j (.opening n) = B i j (.opening n)) ∧ ∀ b, ∃ v, ∀ i ∈ (born G).holders b, pointsOn T i b = pointsOn B i b + v
variable {W}
/-- The run z ends within the budget and the caps, and no message is excused. Each member that stands has stored one share, a point of polynomials c of degree at most f through the secret s. With it the member has
stored the names of its keys. The key under such a name is the true key, and the partner forms it too, also from what its fall shows, unless it fell before the start. The machines of the
schedule have fallen, and no others. Each fall after the start showed a live process of this run, and no share. -/
structure Ended (o : Tables G) (K : Party G × Party G → Dig) (h x : Party G → Dig) (T : Party G → Option ℕ) (s : Pair) (key : KeyInfo) (c : ℕ → Vals) (z : Config (layered W)) : Prop where
  budget : Budget z.log ∧ Capped z.log ∧ Stored z.log key ∧ ∀ msg, ¬ Excused z.log key msg
  secret : key.committee = 0 ∧ Finds (o (.inl (.inl (.a key.rho)))) key.t s ∧ c 0 = keyAndGram (G.params 0).row s
  stored : ∀ i ∈ G.members 0 \ fallen z.log, ∃ κ, (z.state i).2.records = [(key, curve (G.f 0) c (G.point i), κ)] ∧ ∀ j ∈ (G.members 0).erase i,
    let e := named i j (made W o h x i j).1 (made W o h x j i).1; let k := trueKey W o K h x i j
    κ j = some e ∧ pairKey W o i (z.state i).1 j e = .pure k ∧ (T j ≠ some 0 → pairKey W o j (z.state j).1 i e = .pure k)
  fell : ∀ i, (z.log.Corrupt i ↔ ∃ n ∈ T i, n < N + 5) ∧ ∀ n ∈ T i, i ∈ G.members 0 → 1 ≤ n → n < N + 5 → (z.state i).2.records = [] ∧
    ∃ a ∈ (z.state i).2.procs 0, a.proc.t = born G ∧ a.proc.live ∧ a.proc.depth + 1 = n ∧ (2 ≤ n → a.proc.waits)
/-- Take any committee, table for H, key that passes the key test and streams B. For some streams T that are moved from B the run ends on this key, whichever f machines fall and before whatever turns. This holds for each KEM and code that decodes, for all seeds,
hedges and spare keys, and at all tables that are chosen under the true keys and under which no ciphertext fails. The network makes at most 70 steps and falls for each machine, and starts one key run at each. -/
def StoresAcrossFalls : Prop := ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (T : Table G) (N : ℕ) (key : _) (c : _), Moved B T ∧
  ∀ (W : Gear G) dec, Undoes W dec → (∀ F, Paced (fun _ => making W dec N F) (70 * G.n) univ.offDiag 1) ∧
    ∀ o K h x F, Chosen g T o (fun p y => y = trueKey W o K h x p.1 p.2) → Unfailing W o h x → G.Bears {i | (F i).isSome} →
      ∃ z, ((), z) ∈ outcomes o (making W dec N F) (opening W K h x) ∧ Ended N o K h x F s key c z

/-! ## The premises, and the goals -/
/-- At 128 machines, threshold 128 and f = 63 the premises hold with room for 2^56 steps and falls, under a KEM that never fails and whose ciphertexts repeat with the least chance. The
error of the check and the terms of the layer are then small, against 2^128 classical calls, and against 2^128 calls in superposition in 2^32 layers with 2^64 classical calls. For a
failure rate of 2^-174 and a rate of repeats of 2^-255, with up to 2^20 key runs at each machine, the classical terms of the KEM beside its advantages are small too. -/
def Met : Prop := let M := 2 ^ 56; let c := own large M; let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  Ready large ∧ (∃ (W : Gear large) (dec : _), Fits W (2 ^ 128 + 2 ^ 32 + 2 ^ 64) M ∧ Undoes W dec ∧ W.K.fail = 0 ∧ W.K.clash = 1 / 2 ^ 256 ∧
    ∀ x pk m, decaps W x (encaps W pk m).1 = m ∧ (encaps W pk m).2 = m) ∧
  fallError large ≤ 1 / 2 ^ 138 ∧ addedTerm (.counted (2 ^ 128)) large c M ≤ 1 / 2 ^ 190 ∧ rootTerm v large c M ≤ 1 / 2 ^ 98 ∧ addedTerm v large c M ≤ 1 / 2 ^ 186 ∧
  ∀ (W : Gear large) r, W.K.fail ≤ 1 / 2 ^ 174 → W.K.clash ≤ 1 / 2 ^ 255 → r ≤ 2 ^ 20 →
    OnBytes.placeTerms (kit W univ.offDiag r) ≤ 1 / 2 ^ 139 ∧ ∑ _p ∈ (univ : Finset (Party large)).offDiag, (4 * (2 ^ 128 + c : ℕ) / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 111
/-- The adversary makes the moves xs, whatever the replies, and outputs a. -/
def script (xs : List (Threshold.Move (layered W))) (a : α) : Threshold.Adversary (layered W) α := fun _ => xs.foldr (fun x p => .ask x fun _ => p) (.ret a)
/-- The goal is reached, the machines of F have fallen, and each of them fell inside a key run, before it stored. -/
def amid (F : Finset (Party G)) (win : Goal (layered W) α) : Goal (layered W) α := fun a g => do
  pure ((← win a g) ∧ fallen g.log = F ∧ ∀ i ∈ F, (g.state i).2.records = [] ∧ ∃ b ∈ (g.state i).2.procs 0, b.proc.live ∧ b.proc.waits)
/-- Under these premises any 63 or fewer machines fall inside a key generation, with no call of an oracle by the adversary. Then a forgery, the key, and a share modulo P and modulo q are
each right with a chance above 0. -/
def CanBeWon : Prop := ∃ W : Gear large, Fits W (2 ^ 128) (2 ^ 56) ∧ ∀ F, #F ≤ 63 → ∃ (xs : List (Threshold.Move (layered W))) (f : Claim) (s : Pair) (i : _) (u : _) (v : _),
  (∀ (α : Type) (a : α), (∀ y, Law.Calls Threshold.Move.isOracle (script xs a y) 0) ∧ Paced (script xs a) (2 ^ 56) univ.offDiag 1) ∧
  (∀ win ∈ [forged, amid F forged], 0 < chance W win (script xs f)) ∧
  ∀ a ∈ [Guess.key f.1 s, .modP i f.1 u, .modQ i f.1 v], ∀ win ∈ [exposed, amid F exposed], 0 < chance W win (script xs a)
/-- A forgery by a quantum adversary that makes one call in superposition, ignores its answer and then makes such moves. -/
def CanBeWonQuantum : Prop := ∃ W : Gear large, Fits W (2 ^ 128) (2 ^ 56) ∧ ∀ F, #F ≤ 63 → ∃ (A : Quantum.Attacker _ _ (Threshold.Move.Reply (S := layered W)) Claim) (z : _) (xs : _) (f : _),
  A.Caps Threshold.Move.isOracle 1 1 1 0 ∧ (A.shadow = fun y => .ask (.oracle z) fun _ => script xs f y) ∧ Paced A.shadow (2 ^ 56) univ.offDiag 1 ∧ 0 < chance W (amid F forged) A.shadow

/-! ## Controls -/
variable (W)
/-- After the key generation the machines of F fall. The thief reads the shares that these falls show, and interpolates at 0. -/
def thief (key : KeyInfo) (F : Finset (Party G)) : Net W Pair := do
  making W dec N fun _ => none
  let s ← each G.n fun i => if i ∈ F then fall W i else pure none
  pure (both fun k => (MoulinMajority.through G.point F (fun i => ((s i).bind (·.2.records.lookup key)).elim 0 (·.1)) 0 k).1.valMinAbs)
/-- By definition, one committee with more than f falls voids the budget. At the chosen tables the shares that f + 1 falls show give the key. The count of falls is then the one test that
fails: the caps hold, the session has a good party, and each other member keeps its share. -/
def PastBound : Prop := (∀ (G : Setup) (W : Gear G) (w : Log (layered W)) ρ, G.f ρ < #(G.members ρ ∩ fallen w) → ¬ Budget w) ∧
  ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (T : Table G) (N : ℕ) (key : _), Moved B T ∧ ∀ (W : Gear G) dec o K h x F,
    Undoes W dec → Chosen g T o (fun p y => y = trueKey W o K h x p.1 p.2) → Unfailing W o h x → F ⊆ G.members 0 → #F = G.f 0 + 1 →
    ∃ z, (s, z) ∈ outcomes o (thief W dec N key F) (opening W K h x) ∧ fallen z.log = F ∧ ¬ Budget z.log ∧ fixed o (found (.key key s) z) = .pure True ∧ Capped z.log ∧
      (∀ t rid, Ran z.log t rid → ∃ i ∈ everyone t, Good z.log i rid) ∧ ∀ i ∈ G.members 0 \ F, Keeps z i key fun _ => True
/-- Process p of machine i has sent b as its last message before the commit point. -/
def Sent {W : Gear G} (z : Config (layered W)) (i : Party G) (p : ℕ) (b : Message G) : Prop :=
  ∃ a ∈ (z.state i).2.procs p, ∃ y ∈ a.proc.memory.batch, y.log.head?.map (·.2) = some b
/-- The word y of party i is sealed, and under this sum of tags its zero bytes do not come out. -/
def Shut (o : Tables G) (th : Dig) (y : Said G) (i : Party G) (sum : Mark) : Prop :=
  ∃ c, y.word = .sealed c ∧ (under (o (.inl (.inr (.cover .view sum th i)))) c.2.2).take 48 ≠ List.replicate 48 0
/-- The tables differ at most on halves of pair keys, view tags and the streams under seals. -/
def Varies (o o' : Tables G) : Prop := ∀ z, o' z = o z ∨ z matches .inr (.half ..) | .inl (.inr (.keyed _ (.mark ..))) | .inl (.inr (.cover ..))

/-- The network encapsulates to i on its own coins m, and hands this ciphertext over in place of that of j. It gives the words of round 1, and the hash and the words of round 3. -/
def changing (i j : Party G) (m : Short) : Net W (Words G × Dig × Words G) := do
  let y ← starting W; let pk ← (.ask (.ideal none i) fun k => .ret (k.getD []) : Net W Bytes)
  let x ← greeting W 0 (born G) y fun a b => if a = i ∧ b = j then (encaps W pk m).1 else sentTo (born G) y a b
  pure (y, ← roundOn W dec 0 (born G) false x)
/-- Then j falls. With its seed the network reads the ciphertext of i, forms the key that i holds toward j and the tag that i expects, and reads the message of i under the new sum. -/
def prying (i j : Party G) (m : Short) (y : Words G × Dig × Words G) : Net W (Option (Mark × Inner G)) := do
  let some s ← fall W j | pure none
  let c := sentTo (born G) y.1 j i; let c' := encaps W (s.1.2.pk i) m; let e := named i j c c'.1; let all := everyone (born G)
  let k := joined (← look W (.inr (.half (List.ofFn (decaps W s.1.2.seed c)) (W.input i j e)))) (← look W (.inr (.half (List.ofFn c'.2) (W.input j i e))))
  let tag : Mark ← look W (.inl (.inr (.keyed k (.mark .view j i y.2.1))))
  let sum := total ((others all i).map (update (tagIn all y.2.2 i) j tag))
  (fun b => some (sum, b)) <$> openBy W dec y.2.1 (y.2.2 i) i sum
/-- A changed ciphertext. At each table all members seal a message of round 3, and the fall of j opens that of i, within the budget. While j stands the branch is dead at some
table that varies each given one, if the two ciphertexts differ: the tags that were sent do not open the message of i, and i drops its run on the reply of the network. -/
def Changed : Prop := ∀ G, Ready G → ∀ (W : Gear G) dec o K h x m, ∀ i ∈ G.members 0, ∀ j ∈ (G.members 0).erase i, let c := encaps W (publicKeys W x i) m
  Undoes W dec → Unfailing W o h x → decaps W (x i) c.1 = c.2 →
  (∃ y z, (y, z) ∈ outcomes o (changing W dec i j m) (opening W K h x) ∧ fallen z.log = ∅ ∧ Budget z.log ∧ (∀ k ∈ G.members 0, (y.2.2 k).word matches .sealed _) ∧
    ∃ b z', (some b, z') ∈ outcomes o (prying W dec i j m y) z ∧ fallen z'.log = {j} ∧ Budget z'.log ∧ ¬ Shut o y.2.1 (y.2.2 i) i b.1 ∧ Sent z' i 0 b.2.1) ∧
  (c.1 ≠ (made W o h x j i).1 → ∃ o', Varies o o' ∧ ∃ y z, (y, z) ∈ outcomes o' (changing W dec i j m) (opening W K h x) ∧
    Shut o' y.2.1 (y.2.2 i) i (sumIn (everyone (born G)) y.2.2 i) ∧
    ∃ y' z', (y', z') ∈ outcomes o' (roundOn W dec 0 (born G) false y.2) z ∧ (y'.2 i).word matches .nothing ∧ ∃ a ∈ (z'.state i).2.procs 0, ¬ a.proc.live)
/-- After round 3 on the changed ciphertext j falls. The network adds its own secret to the store of j, runs j again on the two recorded replies as the sender of this
ciphertext, and then runs j to the end. -/
def mending (i j : Party G) (m : Short) : Net W Unit := do
  let t := born G; let y ← starting W; let pk ← (.ask (.ideal none i) fun k => .ret (k.getD []) : Net W Bytes); let e := encaps W pk m
  let c (a b : Party G) := if a = i ∧ b = j then e.1 else sentTo t y a b
  let x ← greeting W 0 t y c; let x' ← roundOn W dec 0 t false x
  let some (s, _) ← fall W j | pure ()
  let u (k : Party G) : Dig := match (y k).word with | .nonce u => u | _ => 0
  let list ← each G.n fun k => (look W (.inr (.cts (only (mates k t) (c k)))) : Net W Dig)
  let a : Seat G := ⟨{ t := t, source := (0, 0), nonce := u j }, fun _ => none, 0, update (sentTo t y · j) i e.1⟩
  let z ← (running W j ((s.1, { s.2 with made := ((i, e.1), e.2) :: s.2.made }), { procs := update (fun _ => none) 0 (some a) }) (.inr (.give 0 (.greet u (c j) list)))).via (look W)
  let z ← (running W j z.2 (.inr (.give 0 ((← replyOn W dec t (everyone t) false x).2 j)))).via (look W)
  discard (((List.range' 3 (N + 2)).foldlM (fun x n => turn W dec N n x) (x'.1, update x'.2 j z.1)).serve (acting W) (update (fun _ => none) j (some z.2)))
/-- At the chosen tables the branch on the changed ciphertext then ends in stored shares within the budget, and i has stored the name with the ciphertext of the network. -/
def Mended : Prop := ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (T : Table G) (N : ℕ) (key : KeyInfo) (c : ℕ → Vals), Moved B T ∧
  ∀ (W : Gear G) dec o K h x m, ∀ i ∈ G.members 0, ∀ j ∈ (G.members 0).erase i, let e := encaps W (publicKeys W x i) m
  Undoes W dec → Chosen g T o → Unfailing W o h x → decaps W (x i) e.1 = e.2 →
  ∃ z, ((), z) ∈ outcomes o (mending W dec N i j m) (opening W K h x) ∧ fallen z.log = {j} ∧ Budget z.log ∧ Capped z.log ∧ Stored z.log key ∧
    Finds (g (.a key.rho)) key.t s ∧ c 0 = keyAndGram (G.params 0).row s ∧ ∀ k ∈ (G.members 0).erase j,
      ∃ κ, (z.state k).2.records = [(key, curve (G.f 0) c (G.point k), κ)] ∧ (k = i → κ j = some (named i j (made W o h x i j).1 e.1))

/-- After the words y of round 1 the members of E are copied after their deal. The processes 0 of all members take the reply to round 2, and the copies take a reply whose private parts are moved by δ. It gives the
messages of round 3 that it reads on the first branch, and the hash and the words of each branch. -/
def forking (E : Finset (Party G)) (δ : Party G → Bool → Party G → Vals) (y : Words G) : Net W ((Party G → Inner G) × (Dig × Words G) × Dig × Words G) := do
  let all := everyone (born G); let x ← greeting W 0 (born G) y (sentTo (born G) y)
  let _ ← toEach W E fun _ => .copy 0 1
  let x' ← roundOn W dec 0 (born G) false x; let m ← openAll W dec all x'
  let z ← replyOn W dec (born G) all false x fun i v => v + δ i
  pure (m, x', z.1, ← toEach W E fun i => .give 1 (z.2 i))
/-- Then the machines of C fall. The network forms their tags on the second hash by their code. It gives the words with these tags, and the messages that it reads on the second branch. -/
def unsealing (C : Finset (Party G)) (x : Dig × Words G) : Net W (Words G × (Party G → Inner G)) := do
  let s ← each G.n fun g => if g ∈ C then fall W g else pure none
  let w ← each G.n fun g => (s g).elim (pure (x.2 g)) fun s => (fun y => { word := .sealed y.1 }) <$>
    (((Wish.old ((s.2.procs 0).elim (fun _ => none) (·.ring)) (.close .view x.1 (everyone (born G)) false [])).real W g s.1.1.1 s.1.1.2).serve (Purse.use W g) s.1.2).via (look W)
  (w, ·) <$> openAll W dec (everyone (born G)) (x.1, w)
/-- The move e of the point of dealer i on plain value n, when its private part moves by δ. -/
def moved (i : Party G) (δ : Bool → Party G → Vals) (n : ℕ) : Moulin.Fp := let t := born G
  (t.plan.outputs t false t.dealers (fun j => if t.Unseeded false j i then δ false j else 0) n).1
/-- The point of dealer i, from its two messages of round 3. -/
def solved (i : Party G) (e : Moulin.Fp) (b b' : Message G) (n : ℕ) : Moulin.Fp :=
  (((b'.sum n).1 - (b.sum n).1) / (weightIn (born G).dealers.toFinset i).1 - e ^ 2) / (2 * e)
variable {W} in
/-- Party i sent b on the first branch and b' on the second, and its word y on the hash th opens under the tags in the words w. If i deals, b and b' give its point on each source of a sign that δ moves. -/
def Opened (o : Tables G) (z : Config (layered W)) (i : Party G) (δ : Bool → Party G → Vals) (th : Dig) (y : Said G) (w : Words G) (b b' : Message G) : Prop :=
  ¬ Shut o th y i (sumIn (everyone (born G)) w i) ∧ Sent z i 0 b ∧ Sent z i 1 b' ∧ ∀ a ∈ (z.state i).2.procs 0, ∀ r ∈ a.proc.memory.batch, ∀ n < (born G).plan.signs,
    i ∈ (born G).dealers → moved i δ n ≠ 0 → solved i (moved i δ n) b b' n = ((born G).plan.points (born G) i r.own false n).1
/-- The good parties fall. Let C hold 1 to f members, and E all others. At each table, after the fork nobody has fallen, the budget holds, and the good members are those of C. Then these fall. At
most f have fallen and #E fork, but the budget fails, and the messages of round 3 of both branches are open. While C
stands, at some table that varies the given one and keeps both hashes, no message of the second branch opens under the tags of E alone, nor, if the hashes differ, with the tags that C sent on the first
branch. From f = 2 on some δ moves the points of all dealers. With as many members as the threshold and f falls, this is the edge of `Borne`: f and #E add up to the threshold. -/
def GoodFalls : Prop := ∀ G, Ready G → (∀ (W : Gear G) dec o K h x δ, ∀ C ⊆ G.members 0, let E := G.members 0 \ C; let all := everyone (born G)
  C.Nonempty → #C ≤ G.f 0 → Undoes W dec → Unfailing W o h x →
  ∃ y z rid, (y, z) ∈ outcomes o (starting W >>= forking W dec E δ) (opening W K h x) ∧ fallen z.log = ∅ ∧ Budget z.log ∧ Ran z.log (born G) rid ∧ (∀ i ∈ G.members 0, Good z.log i rid ↔ i ∈ C) ∧
    (∃ b z', (b, z') ∈ outcomes o (unsealing W dec C y.2.2) z ∧ fallen z'.log = C ∧ Forked z'.log (fun _ => #E) ∧ ¬ Budget z'.log ∧
      ∀ i ∈ E, Opened o z' i (δ i) y.2.2.1 (y.2.2.2 i) b.1 (y.1 i).1 (b.2 i).1) ∧
    ∃ o', Varies o o' ∧ ∃ y' z', (y', z') ∈ outcomes o' (starting W >>= forking W dec E δ) (opening W K h x) ∧ y'.2.1.1 = y.2.1.1 ∧ y'.2.2.1 = y.2.2.1 ∧ ∀ i ∈ E,
      Shut o' y'.2.2.1 (y'.2.2.2 i) i (sumIn all y'.2.2.2 i) ∧ (y.2.1.1 ≠ y.2.2.1 → Shut o' y'.2.2.1 (y'.2.2.2 i) i (sumIn all (fun k => if k ∈ C then y'.2.1.2 k else y'.2.2.2 k) i))) ∧
  (2 ≤ G.f 0 → ∃ δ : Party G → _, ∀ i ∈ (born G).dealers, ∀ n < (born G).plan.signs, moved i (δ i) n ≠ 0)
/-- The same fork, where peek reads the secret of a ciphertext. The network forms the keys and the tags of C from the ciphertexts of round 1, with no fall. -/
def peeking (peek : Ct → Short) (C E : Finset (Party G)) (δ : Party G → Bool → Party G → Vals) :
    Net W (((Party G → Inner G) × (Dig × Words G) × Dig × Words G) × Words G × (Party G → Inner G)) := do
  let all := everyone (born G); let y ← starting W; let r ← forking W dec E δ y
  let w ← each G.n fun g => if g ∈ C then (fun l => { word := .sealed (l, [], []) }) <$> (others all g).mapM fun i => do
      let c := sentTo (born G) y i g; let c' := sentTo (born G) y g i; let e := named g i c c'
      let k := joined (← look W (.inr (.half (List.ofFn (peek c)) (W.input g i e)))) (← look W (.inr (.half (List.ofFn (peek c')) (W.input i g e))))
      (look W (.inl (.inr (.keyed k (.mark .view g i r.2.2.1)))) : Net W Mark)
    else pure (r.2.2.2 g)
  pure (r, w, ← openAll W dec all (r.2.2.1, w))
/-- The KEM is needed. If its ciphertexts show their secrets, as those of the KEM in `Met` do, both branches open with no fall, at each table where no decapsulation fails and for each code that decodes, within the budget and the caps. -/
def BrokenKem : Prop := ∀ G, Ready G → ∀ (W : Gear G) dec peek o K h x δ, ∀ C ⊆ G.members 0, let E := G.members 0 \ C
  C.Nonempty → Undoes W dec → Unfailing W o h x → (∀ pk m, peek (encaps W pk m).1 = (encaps W pk m).2) →
  ∃ y z, (y, z) ∈ outcomes o (peeking W dec peek C E δ) (opening W K h x) ∧ fallen z.log = ∅ ∧ Budget z.log ∧ Capped z.log ∧
    ∀ i ∈ E, Opened o z i (δ i) y.1.2.2.1 (y.1.2.2.2 i) y.2.1 (y.1.1 i).1 (y.2.2 i).1
end MoulinMajority.Adaptive.Sealed.Keys.Witness
