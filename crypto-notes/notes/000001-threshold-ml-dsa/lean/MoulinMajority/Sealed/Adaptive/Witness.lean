import MoulinMajority.Sealed.Adaptive.Statement
import MoulinMajority.Adaptive.Witness.Spec
/-! # Witnesses and controls for the sealed layer with falls

A fall is an adaptive corruption, and a standing machine has not fallen. The premises can be met at 128 machines beside a protected key. A fall shows the store and all
processes of a machine. A network that reads the words of the parties, calls the public oracles and runs fallen machines on what their falls showed carries a batch and an
online phase to a valid signature within the budget, across f falls at any turns and beside copies. The controls show that the goals can be reached within the budget, that
f + 1 falls give the key, and that the budget is tight: recorded disclosures of T - f copies open when f good machines fall later, and they give the key.

*Limits of the runs.* The witnesses choose the oracles, so they bound no chance from below, beyond 0. The run is one plain batch of four attempts among all machines of one
committee, with one phase on one attempt. Fallen machines keep to their code. No packed batch, helper, resharing, handed tag or fall in the set-up is played. In the proofs
the key has two entries 1, the matrix is diagonal, the nonce is constant in each part, H takes three values and the tie weights are 0, as in `Witness/NonzeroKey`. All dithers and the masks of the nonces modulo P are 0, so each rounded share
is 0. Each party holds the mask of the key (1 at each place) and the shared part of the nonce modulo q whole. The streams are the same under each true run key, for all pair
keys and identifiers. They are free under all other keys. At the one table of the control in `Tight`, each key but 0 gives the streams of the true run keys, so its last step is shown to fail for the key 0 alone. The steps and falls of the network are counted, and its calls of oracles are not:
a shown state is run with no cap on its calls.

*Limits of the other claims.* `Met` bounds the terms of the layer and the error of the check alone. Once calls are priced, the sum over the 2^23 keys of its setup is void at both of
its settings if the 2^128 calls go to streams (from about 2^118 classical calls and 2^100 in superposition, by `Algorithm/Statement`). Its quantum setting is void for 2^128 calls of any kind,
and both are void for the code as written, by 2^165.6 own steps at 2^56 steps (by hand). `CanBeWon` and its quantum form are guesses at a
constant H and the matrix 0, with a code of length 0 and no step of a machine. They do not read what the falls show, and the call in superposition is idle, so they test the goals and not
the layer. `StaysShut` holds also with no other party, so it says nothing on a missing tag, and no claim here bounds what the network knows before the falls in `Tight`. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Witness (large)
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type} (D : Form G V)

/-- A choice of all answers of the oracles. -/
abbrev Tables (G : Setup) := (z : Oracle G) → Oracle.Ans G z
/-- The game of `chance`, up to the output of the adversary. -/
def play (A : Threshold.Adversary (layered D) α) : Prog (Oracle G) (Oracle.Ans G) (α × Config (layered D)) := do
  let (pub, state, C) ← (layered D).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (model D).answer ⟨⟨pub, C.map .corrupt⟩, state, C⟩
/-- A program of the network. -/
abbrev Net := Prog (Threshold.Move (layered D)) Threshold.Move.Reply
/-- Machine i falls. -/
def fall (i : Party G) : Net D (Option (Store G × Desk G V)) := .ask (.corrupt i) .ret
/-- The machines that have fallen. -/
def fallen {D : Form G V} (w : Log (layered D)) : Finset (Party G) := {j | w.Corrupt j}

/-! ## What a fall shows -/
/-- The inputs that machine i took, oldest first. -/
def inputs {D : Form G V} (w : Log (layered D)) (i : Party G) : List (Command (types G V) ⊕ Order G V) :=
  w.events.reverse.filterMap fun | .step j _ x _ _ => if j = i then some x else none | _ => none
/-- The code of machine i on the inputs l, with the store s and calls of the oracles. -/
def rerun (i : Party G) (s : Store G) (l : List (Command (types G V) ⊕ Order G V)) : Prog (Oracle G) (Oracle.Ans G) (Desk G V) :=
  l.foldlM (fun d x => Prod.snd <$> (d.step i D s.1 x).via (Want.real i s.2.1 s.2.2)) {}
/-- By definition, each machine that stands can fall, the fall shows its store and all its processes, and it takes no step after that. On each path the
pair keys that a fall shows are those of the partners, the store and the recorded inputs give all processes again, and the place of a shown share wins nothing. -/
def FallShows : Prop := ∀ (G : Setup) (V : Type) (D : Form G V),
  (∀ g i, ¬ g.log.Corrupt i → (model D).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) })) ∧
  (∀ g i run x, g.log.Corrupt i → (model D).answer (.step i run x) g = pure (none, g)) ∧
  ∀ α o (A : Threshold.Adversary (layered D) α), ∀ y ∈ (fixed o (play D A)).support, ∀ i, let s := y.2.state i
    (∀ j, s.1.2.1 j = (y.2.state j).1.2.1 i) ∧ fixed o (rerun D i s.1 (inputs y.2.log i)) = .pure s.2 ∧
    (y.2.log.Corrupt i → ∀ no P, (∃ z ∈ s.1.1[no]?, z.1 = i) → ¬ Holds y.2 no P)

/-! ## The premises, and the goals -/
/-- The set-up can end within the budget after k falls, with a key that counts and is protected. A machine that stands keeps a share of it, and each such
machine admits a batch of all machines under this key. -/
def Protected (k : ℕ) : Prop := ∃ o, ∃ y ∈ (fixed o (play D fun _ => pure ())).support, ∃ key ∈ y.2.log.pub.1, #(fallen y.2.log) = k ∧
  Budget y.2.log ∧ Given D.level y.2.log.pub (holding G V D.level y.2.log.pub.1 key) ∧ Stands y.2 key.keyNo ∧
  (model D).Protects y.2.log true (holding G V D.level y.2.log.pub.1 key) ∧ ∀ j ∉ fallen y.2.log, Admits j (y.2.state j).1.1 (.batch univ key 4)
/-- At 128 parties, threshold 128 and f = 63 the premises hold with room for 2^56 steps and falls, beside a set-up that can end with a protected key
after any number of falls up to f. The error of the check and the terms of the layer are then small, against 2^128 classical calls, and
against 2^128 calls in superposition in 2^32 layers with 2^64 classical calls. -/
def Met : Prop := let n₀ := 2 ^ 13; let M := 2 ^ 56; let c := n₀ + own large M; let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  (∀ k ≤ 63, ∃ D : Form large Unit, Fits D n₀ n₀ n₀ (2 ^ 128 + 2 ^ 32 + 2 ^ 64) M ∧ Protected D k) ∧ fallError large ≤ 1 / 2 ^ 138 ∧
  addedTerm (.counted (2 ^ 128)) large c M ≤ 1 / 2 ^ 190 ∧ rootTerm v large c M ≤ 1 / 2 ^ 98 ∧ addedTerm v large c M ≤ 1 / 2 ^ 187
/-- The adversary lets the machines of l fall, and outputs a. -/
def afterFalls (l : List (Party G)) (a : α) : Threshold.Adversary (layered D) α := fun _ => (fun _ => a) <$> l.mapM (fall D)
/-- Under these premises k machines fall in the set-up and 63 - k after it, with no call of an oracle. Then a forgery, also at each level of the common game, the key,
and a share modulo P and modulo q are each right with a chance above 0. -/
def CanBeWon : Prop := ∀ k ≤ 63, ∃ (D : Form large Unit) (l : List (Party large)) (f : _) (no : ℕ) (s : Pair) (x : _) (w : _),
  Fits D (2 ^ 13) (2 ^ 13) (2 ^ 13) (2 ^ 128) (2 ^ 56) ∧ l.length = 63 - k ∧
  (∀ (α : Type) (a : α), (∀ i, Law.Calls Threshold.Move.isOracle (afterFalls D l a i) 0) ∧ Sends Threshold.Move.isOracle (afterFalls D l a) 63) ∧
  Leaves (fun y => y.2.shared.length = k ∧ #(fallen y.2.log) = 63) (play D (afterFalls D l ())) ∧
  0 < forgery D (afterFalls D l f) ∧ (∀ level, 0 < forgeryAt D level (afterFalls D l f)) ∧ ∀ a ∈ [Guess.key no s, .modP no x, .modQ no w], 0 < exposure D (afterFalls D l a)
/-- A forgery after one call in superposition and 63 - k orders to fall. The claim does not count the machines that have fallen. -/
def CanBeWonQuantum : Prop := ∀ k ≤ 63, ∃ (D : Form large Unit) (l : List (Party large)) (f : Forgery (types large Unit)) (z : Oracle large)
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply _), Fits D (2 ^ 13) (2 ^ 13) (2 ^ 13) (1 + 1 + 0) (2 ^ 56) ∧ l.length = 63 - k ∧
  A.Caps Threshold.Move.isOracle 1 1 1 0 ∧ Sends Threshold.Move.isOracle A.shadow 63 ∧
  (A.shadow = fun i => .ask (.oracle z) fun _ => afterFalls D l f i) ∧ 0 < forgery D A.shadow

/-! ## A network -/
/-- The message has values at the places that a sealed round of a plain batch fills, and at no others. -/
def Narrow (b : Message G) : Prop := cut (2 ^ 21, 0) b.sum = b.sum ∧ cut (2 ^ 18, 2 ^ 18) b.toCoordinator = b.toCoordinator ∧
  (∀ j, cut (2 ^ 12, 2 ^ 12) (b.entry j) = b.entry j) ∧ b.deal = 0 ∧ b.covered = 0
/-- dec undoes the code on narrow messages. -/
def Undoes (W : Wire G) (dec : Bytes → Inner G) : Prop := ∀ t i past (x : Inner G), Narrow x.1 → x.1.seeds = (fun _ => none) →
  dec (List.ofFn (W.code t i past x)) = x
def tell (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V) : Net D (Word G) := .ask (.step i run x) fun y => .ret (y.elim .nothing (·.1.1))
def point (x : Point G) : Net D x.Ans := .ask (.oracle (.inr x)) .ret
/-- Calls of H and ExpandA. -/
def hashing (p : X α) : Net D α := p.via fun z => .ask (.oracle (.inl z)) .ret
/-- Process 0 of each machine takes its input. -/
def toAll (x : Party G → Input G V) : Net D (Party G → Word G) := each G.n fun i => tell D i 0 (.inr (.give 0 (x i)))
/-- The sum of the tags for party i in the sealed words w of all others. -/
def sumFor (w : Party G → Word G) (i : Party G) : Mark :=
  total ((others univ i).map fun j => match w j with | .sealed y => (((others univ j).zip y.1).lookup i).getD 0 | _ => 0)
/-- The inner message of party i. A sealed one counts only if its zero bytes come out. -/
def opened (dec : Bytes → Inner G) (th : Dig) (w : Party G → Word G) (i : Party G) : Net D (Inner G) := match w i with
  | .deal b .. => pure (b, fun _ => none, 0)
  | .sealed y => (fun s => let m := under s y.2.2; if m.take 48 = List.replicate 48 0 then dec (m.drop 48) else ({}, fun _ => none, 0)) <$>
      point D (.cover .view (sumFor w i) th i)
  | _ => pure ({}, fun _ => none, 0)
/-- The common part for the messages b, with the further fields of r. -/
def common (t : Task G) (spread : Bool) (b : Party G → Message G) (r : Broadcast G) : Broadcast G :=
  { r with sum := ∑ j ∈ t.dealers.toFinset, (b j).sum, list := fun j => if j ∈ t.parties ∧ ¬ spread then (b j).entry j else 0 }
/-- The private part for party j. -/
def handedTo (t : Task G) (spread : Bool) (b : Party G → Message G) (j : Party G) (k : Bool) (i : Party G) : Vals :=
  if spread then codeword t.f (b i).toCoordinator (G.point j) else (b i).deal k j
/-- The replies to the words w with the inner messages m, with their sums and the list of hashes. It gives the next transcript hash and the next words. -/
def relay (t : Task G) (spread : Bool) (r : Broadcast G) (th : Dig) (w : Party G → Word G) (m : Party G → Inner G) : Net D (Dig × (Party G → Word G)) := do
  let sum (i : Party G) := if w i matches .sealed _ then some (sumFor w i) else none
  let list ← each G.n fun i => point D (.hash (.part (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i)))
  let r := common t spread (m · |>.1) r
  pure (← point D (.hash (.view th r list)), ← toAll D fun i => .reply r (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i) list)
def body : Word G → Message G | .clear b _ => b | _ => {}
def tagsOf : Word G → Party G → Mac | .clear _ y => y | _ => 0
def drawn : Word G → Dig | .nonce u => u | _ => 0
/-- One round of online phase 0. -/
def pass (t : Task G) (spread : Bool) (w : Party G → Word G) : Net D (Party G → Word G) := toAll D fun j =>
  .online 0 (fun i => if spread then codeword t.f (body (w i)).toCoordinator (G.point j) else (body (w i)).entry i) fun i => tagsOf (w i) j
/-- What the network is given: a decoder, the key, the number N of replies up to the commit point, the request, and any party. -/
structure Course (G : Setup) (V : Type) where (dec : Bytes → Inner G) (key : KeyInfo) (N : ℕ) (r : Request (types G V)) (any : Party G)
/-- What it keeps: the identifier, the transcript hash, the last words, the words of round 2 of the phase, the messages that it opened in each round
of the batch, and the common parts from reply 2 on. -/
structure Held (G : Setup) where
  (rid th : Dig := 0) (w w₂ : Party G → Word G := fun _ => .nothing) (heard : ℕ → Party G → Message G := fun _ _ => {}) (past : List (Broadcast G) := [])
variable (c : Course G V) (x : Held G)
/-- A plain batch of four attempts among all machines. -/
def Course.t : Task G := .batch univ c.key 4
/-- The network audits the first four candidates. -/
def audit (G : Setup) : Broadcast G := { audited := range 4 }
/-- The sum of the rounded values of round 3, for attempt τ. -/
def summed (τ k : ℕ) : Fq := ∑ i ∈ c.t.rounders, ((x.heard 3 i).toCoordinator (2816 * candidateOf c.t (audit G) τ + k)).2
/-- The public outputs of the batch and the outputs of each party as functions of what it holds. They follow from the common parts. -/
def ended : Option (PrepResult G) := match (c.t.plan.party c.t c.any).after (({} :: x.past).map fun r => (r, r.list)) with | .done κ => some κ | _ => none
/-- The further fields of reply n: the audit in reply 3, and the image of the rounded values in reply 4. -/
def further (A : Mat) (n : ℕ) : Broadcast G := if n = 3 then audit G else
  if n = 4 then { word := ofQ fun k => nth (imageOf A (summed c x (k / 1536))) (k % 1536) } else {}
/-- Turn n of the network. In turn 0 all machines start process 0 on the same period and source bytes. Turns 1 to N give the replies up to the
commit point, and two more turns load the key. Then all machines approve the request, open the online phase and take its five replies. -/
def turn (n : ℕ) : Net D (Held G) :=
  if n = 0 then (fun w => { x with w := w }) <$> each G.n fun i => tell D i 0 (.inr (.start 0 c.t (0, 0)))
  else if n = 1 then do
    let h ← point D (.hash (.part 0 0 none)); let rid ← point D (.hash (.rid c.t fun i => drawn (x.w i)))
    pure { x with rid := rid, th := ← point D (.hash (.view rid {} fun _ => h)), w := ← toAll D fun _ => .first (fun i => drawn (x.w i)) fun _ => h }
  else if n ≤ c.N + 2 then do
    let m ← each G.n (opened D c.dec x.th x.w); let r := further c x (← hashing D (call (Ora.a c.key.rho))) n
    let y ← relay D c.t (n = c.N + 1) r x.th x.w m
    pure { x with th := y.1, w := y.2, heard := update x.heard n (m · |>.1), past := x.past ++ [common c.t (n = c.N + 1) (m · |>.1) r] }
  else if n = c.N + 3 then (fun _ => x) <$> each G.n fun i => tell D i 1 (.inl (.sign c.r))
  else if n = c.N + 4 then (fun w => { x with w := w }) <$> toAll D fun _ => .sign 0 c.r
  else (fun w => { x with w := w, w₂ := if n = c.N + 5 then w else x.w₂ }) <$> pass D c.t (n = c.N + 6) x.w
/-- The signature of the first attempt, from the words of rounds 2 and 6 of the phase and the public part y of the nonce. There is none unless
each party has sent its message of round 6 and both lists fit. -/
def finish : X (Option Sig) :=
  let line (w : Party G → Word G) := fit G.point c.t.parties c.t.f fun i => (body (w i)).toCoordinator
  if (∀ i, x.w i matches .clear ..) ∧ (line x.w₂).isSome ∧ (line x.w).isSome then do
    let A ← call (Ora.a c.key.rho); let mu ← digest hash (c.key.pk A) c.r.msg
    let y (k : ℕ) : Fq := summed c x 0 k + (flat (rounded c.t (((ended c x).bind (·.revealed 0)).getD 0) 0) k : ℤ)
    let wt := enc' 14 fun k : Fin (6 * 256) => ((line x.w₂).getD 0 0 k).2 + imageOf A y k
    pure ((← pickOffset c.t.row hash A mu wt).map fun p =>
      Correct.assemble (c.key.pk A) wt p fun k => ((line x.w).getD 0 0 k).2 + y k + Correct.offset p.k k)
  else pure none
/-- The turn before which each machine falls, the machines that are copied after their deal, and the turn before which each copy takes End. -/
structure Times (G : Setup) where (fall stop : Party G → Option ℕ := fun _ => none) (copied : Finset (Party G) := ∅)
/-- Falls, copies and End before turn n. The copy is process 1. -/
def before (s : Times G) (n : ℕ) : Net D (Party G → Unit) := each G.n fun i => do
  if s.fall i = some n then discard (fall D i)
  if n = 2 ∧ i ∈ s.copied then discard (tell D i 0 (.inr (.copy 0 1)))
  if s.stop i = some n then discard (tell D i 0 (.inr (.give 1 .stop)))
/-- The first n turns. -/
def turns (s : Times G) : ℕ → Net D (Held G)
  | 0 => pure {}
  | n + 1 => do let x ← turns s n; let _ ← before D s n; turn D c x n
/-- The network keeps what each fall shows, and from then on runs the code of this machine itself. -/
def acting : (z : Threshold.Move (layered D)) → (Party G → Option (Store G × Desk G V)) → Net D (z.Reply × (Party G → Option (Store G × Desk G V)))
  | .corrupt i, d => (fun y => (y, if y.isSome then update d i y else d)) <$> fall D i
  | .step i run z, d => (d i).elim (.ask (.step i run z) fun y => .ret (y, d)) fun s => (fun y => (some (y.1, []), update d i (some (s.1, y.2)))) <$>
      ((s.2.step i D s.1.1 z).via (Want.real i s.1.2.1 s.1.2.2)).via fun z => .ask (.oracle z) .ret
  | z, d => .ask z fun y => .ret (y, d)
/-- A batch, its load and an online phase, across falls and beside copies. -/
def network (s : Times G) : Net D (Option Sig) := Prod.fst <$> (turns D c s (c.N + 10) >>= fun x => hashing D (finish c x)).serve (acting D) fun _ => none

/-! ## Runs -/
/-- One committee holds all machines, and the caps allow a key generation. -/
def Single (G : Setup) : Prop := G.Fit ∧ G.members 0 = univ ∧ 0 < G.n ∧ G.n ≤ G.maxRuns ∧ 0 < G.maxKeys
/-- The tables agree on H, ExpandA, the hash of the tie weights and the streams of dithers. Under each run key that the pair keys K give, o' has the streams
that o has under the key 1. All nonces, seeds, keys, tags, hashes, streams under seals and streams under other keys are free. -/
def Alike (K : Party G × Party G → Dig) (o o' : Tables G) : Prop := (∀ z, o' (.inl z) = o (.inl z)) ∧
  (∀ rid a b, o' (.inr (.streams (o' (.inr (.keyed (K (pairOf a b)) (.run rid (pairOf a b))))) a b)) = o (.inr (.streams 1 a b))) ∧
  ∀ x y z i c, o' (.inr (.dither x y z i c)) = o (.inr (.dither x y z i c))
/-- The state after a set-up with no fall, with the kept shares l, the pair keys K and the hedges h. -/
def opening (D : Form G Unit) (l : Shares G) (K : Party G × Party G → Dig) (h : Party G → Dig) : Config (layered D) :=
  ⟨⟨(l.map (·.2.1), ()), []⟩, fun i => ((mine l i, fun j => K (pairOf i j), h i), {}), []⟩
/-- The set-up makes at most 36 acts for each machine and starts no batch. With all pair keys and hedges it can end with no fall and with the shares l of one
key. They lie on polynomials of degree f through a secret s in range whose image is t, and requests name the threshold of the committee. -/
structure Made (D : Form G Unit) (o : Tables G) (l : Shares G) (key : KeyInfo) (s : Pair) : Prop where
  acts : Law.Calls (fun _ => true) D.driver (36 * G.n) ∧ Law.Calls startsBatch D.driver 0
  ends : ∀ K h, opening D l K h ∈ (fixed o (Prod.snd <$> play D fun _ => pure ())).support
  one : key.committee = 0 ∧ (∀ y ∈ l, y.2.1 = key) ∧ ∀ l no, D.level l no = G.threshold 0
  shared : Finds (o (.inl (.a key.rho))) key.t s ∧ ∃ v, v 0 = keyAndGram (G.params 0).row s ∧
    ∀ j, share l (.batch univ key 4) j = some (curve (G.f 0) v (G.point j))
/-- The results of the network p from the state z. -/
def outcomes {D : Form G V} (o : Tables G) (p : Net D α) (z : Config (layered D)) : Set (α × Config (layered D)) := (fixed o (p.serve (model D).answer z)).support
/-- Tests on the signature. H gives its hash at one input of μ and w₁ alone, and each other such input gives a challenge that fails the filter. The vector
c t1 2^13 passes 2^21 at some place. Verify refuses the signature on each other message, and the response less c s1. -/
def Tested (g : (z : Ora) → z.Ans) (key : KeyInfo) (msg : Bytes) (s : Pair) (σ : Sig) : Prop :=
  let A := g (.a key.rho); let e := sampleInBall (g (.h σ.ct))
  (∃! y : Bytes, y.length = 832 ∧ take 48 (g (.h y)) = σ.ct) ∧
    (∀ y : Bytes, y.length = 832 → take 48 (g (.h y)) ≠ σ.ct → ¬ Moulin.Proof.Filter (sampleInBall (g (.h (take 48 (g (.h y))))))) ∧
    2 ^ 21 < size (centred (scale e (scaleUp (high key.t)))) ∧ (∀ m ≠ msg, Correct.Refused g (key.pk A) m σ.ct σ.z) ∧
    Correct.Refused g (key.pk A) msg σ.ct (σ.z - scale e (modq s.1))
/-- Before turn n the process waits for a reply of the batch, holds a ready batch, or waits for a reply of the online phase. -/
def Inside (N n : ℕ) (a : Proc G) : Prop := a.live ∧ (n ≤ N + 2 → a.waits ∧ a.depth + 1 = n) ∧ (N + 3 ≤ n → n ≤ N + 4 → ready a.memory) ∧
  (N + 5 ≤ n → ∃ b ∈ a.memory.phases 1, b.wait.isSome)
/-- The run z ends within the budget with a signature on the approved message. Verify accepts it under a key that counts, and this message
alone is excused. Each machine of the schedule has fallen, and its fall showed a process inside the batch or the phase. No other machine has fallen. Each standing
machine whose copy took End has sent a sealed disclosure, and its steps fork. -/
structure Signed {D : Form G Unit} (o : Tables G) (c : Course G Unit) (s : Pair) (T : Times G) (σ : Sig) (z : Config (layered D)) : Prop where
  budget : Budget z.log ∧ Stands z c.key.keyNo
  valid : c.r.share = holding G Unit D.level z.log.pub.1 c.key ∧ Given D.level z.log.pub c.r.share ∧
    fixed o ((layered D).verify z.log.pub c.r.share.key c.r.msg σ) = .pure True ∧ ∀ m, Excused z.log ⟨c.r.share, m, σ⟩ ↔ m = c.r.msg
  tested : Tested (fun y => o (.inl y)) c.key c.r.msg s σ
  fell : ∀ i, (z.log.Corrupt i ↔ ∃ n ∈ T.fall i, n < c.N + 10) ∧ ∀ n ∈ T.fall i, 2 ≤ n → n < c.N + 10 → ∃ a ∈ (z.state i).2.procs 0, Inside c.N n a
  forked : ∀ i ∈ T.copied, T.fall i = none → ∀ n ∈ T.stop i, 2 ≤ n → n < c.N + 10 →
    ∃ y rid k, .step i 0 (.inr (.give 1 .stop)) (.sealed y, some (c.t, rid, k)) [] ∈ z.log.events ∧ ¬ Good z.log i rid
/-- In each committee of 3 to 128 machines the network signs, whichever f machines fall and at whatever turns, beside copies of all other machines but one.
This holds for all pair keys and hedges, and for all values of tags, hashes and streams under seals. The network makes at most 160 steps and falls for each machine. -/
def SignsAcrossFalls : Prop := ∀ G, Single G → ∃ (D : Form G Unit) (c : Course G Unit) (o : _) (l : _) (s : Pair),
  Undoes D.wire c.dec ∧ s.1 ≠ 0 ∧ (∀ T, Law.Calls (!·.isOracle) (network D c T) (160 * G.n)) ∧ ∀ K, Alike K o o ∧ ∀ o', Alike K o o' → Made D o' l c.key s ∧
    ∀ h (T : Times G) g, G.Bears {i | (T.fall i).isSome} → T.fall g = none → g ∉ T.copied →
      ∃ σ z, (some σ, z) ∈ outcomes o' (network D c T) (opening D l K h) ∧ Signed o' c s T σ z
/-- The setup of 128 parties is such a committee, and each such set-up meets the premises there. -/
def RunsFit : Prop := Single large ∧ ∀ (D : Form large Unit) o l key s, Made D o l key s → Fits D (2 ^ 13) (2 ^ 13) (2 ^ 13) (2 ^ 128) (2 ^ 56)

/-! ## Controls -/
/-- The value at 0 of the points v of the parties F, read as a secret. -/
def joined (F : Finset (Party G)) (v : Party G → Vals) : Pair := both fun k => (MoulinMajority.through G.point F v 0 k).1.valMinAbs
/-- The machines of F fall. -/
def fallAll (F : Finset (Party G)) : Net D (Party G → Option (Store G × Desk G V)) := each G.n fun i => if i ∈ F then fall D i else pure none
/-- The thief reads the shares that these falls show. -/
def thief (key : KeyInfo) (F : Finset (Party G)) : Net D Pair :=
  (fun s => joined F fun i => ((s i).bind fun y => share y.1.1 (.batch univ key 4) i).getD 0) <$> fallAll D F
/-- By definition, one committee with more than f falls voids the budget. The bound is needed: after a set-up that made one key with shares on polynomials of degree f,
f + 1 falls give the key, while a holder stands. -/
def PastBound : Prop := (∀ (G : Setup) (V : Type) (D : Form G V) (w : Log (layered D)) ρ, G.f ρ < #(G.members ρ ∩ fallen w) → ¬ Budget w) ∧
  ∀ G, Single G → ∀ (D : Form G Unit) o l key s, Made D o l key s → ∀ K h F, #F = G.f 0 + 1 →
    ∃ z, (s, z) ∈ outcomes o (thief D key F) (opening D l K h) ∧ fallen z.log = F ∧ ¬ Budget z.log ∧ ∃ no, fixed o (found (.key no s) z) = .pure True
/-- The machines of E are copied after their deal. The batch becomes ready, and then the copies take End. -/
def ending (E : Finset (Party G)) : Net D (Held G × (Party G → Word G)) := do
  let x ← turns D c { copied := E } (c.N + 3)
  pure (x, ← each G.n fun i => if i ∈ E then tell D i 0 (.inr (.give 1 .stop)) else pure .nothing)
/-- All other machines fall. With their pair keys the network forms their tags on failed, and takes the stream off each disclosure in the words w. -/
def unsealing (E : Finset (Party G)) (rid : Dig) (w : Party G → Word G) : Net D (Party G → Bytes) := do
  let s ← fallAll D Eᶜ
  let v ← each G.n fun i => (s i).elim (pure (w i)) fun s =>
    (fun y => .sealed (y, [], [])) <$> (others univ i).mapM fun j => point D (.keyed (s.1.2.1 j) (.mark .failed i j rid))
  each G.n fun i => match w i with | .sealed y => (under · y.2.2) <$> point D (.cover .failed (sumFor v i) rid i) | _ => pure []
/-- The seeds and the run keys of process a at machine i. -/
def disclosed (a : Proc G) (i : Party G) : Steps G Bytes := do
  let seeds ← want (.seeds a.source a.first)
  pure (disclosure ((places a.t i).map seeds) (← (partners a.t i).mapM fun j => want (.runKey j a.rid)))
/-- From the run keys in the opened bytes b the network forms the streams and the masks of E, and takes the masks off the messages of the load. -/
def unmasking (E : Finset (Party G)) (b : Party G → Bytes) : Net D Pair := do
  let key (i j : Party G) : Dig := fun k => (b i).getD (48 + 64 * ((places c.t i).length + (partners c.t i).idxOf j) + k) 0
  let T ← each G.n fun i => each G.n fun j => do pure (← point D (.streams (key i j) i j), ← point D (.streams (key i j) j i))
  pure (joined E fun i => (x.heard (c.N + 1) i).toCoordinator + (ended c x).elim 0 fun κ => κ.out i ⟨T i, handedTo c.t false (x.heard 2) i, 0⟩ .keyMask)
/-- The budget is tight. Let E hold all machines but at most f, and not all. After End nobody has fallen, the batch is ready, the budget holds, the value at 0 of the messages of the
load is not the key (in the proof it is the key less 1 at each place), and the machines outside E refuse End. Then these good machines fall. At most f have fallen and #E fork, but the budget fails: each disclosure opens to the seeds and run keys of
the ready process, and the network names the key, whatever the streams under other keys are.
At the table o this last step fails on empty bytes. With T machines and f falls this is f + e = T. -/
def Tight : Prop := ∀ G, Single G → ∃ (D : Form G Unit) (c : Course G Unit) (o : _) (l : _) (s : Pair),
  Undoes D.wire c.dec ∧ s.1 ≠ 0 ∧ ∀ K, Alike K o o ∧ ∀ o', Alike K o o' → Made D o' l c.key s ∧ ∀ h E, E ≠ univ → G.Bears Eᶜ →
    ∃ x w y, ((x, w), y) ∈ outcomes o' (ending D c E) (opening D l K h) ∧ fallen y.log = ∅ ∧ Budget y.log ∧
      joined E (fun i => (x.heard (c.N + 1) i).toCoordinator) ≠ s ∧
      (∀ i, (∃ a ∈ (y.state i).2.procs 0, ready a.memory) ∧ (i ∉ E → ∀ p, ∀ u ∈ outcomes o' (tell D i 0 (.inr (.give p .stop))) y, u.1 = .nothing)) ∧
      ∃ b z, (b, z) ∈ outcomes o' (unsealing D E x.rid w) y ∧ fallen z.log = Eᶜ ∧ Forked z.log (fun _ => #E) ∧ ¬ Budget z.log ∧
        (∀ i ∈ E, ∃ a ∈ (z.state i).2.procs 0, fixed o' ((disclosed a i).via (Want.real i (fun j => K (pairOf i j)) (h i))) = .pure ((b i).drop 48)) ∧
        (s, z) ∈ outcomes o' (unmasking D c x E b) z ∧ (o' = o → ∀ u ∈ outcomes o' (unmasking D c x E fun _ => []) z, u.1 ≠ s) ∧ ∃ no, fixed o' (found (.key no s) z) = .pure True
/-- What a party sends for the bytes m it also sends for any other bytes of this length, at a table that differs only in the stream under the
sum of the tags that it expects. -/
def StaysShut : Prop := ∀ (G : Setup) (o : Tables G) i keys hedge l v s last (m m' : Bytes), m.length = m'.length →
  48 + m.length ≤ 2 ^ 25 → let z : Oracle G := .inr (.cover l (total ((others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v))))) v i)
  ∃ y, fixed o ((Want.close l v s last m).real i keys hedge) = fixed (update o z y) ((Want.close l v s last m').real i keys hedge)
end MoulinMajority.Adaptive.Sealed.Witness
