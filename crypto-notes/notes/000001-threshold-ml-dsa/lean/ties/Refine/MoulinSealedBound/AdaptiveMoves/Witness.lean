import Refine.MoulinSealedBound.AdaptiveMoves.Statement
import Refine.MoulinSealedBound.Moves.Witness
import MoulinMajority.Sealed.Adaptive.Moves.Witness
/-! # Witnesses and controls for the sealed game on the code with key generation, resharing and falls

The words are those of `AdaptiveMoves/Statement`. The transfer loses no more than the ciphertexts with two secrets: a win on bytes without one is a win on the code in which each call returns. The network of
`Sealed/Adaptive/Moves/Witness` drives the code, one call for each move. It makes a key in one committee and moves it to a second one, across f falls in each, within the budget, the caps and the trust. Each call returns, the code
of each standing party stores its points and the true pair keys, and each fall after a start finds the run in the code. The first store of the new sharing in the record comes after five calls of each member of both committees that has not fallen
by then (`Handover` of that file). This holds for committees of all sizes. At two committees of 128 the premises of the bounds hold, this run lies inside them, and
the goals are reached after falls that follow calls of the code. The controls show that f + 1 falls give the key from the shares that the code stored, that one start on another public part or four calls at each member void all claims with
no fall, and that a key which stands twice ends a first call.

*Limits of the run.* They are those of the witness on bytes. The witness chooses the tables, so it bounds no chance from below, beyond 0. The tables fix the identifier, the wide integers and the streams of the key generation, so the key is no
secret there, and no claim shows that f falls are too few. After a fall the network forms the words of the fallen machine by the steps of the game on bytes, from the memory that the fall shows, and not by the code. The schedule of
falls is fixed before the run. There is one key and one move, and no ciphertext fails. The calls of oracles by the network are not counted. No run of this file has a batch, an online phase or a signature. `Witness/MoreStatement` has one small run with these, outside the premises of the bounds, and a control with a KEM that shows its secrets. No run has a key file.
`Busy` reads the label of a process alone: that the caller holds it, has not dropped it, and has an identifier or none.

*Limits of the other claims.* `Back` covers the two goals within the budget. `Roomy` meets the premises on the code, the sizes, the counts and the pace, and it bounds no term: the figures are in the witness on bytes.
`MetAll` meets all premises of the quantum bounds, but with the number of pairs as the bounds of the walk, where the bounds say nothing. On bytes a small bound of the walk is shown only for attackers that take no step. The KEM of both claims is a
stand-in whose ciphertext shows the secret. So no witness shows a bound below 1, classical or quantum, for an attacker that runs the code. `CanBeWon` and its quantum form ask for a list of calls with the steps of `Handover`, and do not tie the
replies to the words sent. In the proof the list holds the calls of the run, and the guess is right at a constant H and the matrix 0. The claims run the code, but the guesses read nothing that the falls show, the signature needs no signer, and the
call in superposition is idle. `PastBound` takes the ends of a run with no fall as premises and makes falls alone. So it holds with any function in the place of the code, and ties no code. `Spoilt` takes a KEM that
makes no ciphertext with two secrets under one key, which no claim shows for ML-KEM. No control shows that T - f copies and f later falls give the key, that a fall opens a recorded word of the code, a failed ciphertext, a
ciphertext with two secrets, a fork beside a good party, a call that does not return, or the need for a premise in `Suits`. Claims that name a setting take words of 64 bits as a premise. -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright Shifted ridOf Handover)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {α : Type} {K : MoulinMajority.Kem} (T : Site) (X : Tables) (e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x)

/-- A program of the attacker. -/
abbrev Calls (G : Setup) := Prog (Call G) Call.Reply
instance : Nonempty (Given G) := ⟨.inr (.copy 0 0)⟩
/-- A move of the game on bytes as one call. Commands and bids are translated back. -/
def lower {T : Site} : (x : Threshold.Move (onBytes T K G)) → Calls G x.Reply
  | .oracle (.inl z) => .ask (.ora z) .ret
  | .oracle (.inr (.inl f)) => .ask (.fn f) .ret
  | .oracle (.inr (.inr x)) => .ask (.spare x) .ret
  | .step i run x => .ask (.step i run (invFun upBidden x)) fun y => .ret (y.map (·, []))
  | .corrupt i => .ask (.fall i) fun y => .ret (y.map (·.1))
  | .ideal _ j => .ask (.key j) fun y => .ret (some y)
/-- The world after the set-up, with the spare keys S, the hedges h and the seeds x. -/
def opening (K : MoulinMajority.Kem) (S : Party G × Party G → Dig) (h x : Party G → Dig) : World K G :=
  { log := ⟨([], ()), []⟩, pk := keysOf K x, store := fun i => ((fun j => S (pairOf i j), h i), { seed := x i, pk := keysOf K x }) }
/-- The results of the calls p from the world w. -/
def outcomes (p : Calls G α) (w : World X.K G) : Set (α × World X.K G) := (fixed e (p.serve (World.move T X) w)).support
/-- The machines that have fallen. -/
def World.fallen (w : World K G) : Finset (Party G) := {j | w.log.Corrupt j}
/-- The caller of machine i holds process p and has not dropped it. The process has passed its first reply, unless n is 0. -/
def Busy (w : World K G) (i : Party G) (p n : ℕ) : Prop := ∃ s ∈ (w.bench i).procs p, (label s).2.2 = false ∧ ((label s).1 = none ↔ n = 0)

/-! ## The chance -/
/-- The chance that each call returns, the goal is reached and P holds. -/
def clean (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (gear K G)) α) (P : World K G → Prop) (A : Adversary G α) : ℝ :=
  upper fun d => let X := tablesOf K r d; lazy (laws Spot.law More.law) (do
    let (a, w) ← run T X A (← (onBytes T K G).setup.via (reading X))
    pure (¬ w.broke ∧ (← ((win a w.read).via (T.oracle (fun _ => []) fun _ => [])).via (reading X)) ∧ P w) : Spare G Prop) (fun _ => none) True
/-- The transfer loses no more than the ciphertexts with two secrets. A win on bytes without one is a win on the code in which each call returns. -/
def Back : Prop := ∀ (G : Setup) (T : Site) K r, Suits T G K →
  (∀ A : Adversary G _, outright T K forged (fun z => ¬ Twice (asRead z)) (lifted T K A) ≤ clean T K r forged (fun _ => True) A ∧ ∀ P, clean T K r forged P A ≤ chance T K r forged A) ∧
  ∀ A : Adversary G _, outright T K exposed (fun z => ¬ Twice (asRead z)) (lifted T K A) ≤ clean T K r exposed (fun _ => True) A ∧ ∀ P, clean T K r exposed P A ≤ chance T K r exposed A

/-! ## A key is made and moved across falls -/
/-- Each call has returned. The run is within the budget, the caps and the trust, the sharing is stored, and no message is excused. -/
def Within (key : KeyInfo) (w : World K G) : Prop := w.broke = false ∧ Budget w.log ∧ Capped w.log ∧ Stored w.log key ∧ ∀ msg, ¬ Excused w.log key msg
/-- The code of machine i has stored one share, with this name, public part, points v and pair keys k, and its caller has said the byte 1 at the end of a run on t. -/
def Holding (w : World K G) (i : Party G) (t : MoulinMajority.Adaptive.Task G) (title : Bytes) (key : KeyInfo) (v : Vals) (k : Party G → Dig) : Prop :=
  kept (w.bench i) = [(title, key, v)] ∧ (∀ x ∈ (w.bench i).shares, Rust.bytes x.2.pair_keys.val = keyRow (G.committee i) i k) ∧
  ∃ b y rid n, .step i 0 b y [] ∈ w.log.events ∧ y.word = .octets [1] ∧ y.mark = some (t, rid, n)
variable (h x : Party G → Dig) (F : Party G → Option ℕ)
/-- The end of the key generation. Each member that stands holds a point of the polynomials c of degree f through the secret s, with the true pair keys. The machines of the schedule have fallen, and no others.
At each fall of a member after the start its code held this run, and a share from turn 28 on. -/
structure KeyMade (s : Pair) (key : KeyInfo) (title : Bytes) (c : ℕ → Vals) (w : World X.K G) : Prop where
  within : Within key w
  secret : key.committee = 0 ∧ Finds (X.ora (.a key.rho)) key.t s ∧ c 0 = MoulinMajority.Adaptive.keyAndGram (G.params 0).row s
  stored : ∀ i ∈ G.members 0 \ w.fallen, Holding w i (born G) title key (MoulinMajority.curve (G.f 0) c (G.point i))
    (trueKey X.K (born G) (spared X e) h x (bornParts G (hashAt T X.K (spared X e) x 0)) i)
  fell : ∀ i, (w.log.Corrupt i ↔ ∃ n ∈ F i, n < 29) ∧ ∀ n ∈ F i, i ∈ G.members 0 → 1 ≤ n → n < 29 → Busy w i 0 (n - 1) ∧ ((w.bench i).shares = [] ↔ n < 28)
/-- The end of the resharing on the parts y. The new sharing keeps the number, the seed and the vector t of the key, and it is stored after the calls of both committees in this run. Each old party that stands keeps its share. Each new party that stands holds a point of the polynomials c', of the
degree of its committee, with the value of c at 0 and the true pair keys. At each fall after the start the code held this run, unless an old party had ended, and a new party held a share from turn 36 on. -/
structure KeyMoved (y : List Bytes) (key key' : KeyInfo) (title title' : Bytes) (c c' : ℕ → Vals) (w : World X.K G) : Prop where
  within : Within key w ∧ Within key' w
  same : key'.committee = 1 ∧ (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ c' 0 = c 0
  handover : Handover w.log key key' (ridOf X.K (handed G key) (spared X e) h x y)
  old : ∀ i ∈ G.members 0 \ w.fallen, kept (w.bench i) = [(title, key, MoulinMajority.curve (G.f 0) c (G.point i))]
  new : ∀ i ∈ G.members 1 \ w.fallen, Holding w i (handed G key) title' key' (MoulinMajority.curve (G.f 1) c' (G.point i)) (trueKey X.K (handed G key) (spared X e) h x y i)
  fell : ∀ i, (w.log.Corrupt i ↔ ∃ n ∈ F i, n < 37) ∧ ∀ n ∈ F i, 30 ≤ n → n < 37 → (i ∈ G.members 1 ∨ i ∈ G.members 0 ∧ n < 35 → Busy w i 1 (n - 30)) ∧
    (i ∈ G.members 1 → ((w.bench i).shares = [] ↔ n < 36))
/-- The network of the witness on bytes drives the code. It makes the key and moves it, whichever f machines of each committee fall and before whatever turns, under the premises of that witness. -/
def MovesAcrossFalls : Prop := ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (A : Table G) (key : KeyInfo) (c : _),
  Shifted B A ∧ ∀ (T : Site) (X : Tables), Suits T G X.K → (∀ F, Paced (fun _ => (making T X.K F >>= moving T X.K F).via (lower (G := G))) (77 * G.n) 2) ∧
  ∀ e S h x F, let o := spared X e; Chosen T X.K o h x g A → Apart T X.K o x → Unfailing X.K (born G) o h x (bornParts G (hashAt T X.K o x 0)) → G.Bears {i | (F i).isSome} →
    ∃ title m w, (((key, title), m), w) ∈ outcomes T X e ((making T X.K F).via lower) (opening X.K S h x) ∧ KeyMade T X e h x F s key title c w ∧
      ∀ u, fixed o (keyHash key) = .pure u → let y := handedParts G (hashAt T X.K o x 0) title (hashAt T X.K o x 1) u
        Unfailing X.K (handed G key) o h x y → ridOf X.K (handed G key) o h x y ≠ 0 →
        ∃ key' title' c' w', ((), w') ∈ outcomes T X e ((moving T X.K F ((key, title), m)).via lower) w ∧ KeyMoved X e h x F y key key' title title' c c' w'
/-- Each table of the game on bytes is a table of the code with spare tables, so the tables that the witness on bytes chooses exist here too. -/
def AllTables : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (o : (z : Octet G) → Octet.Ans G z), ∃ (X : Tables) (e : _), X.K = K ∧ spared X e = o

/-! ## The premises, and the goals -/
/-- At two committees of 128 machines the premises on the code and on the counts hold together, classical and quantum, for 2^59 - 256 steps, under a KEM that never fails. Each attacker meets the pace at r = M. -/
def Roomy : Prop := System.Platform.numBits = 64 → let M := 2 ^ 59 - 256
  (∃ (T : Site) (K : MoulinMajority.Kem), Suits T twin K ∧ Fits (gear K twin) (2 ^ 128 + 4 * M + twin.n) (M + twin.n) ∧ Fits (gear K twin) (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * M + twin.n) (M + twin.n) ∧
    K.fail = 0 ∧ K.clash ≤ 1 / 2 ^ 256 ∧ ∃ x : Party twin → Dig, Injective (keysOf K x)) ∧ Few twin (fun _ => 64) ∧
  ∀ (G : Setup) (α : Type) (A : Adversary G α) M, Sends Call.isOra A M → Paced A M M
/-- At these machines, under a stand-in KEM, each attacker on the code within the counts meets all premises of the quantum bounds, with the number of ordered pairs as both bounds of the walk. At these values the bounds say nothing. -/
def MetAll : Prop := System.Platform.numBits = 64 → ∃ (T : Site) (K : MoulinMajority.Kem), ∀ (α : Type) fin r (A : Foe twin α), A.Caps Call.isOra 1 (2 ^ 128) (2 ^ 32) (2 ^ 128) → Paced A.shadow (2 ^ 59 - 256) r →
  Met T K ⟨1, 7, #(pairs twin), #(pairs twin)⟩ fin r A (1 / 2 ^ 256) (1 / 2 ^ 256) (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 59 - 256)
/-- The attacker makes the calls xs, whatever the replies, and outputs a. -/
def script (xs : List (Call G)) (a : α) : Adversary G α := fun _ => xs.foldr (fun x p => .ask x fun _ => p) (.ret a)
/-- The sharing key comes from the move of a stored sharing of committee 0, after the calls of both committees. The machines of C have fallen inside a process that has passed its first reply, each before it stored. In the proof these are
the key generation for the members of committee 0 and the resharing for the others. -/
def Amid (C : Finset (Party G)) (key : KeyInfo) (w : World K G) : Prop := (∃ k rid, k.committee = 0 ∧ Stored w.log k ∧ Handover w.log k key rid) ∧
  w.fallen = C ∧ ∀ i ∈ C, (w.bench i).shares = [] ∧ Busy w i (if i ∈ G.members 0 then 0 else 1) 1
/-- Under these premises any 63 or fewer machines of each committee fall inside the two runs on the code, with no call of an oracle by the attacker. Then each call returns, and a forgery under the moved key, the key, and a share
of a new party modulo P and modulo q are each right, with a chance above 0. -/
def CanBeWon : Prop := System.Platform.numBits = 64 → ∃ (T : Site) (K : MoulinMajority.Kem), Suits T twin K ∧ Fits (gear K twin) (2 ^ 128 + 4 * 2 ^ 58 + twin.n) (2 ^ 58 + twin.n) ∧ ∀ C, twin.Bears C →
  ∃ (xs : List (Call twin)) (f : Claim) (s : Pair) (i : _) (u : _) (v : _), (∀ (α : Type) (a : α), Law.Calls Call.isOra (script xs a ()) 0 ∧ Paced (script xs a) (2 ^ 58) 2) ∧ s.1 ≠ 0 ∧
    ∀ r, 0 < clean T K r forged (Amid C f.1) (script xs f) ∧ ∀ a ∈ [Guess.key f.1 s, .modP i f.1 u, .modQ i f.1 v], 0 < clean T K r exposed (Amid C f.1) (script xs a)
/-- A forgery under the moved key by a quantum attacker with at most one call in superposition. In the proof it ignores the answer. -/
def CanBeWonQuantum : Prop := System.Platform.numBits = 64 → ∃ (T : Site) (K : MoulinMajority.Kem), Suits T twin K ∧ Fits (gear K twin) (2 * (1 + 1 + 0) + 4 * 2 ^ 58 + twin.n) (2 ^ 58 + twin.n) ∧ ∀ C, twin.Bears C →
  ∃ (A : Foe twin Claim) (key : KeyInfo), A.Caps Call.isOra 1 1 1 0 ∧ Paced A.shadow (2 ^ 58) 2 ∧ ∀ r, 0 < clean T K r (fun f z => (· ∧ f.1 = key) <$> forged f z) (Amid C key) A.shadow

/-! ## Controls -/
/-- The machines of C fall. The thief reads the points of the first share that the code of each has stored, and interpolates at 0. -/
def thief (C : Finset (Party G)) : Calls G Pair := do
  let s ← each G.n fun i => if i ∈ C then (.ask (.fall i) .ret : Calls G _) else pure none
  pure (MoulinMajority.both fun k => (MoulinMajority.through G.point C (fun i => ((s i).bind (·.2.head?)).elim 0 (·.2.2)) 0 k).1.valMinAbs)
/-- The bound on falls is needed in both committees. After a move with no fall, f + 1 falls in the new committee give the key, and so do f + 1 falls in the old one. The budget is then void. -/
def PastBound : Prop := ∀ G, Ready G → ∀ (T : Site) (X : Tables) e h x y s key key' title title' c c' (w w' : World X.K G), KeyMade T X e h x (fun _ => none) s key title c w →
  KeyMoved X e h x (fun _ => none) y key key' title title' c c' w' → ∀ ρ ≤ 1, ∀ C ⊆ G.members ρ, #C = G.f ρ + 1 → (outcomes T X e (thief C) w').Nonempty ∧
    ∀ z ∈ outcomes T X e (thief C) w', z.1 = s ∧ z.2.fallen = C ∧ z.2.broke = false ∧ ¬ Budget z.2.log ∧ Stored z.2.log key' ∧ Finds (X.ora (.a key'.rho)) key'.t z.1
/-- No machine tests the trust. At all tables the code of a new party starts on a public part that the network makes up. As the first call of a game, this leaves the budget and the caps whole and voids the trust. -/
def Untrusted : Prop := ∀ (G : Setup) (T : Site) (X : Tables) e S h x O key ρ (title : Bytes) i period u, Suits T G X.K →
  let cx ρ := List.ofFn (X.hashOf "cohort" [T.bytes (keysOf X.K x) ρ]); let t := MoulinMajority.Task.reshare (G := G.static ∅) O key ρ
  t.Ok → Injective (keysOf X.K x) → (∀ j, cx (G.committee j) = cx ρ → G.committee j = ρ) → title.length = 64 → i ∈ G.members ρ →
  ∃ y n w, (some y, w) ∈ outcomes T X e (.ask (.step i 0 (.inr (.open 0 (MoulinMajority.encode (MoulinMajority.Sealed.OnBytes.Moves.Making.written cx title (Refine.Moulin.keyHashAt X key) t)) period u (some key)))) .ret) (opening X.K S h x) ∧
    y.word = .nonce n ∧ w.broke = false ∧ Busy w i 0 0 ∧ Budget w.log ∧ Caps w.log ∧ ¬ Trusted w.log
/-- Where a key stands twice among the old committee and its own, the code of a new party answers its first call with nothing and starts no process. -/
def Refuses : Prop := ∀ (G : Setup) (T : Site) (X : Tables) S h x (key : MoulinMajority.KeyInfo) i task period u, Suits T G X.K → Short (G := G) (.inr (.open 0 task period u (some key))) →
  ¬ Set.InjOn (keysOf X.K x) (G.members key.committee ∪ G.members (G.committee i) : Finset _) →
  ∃ d, coded T X i ((opening X.K S h x).store i) {} (.inr (.open 0 task period u (some key))) = some ({}, d) ∧ d.procs 0 = none
/-- Four calls at each member of one committee void the budget at each table, with no fall and no approval, within the caps and the trust. Each call returns. The KEM makes no ciphertext with two secrets. -/
def Spoilt : Prop := ∀ G, Ready G → ∀ (T : Site) (X : Tables) e S h (x : Party G → Dig), Suits T G X.K → Apart T X.K (spared X e) x →
  (∀ y m m', (encaps (gear X.K G) y m).1 = (encaps (gear X.K G) y m').1 → (encaps (gear X.K G) y m).2 = (encaps (gear X.K G) y m').2) →
  ∃ w, ((), w) ∈ outcomes T X e ((spoiling T X.K).via lower) (opening X.K S h x) ∧ w.log.events.length = 4 * #(G.members 0) ∧ w.broke = false ∧ w.fallen = ∅ ∧ Capped w.log ∧ ¬ Budget w.log
end Refine.MoulinSealedBound.AdaptiveMoves
