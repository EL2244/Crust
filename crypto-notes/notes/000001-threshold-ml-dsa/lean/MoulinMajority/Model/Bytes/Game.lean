import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Model.Claims
/-! # The game on bytes, and the step to ideal channels

The game is the wire and the vault over the parties' steps, over the safe, over ML-KEM. The adversary gets the host
keys, controls the coordinator and the corrupt parties, writes all tasks, replies and requests as bytes, and calls H,
ExpandA, the hash, G and the PRF.

What is ideal: these five functions are independent random oracles. ML-KEM is any scheme, and the bound names its
advantage, its failure rate and the chance of equal ciphertexts. The randomness source gives uniform bytes.

What restricts the adversary. The shape of each committee (T, N, hosts and corrupt parties) is fixed before the game.
Honest hosts serve other committees through one move alone. A committee with an honest host's key at a corrupt party
is refused. A host keeps one key. A receiver starts only on a key that some honest party has stored. SampleInBall
reads 256 bytes.

What gives the adversary more: no approvals, a failed session leaves its batch usable, the adversary names the hedge
of the source, and it may learn which words a draw rejects.

Left out: processes, disks, copies, certificates and running time. Later files add approvals, disks and certificates. -/
open Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β H O Q : Type} {R : Q → Type}

/-- The tests on a reply, where the wire has said which tags fail. -/
def Run.heard (a : Run G H O Q R β) (r : Broadcast G) (p : Private G) : Option (Response G ⊕ PartySteps G O Q R β) :=
  a.take (univ.toList.flatMap fun j => [(j, a.transcript, fun _ => r.list j), (j, a.transcript, fun _ => p.received false j)]) (fun _ => False) r p
/-- The parties' steps, with dithers and wide masks taken from the reply. -/
def StepCall.answer : (x : StepCall G) → GameState G → X (x.Reply × GameState G)
  | .move x, z => host (mode realHooks fun _ _ _ => pure 0) x z
  | .reply c r p d v, (w, s) => do
    let some a := w.runs[c]? | pure (.quiet, w, s)
    let some (.inr y) := a.heard r p |
      pure (((a.heard r p).bind (·.getLeft?)).getD .quiet, { w with runs := w.runs.set c { a with wait := none } }, s)
    let n := a.transcript.past.length
    let own := (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2)
    (fun r => (r.1.1, r.1.2, r.2)) <$> (w.settle (mode { realHooks with wideMask := fun _ => pure v } fun _ _ _ => pure 0) c
      { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := own } y).run s
  | .next c r p, (w, s) => do
    let some a := s.runs[c]? | pure (.quiet, w, s)
    let some y := a.heard r p | pure (.quiet, w, s)
    let s := { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
    (fun r => (r.1, w, r.2)) <$> y.elim (fun x => pure (x, s)) (State.settle realHooks c · s)
/-- The steps with the verdict last, above the safe. -/
def core (last : α → State G → X Bool) : Layer (Party G → Bytes) (Beneath G) α (Party G → Bytes) (SecretCall.Reply (G := G)) Bool where
  σ := GameState G
  Z := Ora
  V := Ora.Ans
  ν := Ora.law
  first pk := pure (pk, .init)
  host | .inl x, z => (x.answer z).via fun y => .ask (.inr y) .ret | .inr x, z => .ask (.inl x) fun y => .ret (y, z)
  last a z := (last a z.2).via fun y => .ask (.inr y) .ret

variable (k : Kit G)
/-- ML-KEM at the host of an honest party: Encaps to its key, and Decaps, which also says if Encaps made the ciphertext. -/
inductive KemCall (G : Setup) | enc (j : Party G) | dec (j : Party G) (ct : Bytes)
/-- Encaps gives a ciphertext and a key. Decaps gives a key and says if Encaps made the ciphertext. -/
abbrev KemCall.Reply : KemCall G → Type | enc _ => Option (Bytes × Bytes) | dec .. => Bytes × Bool
/-- The seeds of the host keys, and each ciphertext that Encaps made, oldest first, with its host and its key. -/
abbrev KemState (G : Setup) := (Party G → Dig) × List (Party G × Bytes × Bytes)
/-- Ciphertext number n has its own key if own n holds, and else a uniform one. If table is set, Decaps reads the list
first. -/
def KemCall.answer (table : Bool) (own : ℕ → Bool) : (x : KemCall G) → KemState G → Prog Q R (x.Reply × KemState G)
  | .enc h, s => if s.2.length < k.m ∧ k.host h = h then (fun m : Coins × Coins => let y := k.K.enc (k.K.gen (s.1 h)).1 m.1
      let x := (y.1, List.ofFn (if own s.2.length then y.2 else m.2)); (some x, s.1, s.2 ++ [(h, x)])) <$> sample (unif _)
    else pure (none, s)
  | .dec h ct, s => let y := s.2.find? fun y => y.1 = h ∧ y.2.1 = ct
    pure ((((y.filter fun _ => table).map (·.2.2)).getD (List.ofFn (k.K.dec (k.K.gen (s.1 h)).2 ct)), y.isSome), s)
/-- Draws the host keys and publishes their public parts. -/
def KemState.first : Prog Q R ((Party G → Bytes) × KemState G) := (fun x => (fun h => (k.K.gen (x h)).1, x, [])) <$> sample (unif _)
/-- ML-KEM at all hosts as a game, with real keys. -/
def kemGame : Game (Party G → Bytes) (KemCall.Reply (G := G)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (KemState.first k) (KemCall.answer k false fun _ => true) fun b _ => pure b
/-- The calls of IND-CCA2. The call none asks for the challenge, which holds its own key or a uniform one, and Decaps
refuses that ciphertext from then on. -/
abbrev CcaReply : Option Bytes → Type | none => Bytes × Coins | some _ => Option Coins
/-- IND-CCA2 with one challenge, in two phases: Decaps opens the challenge until it is asked for. StandardKem takes this game to the usual one,
`Common.Kem.cca`, under a premise on the spread of ciphertexts. -/
def Kem.game (K : Kem) (own : Bool) : Game Bytes CcaReply Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) ((fun x : Dig × Coins × Coins => let y := K.enc (K.gen x.1).1 x.2.1
      ((K.gen x.1).1, (K.gen x.1).2, (y.1, if own then y.2 else x.2.2), false)) <$> sample (unif _))
    (fun | none, s => pure (s.2.1, s.1, s.2.1, true)
         | some ct, s => pure (if s.2.2 ∧ ct = s.2.1.1 then none else some (K.dec s.1 ct), s)) fun b _ => pure b
/-- The advantage of D in IND-CCA2. -/
def Kem.cca (K : Kem) (D : Bytes → Prog _ CcaReply Bool) : ℝ := |(K.game true).chance D - (K.game false).chance D|
/-- The chance that Decaps fails. -/
def Kem.fail (K : Kem) : ℝ := ((unif (Dig × Coins)).toOuterMeasure
  {x | K.dec (K.gen x.1).2 (K.enc (K.gen x.1).1 x.2).1 ≠ (K.enc (K.gen x.1).1 x.2).2}).toReal
/-- The chance that two ciphertexts to one key are equal. -/
def Kem.clash (K : Kem) : ℝ := ((unif (Dig × Coins × Coins)).toOuterMeasure
  {x | (K.enc (K.gen x.1).1 x.2.1).1 = (K.enc (K.gen x.1).1 x.2.2).1}).toReal
/-- The solver for ciphertext number n at host h. -/
def toKem (n : ℕ) (h : Party G) : Layer (Party G → Bytes) (KemCall.Reply (G := G)) Bool Bytes CcaReply Bool where
  σ := KemState G × Bytes
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := (fun x => (update x.1 h y, x.2, y)) <$> KemState.first k
  host
    | .enc i, (s, y) => if i = h ∧ s.2.length < k.m ∧ k.host i = i then
        (fun x => (some x, (s.1, s.2 ++ [(i, x)]), y)) <$> if s.2.length = n then .ask (.inl none) fun x => .ret (x.1, List.ofFn x.2)
          else (fun m : Coins × Coins => let e := k.K.enc y m.1; (e.1, List.ofFn (if n < s.2.length then e.2 else m.2))) <$> sample (unif _)
      else (fun r => (r.1, r.2, y)) <$> KemCall.answer k true (n < ·) (.enc i) s
    | .dec i ct, (s, y) => if i = h ∧ ∀ x ∈ s.2, ¬ (x.1 = i ∧ x.2.1 = ct) then
        .ask (.inl (some ct)) fun r => .ret ((List.ofFn (r.getD 0), false), s, y)
      else (fun r => (r.1, r.2, y)) <$> KemCall.answer k true (n < ·) (.dec i ct) s
  last b s := pure (b ∧ s.1.2[n]?.map (·.1) = some h)

instance : Fintype Stream := .ofFinite _
/-- The exclusive or of the first 64 bytes of two streams. -/
def xor64 (a b : Stream) : Bytes := (List.range 64).map fun n => nth a n ^^^ nth b n
/-- One byte for each word that a draw below m may read: 1 if the draw rejects it. -/
def Stream.refused (s : Stream) (m : ℕ) : Bytes := (List.range (2 ^ 22 + 1024)).map fun i => if i ∈ (s.kept m 0).map (·.2) then 0 else 1
/-- The 1,301 wide masks from four streams. -/
def wideOf (v : Fin 4 → Stream) : Vals := fun n => if n < 1301 then (drawGa (nth v) (13, 0) n : ℤ) else 0
/-- Uniform bytes. -/
def fresh (n : ℕ) : Prog Q R Bytes := List.ofFn <$> sample (unif (Fin n → Fin 256))
/-- The secrets of the protocol: the source, KEM keys, pair keys, run keys and seeds. -/
structure Safe (G : Setup) where
  (pk : Party G → Bytes) (hedge : Bytes × ℕ := ([], 0)) (u : Stream := 0) (pos : ℕ := 2 ^ 25) (kems pairs names : List Bytes := [])
/-- The code of the safe, which calls ML-KEM and the three functions. -/
abbrev Sf (G : Setup) := Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans)
namespace Safe
variable (seeded : Bool) (s : Safe G)
/-- A call of ML-KEM. -/
def ringed (x : KemCall G) : Sf G x.Reply := .ask (.inl x) .ret
/-- G under the label w, on the encoded parts. -/
def gAt (w : String) (parts : List Bytes) : Sf G Stream := .ask (.inr (.g (label w) (encode parts))) .ret
/-- The PRF under a key and the label w, on the encoded parts. -/
def prfAt (key : Bytes) (w : String) (parts : List Bytes) : Sf G Stream := .ask (.inr (.prf key (label w) (encode parts))) .ret
/-- A fresh stream from 64 uniform bytes, the hedge and a counter. -/
def source : Sf G (Safe G) := if seeded then do
    let u ← gAt "source" [← fresh 64, s.hedge.1, le 8 s.hedge.2]; pure { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := u, pos := 0 }
  else pure s
/-- The next n bytes of the source's stream, or uniform bytes if seeded is unset. No step reads past the end of the
stream. -/
def next (n : ℕ) : Sf G (Bytes × Safe G) := if seeded then (fun s => (s.u.read s.pos n, { s with pos := s.pos + n })) <$>
    if 2 ^ 25 < s.pos + n then s.source true else pure s
  else (·, s) <$> fresh n
/-- All draws of a stream in one modulus. -/
def drawn (h : Bool) (u : Sf G Stream) : Sf G (Drawn × Safe G) := (fun u => (fun i => u.draw (modulus h) i, s)) <$> u
/-- The safe's answer to each call. -/
def answer : (x : SecretCall G) → Sf G (x.Reply × Safe G)
  | .ask f => .ask (.inr f) fun y => .ret (y, s)
  | .hash y => .ask (.inr (.hash y)) fun y => .ret (List.ofFn y, s)
  | .hedge y n => pure ((), { s with hedge := (y, n) })
  | .source => ((), ·) <$> s.source seeded
  | .nonce => s.next seeded 64
  | .seed => (fun (x, s) => (s.names.length, { s with names := s.names ++ [x] })) <$> s.next seeded 64
  | .enc h => do
    let (c, s) ← s.next seeded 32; let y := k.K.enc (h.elim s.pk id) (c.getD · 0)
    let some x ← h.elim (fun h => ringed (.enc h)) fun _ => pure (some ([], [])) | pure (none, s)
    let x := if seeded ∨ h.isRight then (y.1, List.ofFn y.2) else x
    pure (some (x.1, s.kems.length), { s with kems := s.kems ++ [x.2] })
  | .pair h ct n x y => do
    let key ← ringed (.dec h ct); let u ← prfAt (s.kems.getD n []) "pair" x; let v ← prfAt key.1 "pair" y
    pure (s.pairs.length, { s with pairs := s.pairs ++ [xor64 u v] })
  | .outside h ct y => do let key ← ringed (.dec h ct); (·.read 0 64, s) <$> prfAt key.1 "pair" y
  | .run n y => (fun u => (s.names.length, { s with names := s.names ++ [u.read 0 64] })) <$> prfAt (s.pairs.getD n []) "run" y
  | .tag n y => (·.read 0 32, s) <$> prfAt (s.pairs.getD n []) "echo" y
  | .check n y τ => (fun u => (decide (τ = u.read 0 32), s)) <$> prfAt (s.pairs.getD n []) "echo" y
  | .commitHash n key y => (·.read 0 192, s) <$> gAt (if key then "key" else "seed") (s.names.getD n [] :: y)
  | .onlinePad n y h => s.drawn h (prfAt (s.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)]))
  | .draws n x => x.input.elim (pure (0, s)) fun y => s.drawn x.2.1 (gAt y.1 (s.names.getD n [] :: y.2))
  | .dither n y r => (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => gAt "dither" (s.names.getD n [] :: y ++ [le 2 j])
  | .wideMask => do
    let (key, s) ← (← s.source seeded).next seeded 64
    (wideOf ·, s) <$> each 4 fun j => gAt "draw" [key, text "wide", le 2 j]
  | .disclose n _ => pure (s.names.getD n [], s)
  | .refused n (.inl x) => x.input.elim (pure ([], s)) fun y => (·.refused (modulus x.2.1), s) <$> gAt y.1 (s.names.getD n [] :: y.2)
  | .refused n (.inr (y, h)) => (·.refused (modulus h), s) <$> prfAt (s.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)])
end Safe
/-- Each function answers uniformly. -/
def Fun.law : (f : Fun) → PMF f.Ans | .hash _ | .g .. | .prf .. => unif _
/-- The safe above ML-KEM. With seeded set it is the protocol. With seeded unset, fresh bytes are uniform and ML-KEM draws
its own coins. -/
def safe (seeded : Bool) : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (KemCall.Reply (G := G)) Bool where
  σ := Safe G
  Z := Fun
  V := Fun.Ans
  ν := Fun.law
  first pk := pure (pk, { pk := pk })
  host x s := s.answer k seeded x
  last b _ := pure b

/-- A point under a hidden secret: its kind (0 a KEM key, 1 a pair key, 2 a name), its number, the label and the input. -/
abbrev Place := Fin 3 × ℕ × Bytes × Bytes
/-- The oracles of the reduction: the public table, private cells, and streams conditioned on a given dither. -/
inductive Cell | pub (f : Fun) | own (x : Place) | dither (y : ℕ × Bytes) (r : Row) (d : Pair)
/-- An answer of a public function, a stream, or the eight streams of a dither. -/
abbrev Cell.Ans : Cell → Type | pub f => f.Ans | own _ => Stream | dither .. => Fin 8 → Stream
/-- Uniform answers, and for a dither uniform streams among those that give it. -/
def Cell.law : (c : Cell) → PMF c.Ans
  | pub f => f.law | own _ => unif _
  | dither _ r d => given (unif (Fin 8 → Stream)) fun s => ditherOf r (nth s) = d
/-- What is fixed of a point: its draws below m, or the dither of its seed. -/
inductive Stated | draws (m : ℕ) (v : Drawn) | dither (y : ℕ × Bytes) (r : Row) (d : Pair)
/-- The stream u with the values v in the words that a draw below m accepts. -/
def Stream.fill (u : Stream) (m : ℕ) (v : Drawn) : Stream := let bits := m.log2 + 1; let w := (bits + 7) / 8
  let u := if (u.kept m 0).length < 2 ^ 21 then 0 else u
  fun p => let k := ((u.kept m 0).map (·.2)).idxOf (p / w)
    if k < 2 ^ 21 then (le w (integer (u.read (w * (p / w)) w) / 2 ^ bits * 2 ^ bits + nth v k)).getD (p % w) 0 else u p
/-- The points under name number c that read stated streams, each with what is stated and its place among the streams of a
dither. -/
def Disclosure.points (c : ℕ) : Disclosure → List (Place × Stated × ℕ)
  | .draws x v => x.input.toList.map fun y => ((2, c, label y.1, encode y.2), .draws (modulus x.2.1) v, 0)
  | .dither y r d => (List.range 8).map fun j => ((2, c, label "dither", encode (y ++ [le 2 j])), .dither (c, encode y) r d, j)
/-- The safe of the reduction. A secret is hidden, with a number, or it is bytes. A hidden secret gets bytes only when it
is disclosed, and G is then programmed to agree with the values already used. -/
structure HiddenStore (G : Setup) where
  (seeds : Party G → Dig) (cts : List (Party G × Bytes) := []) (kems pairs names : List (ℕ ⊕ Bytes) := [])
  (edges : List ((ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) := []) (made : List ((ℕ × Bytes) × ℕ) := []) (tagged : List (ℕ × Bytes) := [])
  (disclosed : List (ℕ × Bytes) := []) (fixed : List (Place × Stated × ℕ) := [])
/-- The code of the reduction's safe. -/
abbrev Sh := Prog Cell Cell.Ans
namespace HiddenStore
variable (s : HiddenStore G)
/-- The stream at a private point, made to agree with what is stated of it. -/
def own (x : Place) : Sh Stream := match s.fixed.lookup x with
  | some (.draws m v, _) => (·.fill m v) <$> call (Cell.own x) | some (.dither y r d, j) => (nth · j) <$> call (Cell.dither y r d)
  | _ => call (Cell.own x)
/-- A public call. G under a disclosed name reads that name's cells, except under the label audit, which reads no name. -/
def ask : (f : Fun) → Sh f.Ans
  | .g w y => match s.disclosed.find? fun p => w ≠ label "audit" ∧ encode [p.2] <+: y with
    | some x => s.own (2, x.1, w, y.drop (encode [x.2]).length) | none => call (Cell.pub (.g w y))
  | f => call (Cell.pub f)
/-- The PRF under a key: a private cell while the key is hidden, and the public function if it is bytes. -/
def prfAt (kind : Fin 3) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Sh Stream :=
  e.elim (fun c => call (Cell.own (kind, c, label w, encode y))) fun b => call (Cell.pub (.prf b (label w) (encode y)))
/-- G under a name: a private cell while the name is hidden, and the public function if it is bytes. -/
def gAt (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Sh Stream :=
  e.elim (fun c => s.own (2, c, label w, encode y)) fun b => s.ask (.g (label w) (encode (b :: y)))
/-- Decaps at host h: the number of a hidden key if Encaps made the ciphertext, and else the bytes of the key. -/
def dec (h : Party G) (ct : Bytes) : ℕ ⊕ Bytes :=
  (s.cts.idxOf? (h, ct)).elim (.inr (List.ofFn (k.K.dec (k.K.gen (s.seeds h)).2 ct))) .inl
instance : Fintype (Fin (2 ^ 21) → Fp) := .ofFinite _
instance : Fintype (Fin (2 ^ 21) → Fq) := .ofFinite _
/-- Uniform draws mod q or mod P. -/
def flat (h : Bool) : PMF Drawn :=
  if h then (unif (Fin (2 ^ 21) → Fq)).map fun v n => (v n).val else (unif (Fin (2 ^ 21) → Fp)).map fun v n => (v n).val
/-- All draws of a stream in one modulus. -/
def drawn (h : Bool) (u : Sh Stream) : Sh (Drawn × HiddenStore G) := (fun u => (fun i => u.draw (modulus h) i, s)) <$> u
/-- The draws at x: those stated, or those of its stream if the name is disclosed, or else uniform ones. -/
def draws (x : Place) (h : Bool) : Sh (Drawn × HiddenStore G) := match s.fixed.lookup x with
  | some (.draws _ v, _) => pure (v, s)
  | _ => if x.1 = 2 ∧ x.2.1 ∈ s.disclosed.map (·.1) then s.drawn h (s.own x)
    else (fun v => (v, { s with fixed := s.fixed ++ [(x, .draws (modulus h) v, 0)] })) <$> sample (flat h)
/-- The answer of the reduction's safe to each call. -/
def answer : (x : SecretCall G) → Sh (x.Reply × HiddenStore G)
  | .ask f => (·, s) <$> s.ask f
  | .hash y => (List.ofFn ·, s) <$> call (Cell.pub (.hash y))
  | .hedge .. | .source => pure ((), s)
  | .nonce => (·, s) <$> fresh 64
  | .seed => pure (s.names.length, { s with names := s.names ++ [.inl s.names.length] })
  | .enc (.inr key) => (fun m => let y := k.K.enc key m
      (some (y.1, s.kems.length), { s with kems := s.kems ++ [.inr (List.ofFn y.2)] })) <$> sample (unif Coins)
  | .enc (.inl h) => if s.cts.length < k.m ∧ k.host h = h then (fun m => let y := k.K.enc (k.K.gen (s.seeds h)).1 m
      (some (y.1, s.kems.length), { s with kems := s.kems ++ [.inl s.cts.length], cts := s.cts ++ [(h, y.1)] })) <$> sample (unif Coins)
    else pure (none, s)
  | .pair h ct n x y => let b := s.dec k h ct
    (s.pairs.length, ·) <$> match s.kems.getD n (.inr []) with
    | .inr a => do let u ← prfAt 0 (.inr a) "pair" x; let v ← prfAt 0 b "pair" y; pure { s with pairs := s.pairs ++ [.inr (xor64 u v)] }
    | .inl a => pure <| if ∃ c, b = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ s.edges then { s with pairs := s.pairs ++ [b] }
      else { s with pairs := s.pairs ++ [.inl a], edges := s.edges ++ [((a, encode x), b, encode y)] }
  | .outside h ct y => (·.read 0 64, s) <$> prfAt 0 (s.dec k h ct) "pair" y
  | .run n y => (s.names.length, ·) <$> match s.pairs.getD n (.inr []) with
    | .inr b => (fun u => { s with names := s.names ++ [.inr (u.read 0 64)] }) <$> prfAt 1 (.inr b) "run" y
    | .inl c => let e := (s.made.lookup (c, encode y)).getD s.names.length
      pure { s with names := s.names ++ [.inl e], made := s.made ++ [((c, encode y), e)] }
  | .tag n y => let e := s.pairs.getD n (.inr [])
    (·.read 0 32, { s with tagged := s.tagged ++ e.getLeft?.toList.map (·, encode y) }) <$> prfAt 1 e "echo" y
  | .check n y τ => let e := s.pairs.getD n (.inr [])
    if ∃ c, e = .inl c ∧ (c, encode y) ∉ s.tagged then pure (false, s) else (fun u => (decide (τ = u.read 0 32), s)) <$> prfAt 1 e "echo" y
  | .commitHash n key y => (·.read 0 192, s) <$> s.gAt (s.names.getD n (.inr [])) (if key then "key" else "seed") y
  | .onlinePad n y h => let e := s.pairs.getD n (.inr []); let y := y ++ [le 8 (modulus h)]
    e.elim (fun c => s.draws (1, c, label "pad", encode y) h) fun _ => s.drawn h (prfAt 1 e "pad" y)
  | .draws n x => let e := s.names.getD n (.inr [])
    x.input.elim (pure (0, s)) fun y => e.elim (fun c => s.draws (2, c, label y.1, encode y.2) x.2.1) fun _ => s.drawn x.2.1 (s.gAt e y.1 y.2)
  | .dither n y r => let e := s.names.getD n (.inr [])
    if ∃ c, e = .inl c ∧ c ∉ s.disclosed.map (·.1) ∧ s.fixed.lookup (2, c, label "dither", encode (y ++ [le 2 0])) = none then
      (fun d => (d, { s with fixed := s.fixed ++ (Disclosure.dither y r d).points (e.getLeft?.getD 0) })) <$>
        sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v))
    else (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => s.gAt e "dither" (y ++ [le 2 j])
  | .wideMask => (·, s) <$> sample ((unif (Fin 4 → Stream)).map wideOf)
  | .disclose n l => match s.names.getD n (.inr []) with
    | .inr b => pure (b, s)
    | .inl c => (fun x => (x, { s with disclosed := s.disclosed ++ [(c, x)], fixed := s.fixed ++ l.flatMap (·.points c) })) <$>
      (s.disclosed.lookup c).elim (fresh 64) pure
  | .refused n (.inl x) => let e := s.names.getD n (.inr [])
    x.input.elim (pure ([], s)) fun y => (·.refused (modulus x.2.1), s) <$> e.elim (fun _ => prfAt 2 e y.1 y.2) fun _ => s.gAt e y.1 y.2
  | .refused n (.inr (y, h)) => (·.refused (modulus h), s) <$> prfAt 1 (s.pairs.getD n (.inr [])) "pad" (y ++ [le 8 (modulus h)])
/-- Draws the host keys and publishes their public parts. -/
def first : Prog Q R ((Party G → Bytes) × HiddenStore G) := (fun x => (fun h => (k.K.gen (x h)).1, { seeds := x })) <$> sample (unif _)
end HiddenStore

/-- What the wire, the vault and the steps make of the adversary. -/
def above (last : α → State G → X Bool) := (wire k α).comp ((vault false _ α).comp (core last))
/-- The game on bytes. -/
def onBytes (last : α → State G → X Bool) : Game (Party G → Bytes) (ByteMove.Reply (G := G)) α := (above k last).comp ((safe k true).comp (kemGame k))
/-- Below the ideal vault, moves go to the game over ideal channels and all other calls to the safe of the reduction. -/
def relay (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Move.Reply (G := G)) α where
  σ := HiddenStore G
  Z := Cell
  V := Cell.Ans
  ν := Cell.law
  first _ := HiddenStore.first k
  host
    | .inl (.move x), s => .ask (.inl x) fun y => .ret (y, s)
    | .inl (.reply c r p ..), s => .ask (.inl (.reply c r p)) fun y => .ret (y, s)
    | .inl (.next c r p), s => .ask (.inl (.online (.next c r p))) fun y => .ret (y, s)
    | .inr x, s => (s.answer k x).via fun y => .ask (.inr y) .ret
  last a _ := pure a
/-- An adversary on bytes, which gets the host keys. -/
abbrev ByteAdversary (G : Setup) (α : Type) := (Party G → Bytes) → Prog (ByteMove G) ByteMove.Reply α
variable {k}
/-- The adversary of the game over ideal channels that a byte adversary gives. -/
def reduced (A : ByteAdversary G α) : Adversary G α := ((wire k α).comp ((vault true _ α).comp (relay k α))).run A
/-- The terms of ML-KEM as a sum over ciphertexts and hosts. -/
def kemTerms (last : α → State G → X Bool) (A : ByteAdversary G α) : ℝ := k.m * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) +
  ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run ((safe k false).run ((above k last).run A)))
/-- A bound on the calls of wire, vault and safe for M messages. -/
def calls (M : ℕ) : ℕ := 2 ^ 40 * (M + 2)
/-- The chance of a win is near x plus the terms of ML-KEM. The other terms pay for queries on hidden keys, collisions,
guessed tags and nonces, and spent streams. -/
def Close (last : α → State G → X Bool) (v : Gains) (M : ℕ) (A : ByteAdversary G α) (x : ℝ) : Prop := let n := calls M
  Near ((onBytes k last).chance A) (x + kemTerms (k := k) last A)
    (max 0 (v.hideX 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 n (n / 2 ^ 512)))
    (max 0 (v.hideE 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideE 2 n (n / 2 ^ 512)) + max 0 (v.collide 2 n (1 / 2 ^ 512)) +
      3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512)
/-- Parties have the points 1 to N, each host is its own host, and ciphertexts have 1,568 bytes. -/
def Kit.Ok (k : Kit G) : Prop := G.Ok ∧ (∀ j, G.point j ≤ #(G.members (G.committee j))) ∧ (∀ j, k.host (k.host j) = k.host j) ∧
  ∀ y m, (k.K.enc y m).1.length = 1568
/-- A claim holds for any gains, for classical adversaries with n calls, and for adversaries that query in superposition. -/
def Against (claim : Gains → ℕ → ByteAdversary G α → Prop) : Prop :=
  (∀ A v M, v.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M → claim v M A) ∧
  (∀ A n M, (∀ i, Law.Calls ByteMove.isOra (A i) n) → Sends ByteMove.isOra A M → claim (Gains.counted n) M A) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (ByteMove G) ByteMove.Reply α) n d h M,
    A.Caps ByteMove.isOra 1 n d h → Sends ByteMove.isOra A.shadow M → claim (Gains.quantum n d h) M A.shadow
/-- Each win on bytes is near the same win over ideal channels. -/
def ChannelsIdeal : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool), k.Ok →
  Against fun v M A => Close (k := k) last v M A ((game last).chance (reduced (k := k) A))
/-- Unforgeability and secrecy on bytes. -/
def ByteMove.Bound : Prop := ∀ (G : Setup) (k : Kit G) (a : ℝ), k.Ok → 1 < a → a ≤ 2 ^ 16 → Against fun v M A =>
  let u := ((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (M + 2) + 2
  let x := checkError G + samplerFactor G * Reduction.bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N) ((simulator G).run (reduced (k := k) A))
  Close (k := k) (adversaryWins true) v M A x ∧ Close (k := k) (adversaryWins false) v M A (x + u.collide 1 (1024 * N) (1 / 2 ^ 512))
/-- Key consistency on bytes. -/
def ByteMove.KeyConsistent : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → Against fun v M A => Close (k := k) inconsistent v M A (checkError G + G.maxKeys / 2 ^ 146)
open MoulinMajority.Reduction in
/-- The bound at 2^64 runs and batches, 2^60 attempts, 2^23 keys and 2^70 messages. Y bounds the lattice advantages for
each key, Z the terms of ML-KEM, and x is the price of quantum queries on hidden keys. -/
def ConcreteAt (k : Kit G) (A : ByteAdversary G Win) (M : ℕ) (x : ℝ) : Prop := G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 60 →
  Sends ByteMove.isOra A M → M ≤ 2 ^ 70 → ∀ (b : Bool) (Y Z : ℝ), kemTerms (k := k) (adversaryWins b) A ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) A)))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  (onBytes k (adversaryWins b)).chance A ≤ (x + √(Z + 1 / 2 ^ 70 + 1.001 * G.maxKeys *
    (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)))) ^ 2
/-- It holds for 2^180 quantum queries in depth 2^32 beside 2^180 classical ones at x = 2^-19, and for 2^180 classical
queries at x = 0. -/
def ByteMove.Concrete : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
  (∀ (A : Quantum.Attacker (Party G → Bytes) (ByteMove G) Reply Win) (n d h : ℕ), A.Caps isOra 1 n d h →
    n ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → ConcreteAt k A.shadow M (1 / 2 ^ 19)) ∧
  ∀ A, (∀ i, Law.Calls isOra (A i) (2 ^ 180)) → ConcreteAt k A M 0
def ByteMove.Claims : Prop := ChannelsIdeal ∧ Bound ∧ ByteMove.KeyConsistent ∧ ByteMove.Concrete
end MoulinMajority
