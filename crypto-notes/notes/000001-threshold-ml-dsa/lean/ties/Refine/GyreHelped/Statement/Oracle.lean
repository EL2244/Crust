import Refine.GyreHelped.Statement.Game
import Common.OracleGames.Statement.Whole
/-! # The game on the code under random oracles and hidden keys

`Statement/Game` gives the signers ideal pads, seeds and `G`. Here the oracles of `hash.rs` are one random function `g`, drawn once
for the whole game. All calls of `round1`, `round2` and `round3` run under the outside calls that compute it, and the forger calls it at
any point, in both of its stages. The key of each pair of honest holders and the private seed of each honest holder are uniform
strings of 32 bytes that the forger is not shown. It names the keys of pairs with a corrupt holder. A forger of this game gives a
forger of `Layer.game`, at the cost of one term for a guess of a hidden key, one for a clash of digests, and one for a seed that
meets an earlier call of `G` (`Lifts`). So the model's bound carries over (`UnforgeableRO`).

The step holds for each key and for each test of the forger's output (`EachKey`, which has no first stage), so the code must read the
right keys, digests and labels of pads and of `G`. `Signs` binds the input of the seed. Both claims come from one wider lemma.

What stays ideal or absent ("real" below means only that pads, seeds and `G` come from `g` and the keys):
- Key generation and the hand-off, as in `game`: one key, static corruption, new names, one public value `p` for all calls, no `Signer`
  copied or restored, and no call of `nonce`, `take`, `accept`, `close` or `forget_nonce`.
- The hidden keys are uniform. The crate derives pair keys from secrets of ML-KEM and private seeds from seeds. They also key nonces,
  MACs of key generation and, in setting A, streams and echoes of the dealings and streams and MACs of the hand-off. None of this
  occurs here, so the design's terms for ML-KEM, for those uses and for nonces are absent. The term for a guess uses that each input
  of a pad or a seed names its holders.
- `g` is random and independent of `H`, ExpandA and `kid`, which rests on cSHAKE256 being apart from SHAKE (`Statement/Hash`), and calls are
  classical. `short`, which no round calls, is zero. Digests and values at one input are independent: the crate uses each label for
  one of the two.
- `g` gives elements of `ℤ/q`, where the crate samples them from bytes. A stream holds `2816 + 11 N` values, which no round passes. It
  is cut after 640 values, the length of a value of `G`, so one call of cSHAKE256 counts as up to two calls of `g`. In `UnforgeableRO` a
  call pays `1/q^11` twice: in the model's bound and in the cost of the step.
- Words have 64 bits, messages are shorter than `2^32` bytes, and there are at most `2^32` attempts, which `n` counts.
- The term of ExpandA has no bound in Lean at SHAKE128. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common Common.Regularity _root_.GyreHelped MeasureTheory
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped BigOperators ENNReal

/-! ## The random function -/

/-- An input of an oracle: a label and parts. -/
abbrev Inp := Bytes × List Bytes
/-- A point of the random function: the digest at an input, the first 640 values of its stream, or the values after them. -/
inductive Point | dig (z : Inp) | head (z : Inp) | tail (z : Inp)
abbrev Head := Fin 640 → Fq
abbrev Tail (N : ℕ) := Fin (2176 + 11 * N) → Fq
abbrev Point.V (N : ℕ) : Point → Type
  | .dig _ => Dig
  | .head _ => Head
  | .tail _ => Tail N
variable {N : ℕ}
/-- Each value is uniform. -/
def Point.law (N : ℕ) : (z : Point) → PMF (z.V N)
  | .dig _ => unif Dig
  | .head _ => unif Head
  | .tail _ => unif (Tail N)
instance (z : Point) : MeasurableSpace (z.V N) := ⊤
/-- A stream from its two parts. -/
def joinParts (h : Head) (t : Tail N) : ℕ → Fq := fun c => (ofFn h ++ ofFn t).getD c 0
/-- The oracles that the function `g` gives. No round calls `short`. -/
def Oracles.of (g : (z : Point) → z.V N) : Oracles where
  digest l p := g (.dig (l, p))
  short _ _ := 0
  values l p := joinParts (g (.head (l, p))) (g (.tail (l, p)))

/-! ## The game -/

/-- What the forger asks: a hand-off and the rounds as in `game`, or the value of `g` at a point. -/
inductive Query (N : ℕ)
  | handoff (id : Name) (d : Vec 6 Fq) (S : List (Fin N)) (named : Fin N → Share N) (coord : Share N)
  | round1 (j : Fin N) (msg b : Bytes)
  | round2 (j : Fin N) (b : Bytes)
  | round3 (j : Fin N) (b : Bytes)
  | hash (z : Point)
abbrev Query.Reply : Query N → Type
  | .handoff .. => Bool
  | .hash z => z.V N
  | _ => Except Abort Bytes
def Query.isHandoff : Query N → Bool
  | .handoff .. => true
  | _ => false
def Query.isHash : Query N → Bool
  | .hash _ => true
  | _ => false
def Query.isRound : Query N → Bool
  | .handoff .. | .hash _ => false
  | _ => true

section Host
variable (P : Setting) (g : (z : Point) → z.V P.N) (p : key.Public) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11)
  (key : Fin P.N → Fin P.N → Bytes)
/-- One call of an honest holder. Its result `r` is the reply, and `note` records an answer. -/
def act (st : State P.N) (j : Fin P.N) (r : Option (Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer)))
    (note : List (Log P.N)) : Except Abort Bytes × State P.N :=
  if j ∈ C then (.error .Step, st) else
  match r.map settle with
  | none => (.error .Malformed, st)
  | some none => (.error .Step, { st with failed := true })
  | some (some (.error e, x)) => (.error e, { st with signer := update st.signer j x })
  | some (some (.ok v, x)) => (.ok v, { st with signer := update st.signer j x, logs := note })
/-- The records once holder `j` has answered the request `b` of round 1 on `msg`. -/
def noteMsg (logs : List (Log N)) (j : Fin N) (msg b : Bytes) : List (Log N) :=
  ((read request1 b).map fun x => logs.modify (placeOf logs x.1) fun r => { r with msg := update r.msg j (some msg) }).getD logs
/-- The ideal hand-off of `game`, the translated signers under the outside calls that compute `g`, and `g` itself. The tables of
`State` stay empty. -/
def signers : (x : Query P.N) → State P.N → W.Prog (x.Reply × State P.N)
  | .handoff id d S named coord, st =>
    holders (Q₀ := W.Q) (R₀ := W.R) (fun y => call y) (.of g) P p C K key (.inr (.handoff id d S named coord)) st
  | .round1 j msg b, st => pure (act P C st j
      (do pure (@sign.Signer.round1 (Oracles.of g).ext (st.signer j) p (← slice? msg) (← slice? b))) (noteMsg st.logs j msg b))
  | .round2 j b, st => pure (act P C st j (do pure (@sign.Signer.round2 (Oracles.of g).ext (st.signer j) p (← slice? b))) st.logs)
  | .round3 j b, st => pure (act P C st j (do pure (@sign.Signer.round3 (Oracles.of g).ext (st.signer j) p (← slice? b))) st.logs)
  | .hash z, st => pure (g z, st)
end Host

/-- A forger in two stages, with calls of `g` in both. The pair keys that it names count only where a corrupt holder is in the pair. -/
structure RealForger (N : ℕ) where
  (σ : Type)
  (first : (Rho × Mat) × Vec 6 Fq → Prog Point (Point.V N) ((Finset (Fin N) × (Fin N → Fin 284 → F11)) × Pairs N (Fin 32 → Fin 256) × σ))
  (rest : σ → (Fin N → Option (Layer.KeyShare lock N)) → Prog (Query N) Query.Reply (Bytes × Bytes))
/-- At most `Q₀` calls of `g` in the first stage, and then at most `n` hand-offs, `Q` calls of `g` and `R` requests for rounds. -/
def RealForger.Bounds (B : RealForger N) (n Q₀ Q R : ℕ) : Prop := (∀ pk, (B.first pk).Calls (fun _ => true) Q₀) ∧ ∀ x held,
  (B.rest x held).Calls Query.isHandoff n ∧ (B.rest x held).Calls Query.isHash Q ∧ (B.rest x held).Calls Query.isRound R
/-- The key that holder `j` keeps for holder `i`: the forger's if one of them is corrupt, and otherwise the hidden key of the pair,
which for `i = j` is the private seed. -/
def pairKey (C : Finset (Fin N)) (named hidden : Pairs N (Fin 32 → Fin 256)) (j i : Fin N) : Bytes :=
  ofFn (if j ∈ C ∨ i ∈ C then named j i else hidden (min j i) (max j i))
/-- A test of the forger's output and of the set of signed messages. -/
abbrev Verdict := Bytes × Bytes → (Bytes → Prop) → Prop
/-- The run from the draw of the hidden keys on. It is won if a call fails or the test `φ` passes. -/
def realRun (P : Setting) (p : key.Public) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11)
    (share : Fin P.N → Layer.KeyShare lock P.N) (pair : Pairs P.N (Fin 32 → Fin 256)) (B : Prog (Query P.N) Query.Reply (Bytes × Bytes))
    (φ : Verdict) (g : (z : Point) → z.V P.N) : W.Prog Prop := do
  let hidden ← sample (unif (Pairs P.N (Fin 32 → Fin 256)))
  let key := pairKey C pair hidden
  match some? fun f : Fin P.N → sign.Signer => ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
      y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = key j ∧ sign.Signer.new k = ok (f j) with
  | none => pure True
  | some f => do
    let (out, st) ← B.serve (signers P g p C K key) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
    pure (st.failed ∨ φ out fun m => ∃ r ∈ st.logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some m)
/-- The game under one function `g`. It differs from `game` in the forger's calls, the hidden keys and the host. -/
def realGame (P₀ : Setting) (B : RealForger P₀.N) (g : (z : Point) → z.V P₀.N) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let P : Setting := { P₀ with a := a, t := image a.2 s }
  let ((C, named), pair, x) ← (B.first (a, P.t)).via fun z => pure (g z)
  if P.T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin P.N → Fin 284 → F11))
    let K : Fin P.N → Fin 284 → F11 := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (P.T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin P.N → Fin (P.T - 1) → Fin 256 → F11))
    let share : Fin P.N → Layer.KeyShare lock P.N := fun j =>
      (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock a.2 s (K i)) (cσ i) j)
    match some? (IsPublic · P) with
    | none => pure False
    | some p => realRun P p C K share pair (B.rest x fun j => if j ∈ C then some (share j) else none) (fun out signed =>
        (∃ u v : Slice U8, bytes u.val = out.1 ∧ bytes v.val = out.2 ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧
          ¬ signed out.1) g
/-- The chance of a win, over a function `g` whose values are independent and uniform. -/
def chance {N : ℕ} (run : ((z : Point) → z.V N) → W.Prog Prop) : ℝ :=
  (∫⁻ g, W.env.law (run g) True ∂Measure.infinitePi fun z => (Point.law N z).toMeasure).toReal

/-! ## The reduction -/

/-- Programs that read `g`. -/
abbrev Reading (N : ℕ) := Prog Point (Point.V N)
/-- A table of values of `g`. -/
abbrev Table (N : ℕ) := (z : Point) → Option (z.V N)
/-- The input of the first digest of an attempt, of a later one, of the stream of a pair, and of `G`. -/
def firstInp (id : Name) (msg : Bytes) : Inp := (label "attempt", [ofFn id.1, le 4 id.2.1, le 4 id.2.2, msg])
def nextInp (d : Bytes) (reply : List Fq) : Inp := (label "reply", [d, three reply])
def padInp (k : Bytes) (j i : Fin N) (d : Bytes) : Inp := (label "pad", [k, le 4 (min j i : Fin N), le 4 (max j i : Fin N), d])
def lockInp (d : Bytes) (j : Fin N) (g : F11) : Inp := (label "lock", [d, le 4 j, three (ofFn (coords g))])
/-- The digest after a message and the replies so far, the newest first: read from `g`, and looked up in a table. -/
def chain (id : Name) (msg : Bytes) : List (List Fq) → Reading N Bytes
  | [] => do pure (ofFn (← call (R := Point.V N) (.dig (firstInp id msg))))
  | r :: l => do pure (ofFn (← call (R := Point.V N) (.dig (nextInp (← chain id msg l) r))))
def chainAt (T : Table N) (id : Name) (msg : Bytes) : List (List Fq) → Option Bytes
  | [] => (T (.dig (firstInp id msg))).map ofFn
  | r :: l => (chainAt T id msg l).bind fun d => (T (.dig (nextInp d r))).map ofFn
/-- The part of holder `j`'s pad that its pairs with the holders `l` give. -/
def padFrom (key : Fin N → Bytes) (j : Fin N) (d : Bytes) : List (Fin N) → Reading N (ℕ → Fq)
  | [] => pure 0
  | i :: l => do
    let h ← call (R := Point.V N) (.head (padInp (key i) j i d))
    let t ← call (R := Point.V N) (.tail (padInp (key i) j i d))
    let rest ← padFrom key j d l
    pure fun c => (if j < i then 1 else -1) * joinParts h t c + rest c
/-- The value in the table, or a fresh one. -/
def look {Q : Type} {R : Q → Type} (z : Point) (T : Table N) : Prog Q R (z.V N × Table N) :=
  match T z with
  | some v => pure (v, T)
  | none => do let v ← sample (z.law N); pure (v, update T z (some v))
/-- The input `z` of `G` hashes, by the digests in the table, the values `x` of an attempt that has been handed off. -/
def Names (T : Table N) (ids : List Name) (x : Layer.D3 × Fin N × F11) (z : Inp) : Prop := ∃ id ∈ ids[x.1.1]?,
  ∃ d ∈ chainAt T id x.1.2.1 [ofFn x.1.2.2.2.1 ++ ofFn x.1.2.2.2.2, ofFn x.1.2.2.1], z = lockInp d x.2.1 x.2.2
/-- One round, from the verdict `step` of the specification on the public part of the signer's state. -/
def relayWith {P : Setting} {Q τ ω : Type} {R : Q → Type} (C : Finset (Fin P.N)) (st : (Fin P.N → Signer P) × ω) (j : Fin P.N)
    (small : Prop) (step : Except Abort Bytes × Signer P) (known : Option τ) (answer : τ → Prog Q R (Bytes × ω)) :
    Prog Q R (Except Abort Bytes × (Fin P.N → Signer P) × ω) :=
  if j ∈ C then pure (.error .Step, st) else if ¬ small then pure (.error .Malformed, st) else
  match step.1, known with
  | .ok _, some x => do let r ← answer x; pure (.ok r.1, update st.1 j step.2, r.2)
  | r, _ => pure (r, update st.1 j step.2, st.2)
/-- What a request names, if the signer `s` holds that attempt, for rounds 2 and 3 at the stage before the round. -/
def Signer.at1 {P : Setting} (s : Signer P) (b : Bytes) : Option (Attempt P) := do
  let (id, _) ← read request1 b
  pure (← s.held[s.place id]?).1
def Signer.at2 {P : Setting} (s : Signer P) (b : Bytes) : Option (Attempt P × Bytes × (Fin 308 → Fq)) := do
  let (id, e) ← read request2 b
  let (a, .first msg) ← s.held[s.place id]? | none
  pure (a, msg, e)
def Signer.at3 {P : Setting} (s : Signer P) (b : Bytes) : Option (Attempt P × Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) := do
  let (id, v) ← read request3 b
  let (a, .second msg e) ← s.held[s.place id]? | none
  pure (a, msg, e, v)
/-- Oracles for verdicts, which read none. -/
def blank : Oracles := ⟨0, 0, 0⟩

section Shim
variable (P : Setting) (C : Finset (Fin P.N)) (key : Fin P.N → Fin P.N → Bytes)
/-- An answer of the reduction: it reads the digest, asks the model's signer, reads the pad of the pairs with corrupt holders,
and joins the two by `out`. -/
def forward (ids : List Name) (T : Table P.N) (j : Fin P.N) (a : Attempt P) (msg : Bytes) (replies : List (List Fq))
    (ask : Layer.Ask lock P.N) (out : ask.Reply → (ℕ → Fq) → Bytes) : Up P.N (Bytes × List Name × Table P.N) := do
  let (d, T) ← (chain a.id msg replies).serve look T
  let v ← call (R := Two W.R Layer.Ask.Reply) (Sum.inr ask)
  let (pad, T) ← (padFrom (key j) j d (a.S.filter (· ∈ C))).serve look T
  pure (out v pad, ids, T)
/-- How the reduction answers. It keeps the public part of each signer's state, the names, and its own table of `g`. It sends a new
call of `G` on to the model's game if the table shows what the input hashes, in one way alone. -/
def lazyShim : (x : Query P.N) → (Fin P.N → Signer P) × List Name × Table P.N →
    Up P.N (x.Reply × (Fin P.N → Signer P) × List Name × Table P.N)
  | .handoff id d S named coord, st => do
    let r ← shim blank P C (.inr (.handoff id d S named coord)) (st.1, st.2.1)
    pure (r.1, r.2.1, r.2.2, st.2.2)
  | .round1 j msg b, st => relayWith C st j (Small msg ∧ Small b) ((st.1 j).round1 blank msg b) ((st.1 j).at1 b) fun a =>
      forward P C key st.2.1 st.2.2 j a msg [] (.round1 (st.2.1.idxOf a.id) j msg) fun v pad =>
        wire (ofFn (v.getD 0 + fun c : Fin 308 => pad c))
  | .round2 j b, st => relayWith C st j (Small b) ((st.1 j).round2 blank b) ((st.1 j).at2 b) fun (a, msg, e) =>
      forward P C key st.2.1 st.2.2 j a msg [ofFn e] (.round2 (st.2.1.idxOf a.id) j e) fun v pad =>
        let out : Vec 5 Fq × Vec 6 Fq := v.getD 0 + (fun i : Fin (5 * 256) => pad i, fun i : Fin (6 * 256) => pad (1280 + i))
        wire (ofFn out.1 ++ ofFn out.2)
  | .round3 j b, st => relayWith C st j (Small b) ((st.1 j).round3 blank b) ((st.1 j).at3 b) fun (a, msg, e, psi, psi') =>
      forward P C key st.2.1 st.2.2 j a msg [ofFn psi ++ ofFn psi', ofFn e] (.round3 (st.2.1.idxOf a.id) j psi psi') fun v pad =>
        wire (Third.flat a.S (v.getD 0 + .of a.S pad))
  | .hash (.head z), st =>
    match st.2.2 (.head z), some? fun x => Names st.2.2 st.2.1 x z ∧ ∀ y, Names st.2.2 st.2.1 y z → y = x with
    | none, some x => do
      let v ← call (R := Two W.R Layer.Ask.Reply) (Sum.inr (.oracle x.1 x.2.1 x.2.2))
      pure (v, st.1, st.2.1, update st.2.2 (.head z) (some v))
    | _, _ => do let r ← look (.head z) st.2.2; pure (r.1, st.1, st.2.1, r.2)
  | .hash z, st => do let r ← look z st.2.2; pure (r.1, st.1, st.2.1, r.2)
end Shim

/-- The forger of the model's game. It runs `B` once, holds no hidden key, and draws `g` as it goes. -/
def fromReal (P₀ : Setting) (B : RealForger P₀.N) : Layer.Forger H expand lock P₀.N where
  σ := ((Rho × Mat) × Vec 6 Fq) × Finset (Fin P₀.N) × Pairs P₀.N (Fin 32 → Fin 256) × B.σ × Table P₀.N
  first pk := do let ((named, pair, x), T) ← (B.first pk).serve look fun _ => none; pure (named, pk, named.1, pair, x, T)
  rest := fun (pk, C, pair, x, T) held => do
    let P : Setting := { P₀ with a := pk.1, t := pk.2 }
    let ((m, sig), _) ← (B.rest x held).serve (lazyShim P C fun j i => ofFn (pair j i))
      (fun j => ⟨⟨j, 0, 0, 0, fun _ => [], fun _ => []⟩, [], [], 0⟩, [], T)
    let (ct, z, h) := Fips204.sigDecode Fips204.ml65 sig
    pure (m, Fips204.toSig ct z (h.getD (.replicate _ (.replicate _ false))))

/-- The cost of the step: a guess of a hidden key, a clash of two digests, and a seed that meets an earlier call of `G`. -/
def liftCost (Q R : ℕ) : ℝ := Q / 2 ^ 256 + (Q + 3 * R) ^ 2 / 2 ^ 512 + Q / q ^ 11
/-- **Under each key, the code and the model are apart by the cost alone**, for each test `φ`. -/
def EachKey : Prop := ∀ (P : Setting) p (s : Pair) C K share pair B (φ : Verdict) (Q R : ℕ), IsPublic p P → P.t = image P.a.2 s →
  B.Calls Query.isHash Q → B.Calls Query.isRound R → Measurable (fun g => W.env.law (realRun P p C K share pair B φ g) True) ∧
  chance (realRun P p C K share pair B φ) ≤ W.Pr (do
    let ((out, _), st) ← (B.serve (lazyShim P C fun j i => ofFn (pair j i))
      (fun j => ⟨⟨j, 0, 0, 0, fun _ => [], fun _ => []⟩, [], [], 0⟩, [], fun _ => none)).serve
        (Layer.parties (fun y => call y) H lock P.T P.a.2 s P.pk C K share) .empty
    pure (φ out (st.Signed C))) + liftCost Q R
/-- **The game under random oracles reduces to the model's game**, with no further hand-off or call of `G`. -/
def Lifts : Prop := ∀ (P₀ : Setting) (B : RealForger P₀.N) (n Q₀ Q R : ℕ), B.Bounds n Q₀ Q R →
  Measurable (fun g => W.env.law (realGame P₀ B g) True) ∧
  chance (realGame P₀ B) ≤ W.Pr (Layer.game H expand P₀.T (fromReal P₀ B)) + liftCost (Q₀ + Q) R ∧ (fromReal P₀ B).Bounds n Q
/-- **Unforgeability of the translated signers under random oracles**: the bound of `Unforgeable` and the cost of the step. -/
def UnforgeableRO : Prop := ∀ (P₀ : Setting) (B : RealForger P₀.N) (n Q₀ Q R L : ℕ), B.Bounds n Q₀ Q R → 6 ≤ L →
  let B₁ := Layer.toOnline H expand P₀.T (fromReal P₀ B)
  let B₂ := Online.toWrapped H expand B₁
  chance (realGame P₀ B) ≤ W.euf65 true L (prep.toStock H expand L B₂) +
    ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expand true B₁ τ)) -
      W.mlwe65 (Ladder.widenM widening (Online.lieTest H expand false B₁ τ)) +
      W.mlwe65 (Ladder.widenM widening (prep.test H expand L B₂ τ))) +
    n * (𝔼 rho, min 1 (7 / 4 * fine (expand rho))) + n / 2 ^ 299 + Q / q ^ 11 + liftCost (Q₀ + Q) R
end Refine.GyreHelped
