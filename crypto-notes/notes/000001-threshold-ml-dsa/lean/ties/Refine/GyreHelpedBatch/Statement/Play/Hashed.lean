import Refine.GyreHelpedBatch.Statement.Play.Game
import Common.OracleGames.Statement.Whole
/-! # The game on the code under one random function

`Statement/Play/Game` sets ideal values call by call. Here all calls of the translated helpers, senders and signers run under one
random function, which the forger calls at any point. The key of each pair of honest parties and each private seed are uniform
strings of 32 bytes that the forger is not shown, and the keys of pairs with a corrupt party are any strings fixed
before the function is drawn, where the crate lets a corrupt party bear on them. Streams of dealings, masks,
pads, seeds of locks, MACs, nonces, names of batches, digests, labels, coins and `G` all come from the function at the inputs that the
crate hashes. No record follows the crate's calls: a message counts as signed once the honest signers of an attempt have answered
round 1 on it, and a lane as taken once an honest signer has stored it.

What stays ideal or absent:
- Key generation is the model's own, with ideal links and coins of its own, and the forger makes its moves. `kid` is the number of
  the run. Each run has its own hidden keys, apart from all that key generation used. The crate derives them from secrets of ML-KEM
  and seeds, and also uses them there, so the design's terms for ML-KEM and for those uses are absent.
- The function is random and independent of `H` and ExpandA, and calls are classical. Digests, MACs and values at one input are
  independent, since the crate uses each label for one of them (`Statement/Play/Raw`). It gives elements of `ℤ/q`, where the crate samples them from
  bytes, and one call gives a whole stream.
- Corruption is static. The forger names each helper's task, a name stands for one number of groups, and each helper and nonce gets
  a new seed. Each party gets the public value of its own key. No party is copied or restored, a batch has one sender, a holder one
  signer for each run, and `close`, `forget_nonce` and `resume` do not occur.
- A forger that starts a party on a key whose `ρ` ExpandA refuses loses. The crate's key generation gives out no such key.
- Words have 64 bits, messages are shorter than `2^32` bytes, there are at most `2^255` helpers and nonces, and a signer holds fewer
  than `2^32` live nonces and attempts. At a signer's count `2^64 - 1` the game refuses a nonce in the crate's place, so the crate's own refusal is not played. The term of ExpandA has no bound in Lean at SHAKE128. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open MeasureTheory
open scoped ENNReal
variable {c : Scene}

/-! ## The random function and the hidden keys -/

/-- A point of the random function: the digest, the MAC or the stream of `2^30` values at an input. -/
inductive Point | dig (z : Inp) | mac (z : Inp) | val (z : Inp)
abbrev Stream := Fin (2 ^ 30) → Fq
abbrev Point.V : Point → Type | .dig _ => Dig | .mac _ => Fin 32 → Fin 256 | .val _ => Stream
/-- The oracles that a function gives. No call reads a stream past its end. -/
def oraclesOf (g : (z : Point) → z.V) : Oracles :=
  ⟨fun l p => g (.dig (l, p)), fun l p => g (.mac (l, p)), fun l p i => if h : i < 2 ^ 30 then g (.val (l, p)) ⟨i, h⟩ else 0⟩
/-- The party that holds a role. In setting A helper `i` and holder `i` are one party. -/
def party (c : Scene) : Role c.p → ℕ | .inl a => a | .inr i => if c.shared then i else c.M + i
/-- What is drawn once: the function, and a key for each run and pair of parties, which for one party is its private seed. -/
abbrev Seat (c : Scene) := Point ⊕ Run c.p × ℕ × ℕ
abbrev Seat.V : Seat c → Type | .inl z => z.V | .inr _ => Fin 32 → Fin 256
def Seat.law : (z : Seat c) → PMF z.V | .inl (.dig _) => unif _ | .inl (.mac _) => unif _ | .inl (.val _) => unif _ | .inr _ => unif _
instance (z : Seat c) : MeasurableSpace z.V := ⊤
/-- The keys: the forger's where a corrupt party is in the pair, and hidden ones between honest parties. -/
def keysOf (named : Keys c) (hidden : ℕ → ℕ → Run c.p → Fin 32 → Fin 256) : Keys c := fun r x y =>
  if x.Bad ∨ y.Bad then named r x y else hidden (min (party c x) (party c y)) (max (party c x) (party c y)) r

/-! ## The game -/

/-- The moves of the model's key generation, with its coins. -/
def Keyed (mv : Move c.p lock) : Prop := Free mv ∧ match mv with | .oracle _ | .coin (.inl _, _) => False | _ => True
/-- A request as in `game`, or a call of the function. -/
abbrev Query (c : Scene) := {a : Ask c // ∀ mv, a = .model mv → Keyed mv.1} ⊕ Point
abbrev Query.Reply : Query c → Type | .inl a => a.1.Reply | .inr z => z.V
abbrev Forger (c : Scene) := Prog (Query c) Query.Reply (Run c.p × Bytes × Bytes)
/-- The state: the model's record of key generation, the crate's parties, the counts of helpers and of nonces, each attempt that a
signer stored with its signers, each answer in round 1 with its message, and whether a call failed or a key had no matrix. -/
structure State (c : Scene) where
  (record : Engine.State c.p lock) (code : Code c) (helpers nonces : ℕ)
  (taken : List (Run c.p × GyreHelped.Name × List ℕ)) (answered : List (Fin c.N × Run c.p × GyreHelped.Name × Bytes)) (failed void : Prop)
/-- The name and the signers of an attempt of the crate. -/
def stored (a : sign.Attempt) : GyreHelped.Name × List ℕ :=
  ((fixed 64 a.share.label.val, .ofNat _ a.share.group.val, .ofNat _ a.share.lane.val), nats a.share.signers.val)
variable (key : Keys c) (g : (z : Point) → z.V) (ω : Table c.p lock)
/-- The crate's call under the function, with the reply `v` where it gives none. `note` records what it did. -/
def perform (a : Ask c) (h : Hint c) (v : a.Reply) (st : State c) (note : a.Reply → Code c → State c → State c) : a.Reply × State c :=
  match some? fun y => @act c key (calls (oraclesOf g)) ω st.record h a st.code = ok y with
  | some (r, x) => (r.getD v, note (r.getD v) x { st with code := x })
  | none => (v, { st with failed := True })
/-- A call of a party that exists, on strings under `2^32` bytes. -/
def ofParty {α : Type} (x : Option α) (fits : Prop) (room : α → Prop) (st : State c) (f : Except Abort Bytes × State c) :
    Except Abort Bytes × State c := match x with
  | some x => if ¬ fits then (.error .Malformed, st) else if room x then f else (.error .Step, st)
  | none => (.error .Step, st)
/-- One request. The caller numbers helpers and nonces, which picks their seeds. -/
def host : (q : Query c) → State c → Act c.p lock W.Q W.R (q.Reply × State c)
  | .inr z, st => pure (g z, st)
  | .inl ⟨.model mv, _⟩, st => (fun y => (y.1, { st with record := y.2 })) <$> answer H GyreHelped.expand slots ω mv.1 st.record
  | .inl ⟨.start j r t, _⟩, st => pure <|
    if j ∈ c.Ch ∨ helperKey GyreHelped.expand slots ω st.record j r = none ∨ 2 ^ 255 ≤ st.helpers then (none, st) else
      perform key g ω (.start j r t) (.helper st.helpers ⟨j, r, c.size t, 0, .new _, [], [], st.helpers, t⟩ none []) (some st.helpers) st
        fun _ x s => { s with helpers := s.helpers + 1, void := s.void ∨ x.procs st.helpers = none }
  | .inl ⟨.enrol i r, _⟩, st => pure <|
    if i ∈ c.Cs ∨ (st.code.signers i r).isSome ∨ holderKey GyreHelped.expand slots ω st.record i r = none ∨ 2 ^ 255 ≤ st.helpers then (false, st)
    else perform key g ω (.enrol i r) .plain true st fun _ x s =>
      { s with helpers := if c.shared then s.helpers + 1 else s.helpers, void := s.void ∨ x.signers i r = none }
  | .inl ⟨.round n b, _⟩, st => pure <| ofParty (st.code.procs n) (Small b) (fun _ => True) st
      (perform key g ω (.round n b) .plain (.error .Step) st fun _ _ s => s)
  | .inl ⟨.handOff n b, _⟩, st => pure <| ofParty (st.code.procs n) (Small b) (fun _ => True) st
      (perform key g ω (.handOff n b) .plain (.error .Step) st fun _ _ s => s)
  | .inl ⟨.nonce i r, _⟩, st => pure <| ofParty (st.code.signers i r) True
      (fun y => Small y.2.nonces.val ∧ y.2.issued.val + 1 < 2 ^ 64 ∧ st.nonces < 2 ^ 255) st
      (perform key g ω (.nonce i r) (.nonce ([], []) st.nonces) (.error .Step) st fun _ _ s => { s with nonces := s.nonces + 1 })
  | .inl ⟨.take i r b, _⟩, st => pure <| ofParty (st.code.signers i r) (Small b) (fun y => Small y.2.attempts.val) st
      (perform key g ω (.take i r b) .plain (.error .Step) st fun _ x s =>
        { s with taken := s.taken ++ ((x.signers i r).elim [] (·.2.attempts.val)).map fun a => (r, stored a) })
  | .inl ⟨.round1 i r msg b, _⟩, st => pure <| ofParty (st.code.signers i r) (Small msg ∧ Small b) (fun _ => True) st
      (perform key g ω (.round1 i r msg b) .plain (.error .Step) st fun v _ s => match v, read request1 b with
        | .ok _, some x => { s with answered := (i, r, x.1, msg) :: s.answered }
        | _, _ => s)
  | .inl ⟨.round2 i r b, _⟩, st => pure <| ofParty (st.code.signers i r) (Small b) (fun _ => True) st
      (perform key g ω (.round2 i r b) .plain (.error .Step) st fun _ _ s => s)
  | .inl ⟨.round3 i r b, _⟩, st => pure <| ofParty (st.code.signers i r) (Small b) (fun _ => True) st
      (perform key g ω (.round3 i r b) .plain (.error .Step) st fun _ _ s => s)
/-- The message is signed under run `r`: every honest signer of an attempt that an honest signer stored has answered round 1 on it. -/
def State.Signed (st : State c) (r : Run c.p) (m : Bytes) : Prop :=
  ∃ x ∈ st.taken, x.1 = r ∧ ∀ j ∉ c.Cs, j.val ∈ x.2.2 → (j, r, x.2.1, m) ∈ st.answered
/-- The attempts stored under run `r`, by name. -/
def State.lanes (st : State c) (r : Run c.p) : Finset GyreHelped.Name := ((st.taken.filter (·.1 = r)).map (·.2.1)).toFinset
/-- **The game** under one draw `γ` of the function and the hidden keys. -/
def game (named : Keys c) (count n : ℕ) (B : Forger c) (γ : (z : Seat c) → z.V) : W.Prog Prop := do
  let ω ← sample (tables c.p lock)
  let ((r, m, sig), st) ← aside Oracle.law (B.serve (host (keysOf named fun x y r => γ (.inr (r, x, y))) (fun z => γ (.inl z)) ω)
    ⟨.empty, ⟨fun _ => none, fun _ _ => none⟩, 0, 0, [], [], False, False⟩)
  let pk := keyOf GyreHelped.expand ω st.record r
  pure (¬ st.void ∧ (st.failed ∨ (∃ pub, IsPublic pub (c.setting r (pk.1.1, pk.2)) ∧ ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true) ∧ r ∈ st.record.born ∧ ¬ st.Signed r m ∧
    st.record.born.length ≤ count ∧ ∀ r' ∈ st.record.born, #(st.lanes r') ≤ n))
/-- The chance of a win, over a draw whose values are independent and uniform, as an upper integral. -/
def chance (run : ((z : Seat c) → z.V) → W.Prog Prop) : ℝ :=
  (⨅ (F : ((z : Seat c) → z.V) → ℝ≥0∞) (_ : Measurable F) (_ : ∀ γ, W.env.law (run γ) True ≤ F γ),
    ∫⁻ γ, F γ ∂Measure.infinitePi fun z => (Seat.law z).toMeasure).toReal
end Refine.GyreHelpedBatch.Play.Hashed
