import Refine.Nunatak.Statement.Whole
import Refine.Nunatak.Statement.Link
/-!
# The forged MAC of signing, with real batches

In Statement.Whole the key of a link is read from the record of seed C, and forgery is the chance that a MAC of signing passes
between two honest signers on bytes for which neither made one, in a run with no slip and no forged body. Here it is at most a
PRF term and the win of a written forger in Statement.Link's game of a MAC under many keys. The solver of the PRF term plays
that run and asks for the records of the keys that the adversary lacks. The forger plays it on uniform records of its own. It
opens one key for each batch of two honest signers, when the first of them finishes, and never sees it. Both terms are read
through these programs. Time, tags and lengths are not counted, nor the calls of a solver or of the distinguisher built on the
forger; a call for a pad reads 2^20 bytes.

No Outside's Fw is uniform as a record, since two of its fields are read from one stream, so no assumption bounds that solver's
term. ReducedPrf and SecurePrf do without it: they have one term for KMAC on the streams of the whole run and one for the MAC of
signing as a PRF. That MAC is any function here (KMAC for the crate, by Statement.EngineServed), the crate's streams meet their
premise on Fw under AmpleEngine, which is not proved of KMAC, and the hedge stays ideal. No control shows a win of this forger.
-/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset
open _root_.Nunatak.Engine (Call Sid PairKey hiddenKey RState RandState)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (LinkAsk Output away relayStep keysOf macGame macWins)
open scoped BigOperators

abbrev Record := Nunatak.Engine.Wire.Record gfField etaMac padLen
/-- The calls of a program of Statement.Batch, and their answers. -/
abbrev Asking := (world.Q ⊕ Call gfField etaMac) ⊕ Batch.Ask
abbrev Answering : Asking → Type :=
  Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac)
abbrev Engines := (RState gfField etaMac × RandState gfField etaMac) × Prop
variable (C : Outside) (c : Corruption) (h : Coded)

/-! ## The run on open records -/

section
variable {Q : Type} {R : Q → Type} (lift : (y : world.Q ⊕ Call gfField etaMac) → Prog Q R (Two world.R (Call.Reply gfField etaMac) y))
  (hash : (y : Hash) → Prog Q R y.Reply) (record : Party → Sid → Prog Q R Record)
/-- The honest parties of the byte game, with the records of the keys that the adversary lacks read by record. -/
abbrev opened (K : Keys) (keys : Party → PairKey) :=
  letI := EarlyRule.specified
  Nunatak.Engine.Wire.host (crateCode h)
    (Nunatak.Engine.Wire.hook world c C.Fw lift (fun p s => (·.1) <$> record p s) K.a K.s K.piece keys) hash
    (fun p s i j => if hiddenKey c p then (·.2 i j) <$> record p s else pure ((C.Fw (keys p) s).2 i j)) K.a.2 c K.piece
/-- The key, the adversary's first stage, and then the rest of a run. -/
def begun {β γ : Type} (A : Adversary β) (rest : Keys → (Party → PairKey) → A.σ → Prog Q R γ) : Prog Q R γ := do
  let a ← world.matrix.via fun y => lift (.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (A.first (a, image a.2 s)).via fun y => lift (.inl y)
  rest (keysOf c (fun _ => []) a s named) keys x
end
/-- The calls of a run: those of the first kind, the engine's oracles and the link's. -/
abbrev With (Q : Type) := (Q ⊕ Call gfField etaMac) ⊕ Hash
abbrev WithR {Q : Type} (R : Q → Type) : With Q → Type :=
  Two (Two R (Call.Reply gfField etaMac)) Nunatak.Engine.Wire.Hash.Reply
/-- The oracles are random. -/
def alone {Q α : Type} {R : Q → Type} (p : Prog (With Q) (WithR R) α) : Prog Q R α :=
  aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν p)
def oracle {Q : Type} {R : Q → Type} : (y : world.Q ⊕ Call gfField etaMac) →
    Prog (With Q) (WithR R) (Two world.R (Call.Reply gfField etaMac) y)
  | .inl y => y.elim
  | .inr z => call (R := WithR R) (.inl (.inr z))
/-- **The solver of the PRF term.** It answers whether a MAC was forged in a run with no slip and no forged body. -/
def solver {β : Type} (A : Adversary β) : Prog (world.Q ⊕ Party × Sid) (Two world.R fun _ => Record) Prop :=
  alone (begun c oracle A fun K keys x => do
    let r ← ((A.rest x).serve (relay c C.O.mac (K.a, image K.a.2 K.s)) noBooks).serve
      (opened C c h oracle (fun y => call (Sum.inr y))
        (fun p s => call (R := WithR (Two world.R fun _ => Record)) (.inl (.inl (.inr (p, s))))) K keys)
      ((.init gfField etaMac, .init), False)
    pure (r.1.2.notes.forged = true ∧ ¬ (Nunatak.Engine.Bad r.2.1.1 ∨ r.2.2)))

/-- The byte game with relay, on seeds and pads read by seed and pad. A forged MAC of signing counts as a win too. -/
def played {Q : Type} {R : Q → Type}
    (lift : (y : world.Q ⊕ Call gfField etaMac) → Prog Q R (Two world.R (Call.Reply gfField etaMac) y))
    (hash : (y : Hash) → Prog Q R y.Reply) (seed : Party → Sid → Prog Q R (Nunatak.Engine.Seed gfField etaMac))
    (pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin padLen → Fin 256)) (strong : Bool) (A : Adversary Output) :
    Prog Q R Prop :=
  letI := EarlyRule.specified
  begun c lift A fun K keys x => do
  let r ← ((A.rest x).serve (relay c C.O.mac (K.a, image K.a.2 K.s)) noBooks).serve
    (Nunatak.Engine.Wire.host (crateCode h) (Nunatak.Engine.Wire.hook world c C.Fw lift seed K.a K.s K.piece keys) hash
      (fun p s i j => if hiddenKey c p then pad p s i j else pure ((C.Fw (keys p) s).2 i j)) K.a.2 c K.piece)
    ((.init gfField etaMac, .init), False)
  let m := bytes r.1.1.msg.val; let σ := Code.sigOf (bytes r.1.1.sig.val)
  let ok ← (accepts world.hash 55 (.of K.a (image K.a.2 K.s)) m σ).via fun y => lift (.inl y)
  pure (((ok ∧ if strong then (m, some σ) ∉ r.2.1.2.proto.log else m ∉ r.2.1.2.proto.log.map Prod.fst) ∨
    Nunatak.Engine.Bad r.2.1.1 ∨ r.2.2) ∨ r.1.2.notes.forged = true)
open _root_.Nunatak.Engine.Labels in
/-- That game with one kind of call for a pad and another for a seed, as Labels.splitProg. -/
def splitRun (strong : Bool) (A : Adversary Output) : Prog ((world.Q ⊕ PadAt) ⊕ Party × Sid)
    (Two (Two world.R fun _ => Fin padLen → Fin 256) fun _ => Nunatak.Engine.Seed gfField etaMac) Prop :=
  let R := WithR (Two (Two world.R fun _ : PadAt => Fin padLen → Fin 256) fun _ : Party × Sid => Nunatak.Engine.Seed gfField etaMac)
  alone (played C c h oracle (fun y => call (R := R) (.inr y)) (fun p s => call (R := R) (.inl (.inl (.inr (p, s)))))
    (fun p s i j => call (R := R) (.inl (.inl (.inl (.inr (p, s, i, j)))))) strong A)

/-! ## The forger -/

/-- The links of the notes, with the mark away at each batch of two honest signers. -/
def masked (N : Notes) (sid : Bytes) : Bytes :=
  if ∃ y ∈ N.names.plans[N.names.batch sid]?, ¬ (c.At y.1 1 ∨ c.At y.1 2) then away else N.link sid
/-- A program of signing asks the model's parties through the engine, and the holder for MACs. -/
def asking : (x : Code.Asks) → Prog (Asking ⊕ LinkAsk) (Two Answering LinkAsk.Reply) (Code.Replies x)
  | .inl (.inl y) => y.elim
  | .inl (.inr x) => call (R := Two Answering LinkAsk.Reply) (.inl (.inr (.pass (.sign x) rfl)))
  | .inr y => call (R := Two Answering LinkAsk.Reply) (.inr y)
/-- relay, with the keys of these links at the holder. -/
def linked (mac : Mac) (k : Key) : (m : Move) → Books → Prog (Asking ⊕ LinkAsk) (Two Answering LinkAsk.Reply) (m.Reply × Books)
  | .step m, B => (long m).elim (do
      let (r, N) ← (relayStep mac c k.1.1 m { B.notes with link := masked c B.notes }).via asking
      pure (r, { B with notes := N, stage := fun p => if (N.party p).working.isSome then B.stage p else none })) fun r => pure (r, B)
  | m, B => (relay c mac k m B).via fun y => call (R := Two Answering LinkAsk.Reply) (.inl y)
/-- The name of the batch whose key an ask shows, with its dealer, if both signers are honest. -/
def shows : Asking → Engines → Option (Party × Sid)
  | .inr (.pass (.onlineKey i) _), u => u.1.1.runs[i]?.bind fun r => r.request.bind fun rq => r.sid.bind fun s =>
      if hiddenKey c (rq.plan.roles 0) then some (rq.plan.roles 0, s) else none
  | _, _ => none
/-- The answer to an ask that is not passed on. -/
def mute : (y : LinkAsk) → y.Reply | .fresh _ => () | .tag .. => [] | .test .. => false
/-- The forger answers the asks by parties, opens a key where an ask would show one, and passes the holder's asks on. After a
slip or a forged body it asks the holder nothing more. -/
def keeping {Q : Type} {R : Q → Type} (parties : (x : Asking) → Engines → Prog Q R (Answering x × Engines))
    (link : (y : LinkAsk) → Prog Q R y.Reply) : (x : Asking ⊕ LinkAsk) → Engines → Prog Q R (Two Answering LinkAsk.Reply x × Engines)
  | .inl x, u => if Nunatak.Engine.Bad u.1.1 ∨ u.2 then parties x u else
      (shows c x u).elim (parties x u) fun y => link (.fresh (b64Bytes y.2)) >>= fun _ => parties x u
  | .inr y, u => if Nunatak.Engine.Bad u.1.1 ∨ u.2 then pure (mute y, u) else (·, u) <$> link y
/-- **The forger.** -/
def forger {β : Type} (A : Adversary β) : Prog LinkAsk LinkAsk.Reply Unit :=
  aside (fun _ : Party × Sid => unif Record) (alone (begun c oracle A fun K keys x => do
    let _ ← ((A.rest x).serve (linked c C.O.mac (K.a, image K.a.2 K.s)) noBooks).serve
      (keeping c (opened C c h oracle (fun y => call (Sum.inr y))
          (fun p s => call (R := WithR (Two LinkAsk.Reply fun _ => Record)) (.inl (.inl (.inr (p, s))))) K keys)
        fun y => call (R := WithR (Two LinkAsk.Reply fun _ : Party × Sid => Record)) (.inl (.inl (.inl y))))
      ((.init gfField etaMac, .init), False)))

/-! ## The claims -/

/-- The items that a move carries to a signer, played or not, and one more for a message to E₂, as in Statement.Link. -/
def Move.items : Move → ℕ | .step m => (Code.Move.step m).items | _ => 0
/-- On each path the adversary delivers at most T items of signing. -/
def Delivers {β : Type} : Prog Move Move.Reply β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, T => ∀ b, Delivers (k b) T
  | .ask m k, T => m.items ≤ T ∧ ∀ r, Delivers (k r) (T - m.items)
/-- **On uniform records a forged MAC is a win of the forger**, so forgery costs the solver's term and that win. In the game of
the MAC the forger opens at most d keys and makes at most T tests, if the adversary makes at most d calls of a batch and
delivers at most T items. -/
def Forged : Prop := ∀ (h : Coded) (C : Outside) (c : Corruption) (β : Type) (A : Adversary β),
  world.Pr (aside (fun _ => unif Record) (solver C c h A)) ≤ macWins C.O.mac (forger C c h A) ∧
  forgery C c h A ≤ Common.Channels.prfMany world.env C.Fw (solver C c h A) + macWins C.O.mac (forger C c h A) ∧
  ∀ d T, (∀ x, (A.rest x).Calls Move.batch d ∧ Delivers (A.rest x) T) →
    world.Pr ((fun S => d < S.keys.length ∨ T < S.tests) <$> macGame C.O.mac (forger C c h A)) = 0
/-- cost, with these two terms in place of forgery. -/
def costMac (strong : Bool) (A : Adversary Output) (m d o : ℕ) : ℝ :=
  letI := EarlyRule.specified
  Common.Channels.prfMany world.env C.Fw
      (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A)) +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o +
    Common.Channels.prfMany world.env C.Fw (solver C c h A) + macWins C.O.mac (forger C c h A)
/-- The bounds of Secure in the ordinary and the strong game, with another cost. -/
def Bounds (A : Adversary Output) (m L : ℕ) (cost : Bool → ℝ) : Prop :=
  let B := @toOnline _ EarlyRule.specified world c (toIdeal C c h A)
  let N := 64 * m
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine
    (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (rho : Rho)))))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256)
  chance C c false A ≤ world.euf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (detachTest world false B τ) - world.mlwe maskKey (detachTest world true B τ) +
      world.mlwe maskKey (maskTest world L N B τ)) + rare + cost false ∧
  chance C c true A ≤ world.suf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (strongDetachTest world false B τ) - world.mlwe maskKey (strongDetachTest world true B τ) +
      world.mlwe maskKey (nearTest world N B τ) + world.mlwe maskKey (strongMaskTest world L N B τ)) +
    N * Nunatak.count + N * L / 2 ^ 25600 + rare + cost true
/-- A step: Secure with that cost, whose solver's term no assumption bounds. -/
def SecureMac : Prop := Words64 → ∀ (h : Coded) (C : Outside) (c : Corruption) (A : Adversary Output) (m d o L : ℕ),
  A.Short → A.Makes m d o → 6 ≤ L → Bounds C c h A m L fun strong => costMac C c h strong A m d o
open _root_.Nunatak.Engine.Labels in
/-- The cost under KMAC: its advantage on the streams of the whole run, the rejection loops that pass their bounds, the slips,
the loss of the link, and the MAC's advantage as a PRF with T guesses. -/
def costKmac (e : Nunatak.Engine.B32 ≃ gfField.E) (e' : Nunatak.Engine.B32 ≃ etaMac.F) (strong : Bool)
    (A : Adversary Output) (m d o T : ℕ) : ℝ :=
  Common.Channels.prfMany world.env kmac ((toStreams e e' (splitRun C c h strong A)).via padReads) + 3 * d / 2 ^ 304 +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o +
    Code.prfAdvantage C.O.mac (Code.teller T (forger C c h A)) + T / 2 ^ 256
open _root_.Nunatak.Engine.Labels in
/-- **Reduced to KMAC's streams and the MAC's advantage as a PRF**, if the records are those that the design reads from
KMACXOF256 and the adversary delivers at most T items of signing. -/
def ReducedPrf : Prop := Words64 → ∀ (h : Coded) (C : Outside) e e' (c : Corruption) (strong : Bool) (A : Adversary Output)
  (m d o T : ℕ), C.Fw = wireDesign e e' _ kmac → A.Short → A.Makes m d o → (∀ x, Delivers (A.rest x) T) → chance C c strong A ≤
    world.Pr (@Protocol.game EarlyRule.specified world etaMac strong c (toIdeal C c h A)) + costKmac C c h e e' strong A m d o T
open _root_.Nunatak.Engine.Labels in
/-- **Secure under KMAC**, likewise. -/
def SecurePrf : Prop := Words64 → ∀ (h : Coded) (C : Outside) e e' (c : Corruption) (A : Adversary Output) (m d o T L : ℕ),
  C.Fw = wireDesign e e' _ kmac → A.Short → A.Makes m d o → (∀ x, Delivers (A.rest x) T) → 6 ≤ L →
  Bounds C c h A m L fun strong => costKmac C c h e e' strong A m d o T

end Refine.Nunatak.Whole
