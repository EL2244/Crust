import Refine.Nunatak.Statement.Game
/-!
# The forged MAC as a win in a game of MACs

The term forgery of Statement.Game is the chance that a MAC passes between two honest signers on bytes for which neither made
one. Here it equals the win of a written forger in the usual game of a MAC under many keys: a holder draws a uniform key for
each name that the forger opens, gives tags and tests them, and the forger wins if a test passes on a label and data that were
not tagged under that name. A test computes the tag again, so this is also strong unforgeability, and no key is ever shown. The
forger runs the adversary once, with the programs of Statement.Wire and the model's parties. It opens one key for each batch of
two honest signers and never sees it. Time, tags and lengths are not counted, so the term is read through the written forger,
as the advantages of the model's bounds are. That win is at most the advantage of a written program in telling the MAC under
many keys from a random function, plus T / 2^256 if the forger makes at most T tests.
-/
noncomputable section
namespace Refine.Nunatak.Code
open Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire Finset
open scoped BigOperators

/-! ## The game -/

/-- A new key under a name, a tag, and the test of a tag. -/
inductive LinkAsk
  | fresh (id : Bytes) | tag (id label data : Bytes) | test (id label data tag : Bytes)
abbrev LinkAsk.Reply : LinkAsk → Type
  | .fresh _ => Unit
  | .tag .. => Bytes
  | .test .. => Bool
/-- The keys by name, what was tagged, the count of tests, and whether a test passed on anything else. -/
structure Holder where
  (keys : List (Bytes × (Fin 32 → Fin 256))) (tagged : List (Bytes × Bytes × Bytes)) (tests : ℕ) (won : Bool)
/-- The tag under the key of a name, if it has one. -/
def Holder.mac (S : Holder) (mac : Mac) (id label data : Bytes) : Option Bytes :=
  (S.keys.lookup id).map fun k => .ofFn (mac (.ofFn k) label data)
/-- A name keeps its first key. -/
def holder (mac : Mac) : (x : LinkAsk) → Holder → world.Prog (x.Reply × Holder)
  | .fresh id, S => do
    let k ← sample (unif (Fin 32 → Fin 256))
    pure ((), if (S.keys.lookup id).isSome then S else { S with keys := (id, k) :: S.keys })
  | .tag id label data, S => pure ((S.mac mac id label data).getD [],
      { S with tagged := if (S.keys.lookup id).isSome then (id, label, data) :: S.tagged else S.tagged })
  | .test id label data y, S =>
    let passes := decide (S.mac mac id label data = some y)
    pure (passes, { S with tests := S.tests + 1, won := S.won || passes && decide ((id, label, data) ∉ S.tagged) })
/-- The holder at the end of a forger's run. -/
def macGame (mac : Mac) (F : Prog LinkAsk LinkAsk.Reply Unit) : world.Prog Holder :=
  Prod.snd <$> F.serve (holder mac) ⟨[], [], 0, false⟩
/-- **The advantage of a forger** against the MAC under many keys. -/
def macWins (mac : Mac) (F : Prog LinkAsk LinkAsk.Reply Unit) : ℝ := world.Pr ((·.won = true) <$> macGame mac F)

/-! ## The MAC against a random function -/

/-- A new key under a name, and the value under the key of a name, if it has one. -/
inductive PrfAsk
  | fresh (id : Bytes) | value (x : Bytes × Bytes × Bytes)
abbrev PrfAsk.Reply : PrfAsk → Type
  | .fresh _ => Unit
  | .value _ => Option Bytes
/-- The values are MACs under uniform keys. A name keeps its first key. -/
def keyed (mac : Mac) : (x : PrfAsk) → List (Bytes × (Fin 32 → Fin 256)) →
    world.Prog (x.Reply × List (Bytes × (Fin 32 → Fin 256)))
  | .fresh id, keys => do
    let k ← sample (unif (Fin 32 → Fin 256))
    pure ((), if (keys.lookup id).isSome then keys else (id, k) :: keys)
  | .value x, keys => pure ((keys.lookup x.1).map fun k => .ofFn (mac (.ofFn k) x.2.1 x.2.2), keys)
/-- The names that have a key, and the values drawn so far. -/
structure Drawn where (ids : List Bytes) (values : List ((Bytes × Bytes × Bytes) × (Fin 32 → Fin 256)))
/-- The values are uniform and independent, one for each name, label and data. -/
def random : (x : PrfAsk) → Drawn → world.Prog (x.Reply × Drawn)
  | .fresh id, D => pure ((), { D with ids := id :: D.ids })
  | .value x, D => if x.1 ∉ D.ids then pure (none, D) else match D.values.lookup x with
    | some y => pure (some (.ofFn y), D)
    | none => do
      let y ← sample (unif (Fin 32 → Fin 256))
      pure (some (.ofFn y), { D with values := (x, y) :: D.values })
/-- **The advantage of a program in telling the MAC under many keys from a random function.** It is signed, and has the form
of Channels.prfMany with keys opened by name; no claim ties the two. -/
def prfAdvantage (mac : Mac) (P : Prog PrfAsk PrfAsk.Reply Bool) : ℝ :=
  world.Pr ((·.1 = true) <$> P.serve (keyed mac) []) - world.Pr ((·.1 = true) <$> P.serve random ⟨[], []⟩)
/-- What was tagged, and the tags that were tried on anything else. -/
structure Tries where (tagged : List (Bytes × Bytes × Bytes)) (tried : List ((Bytes × Bytes × Bytes) × Bytes))
/-- The holder's answers from values. A test on what was not tagged fails, and the first T of these are noted. -/
def noting (T : ℕ) : (x : LinkAsk) → Tries → Prog PrfAsk PrfAsk.Reply (x.Reply × Tries)
  | .fresh id, G => (·, G) <$> call (R := PrfAsk.Reply) (.fresh id)
  | .tag id label data, G => do
    let y : Option Bytes ← call (R := PrfAsk.Reply) (.value (id, label, data))
    pure (y.getD [], { G with tagged := if y.isSome then (id, label, data) :: G.tagged else G.tagged })
  | .test id label data y, G => if (id, label, data) ∈ G.tagged then do
      let z : Option Bytes ← call (R := PrfAsk.Reply) (.value (id, label, data))
      pure (decide (z = some y), G)
    else pure (false, if G.tried.length < T then { G with tried := ((id, label, data), y) :: G.tried } else G)
/-- One of the tags that were tried is the value. -/
def hits : List ((Bytes × Bytes × Bytes) × Bytes) → Prog PrfAsk PrfAsk.Reply Bool
  | [] => pure false
  | g :: l => do
    let z : Option Bytes ← call (R := PrfAsk.Reply) (.value g.1)
    if z = some g.2 then pure true else hits l
/-- **The distinguisher.** It runs the forger once, and says whether one of its first T tries hits. -/
def teller (T : ℕ) (F : Prog LinkAsk LinkAsk.Reply Unit) : Prog PrfAsk PrfAsk.Reply Bool := do
  hits (← F.serve (noting T) ⟨[], []⟩).2.tried

/-! ## The forger -/

/-- A program that asks the model's parties and the holder. -/
abbrev Asks := (world.Q ⊕ Protocol.Ask etaMac) ⊕ LinkAsk
abbrev Replies : Asks → Type := Two (Two world.R Protocol.Ask.Reply) LinkAsk.Reply
/-- The notes hold this mark in place of a key that the holder keeps. A key has 32 bytes, and a name with no batch has
the empty key. -/
def away : Bytes := [0]
/-- The calls ask the holder for the MACs of such a link. -/
instance : Base Asks Replies where
  ask x := call (R := Replies) (.inl (.inr x))
  tag mac key sid purpose data := if key = away then call (R := Replies) (.inr (.tag sid (ascii ("nunatak/sign-" ++ purpose)) data))
    else pure (Link.tag ⟨mac, key⟩ purpose data)
  test mac key sid purpose data y :=
    if key = away then call (R := Replies) (.inr (.test sid (ascii ("nunatak/sign-" ++ purpose)) data y))
    else pure (decide (y = Link.tag ⟨mac, key⟩ purpose data))
def up {α : Type} (x : Below α) : Prog Asks Replies α := x.via fun y => call (R := Replies) (.inl y)
variable (mac : Mac) (c : Corruption)
/-- relay, with the key of a link of two honest signers at the holder. -/
def linked (rho : Rho) : (m : Move) → Notes → Prog Asks Replies (m.Reply × Notes)
  | .batch roles sid plan v, N => if Runnable N.names roles sid plan then do
      let key ← if c.At roles 1 ∨ c.At roles 2 then (fun _ => .ofFn v.link) <$> sample (unif (Fin 32 → Fin 256))
        else (fun _ => away) <$> call (R := Replies) (.inr (.fresh sid))
      let (shown, names) ← up (prepare N.names roles sid plan v)
      pure (some shown, { N with names, link := update N.link sid key })
    else pure (none, N)
  | .step m, N => relayStep mac c rho m N
  | m, N => up (relay mac c rho m N)
def closed {α : Type} (x : world.Prog α) : Prog LinkAsk LinkAsk.Reply α := x.via fun e => e.elim
/-- The forger answers the model's asks by h, and passes the others on. -/
def passing {σ : Type} (h : (x : world.Q ⊕ Protocol.Ask etaMac) → σ → world.Prog (Two world.R Protocol.Ask.Reply x × σ)) :
    (x : Asks) → σ → Prog LinkAsk LinkAsk.Reply (Replies x × σ)
  | .inl x, s => closed (h x s)
  | .inr y, s => (·, s) <$> call y
/-- **The forger.** It plays the run of modelRun, with its own key, pieces and model. -/
def forger {β : Type} (A : Adversary β) : Prog LinkAsk LinkAsk.Reply Unit := do
  let a ← closed world.matrix; let s ← sample Stock.key
  let (named, x) ← closed (A.first (a, image a.2 s))
  let _ ← ((A.rest x).serve (linked mac c a.1) noNotes).serve
    (passing (@Protocol.parties _ EarlyRule.specified world c a s (keysOf c (fun _ => []) a s named).piece)) ⟨[], [], [], []⟩

/-! ## The claims -/

/-- The items that a move carries to a signer, played or not. E₂ may test the first start twice, so a message to E₂ counts one more. -/
def Move.items : Move → ℕ
  | .step (.signing _ x) => (readItems false (bytes x.val)).elim 0 (·.length)
  | .step (.cosign _ _ x) => (readItems true (bytes x.val)).elim 0 (·.length + 1)
  | _ => 0
/-- On each path the adversary delivers at most T items. -/
def Delivers {β : Type} : Prog Move Move.Reply β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, T => ∀ b, Delivers (k b) T
  | .ask m k, T => m.items ≤ T ∧ ∀ r, Delivers (k r) (T - m.items)
/-- **A forged MAC is a win of the forger, and the reverse.** The forger opens at most B keys and makes at most T tests if the adversary runs at most
B batches and delivers at most T items. -/
def Forged : Prop := ∀ (mac : Mac) (c : Corruption) (β : Type) (A : Adversary β),
  forgery mac c A = macWins mac (forger mac c A) ∧
  ∀ B T, (∀ x, (A.rest x).Calls Move.isBatch B ∧ Delivers (A.rest x) T) →
    world.Pr ((fun S => B < S.keys.length ∨ T < S.tests) <$> macGame mac (forger mac c A)) = 0
/-- **A forger wins by telling the MAC from a random function, or by a guess.** The last term is the chance of more than T tests. -/
def Guessed : Prop := ∀ (mac : Mac) (F : Prog LinkAsk LinkAsk.Reply Unit) (T : ℕ),
  macWins mac F ≤ prfAdvantage mac (teller T F) + T / 2 ^ 256 + world.Pr ((T < ·.tests) <$> macGame mac F)
/-- The bounds of Secure in the ordinary and the strong game, with another last term. -/
def Bounded (C : Outside) (pair : Party → Bytes) (N L : ℕ) (A : Adversary Output) (last : ℝ) : Prop :=
  let B := @toOnline _ EarlyRule.specified world c (toModel mac c A)
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine
    (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (rho : Rho)))))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256) + last
  world.Pr (game C mac c pair false A) ≤ world.euf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (detachTest world false B τ) - world.mlwe maskKey (detachTest world true B τ) +
      world.mlwe maskKey (maskTest world L N B τ)) + rare ∧
  world.Pr (game C mac c pair true A) ≤ world.suf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (strongDetachTest world false B τ) - world.mlwe maskKey (strongDetachTest world true B τ) +
      world.mlwe maskKey (nearTest world N B τ) + world.mlwe maskKey (strongMaskTest world L N B τ)) +
    N * Nunatak.count + N * L / 2 ^ 25600 + rare
/-- **The code is unforgeable**, as in Secure, with the forger's advantage against the MAC as the last term. Forged counts the
forger's keys and tests; N does not bound the tests. -/
def SecureMac : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (c : Corruption) (pair : Party → Bytes) (N L : ℕ)
  (A : Adversary Output), PairKeys pair → (toModel mac c A).Requests N → 6 ≤ L →
  Bounded mac c C pair N L A (macWins mac (forger mac c A))
/-- **The same, down to the MAC's advantage as a PRF.** If the adversary runs at most B batches and delivers at most T items,
as Move.items counts them, the last term is the advantage of the distinguisher and T / 2^256. B only lets Forged apply. No claim
counts the distinguisher's calls; as written, it opens the forger's keys and asks at most one value a tag or a test. -/
def SecurePrf : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (c : Corruption) (pair : Party → Bytes) (N L B T : ℕ)
  (A : Adversary Output), PairKeys pair → (toModel mac c A).Requests N → 6 ≤ L →
  (∀ x, (A.rest x).Calls Move.isBatch B ∧ Delivers (A.rest x) T) →
  Bounded mac c C pair N L A (prfAdvantage mac (teller T (forger mac c A)) + T / 2 ^ 256)

end Refine.Nunatak.Code
