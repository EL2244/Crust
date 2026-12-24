import Aggregate.Outer.Proof.Oracle.Luck
import Aggregate.Outer.Statement.Chains
/-! # Extraction on lists of unregistered keys: definitions and statements

This module states a bound on the chance that a run is accepted although its claim is false or the extractor fails,
for programs that query the inner hash. It covers the form for unregistered keys, where an inner proof names a list by
its digest md, the list is hashed as pairs (kd, mu), and each kd is the digest of a key's words (section 3 of specs/unregistered-keys.md). It extends the
imported game on databases, chains and trees by one level of pointers, from a list to
its keys. A database records values at inputs of the hash, and a clash is two inputs of one label with one digest. The
module defines the constants of the bound, the game, the rules that the game must meet and four statements. -/
open Compressed

open Classical Aggregate.Iop Aggregate.Iop.Oracle

namespace Aggregate.Circuit.Unregistered.KDefine

variable {T : Sorts}

/-- The numbers `N` meet `N.Ok`, and 3 W + 3 is at most `N.n0`, where `W` bounds the length of a list. The second
condition says that 4 W + 4, the count for a fold of four lists with their keys, is at most `N.n0` + W + 1. -/
def Ok (N : Nums) (W : ℕ) : Prop := N.Ok ∧ 3 * W + 3 ≤ N.n0

/-- The number (β n0 + W + 3) r2, with β, n0 and r2 read from `N`. Under `RulesK`, `N.r2` bounds the chance that a uniform
value has a given digest. -/
noncomputable def lamK (N : Nums) (W : ℕ) : ℝ := (N.β * N.n0 + W + 3) * N.r2

/-- The number sqrt(2 min(d, q) q ((sqrt κ + sqrt(R (q + n) cc))^2 + lam (q / 2 + n))) + q (sqrt lam + π r0), with lam =
`lamK N W` and r0 = `r0 N`. Here `q`, `d` and `n` are the caps on a program's calls, `κ` is a free argument, and R and
cc come from `N`. -/
noncomputable def ampK (N : Nums) (W q d n : ℕ) (κ : ℝ) : ℝ :=
  √(2 * min d q * q * ((√κ + √(N.R * (q + n) * N.cc)) ^ 2 + lamK N W * (q / 2 + n))) +
    q * (√(lamK N W) + Real.pi * r0 N)

/-- The number (β + 1) (2 (n0 + R + W + 1) + 4) n (q + n / 2) r2, where `n` caps the classical calls. The sum n0 + R + W +
1 is the bound that `KeyStmt` puts on the inputs that a bad chain reads. -/
noncomputable def zSqK (N : Nums) (W q n : ℕ) : ℝ :=
  (N.β + 1) * (2 * (N.n0 + N.R + W + 1) + 4) * n * (q + n / 2) * N.r2

/-- The number whose square is the bound of `BoundStmt`, for free parameters `a` and `e` and a charged error `xSq`. With c
= 1 + a + e, it is (c + e) A(`N.κ`) + a A(0) + c r0 sqrt(n q) + sqrt(c (1 + e) xSq / a + c^2 Z / e). Here A(κ) is
`ampK N W q d n κ`, r0 is `r0 N` and Z is `zSqK N W q n`. -/
noncomputable def yK (N : Nums) (W q d n : ℕ) (xSq a e : ℝ) : ℝ :=
  (1 + a + e + e) * ampK N W q d n N.κ + a * ampK N W q d n 0 + (1 + a + e) * r0 N * √(n * q) +
    √((1 + a + e) * (1 + e) * xSq / a + (1 + a + e) ^ 2 * zSqK N W q n / e)

/-- An entry of a list. Its first part is a key's words, and its second part is the pair (kd, mu) that the hashed list
holds for it. -/
abbrev Entry (T : Sorts) := T.Ws × T.Txt

/-- What the predicates `before`, `after` and `ext` of a game read. `chain` is a prefix of a transcript, and `vals` holds
the values recorded along it, where there are any. `words` gives for each position the words that the database
resolves there, and `lists` gives for each list field of the start the lists that it resolves. -/
structure ViewK (T : Sorts) where
  chain : Chain T
  vals : List (Option T.Val)
  words : Pos → Set T.Ws
  lists : ℕ → Set (List (Entry T))

/-- What the challenger names and hashes in one run. `chain` is the transcript, and `named` holds the lists of entries
that the run names. `com` gives the words of the commitment by position, and `opened` gives the words opened at a
position, if any. -/
structure RunK (T : Sorts) where
  chain : Chain T
  named : List (List (Entry T))
  com : Pos → T.Ws
  opened : Pos → Option T.Ws

/-- The same run with the keys' words dropped, so that each named list keeps only its pairs (kd, mu). -/
def RunK.pairs (r : RunK T) : Run T := ⟨r.chain, r.named.map (·.map Prod.snd), r.com, r.opened⟩

/-- The fixed maps of the game. `frame` holds the maps on inputs of the hash, with a pair (kd, mu) in the place of a
message and `msgLab` as the label of a list's digest; `keyLab` is the label under which a key's words are hashed,
`isKey` tells which words are a key, and `kd` reads the key's digest from a pair. `before` and `after` say that a view
is doomed before and after the value of its last call, `ext` says that the extractor succeeds on a view, `accepts` is
the verifier's verdict on a run, and `holds` is the claim that acceptance should imply for a start, a commitment and
lists; these five read whole entries and replace the fields of `frame` with the same names. -/
structure GameK (T : Sorts) where
  frame : Game T
  keyLab : T.Lab
  isKey : T.Ws → Prop
  kd : T.Txt → T.Dig
  before : ViewK T → Prop
  after : ViewK T → T.Val → Prop
  ext : ViewK T → Prop
  accepts : RunK T → List (Option T.Val) → T.Val → Prop
  holds : Start T → (Pos → T.Ws) → List (List (Entry T)) → Prop

namespace GameK

variable (K : GameK T) (D : DB (Cell T) T.Val)

/-- The keys at which the digest `dg` resolves in `D`. These are the words `ws` that pass `isKey` and whose input, under
the salt of `st` and the label `keyLab`, has a recorded value with digest `dg`. -/
def keys (st : Start T) (dg : T.Dig) : Set T.Ws :=
  {ws | K.isKey ws ∧ ∃ u, D (.hash st.salt K.keyLab ws) = some u ∧ K.frame.dig u = dg}

/-- The lists of entries that list field `i` of `st` defines in `D`. The pairs of such a list form an element of
`K.frame.msgLists D st i`, and the kd of each entry resolves at that entry's key. -/
def lists (st : Start T) (i : ℕ) : Set (List (Entry T)) :=
  {L | L.map Prod.snd ∈ K.frame.msgLists D st i ∧ ∀ x ∈ L, x.1 ∈ K.keys D st (K.kd x.2)}

/-- The view of the chain `ch` in `D`. It holds the chain, the values recorded along it, the words that `K.frame.words`
resolves, and the lists that the fields of its start define. -/
def view (ch : Chain T) : ViewK T := ⟨ch, ch.vals D, K.frame.words D ch, K.lists D ch.start⟩

/-- The inputs of the hash that resolve a kd below the start `st`. Each hashes, under the salt of `st` and the label
`keyLab`, a key at which the kd of some pair resolves, where the pair lies in a list of `K.frame.msgLists D st i` for
some `i`. -/
def keyCells (st : Start T) : Set (Cell T) :=
  {c | ∃ i, ∃ ρ ∈ K.frame.msgLists D st i, ∃ t ∈ ρ, ∃ ws ∈ K.keys D st (K.kd t), c = .hash st.salt K.keyLab ws}

/-- The inputs that the chain `ch` reads in `D`. They are those of `K.frame.rd` together with the inputs of keys below the
chain's start. -/
def rd (ch : Chain T) : Set (Cell T) := K.frame.rd D ch ∪ K.keyCells D ch.start

/-- The chain `ch` is ready in `D` if `K.frame.Ready` holds and each list field of its start defines at least one list of
entries. So each field resolves at a list of pairs all of whose key digests resolve too. -/
def Ready (ch : Chain T) : Prop :=
  K.frame.Ready D ch ∧ ∀ i < (K.frame.msgPtrs ch.start).length, (K.lists D ch.start i).Nonempty

/-- A chain is bad in `D` if it is ready, its view is doomed before its last call, and the extractor fails on the view of
its start alone. In addition `D` records a value `u` at the chain's last input, and the view is not doomed after `u`. -/
def bad (ch : Chain T) : Prop :=
  K.Ready D ch ∧ K.before (K.view D ch) ∧ ¬ K.ext (K.view D (.first ch.start)) ∧
    ∃ u, D ch.last = some u ∧ ¬ K.after (K.view D ch) u

/-- The system of `K.frame` with `rd`, `bad` and `kind` replaced, and all other fields kept. A `.hash` input has the kind
`.msgList` if its label is `msgLab` or `keyLab`, and the kind `.tree` otherwise. Every other input has the kind
`.round`. -/
noncomputable def system : System (Cell T) T.Val :=
  { K.frame.system with
    kind := fun c => match c with
      | .hash _ lab _ => if lab = K.frame.msgLab ∨ lab = K.keyLab then .msgList else .tree
      | _ => .round
    rd := K.rd
    bad := K.bad }

/-- The lists `named` fill all list fields of the start `st`. There are as many lists as fields, and list `i` is one that
field `i` defines in `D`. -/
def Named (st : Start T) (named : List (List (Entry T))) : Prop :=
  named.length = (K.frame.msgPtrs st).length ∧ ∀ i L, named[i]? = some L → L ∈ K.lists D st i

/-- The run `r` is accepted in `D`. The run cut down to its pairs is tied to `D` in the sense of `K.frame.Tied`, and its
named lists fill the fields of its start, so `D` records the call for each key's digest. `D` also records a value at
the chain's last input, and `accepts` holds on it and on the values along the chain. -/
def Accepted (r : RunK T) : Prop :=
  K.frame.Tied D r.pairs ∧ K.Named D r.chain.start r.named ∧
    ∃ u, D r.chain.last = some u ∧ K.accepts r (r.chain.vals D) u

/-- `D` has a clash, or some run is accepted in `D` although `holds` fails for its start, its commitment and its named
lists. -/
def Miss : Prop := K.system.ST D ∨ ∃ r, K.Accepted D r ∧ ¬ K.holds r.chain.start r.com r.named

/-- `D` has a clash, or some run is accepted in `D` although the extractor fails on the view of its start alone. -/
def ExtFails : Prop := K.system.ST D ∨ ∃ r, K.Accepted D r ∧ ¬ K.ext (K.view D (.first r.chain.start))

end GameK

/-- The hypotheses on the game, of which the first group concerns hashing and counts: `digs` and `cvs` bound the chance of
a given digest by `N.r2` and of a given chaining value by `N.cc`; `code` says that two fit lists of pairs with one
code are equal; `apart` says that trees, lists and keys have distinct labels; `fields` bounds the lengths of `caps`
and `kids` by `N.β`; `rounds` says that a running chain has a round number below `N.R` and running prefixes; `places`
says that a running chain has at most `N.n0` positions with a shape, `room` at most `W`, at most one list field for an
inner proof, and at most four list fields and no position with a shape otherwise; `comFirst` puts the commitment's
positions in round 0. The second group holds in databases with no clash: `doomFirst` says that a ready start on which
the extractor fails is doomed; `doomKeeps` says that doom after the recorded last value of a chain passes to each
extension by one round that is itself ready; `doomRefuses` says that a run on a ready chain, with resolved lists and
openings, that is doomed after `u` is not accepted on `u`; `doomLine` bounds by `line` the chance that the doom of a
ready chain ends while the extractor fails on its start; `extGives` says that success of the extractor on a ready
start gives `holds` for the resolved commitment and lists. The field `lines` says that `line` is never negative and is
at most `N.κ` on running chains. -/
structure RulesK [Fintype T.Val] (K : GameK T) (N : Nums) (W : ℕ) : Prop where
  digs : ∀ d, chance {u | K.frame.dig u = d} ≤ N.r2
  cvs : ∀ k, chance {u | K.frame.cv u = k} ≤ N.cc
  code : ∀ st st' ρ ρ', K.frame.Fit st ρ → K.frame.Fit st' ρ' → K.frame.code ρ = K.frame.code ρ' → ρ = ρ'
  apart : K.keyLab ≠ K.frame.msgLab ∧
    ∀ st p lab l, K.frame.shape st p = some (lab, l) → lab ≠ K.frame.msgLab ∧ lab ≠ K.keyLab
  fields : (∀ ch, (K.frame.caps ch).length ≤ N.β) ∧ ∀ ws, (K.frame.kids ws).length ≤ N.β
  rounds : ∀ ch, K.frame.runs ch → ch.round + 1 ≤ N.R ∧ ∀ pre ∈ ch.prefixes, K.frame.runs pre
  places : ∀ ch, K.frame.runs ch → Set.encard {p | K.frame.shape ch.start p ≠ none} ≤ N.n0 ∧
    K.frame.room ch.start ≤ W ∧ (K.frame.inner ch.start → (K.frame.msgPtrs ch.start).length ≤ 1) ∧
    (¬ K.frame.inner ch.start → (K.frame.msgPtrs ch.start).length ≤ 4 ∧ ∀ p, K.frame.shape ch.start p = none)
  comFirst : ∀ st p, K.frame.isCom st p → p.round = 0
  doomFirst : ∀ D st, ¬ K.system.ST D → K.Ready D (.first st) → ¬ K.ext (K.view D (.first st)) →
    K.before (K.view D (.first st))
  doomKeeps : ∀ D ch k m u, ¬ K.system.ST D → K.Ready D (.next ch k m) → D ch.last = some u →
    K.after (K.view D ch) u → K.before (K.view D (.next ch k m))
  doomRefuses : ∀ D (r : RunK T) u, ¬ K.system.ST D → K.Ready D r.chain → K.Named D r.chain.start r.named →
    (∀ p ws, r.opened p = some ws → ws ∈ K.frame.words D r.chain p) → K.after (K.view D r.chain) u →
    ¬ K.accepts r (r.chain.vals D) u
  doomLine : ∀ D ch, ¬ K.system.ST D → K.Ready D ch → K.before (K.view D ch) →
    ¬ K.ext (K.view D (.first ch.start)) → chance {u | ¬ K.after (K.view D ch) u} ≤ K.frame.line ch
  lines : ∀ ch, 0 ≤ K.frame.line ch ∧ (K.frame.runs ch → K.frame.line ch ≤ N.κ)
  extGives : ∀ D st com named, ¬ K.system.ST D → K.Ready D (.first st) → K.frame.ComIs D st com →
    K.Named D st named → K.ext (K.view D (.first st)) → K.holds st com named

/-- The map `luck`, the error charged to a call, is never negative and covers the round error of each call at risk. Let
`D` lie within a database `D'` that has no clash and no value at the last input of `ch`, let `ch` be ready in `D'`,
and let the extractor fail on the view of its start in `D'`. Then `luck D ch.last` is at least `K.frame.line ch`. -/
def Charges (K : GameK T) (luck : DB (Cell T) T.Val → Cell T → ℚ) : Prop :=
  (∀ D j, 0 ≤ luck D j) ∧ ∀ (D D' : DB (Cell T) T.Val) (ch : Chain T), D.Within D' → ¬ K.system.ST D' →
    D' ch.last = none → K.Ready D' ch → ¬ K.ext (K.view D' (.first ch.start)) → K.frame.line ch ≤ luck D ch.last

/-- The counts at inputs with the label `keyLab`, under `RulesK` and `Ok`. If `D` records at most `s` inputs and no value
at such an input, then a uniform value there meets `K.system.Edge` for some chain with chance at most s r2. If `D` has
no clash and `ch` is bad, then `keyCells` has at most W elements for an inner proof and at most 4 W otherwise, and
`rd` has at most n0 + R + W + 1. In that case, a new value at an unrecorded input with the label `keyLab` that makes
no clash leaves this input outside `rd` of `ch` in the new database. -/
def KeyStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (K : GameK T) (N : Nums) (W : ℕ) (D : DB (Cell T) T.Val), RulesK K N W → Ok N W →
    (∀ salt ws (s : ℕ), D (.hash salt K.keyLab ws) = none → D.AtMost s →
      chance {u | ∃ ch, K.system.Edge D (.hash salt K.keyLab ws) u ch} ≤ s * N.r2) ∧
    ∀ ch, ¬ K.system.ST D → K.bad D ch →
      (K.keyCells D ch.start).encard ≤ (if K.frame.inner ch.start then W else 4 * W : ℕ) ∧
      (K.rd D ch).encard ≤ (N.n0 + N.R + W + 1 : ℕ) ∧
      ∀ salt ws u, D (.hash salt K.keyLab ws) = none → ¬ K.system.ST (D.put (.hash salt K.keyLab ws) u) →
        .hash salt K.keyLab ws ∉ K.rd (D.put (.hash salt K.keyLab ws) u) ch

/-- Two claims on a run that is accepted in `D`, under `RulesK`. If `D` has no clash, then each list field of the run's
start defines exactly one list, the named one. If the event `K.system.PP` fails in `D`, then the extractor succeeds on
the view of the run's start. -/
def AcceptStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (K : GameK T) (N : Nums) (W : ℕ) (D : DB (Cell T) T.Val) (r : RunK T),
    RulesK K N W → K.Accepted D r →
    (¬ K.system.ST D → ∀ i L, r.named[i]? = some L → K.lists D r.chain.start i = {L}) ∧
    (¬ K.system.PP D → K.ext (K.view D (.first r.chain.start)))

/-- Under `RulesK` and `Ok`, some map `luck` of charged errors meets `Charges` and the following limits in every database
`D`. It charges zero at each `.hash` input and at most `N.κ` at any input. At the last input of a chain that `D`
links, it charges at most the round error `line` of that chain. It charges zero there if `K.frame.Recorded` holds for
the chain's start, each list field defines a list, and the extractor succeeds on the start. -/
def LuckStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (K : GameK T) (N : Nums) (W : ℕ), RulesK K N W → Ok N W →
    ∃ luck, Charges K luck ∧ ∀ D : DB (Cell T) T.Val,
      (∀ s l w, luck D (.hash s l w) = 0) ∧ (∀ j, luck D j ≤ N.κ) ∧
      ∀ ch, K.frame.Linked D ch → luck D ch.last ≤ K.frame.line ch ∧
        (K.frame.Recorded D ch.start → (∀ i < (K.frame.msgPtrs ch.start).length, (K.lists D ch.start i).Nonempty) →
          K.ext (K.view D (.first ch.start)) → luck D ch.last = 0)

/-- The main bound, under `RulesK`, `Ok` and `Charges`, for a program `P` within the caps `q`, `d` and `n` and a start
state `ψ` of mass 1. For all positive `a` and `e`, the chance `P.prob` of `Miss` is at most y^2, where y is `yK` at
the charged error `P.lucky ψ luck`. The chance of `ExtFails` on the measured database has the same bound. If q = 0,
the chance of `Miss` is at most `P.lucky ψ luck` + (β + 1) n^2 r2 / 2. The cap `n` counts all classical calls of `P`,
so also those that hash the named keys and lists. -/
def BoundStmt : Prop :=
  ∀ (T : Sorts) (Mem : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype Mem] [AddCommGroup T.Val] (slots : ℕ)
    (K : GameK T) (N : Nums) (W : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem slots)
    (ψ : Reg (Cell T) T.Val Mem slots → ℂ) (q d n : ℕ),
    RulesK K N W → Ok N W → Charges K luck → P.Caps q d n → mass ψ = 1 →
    (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ K.Miss ≤ yK N W q d n (P.lucky ψ luck) a e ^ 2 ∧
      Chains.measured P ψ (fun _ D => K.ExtFails D) ≤ yK N W q d n (P.lucky ψ luck) a e ^ 2) ∧
    (q = 0 → P.prob ψ K.Miss ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2)

/-- The conjunction of `KeyStmt`, `AcceptStmt`, `LuckStmt` and `BoundStmt`. -/
def DefineKStmt : Prop := KeyStmt ∧ AcceptStmt ∧ LuckStmt ∧ BoundStmt

end Aggregate.Circuit.Unregistered.KDefine
