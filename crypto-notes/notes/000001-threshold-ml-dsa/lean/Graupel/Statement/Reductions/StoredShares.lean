import Common.Hops.Game
import Common.Laws
import Graupel.Statement.Rings
/-! # Graupel's reductions: shares in records, and resharing between committees

The file models honest parties that keep Shamir shares of a secret in named records and pass them from committee to
committee. A dealer sends points of a fresh polynomial, a new party adds them, shows a list of weighted values under
blinds, and writes its share. The caller plays the coordinator and all corrupt parties. The layer `toHeldWith` runs
this code on the secret 0. In Graupel, `K` is the ring of integers modulo Q, `M` holds shares of the opening key and
`N` holds the 40 blinds. A stream between two honest parties is the value of a random function at the stream's name
(`Cell`), and the caller cannot call this function.

The claims on signing alone read the first sharing (`shared`), the records and the Lagrange weights, and they never
call a step of resharing. The claims of unforgeability across resharing call all steps but `opens` and `peek`. -/
noncomputable section
namespace Graupel.Proof.Offsets
universe u
open Classical Finset Function Common Polynomial
open Common (Game Layer Nothing)
variable {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [Fintype M] [AddCommGroup N] [Module K N] [Fintype N]
  {n : ℕ} {m : Type → Type u} [Monad m]

/-- The committees. Party `i` has the point `pt i`. Committee `r` has the parties below `size r`, the threshold `t r` and
the corrupt parties `corrupt r`. A dealer draws its blinds from `flood`. -/
structure Setting (K N : Type) (n : ℕ) where
  (pt : Fin n → K) (size t : ℕ → ℕ) (corrupt : ℕ → Finset (Fin n)) (flood : PMF N)
/-- Points and their differences are units, each threshold is at most the committee's size, and each committee has fewer
corrupt parties than its threshold. Used in the proof alone. -/
structure Setting.Fits (G : Setting K N n) : Prop where
  unit : ∀ i, IsUnit (G.pt i)
  apart : ∀ i j, i ≠ j → IsUnit (G.pt i - G.pt j)
  room : ∀ r, G.t r ≤ G.size r
  few : ∀ r, #(G.corrupt r) < G.t r
/-- The Lagrange weight at `a` of node `j` among the nodes `S`, which lie at the points `x`. -/
def weight {ι : Type} [DecidableEq ι] (x : ι → K) (S : Finset ι) (a : K) (j : ι) : K :=
  ∏ k ∈ S.erase j, (a - x k) * Ring.inverse (x j - x k)
/-- A request to reshare: the old committee `source`, the new committee `target`, the name of the record that dealers
read, and the set of dealers. -/
structure Task (n : ℕ) where (source target name : ℕ) (set : Finset (Fin n))
/-- The name of a run: the task, with the numbers of the processes that the coordinator lists for old and for new parties. -/
structure Rid (n : ℕ) where (task : Task n) (old new : Fin n → ℕ)
/-- The name of a stream between the dealer `j` and the new party `i`: the number of their key, whether the stream is a
point of the dealt polynomial or a pad, and the run. -/
structure Cell (n : ℕ) where (key : ℕ) (point : Prop) (rid : Rid n) (j i : Fin n)
/-- An affine map of a share, with the constant part `const` and the linear part `lin`. -/
structure Weights (K M N : Type) [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] where
  (const : N) (lin : M →ₗ[K] N)
/-- The value of the map at `x`. -/
def Weights.at (w : Weights K M N) (x : M) : N := w.const + w.lin x
/-- A switch that removes one rule: the test of the set of dealers (`size`), the run in the name of a stream (`rid`), a
dealer's test that the run lists its own process (`own`), or the rule that a run takes one set of weights (`echo`).
The reductions and the proof use `nothing`, which removes none. -/
inductive Cut | nothing | size | rid | own | echo

namespace Setting
variable (G : Setting K N n)
/-- Party `i` belongs to committee `r` and is not corrupt. -/
def Honest (r : ℕ) (i : Fin n) : Prop := i.val < G.size r ∧ i ∉ G.corrupt r
/-- The set `S` holds `t r` or more parties, all of committee `r`. -/
def Takes (r : ℕ) (S : Finset (Fin n)) : Prop := (∀ j ∈ S, j.val < G.size r) ∧ G.t r ≤ #S
/-- The `t r - 1` lowest parties, whose points of a dealt polynomial are streams. -/
def low (r : ℕ) : Finset (Fin n) := {i | i.val + 1 < G.t r}
/-- The Lagrange weight at 0 of party `j` in the set `S`. -/
def lam (S : Finset (Fin n)) (j : Fin n) : K := weight G.pt S 0 j
/-- The value at party `i` of the polynomial of degree below `t r` with the value `c` at 0 and `str j` at each low party
`j` of committee `r`. -/
def through (r : ℕ) (c : M × N) (str : Fin n → M × N) (i : Fin n) : M × N :=
  ∑ o ∈ insertNone (G.low r), weight (·.elim 0 G.pt) (insertNone (G.low r)) (G.pt i) o • o.elim c str
/-- The name of the stream between the dealer `j` and the new party `i` in the run `ρ`, under the key with the number
`key`. -/
def cell (c : Cut) (key : ℕ) (ρ : Rid n) (j i : Fin n) : Cell n :=
  ⟨key, i ∈ G.low ρ.task.target, if c = .rid then ⟨⟨0, 0, 0, ∅⟩, 0, 0⟩ else ρ, j, i⟩
/-- Party `j` is the lowest dealer of the task that is not corrupt. -/
def Head (T : Task n) (j : Fin n) : Prop := IsLeast ↑(T.set \ G.corrupt T.source) j
/-- The polynomial with the value 1 at 0 and the value 0 at the point of each corrupt party of committee `r`. -/
def away (r : ℕ) : K[X] := ∏ k ∈ G.corrupt r, (1 - C (Ring.inverse (G.pt k)) * Polynomial.X)
/-- The value of `away r` at the point of party `i`. -/
def ell (r : ℕ) (i : Fin n) : K := (G.away r).eval (G.pt i)
end Setting

/-- The state of one process of an honest party: ended or not started, a dealer with its share, a new party that waits for
points, one that has added them, and one that has shown its list. -/
inductive Proc (M N : Type) (n : ℕ)
  | gone | old (T : Task n) (j : Fin n) (x : M) | new (T : Task n) (i : Fin n)
  | added (ρ : Rid n) (i : Fin n) (x : M × N) | listed (ρ : Rid n) (i : Fin n) (x : M)
variable (K M N n) in
/-- The number of the next process, all processes, the records and the weights that each run has taken. `disk r name i` is
the share that party `i` of committee `r` stores under `name`. -/
structure State where
  (next : ℕ) (proc : ℕ → Proc M N n) (disk : ℕ → ℕ → Fin n → Option M) (echo : Rid n → Option (Weights K M N))
/-- Sets the state of process `p`. -/
def State.put (s : State K M N n) (p : ℕ) (x : Proc M N n) : State K M N n := { s with proc := update s.proc p x }
/-- Starts a process under the next number. -/
def State.start (s : State K M N n) (x : Proc M N n) : State K M N n := { s.put s.next x with next := s.next + 1 }
variable (K M N n) in
/-- The caller's requests. `p` is a process, `old` and `new` list the processes of the run, `key` numbers the keys,
`known` gives the streams under keys with corrupt parties, and `seals` gives the padded points that the coordinator
relays. `opens` asks for the weighted sum of the honest shares of a set, and `peek` for one share. -/
inductive Call
  | startOld (T : Task n) (j : Fin n) | startNew (T : Task n) (i : Fin n)
  | deal (p : ℕ) (old new key : Fin n → ℕ) (known : Fin n → M × N)
  | add (p : ℕ) (old new key : Fin n → ℕ) (known seals : Fin n → M × N)
  | list (p : ℕ) (w : Weights K M N) | write (p name : ℕ)
  | opens (r name : ℕ) (S : Finset (Fin n)) | peek (r name : ℕ) (i : Fin n)
/-- The replies. `none` and `false` are refusals. -/
abbrev Call.Reply : Call K M N n → Type
  | .startOld .. | .startNew .. => Option ℕ | .deal .. => Option (Fin n → M × N) | .add .. | .write .. => Bool
  | .list .. => Option (Rid n × Fin n × N) | .opens .. | .peek .. => Option M
/-- The stream with each party `k`: the value that `read` gives at the name `cell k` if `hidden k` holds, and else the
value that the caller names. -/
def streams (read : Cell n → m (M × N)) (cell : Fin n → Cell n) (hidden : Fin n → Prop) (known : Fin n → M × N) :
    m (Fin n → M × N) := each n fun k => if hidden k then read (cell k) else pure (known k)

namespace Setting
variable (G : Setting K N n)
/-- The honest processes. `read` gives the stream at a name and `flood` gives a dealer's blinds. A process starts only at
an honest party and on a set of `t` or more dealers of the old committee, and a dealer must also be in the set and
have the record. A process deals or adds only if the run lists it at its party's place. A dealer's process deals once:
it takes the polynomial with its weighted share and its blinds at 0 and the streams at the low parties, and it returns
each other new party's point under a pad. A new party adds one point for each dealer, shows the weights' map of its
share plus its blinds, and writes the share under a name that is still free. The test of the lists before a write is
left to the caller. A run takes the weights of its first list and refuses others, and a refusal changes nothing. -/
def answer (c : Cut) (read : Cell n → m (M × N)) (flood : Rid n → Fin n → m N) :
    (x : Call K M N n) → State K M N n → m (x.Reply × State K M N n)
  | .startOld T j, s => pure <| match s.disk T.source T.name j with
    | some x => if (G.Takes T.source T.set ∨ c = .size) ∧ j ∈ T.set ∧ G.Honest T.source j then
        (some s.next, s.start (.old T j x)) else (none, s)
    | none => (none, s)
  | .startNew T i, s => pure <| if (G.Takes T.source T.set ∨ c = .size) ∧ G.Honest T.target i then
      (some s.next, s.start (.new T i)) else (none, s)
  | .deal p old new key known, s => match s.proc p with
    | .old T j x => if old j = p ∨ c = .own then do
        let str ← streams read (fun i => G.cell c (key i) ⟨T, old, new⟩ j i) (G.Honest T.target) known
        let φ ← flood ⟨T, old, new⟩ j
        pure (some fun i => if i.val < G.size T.target ∧ i ∉ G.low T.target then
          G.through T.target (G.lam T.set j • x, φ) str i + str i else 0, s.put p .gone)
      else pure (none, s)
    | _ => pure (none, s)
  | .add p old new key known seals, s => match s.proc p with
    | .new T i => if new i = p then do
        let str ← streams read (fun j => G.cell c (key j) ⟨T, old, new⟩ j i) (fun j => j ∈ T.set ∧ G.Honest T.source j) known
        pure (true, s.put p (.added ⟨T, old, new⟩ i (∑ j ∈ T.set, if i ∈ G.low T.target then str j else seals j - str j)))
      else pure (false, s)
    | _ => pure (false, s)
  | .list p w, s => pure <| match s.proc p with
    | .added ρ i x => if s.echo ρ = none ∨ s.echo ρ = some w ∨ c = .echo then
        (some (ρ, i, w.at x.1 + x.2), { s.put p (.listed ρ i x.1) with echo := update s.echo ρ (some w) }) else (none, s)
    | _ => (none, s)
  | .write p name, s => pure <| match s.proc p with
    | .listed ρ i x => if s.disk ρ.task.target name i = none then (true, { s.put p .gone with
        disk := fun r a k => if r = ρ.task.target ∧ a = name ∧ k = i then some x else s.disk r a k }) else (false, s)
    | _ => (false, s)
  | .opens r name S, s => pure (if G.Takes r S ∧ ∀ j ∈ S \ G.corrupt r, (s.disk r name j).isSome then
      some (∑ j ∈ S \ G.corrupt r, G.lam S j • (s.disk r name j).getD 0) else none, s)
  | .peek r name i, s => pure (s.disk r name i, s)
/-- The first sharing of `x`, with the higher coefficients `a`. The caller gets the shares of the corrupt parties of
committee 0, and honest parties store theirs under the name 0. -/
def shared (x : M) (a : Fin (G.t 0 - 1) → M) : (Fin n → M) × State K M N n :=
  let F (i : Fin n) := x + ∑ k, G.pt i ^ (k.val + 1) • a k
  (fun i => if i ∈ G.corrupt 0 then F i else 0,
    ⟨0, fun _ => .gone, fun r name i => if r = 0 ∧ name = 0 ∧ G.Honest 0 i then some (F i) else none, fun _ => none⟩)
/-- The game on a sharing of `x`, in which `flood` gives the blinds of each dealer in each run. Used in the proof alone. -/
def game (c : Cut) (x : M) (flood : Rid n → Fin n → PMF N) : Game (Fin n → M) (Call.Reply (K := K) (M := M) (N := N) (n := n)) Bool :=
  Game.on (fun _ => unif (M × N)) (G.shared x <$> sample (unif _)) (G.answer c call fun ρ j => sample (flood ρ j)) fun a _ => pure a
/-- The game in which all dealers draw their blinds. Used in the proof alone. -/
def real (c : Cut) (x : M) := G.game c x fun _ _ => G.flood
/-- The game on the secret 0, in which the lowest honest dealer of each run adds no blinds. Used in the proof alone. -/
def bare (c : Cut) := G.game c (0 : M) fun ρ j => if G.Head ρ.task j then .pure 0 else G.flood
/-- Answers that add the secret `x` to those of the game on 0. One value for each run is drawn from `Y w` at its first
list and kept. Used in the proof alone. -/
def adds (x : M) (Y : Weights K M N → PMF N) : (q : Call K M N n) → (Rid n → Option N) →
    Prog (Call K M N n) Call.Reply (q.Reply × (Rid n → Option N))
  | .opens r name S, y => .ask (.opens r name S) fun v => .ret (v.map (· + x), y)
  | .peek r name i, y => .ask (.peek r name i) fun v => .ret (v.map (· + G.ell r i • x), y)
  | .list p w, y => .ask (.list p w) fun
    | some (ρ, i, v) => (fun z => (some (ρ, i, v + G.ell ρ.task.target i • (z - w.const)), update y ρ (some z))) <$>
        (y ρ).elim (sample (Y w)) pure
    | none => .ret (none, y)
  | q, y => .ask q fun v => .ret (v, y)
/-- The layer that gives the answers of `adds`. Used in the proof alone. -/
def outer (x : M) (Y : Weights K M N → PMF N) : Layer (Fin n → M) (Call.Reply (K := K) (M := M) (N := N) (n := n)) Bool
    (Fin n → M) (Call.Reply (K := K) (M := M) (N := N) (n := n)) Bool :=
  ⟨Rid n → Option N, Empty, Nothing, fun e => e.elim, fun i => pure (i, fun _ => none),
    fun q y => (G.adds x Y q y).via fun q => call (Sum.inl q), fun a _ => pure a⟩
/-- The chance in the game on 0 under this layer, where the kept value is the weights' map of the secret plus one draw of
blinds. Used in the proof alone. -/
def simulated (c : Cut) (x : M) (A : (Fin n → M) → Prog (Call K M N n) Call.Reply Bool) : ℝ :=
  (G.bare c).chance ((G.outer x fun w => G.flood.map (w.at x + ·)).run A)
end Setting
/-- The requests that show a value of a share. -/
def Call.shows : Call K M N n → Bool | .list .. | .opens .. | .peek .. => true | _ => false

/-- Each program has the same chance in the real game and in the simulated one. Used in the proof alone. -/
def SameChance : Prop := ∀ (K M N : Type) [CommRing K] [AddCommGroup M] [Module K M] [Fintype M] [AddCommGroup N] [Module K N]
  [Fintype N] (n : ℕ) (G : Setting K N n), G.Fits → ∀ (x : M) A, (G.real .nothing x).chance A = G.simulated .nothing x A
/-- Modulo Q, the points 1 to 128 meet the conditions on units. Used in the proof alone. -/
def Meets : Prop := ∀ (N : Type) (G : Setting (ZMod Q) N 128), (∀ i, G.pt i = (i.val + 1 : ℕ)) → (∀ r, G.t r ≤ G.size r) →
  (∀ r, #(G.corrupt r) < G.t r) → G.Fits
end Graupel.Proof.Offsets
