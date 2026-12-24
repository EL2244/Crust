import Gyre.Async.Quantum.Statement.BuiltTwo
import Gyre.Async.Quantum.Statement.Counts
import Gyre.Async.Quantum.Statement.Hashed
import Gyre.Async.Quantum.Statement.Rule
import Gyre.Async.Statement.Game.Strong
/-! # Solvers built from the adversary

This module defines how each solver in the terms of `Gyre.Async.Quantum.Statement.Attackers` is built from the
adversary. A solver runs the adversary once. It answers each call in superposition by one call, either of FIPS 204's
hash or of an oracle of its own. Its own oracles are the simulator's tables on the sets S, with uniform values
(premise RF). Above ideal digests, a call also reads the list of honest dealings, which gains at most one dealing per
action (premise QRACM). With real digests, a call reads no list. The forger of the stock signer and the distinguishers
for the attempts play games in which the hash is the function H, so they answer a call of it by its value.

For a actions, a solver makes at most c (a + 1) classical calls of its problem's oracles, apart from its answers to
the adversary's calls. For a drawn H, no single c is claimed. The number and position of a dealing have no cap. The
number c is chosen after the setup, H, Ex and the number of passes, and before S, a, the adversary and the problem's
input. The code in the proof reads each table whole at the start, as the simulators draw them. Its calls of its own
oracles are therefore capped by the size of the tables plus c (a + 1). No claim bounds the entries that an honest step
needs.

Four things are not counted:
- The simulators and the marker compute the fixed function H.
- Each solver draws H on ω whole, about 2^276 entries, and gives it to the adversary as an input. H is not among the
kept oracles.
- The solvers at a place also draw B, while `toHide` gets B from its problem.
- Reads of the list of dealings are free. `fits` caps the number of dealings and their keys at 128 lists of 128
values, but it does not cap the name of a session. -/
open Gyre.Async.Game Gyre.Async.Hashed Gyre.Async.Ordinary Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (Ex : Game.Rho → Arith.Mat)
variable {G β Q X J Z : Type} {RG : G → Type} {R : Q → Type} {W : Z → Type}
/-- A hash oracle, as a program of the model of quantum adversaries that maps bytes to a `Out`. -/
abbrev Hash (RG : G → Type) := Bytes → Common.Prog G RG Common.Out

/-- Recasts a program tree of the common model as a program of the model of quantum adversaries. It keeps each draw and
each call. -/
def back : Common.Prog G RG β → Common.Prog G RG β
  | .ret a => .ret a
  | .draw μ k => .draw μ fun b => back (k b)
  | .ask x k => .ask x fun r => back (k r)
/-- States that `F` builds a solver from each adversary, on the sets `S` and the input `j`. Some `c` must work for all
`S`, `j` and `a`. An adversary that makes at most `a` actions must then give a solver that keeps the oracles `K S a
hash`. That solver makes at most `c * (a + 1)` classical calls of its problem's oracles, apart from its answers to the adversary's
calls. -/
def Solver (o : Q → Bool) (K : X → ℕ → Hash RG → Keeps R RG) (hash : Hash RG)
    (F : X → J → (Public → Coin.Prog Q R Forgery) → Common.Prog G RG β) : Prop := ∃ c, ∀ S j a,
  BuiltTwo (K S a hash) o (fun _ => true) 1 (c * (a + 1)) (fun 𝒜 => ∀ u, (𝒜 u).Calls (!o ·) a)
    (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => F S j 𝒜
/-- States that the solvers of MLWE at each commitment are built from the adversary, with the hash oracle `call`.
`toHide` builds these solvers from the simulator `sim` and the last test `test`. -/
def Hiders (o : Q → Bool) (K : X → ℕ → Hash (fun _ : Bytes => Common.Out) → Keeps R fun _ : Bytes => Common.Out)
    (sim : X → (Public → Coin.Prog Q R Forgery) → User) (test : Test) : Prop :=
  Solver o K Common.call fun S (j : ℕ × Com × Vec 6 Fq) 𝒜 => ofCoins (toHide Ex (sim S 𝒜) test j.1 j.2.1 j.2.2)
/-- States that the solvers at each place are built from the adversary, for every value of `passes`. They are the forger
of the stock signer, given by `Gyre.Online.toStock`, and, for each `strong`, the distinguisher for each attempt, given
by `Gyre.Online.toMlwe`. Their games hold the hash as the function `H`, so they answer a call of it by its value. -/
def Placed (H : Bytes → Common.Out) (o : Q → Bool) (K : ∀ {G : Type} {RG : G → Type}, X → ℕ → Hash RG → Keeps R RG)
    (sim : X → (Public → Coin.Prog Q R Forgery) → User) : Prop := ∀ passes,
  (Solver o K (fun x => pure (H x)) fun S (j : ℕ × Gyre.Online.Key) 𝒜 =>
    back (Gyre.Online.toStock (.plain H Ex) passes (forger H Ex (sim S 𝒜) j.1) j.2)) ∧
  ∀ strong, Solver o K (fun x => pure (H x)) fun S (j : ℕ × ℕ × Gyre.Online.Key) 𝒜 =>
    back (Gyre.Online.toMlwe (.plain H Ex) strong passes (forger H Ex (sim S 𝒜) j.1) j.2.1 j.2.2.1 j.2.2.2)
/-- A call of FIPS 204's hash, made only if the solver has not stopped. After a stop, the answer is 0. -/
def pass (hash : Hash RG) (stop : Bool) (x : Bytes) : Common.Prog (G ⊕ Z) (Two RG W) Common.Out :=
  if stop then pure 0 else onLeft (hash x)
/-- The entry at `y` of a table on `s`. The function `get` gives the entries on `s`, and the table is 0 off `s`. -/
def entry {Y : Type} [Zero Y] (s : Finset X) (get : s → Common.Prog G RG Y) (y : X) : Common.Prog G RG Y :=
  if m : y ∈ s then get ⟨y, m⟩ else pure 0

namespace Ideal
open Gyre.Async.Digests Gyre.Async.Rule
/-- A dealing: its session, its number, the dealer's position and the keys. -/
abbrev Dealing (L : Type) := Sid ℕ (V L) × ℕ × ℕ × List (List (V L))
/-- The map `behind` of `Gyre.Async.Statement.Game.Digests`, computed from a list of dealings. For a hidden leaf, it looks
for the first dealing with the leaf's session, number and position. If it finds one, it replaces the leaf's part by
the interpolation of that dealing's key at `lf.h`. If it finds none, it sets `l` to 0. Other leaves stay as they are. -/
def behindIn (ds : List (Dealing L)) (lf : Leaf ℕ (V L)) : Leaf ℕ (V L) :=
  if Hidden p lf then (ds.findSome? fun d => if (d.1, d.2.1, d.2.2.1) = (lf.sid, lf.b, lf.i) then
    some (nodes.interp (List.range (lf.sid.f + 1)) ((Ctx.keyOf d.2.2.2 lf.l).getD · 0) lf.h) else none).elim
      { lf with l := 0 } fun a => { lf with part := a } else lf
/-- The entries of the tables τ, τ', υ, ς and π of `Setup.sim`. -/
abbrev Cell (S : Game.Inputs L) := S.1.1 ⊕ S.1.1 ⊕ S.1.2.1 ⊕ S.1.2.2 ⊕ S.2
/-- The type of the value in each cell. Entries of τ, τ', υ and π take values in `V L`, and entries of ς take numbers
below 2^256. -/
abbrev Cell.Value {S : Game.Inputs L} : Cell S → Type := Two (fun _ => V L) <| Two (fun _ => V L) <|
  Two (fun _ => V L) <| Two (fun _ => Fin (2 ^ 256)) fun _ => V L
/-- The oracles that a solver keeps above ideal digests for `a` actions. They are the cells of `Setup.sim`, each with a
uniform value. The state holds the list of honest dealings and the stop bit. `fits` allows at most `a` dealings, each
with at most 128 keys of at most 128 values.

Calls read τ and υ:
- A call of FIPS 204's hash goes through `pass`.
- A hash call reads τ at its place under `behindIn`, and key and offset places answer 0.
- A product call reads υ.
- Guesses answer false, and actions and salts answer nothing. -/
def keeps (S : Game.Inputs L) (a : ℕ) (hash : Hash RG) : Keeps (Call₂.Reply (L := L)) RG where
  Z := Cell S
  V := Cell.Value
  ν | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inr _))) => Common.unif (V L)
    | .inr (.inr (.inr (.inl _))) => Common.unif (Fin (2 ^ 256))
  T := List (Dealing L) × Bool
  fits t := t.1.length ≤ a ∧ ∀ d ∈ t.1, d.2.2.2.length ≤ 128 ∧ ∀ k ∈ d.2.2.2, k.length ≤ 128
  ans t
    | .old (.fips x) => pass hash t.2 x
    | .old (.hash x) => match onPlace (behindIn p t.1) x with
      | .key .. | .offset .. => pure 0
      | y => (fun v => inField sidOf (fun _ => v) y) <$> entry S.1.1 (fun z => _root_.Quantum.own (V := Cell.Value) (.inl z)) y
    | .mul x => let y := onMul (behindIn p t.1) x
      (fun v => inField (·.s) (fun _ => v) y) <$> entry S.1.2.1 (fun z => _root_.Quantum.own (V := Cell.Value) (.inr (.inr (.inl z)))) y
    | .old (.guess ..) => pure false
    | .old (.act _) | .salt .. => pure none
variable (L)
/-- States that all solvers are built from the adversary above ideal digests, for each setup `p`, hash `H` and `Ex`. The
solvers are:
- the MLWE solvers for the simulator, with the test `forged`;
- the solvers at each place;
- the MLWE solvers for the marker `Strong.marker`, with the test `Strong.marked`. -/
def Made : Prop := ∀ (p : Game.Setup L) H Ex, let sim S 𝒜 := p.sim H S (wrap p 𝒜)
  Hiders Ex Rule.oracle (keeps p) sim forged ∧ Placed Ex H Rule.oracle (keeps p) sim ∧
  Hiders Ex Rule.oracle (keeps p) (fun S 𝒜 => Strong.marker p H S (wrap p 𝒜)) Strong.marked
end Ideal

namespace Real
open Gyre.Async.Hashed hiding Call Adv Inputs
/-- The entries of the tables τ, τ', h, h', ς and π of `Hashed.sim`. -/
abbrev Cell (S : Hashed.Inputs L) := S.1 ⊕ S.1 ⊕ S.2.1 ⊕ S.2.1 ⊕ S.2.2.1 ⊕ S.2.2.2
/-- The type of the value in each cell. Entries of τ, τ' and π take values in `V L`, entries of h and h' take values in
`Ans L`, and entries of ς take numbers below 2^256. -/
abbrev Cell.Value {S : Hashed.Inputs L} : Cell S → Type := Two (fun _ => V L) <| Two (fun _ => V L) <|
  Two (fun _ => Ans L) <| Two (fun _ => Ans L) <| Two (fun _ => Fin (2 ^ 256)) fun _ => V L
/-- The oracles that a solver keeps with real digests. They are the cells of `Hashed.sim`, each with a uniform value. The
state is the stop bit alone, so the solver reads no list of dealings and `fits` allows every state.

Calls read τ and h:
- A call of FIPS 204's hash goes through `pass`.
- A stream call reads τ at its stream place.
- A hash call reads h.
- Actions answer nothing. -/
def keeps (S : Hashed.Inputs L) (_ : ℕ) (hash : Hash RG) : Keeps (Hashed.Call.Reply (L := L)) RG where
  Z := Cell S
  V := Cell.Value
  ν | .inl _ | .inr (.inl _) | .inr (.inr (.inr (.inr (.inr _)))) => Common.unif (V L)
    | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) => Common.unif (Ans L)
    | .inr (.inr (.inr (.inr (.inl _)))) => Common.unif (Fin (2 ^ 256))
  T := Bool
  fits _ := True
  ans stop
    | .fips x => pass hash stop x
    | .stream s b i l key v => let y := Place.stream s b i l key v
      (fun v => inField sidOf (fun _ => v) y) <$> entry S.1 (fun z => _root_.Quantum.own (V := Cell.Value) (.inl z)) y
    | .hash x => entry S.2.1 (fun z => _root_.Quantum.own (V := Cell.Value) (.inr (.inr (.inl z)))) x
    | .act .. => pure none
variable (L)
/-- States that all solvers are built from the adversary with real digests, for each setup `p`, hash `H` and `Ex`. The
solvers are the MLWE solvers for the simulator `sim p H` with the test `forged`, and the solvers at each place. -/
def Made : Prop := ∀ (p : Game.Setup L) H Ex,
  Hiders Ex oracle keeps (sim p H) forged ∧ Placed Ex H oracle keeps (sim p H)
end Real
end Gyre.Async.Quantum
