import Common.Hops.Statement.Layers
import Quantum.Statement.Logged
import Quantum.Statement.Unrolled
/-! # Graupel's reductions: quantum programs for layers

The bounds for a quantum adversary A name chances of programs `L.run A.shadow`, where L is a layer and the shadow is
the classical program that plays A by Born's rule. `Lifts` says that a named quantum program has the same chances, and
counts its calls. `served` runs A once under the layer's code, `capped` stops it at its counts, and `unrolled` writes
it in the usual model, where each call in superposition is one oracle call. A routine is the code that answers one
call in superposition. The count `d` is of layers of such calls, which is the depth of the quantum program, and these
are not layers in the sense of L.

The layer's private oracles become random oracles beside the problem's game. The quantum program calls them in
superposition, and the game does not read them. A layer that keeps H as a private oracle so has a random function on
all byte strings beside it. A routine in superposition also reads the layer's state, such as its written values, at no
counted cost. Nothing here counts gates, time or memory, and nothing replaces the oracles beside the game by functions
that a program could hold. -/
noncomputable section
namespace Graupel.Proof.Solver
open Classical Function Common Quantum
open Common (Layer Game Sends onBelow)
variable {I Q α I' Q' α' Z β G : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Marks the calls to the game that `o` marks as oracle calls, and every call of an oracle beside the game. -/
abbrev oracles (o : Q → Bool) : Q ⊕ Z → Bool := Sum.elim o fun _ => true
/-- Marks the messages to the game, which are the calls to it that `o` does not mark. -/
abbrev messages (o : Q → Bool) : Q ⊕ Z → Bool := onBelow (!o ·)
/-- The game `Γ` beside random oracles with the distributions `ν`. The caller reaches these oracles, and the game's code
does not read them. -/
def beside (Γ : Game I R α) (ν : (z : Z) → PMF (V z)) : Game I (Two R V) α :=
  ⟨Γ.σ, Z ⊕ Γ.Z, Two V Γ.V, laws ν Γ.ν, fun i => right (Γ.first i), Γ.inner V, fun a s => right (Γ.last a s)⟩
/-- The game answers each call that `o` marks with no draw and no change of state, from its state and a bounded number of
calls of its own oracles, so that the answer can be computed in superposition. The answers of its own oracles lie in
countable types. If `o` marks no call, this last condition is all that is asked. -/
def Host (o : Q → Bool) (Γ : Game I R α) : Prop := (∃ c, Γ.Profile o (fun _ => false) c) ∧ ∀ z, Countable (Γ.V z)
/-- The shadow of `B`, with the oracles `ν` as private ones that are drawn as they are read. -/
def alone (ν : (z : Z) → PMF (V z)) (B : Attacker I (Q ⊕ Z) (Two R V) α) (i : I) : Prog Q R α := aside ν (B.shadow i)

/-- The quantum program that runs `A` once under the layer's code, on the registers of `A`. It answers a call in
superposition by the layer's answer to that call, which reads the layer's present state. -/
def served (L : Layer I R α I' R' α') (A : Attacker I Q R α) : Attacker I' (Q' ⊕ L.Z) (Two R' L.V) α' :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => (A.tree y.1).serve L.host L.last y.2⟩
/-- The program `B`, stopped with the output `a` before its classical oracle call number `N + 1` and before its message
number `m + 1`. -/
def capped (B : Attacker I (Q ⊕ Z) (Two R V) α) (o : Q → Bool) (a : α) (N m : ℕ) : Attacker I (Q ⊕ Z) (Two R V) α :=
  ⟨B.S, B.start, fun i => ((B.tree i).cut (oracles o) a N).cut (messages o) a m⟩
/-- The program `B` in the usual model, for routines of `k` calls. It makes the calls in turn, adds the routine's value,
and erases the answers by making the calls again, on wider registers. -/
def unrolled [Fintype G] [AddCommGroup G] (B : Attacker I Q R α) (o : Q → Bool) (enc : (x : Q) → R x → G) (k : ℕ) :
    Attacker I Q R α :=
  ⟨Unrolled.wide B.S G k, Unrolled.beside Unrolled.split 0 B.start, fun i => Unrolled.unroll o enc k (B.tree i)⟩
/-- On every branch `B` makes at most `m` classical calls that `c` marks. -/
def Asks (B : Attacker I Q R α) (c : Q → Bool) (m : ℕ) : Prop := ∀ i, Law.Calls c (B.tree i).skel m
/-- The quantum program `B` beside the random oracles `ν` stands for the classical program `P` in two ways. First, take
any responder with a state that answers the calls marked by `o` with a value that its state fixes, and keeps its state
there (`Still`). Against it, `alone ν B` and `P` give the same distribution of the output and the responder's last
state. Second, in each game that meets `Host`, the shadow of `B` beside `ν` wins with the chance of `P`. -/
structure Stands (o : Q → Bool) (ν : (z : Z) → PMF (V z)) (B : Attacker I (Q ⊕ Z) (Two R V) α) (P : I → Prog Q R α) :
    Prop where
  law : ∀ i (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
    lawWith host (alone ν B i) s = lawWith host (P i) s
  chance : ∀ Γ : Game I R α, Host o Γ → (beside Γ ν).chance B.shadow = Γ.chance P
/-- Let B be the quantum program `served L A`, stopped at `N` classical oracle calls and `m` messages. It makes at most
`q` calls in superposition in at most `d` layers, each by a routine of at most `k` oracle calls, and it stands for
`L.run A.shadow`. The stop enforces the counts `N` and `m`, so their content is that the stopped program still stands
for that run. For each one-to-one code of the oracles' answers in a finite group, the unrolled form of B makes at most
2 k q calls in 2 k d layers of the usual model, keeps `N` and `m`, and stands for the same run. Such a code needs
answers of bounded size. The oracles of signing have them, and the largest is one half of the rows under sk. Where an oracle has no such
code, this half says nothing. -/
def Lifts (L : Layer I R α I' R' α') (o' : Q' → Bool) (A : Attacker I Q R α) (a : α') (k q d N m : ℕ) : Prop :=
  let B := capped (served L A) o' a N m
  (B.Caps (oracles o') k q d N ∧ Asks B (messages o') m ∧ Stands o' L.ν B (L.run A.shadow)) ∧
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (enc : (x : Q' ⊕ L.Z) → Two R' L.V x → G),
    (∀ x, oracles o' x → Injective (enc x)) → let U := unrolled B (oracles o') enc k
    U.Usual (oracles o') enc (2 * k * q) (2 * k * d) N ∧ Asks U (messages o') m ∧ Stands o' L.ν U (L.run A.shadow)

/-- If `b + 1` calls below weigh more than the layer's profile allows for one oracle call, then each routine of the
stopped program makes at most `j b` calls below. Used in the proof alone. -/
def Parted : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' c
  (A : Attacker I Q R α) (j q d h k b N m : ℕ) a, L.Profile o o' c → A.Caps o j q d h → c k < (b + 1) * k →
  (capped (served L A) o' a N m).Meets (fun _ => false) (Law.Calls (onBelow fun _ => true) · (j * b)) q d 0
end Graupel.Proof.Solver
