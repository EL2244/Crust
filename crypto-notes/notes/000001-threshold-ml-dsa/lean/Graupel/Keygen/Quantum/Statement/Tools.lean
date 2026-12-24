import Graupel.Keygen.Program.Statement.Quantum
import Common.Hops.Statement.Boxes
/-! # Quantum adversaries behind reductions with private oracles

A reduction for key generation answers some calls in superposition from random functions of its own. This file says what such a
reduction may do with a call, names the quantum program that it makes of an adversary, and states that the private functions do
not raise the counts on which later bounds depend. Calls are counted, and gates, time and memory are not. No term pays for the private
functions, and no claim here removes them. The step to the usual model of queries asks for a finite code of all answers. So a problem is assumed hard for solvers
that hold such functions free. -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common _root_.Quantum
variable {I Q α I' Q' α' Z β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Under every host the program A has the distribution of the shadow of a quantum adversary that makes at most q marked calls in
superposition in d layers and h marked classical calls. This is a premise on what A gains from its calls, and it says nothing on the
cost of A. A classical program with h marked calls meets it at q = d = 0. -/
def Acts (o : Q → Bool) (q d h : ℕ) (A : I → Prog Q R α) : Prop :=
  ∃ 𝒜 : Attacker I Q R α, 𝒜.Caps o 1 q d h ∧ ∀ i, Same (A i) (𝒜.shadow i)
/-- The routine draws nothing. It makes at most k calls of private oracles, and then at most one marked call below, whose answer ends it. -/
def Leans (o' : Q' → Bool) : Prog (Q' ⊕ Z) (Two R' V) β → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask (.inr _) f, k => 0 < k ∧ ∀ v, Leans o' (f v) (k - 1)
  | .ask (.inl x) f, _ => o' x ∧ ∀ r, ∃ b, f r = .ret b
variable (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool)
/-- The layer answers a marked call by such a routine and keeps its state. Its first step, its last step and its answer to any other
call make at most w marked calls below and calls of private oracles together, and at most m other calls below. Draws, the state and the
sizes of private values are not bounded, so a layer that holds a whole table in its state or in one private value passes too. Only the
written code of a layer shows that it holds none. -/
structure Passes (k w m : ℕ) : Prop where
  marked : ∀ x s, o x → ∃ f, Leans o' f k ∧ L.host x s = (·, s) <$> f
  calls : ∃ Inv, L.Steps o (Sum.elim o' fun _ => true) Inv w
  sends : ∃ Inv, L.Steps o (onBelow (!o' ·)) Inv m
/-- The run of the layer around the shadow of 𝒜 has the distribution of the quantum program 𝒜.through L beside the private oracles. This
program has the registers, the first vector, the operations and the q slots in d layers of 𝒜. It makes at most n classical calls of
oracles on each live branch. -/
def Runs (𝒜 : Attacker I Q R α) (k q d n : ℕ) : Prop :=
  (∀ i, Same (L.run 𝒜.shadow i) (aside L.ν ((𝒜.through L).shadow i))) ∧
  (𝒜.through L).Within (Sum.elim o' fun _ => true) (Leans o' · k) q d n
/-- The layer L is the code of the reduction F: its run is F on every program, so it runs the adversary once, and it passes calls. -/
def Is (F : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (o' : Q' → Bool) (k w m : ℕ) : Prop :=
  (∀ A, L.run A = F A) ∧ Passes L o o' k w m
/-- **Such a layer makes a named quantum program of each adversary, its private oracles add no quantum call below, and layers compose.**
The second part draws the private values that a layer of calls may read before that layer. No solver should run that form, and it says
nothing if no call below is marked. -/
def Lifts : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) [∀ x, Nonempty (R x)] [∀ x, Nonempty (R' x)] [Nonempty α']
  (L : Layer I R α I' R' α') o o' k w m, Passes L o o' k w m →
  (∀ 𝒜 q d h M, Program.Quantum.Counts 𝒜 o q d h M → Runs L o' 𝒜 k q d (w * (M + 2) + (k + 1) * h)) ∧
  (∀ A q d h M, Acts o q d h A → Sends o A M → Acts o' q d (h + w * (M + 2)) (L.run A) ∧ Sends o' (L.run A) (m * (M + 2))) ∧
  ∀ (I'' Q'' α'' : Type) (R'' : Q'' → Type) (L' : Layer I' R' α' I'' R'' α'') o'' k' w' m', Passes L' o' o'' k' w' m' →
    Passes (L.comp L') o o'' (k + k') (w * (k' + 1) + (m + 1) * w') ((m + 1) * m')
open MeasureTheory in
/-- **A named layer gives a quantum program with the distribution of the reduction, and this distribution is that of Born's rule**, in each
mixture over the oracles below and the private ones. No clause ties the mixture to a problem's game or says that one exists. -/
def Programs : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') F o o' k w m 𝒜 q d h M,
  Is L F o o' k w m → Program.Quantum.Counts 𝒜 o q d h M → let ℬ := 𝒜.through L
  Runs L o' 𝒜 k q d (w * (M + 2) + (k + 1) * h) ∧ (∀ i, Same (F 𝒜.shadow i) (aside L.ν (ℬ.shadow i))) ∧
  ∀ (E : Env (Q' ⊕ L.Z) (Two R' L.V)) (T : Mixture E (Sum.elim o' fun _ => true)) i (φ : α' → ENNReal), ∑' a, E.law (ℬ.shadow i) a * φ a =
    ∫⁻ ω, ∑' s, (T.part ω).start s * (ℬ.tree i).form (T.part ω).answer (value (T.part ω).answer) (fun r => φ r.1) ℬ.start s ∂T.μ
/-- **For each one-to-one code of the answers in a finite group, this program unrolls to the usual model of queries**, once it is stopped at
its n classical calls, with 2 (k + 1) q calls in 2 (k + 1) d layers and the same distribution on tables of the oracles. No clause counts the
messages to a challenger or ties the tables to a problem's game. The code need not be onto a subgroup, as the papers' model asks, and no
width is claimed. -/
def Usual : Prop := ∀ (I Q α I' Q' α' G : Type) (R : Q → Type) (R' : Q' → Type) [Fintype G] [AddCommGroup G] (L : Layer I R α I' R' α') o' 𝒜
  k q d n (b : α') (enc : (x : Q' ⊕ L.Z) → Two R' L.V x → G), let c := Sum.elim o' fun _ => true
  Runs L o' 𝒜 k q d n → (∀ x, c x → Function.Injective (enc x)) → let U := ((𝒜.through L).trimmed c b n).unrolled c enc (k + 1)
  U.Usual c enc (2 * (k + 1) * q) (2 * (k + 1) * d) n ∧ ∀ i, SameOnTables c ((𝒜.through L).shadow i) (U.shadow i)

/-! ## Layers from hosts -/
section
variable {γ σ : Type}
/-- Code with no private oracle. -/
def coded (K : _root_.Quantum.Code I R α I' R' α') : Layer I R α I' R' α' :=
  let up {β : Type} (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun y => .ask (.inl y) .ret
  ⟨K.σ, Empty, Nothing, fun _ => .pure (), fun j => up (K.first j), fun x s => up (K.host x s), fun a s => up (K.last a s)⟩
/-- A first step that gives y, the host g y from the state s, and a map f of the output and the last state. -/
def hosted (pre : I' → Prog Q' R' γ) (inp : γ → I) (g : γ → (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) (f : α × σ → α') :
    Layer I R α I' R' α' :=
  coded ⟨γ × σ, fun j => (fun y => (inp y, y, s)) <$> pre j, fun x u => (fun r => (r.1, u.1, r.2)) <$> g u.1 x u.2, fun a u => pure (f (a, u.2))⟩
/-- The host g from the state s. -/
def behind (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) (f : α × σ → α') : Layer I R α I R' α' := hosted pure id (fun _ => g) s f
/-- A first step that gives y, and the translation g y of calls. -/
def relayed (pre : I' → Prog Q' R' γ) (inp : γ → I) (g : γ → (x : Q) → Prog Q' R' (R x)) : Layer I R α I' R' α :=
  hosted pre inp (fun y x (s : Unit) => (·, s) <$> g y x) () Prod.fst
/-- The translation g of calls. -/
def renamed (g : (x : Q) → Prog Q' R' (R x)) : Layer I R α I R' α := relayed pure id fun _ => g
/-- The oracles Z become private. -/
def holding (ν : (z : Z) → PMF (V z)) : Layer I (Two R V) α I R α :=
  ⟨Unit, Z, V, ν, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩
end

/-- **Secrets that open later** (a form of Lemma 1 in proofs/graupel-quantum.md, for one secret under each label). Each label has a secret name,
and the labels may be infinitely many. In the early game the value at this name is that of the oracle from the start, and in the
late game only once the name is shown. The bound goes one way, from early to late. -/
def Opens : Prop := ∀ (N X : Type) (Y : X → Type) [Fintype N] [Nonempty N] [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x))
  (B : Hop.Caller (Hop.Keyed.Call.Reply (N := N) Y (· = ·))) (v : Gains), v.Bounds (· matches .ask ..) B → let μ : ℝ := 1 / Fintype.card N
  Near ((Hop.Keyed.early (· = ·) ν).chance B) ((Hop.Keyed.late (· = ·) ν).chance B) (v.hideX 1 0 μ) (v.hideE 1 0 μ)
/-- The price of reading a value through M strings, for q calls in superposition in d layers and h classical calls. Its square is 8 times
that of SR in proofs/graupel-quantum.md where d q leads. This square is cubic in the classical calls, so a classical bound is better at q = 0. The
added form of Hop.Factors is better for d > q / 36, by up to 5.2 bits at d = q or where classical calls lead (computed). -/
def smallRange (q d h M : ℕ) : ℝ := 2 * Real.pi * √(3 * (2 * q + h) / M) * (2 * √(d * q) + h)
/-- **A second part that is a function of the first**, both ways and in root form. -/
def Factors : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ p, Fintype (Z p)] [∀ p, Nonempty (Z p)] (s : X → P)
  (B : Hop.Caller fun x : X => Y × Z (s x)) (q d h M : ℕ) b, 0 < M → M ≤ Fintype.card Y → Acts (fun _ => true) q d h B →
  Near ((Hop.factoring Y Z s b).chance B) ((Hop.factoring Y Z s (!b)).chance B) (smallRange q d h M) 0
end Graupel.Keygen.Quantum
