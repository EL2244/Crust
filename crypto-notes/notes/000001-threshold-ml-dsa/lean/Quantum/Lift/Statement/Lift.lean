import Common.Hops.Game
import Quantum.Statement.Built
import Quantum.Statement.Looks
import Quantum.Statement.Independent
import Quantum.Lift.Statement.Circuits
/-! # From a classical proof to quantum adversaries

A game takes a program, and a quantum adversary enters it as its shadow. This file says why that is the quantum random
oracle model (`Born`), and which circuit a reduction makes of the adversary, with how many queries. Each claim names its
circuit (`Circuits`). The steps of a proof that depend on queries are priced by `Gains`.

Queries and layers are counted. Gates, time and memory are not. A routine that reads the reduction's state, such as a
list of programmed points, needs a scan of the list at each query or a memory that can be read in superposition. Under
`Caps` a call may add any function of the answer. Under `Once` and `Known` it adds a fixed code of the answer, and this is
the model of the papers when each code is one to one onto a subgroup. -/
noncomputable section
namespace Quantum
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q G Z I J V α β σ : Type} {R : Q → Type} {RG : G → Type} {W : Z → Type}

/-! ## Environments that can answer superposition queries -/
/-- The environment `E` is a mixture: first `ω` is drawn, and then `part ω` answers each oracle call, which `o` marks, by a
value that its state fixes. For random oracles `ω` is the whole table. -/
structure Mixture (E : Env Q R) (o : Q → Bool) where
  (Ω : Type) [space : MeasurableSpace Ω] (μ : Measure Ω) [one : IsProbabilityMeasure μ] (part : Ω → Env Q R)
  still : ∀ ω, Still o (part ω).answer
  mean : ∀ (α : Type) (p : Prog Q R α) (φ : α → ℝ≥0∞),
    ∑' a, E.law p a * φ a = ∫⁻ ω, ∑' a, (part ω).law p a * φ a ∂μ
attribute [instance] Mixture.space Mixture.one
def Tabled (E : Env Q R) (o : Q → Bool) : Prop := Nonempty (Mixture E o)
/-- The environment that the host of a game shows to the adversary, from the state `s`, on top of `E`. A game whose verdict
reads the host's last state is a `Code`, and `Serve` with `Born` gives its chance. -/
def hosted (E : Env G RG) (host : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) : Env Q R :=
  ⟨σ × E.σ, E.start.map (s, ·), fun x u => (lawWith E.answer (host x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)⟩
/-- Fixed functions and random oracles are mixtures, the second over tables drawn whole by the product of the
distributions. So is each pointwise host on top of a mixture, such as a game that programs its oracles. -/
def Mixtures : Prop :=
  (∀ (Q : Type) (R : Q → Type) o, (∀ g, Tabled (Env.fixed (R := R) g) o) ∧ ∀ ν, Tabled (Env.random (R := R) ν) o) ∧
  (∀ (Q α : Type) (R : Q → Type) [∀ x, MeasurableSpace (R x)] [∀ x, DiscreteMeasurableSpace (R x)] [∀ x, Countable (R x)]
    (ν : (x : Q) → PMF (R x)) (p : Prog Q R α) (φ : α → ℝ≥0∞), ∑' a, (Env.random ν).law p a * φ a =
      ∫⁻ g, ∑' a, (Env.fixed g).law p a * φ a ∂Measure.infinitePi fun x => (ν x).toMeasure) ∧
  ∀ (Q G σ : Type) (R : Q → Type) (RG : G → Type) (E : Env G RG) (host : (x : Q) → σ → Prog G RG (R x × σ)) s o a k,
    (∀ (α : Type) (p : Prog Q R α), (hosted E host s).law p = E.law (Prod.fst <$> p.serve host s)) ∧
    (Tabled E a → Law.Pointwise o a k host → Tabled (hosted E host s) o)

/-! ## Born's rule -/
/-- The value of a routine on the tables that the host holds in the state `s`. -/
def value [Zero β] (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) : Prog Q R β → β
  | .ret b => b
  | .draw .. => 0
  | .ask x k => value h s (k (h x s).support_nonempty.some.1)
/-- In a mixture, the mean of `φ` on the shadow's output is the mean over tables of the quadratic form `Tree.form`, in
which each layer adds the present values of the oracles and each outcome weighs the squared norm of its branch. -/
def Born : Prop := ∀ (I Q α : Type) (R : Q → Type) (E : Env Q R) o (M : Mixture E o) (A : Attacker I Q R α) c j q d h i
  (φ : α → ℝ≥0∞), A.Meets c (Law.Plain o · j) q d h → ∑' a, E.law (A.shadow i) a * φ a = ∫⁻ ω, ∑' s, (M.part ω).start s *
    (A.tree i).form (M.part ω).answer (value (M.part ω).answer) (fun r => φ r.1) A.start s ∂M.μ

/-! ## Programs that act alike on tables -/
/-- One distribution of result and last state under each host that holds whole tables for the calls that `o` marks. -/
def SameOnTables (o : Q → Bool) (p p' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, Still o h → lawWith h p s = lawWith h p' s
/-- Such programs may stand for each other inside any larger program, in any mixture. -/
def Replace : Prop := ∀ (Q I J α β : Type) (R : Q → Type) (E : Env Q R) o (D D' : I → Prog Q R α) (pre : Prog Q R J)
  (f : J → I) (post : J → α → Prog Q R β), Tabled E o → (∀ i, SameOnTables o (D i) (D' i)) →
  E.law (pre >>= fun y => D (f y) >>= post y) = E.law (pre >>= fun y => D' (f y) >>= post y)
/-- Some algorithm of the usual model, with `q` queries in `d` layers and `h` classical queries, acts on tables as `D` does. This counts
queries and says nothing on cost, since the algorithm is not named: each program with `h` calls meets it, whatever it
computes. A claim on a reduction should name its circuit, as those below do. -/
def IsQuantum [AddCommGroup V] (o : Q → Bool) (code : (x : Q) → R x → V) (q d h : ℕ) (D : I → Prog Q R α) : Prop :=
  ∃ (B : Attacker I Q R α) (e : V ≃+ B.S.V), B.Usual o (fun x r => e (code x r)) q d h ∧
    ∀ i, SameOnTables o (D i) (B.shadow i)
/-- The same for an algorithm that holds private random oracles with the distributions `ν`. An unnamed algorithm may draw
these tables itself, so the count says nothing on them. -/
def IsQuantumWith [AddCommGroup V] (ν : (z : Z) → PMF (W z)) (o : Q → Bool) (code : (x : Q ⊕ Z) → Two R W x → V) (q d h : ℕ)
    (D : I → Prog Q R α) : Prop :=
  ∃ (B : Attacker I (Q ⊕ Z) (Two R W) α) (e : V ≃+ B.S.V), B.Usual (Sum.elim o fun _ => true) (fun x r => e (code x r)) q d h ∧
    ∀ i, SameOnTables o (D i) (aside ν (B.shadow i))

/-! ## Reductions -/
/-- `q` slots in `d` layers with routines that meet `ok`, and at most `n` classical calls that `a` marks on each live branch. -/
def Attacker.Within (B : Attacker J G RG β) (a : G → Bool) (ok : Prog G RG B.S.V → Prop) (q d n : ℕ) : Prop :=
  B.Meets (fun _ => false) ok q d 0 ∧ ∀ j, (B.tree j).Live a B.start n
/-- Each answer to an oracle call is a value that the state fixes, or one answer of an oracle below with the same code. -/
def Forwards (o : Q → Bool) (a : G → Bool) (enc : (x : Q) → R x → V) (code : (y : G) → RG y → V)
    (host : (x : Q) → σ → Prog G RG (R x × σ)) : Prop := ∀ x s, o x → (∃ r, host x s = pure (r, s)) ∨
  ∃ (y : G) (m : RG y → R x), a y ∧ host x s = (fun v => (m v, s)) <$> call y ∧ ∀ v, enc x (m v) = code y v
/-- Code that only prepares the input and reads the output keeps the layers as they are, and adds its own calls. -/
def Around : Prop := ∀ (I J Q α β σ : Type) (R : Q → Type) (A : Attacker I Q R α) (pre : J → Prog Q R (I × σ))
  (post : α → σ → Prog Q R β) o ok q d h n₁ n₂, A.Meets o ok q d h → (∀ j, Law.Calls o (pre j) n₁) →
  (∀ a s, Law.Calls o (post a s) n₂) → (A.around pre post).Meets o ok q d (n₁ + h + n₂) ∧
    ∀ j, Same (pre j >>= fun y => A.shadow y.1 >>= (post · y.2)) ((A.around pre post).shadow j)
/-- **Pointwise code around a quantum adversary.** Its first step, its answers to messages and its last step make at most
`n₁`, `n₂` and `n₃` oracle calls. If it answers each oracle call from at most `k` values of the oracles below, with no draw and
no change of state, then its run on the shadow is the shadow of `A.inside c`, whose routines make `k` calls. If it
forwards, as code that programs points and passes the other queries on does, no query is added. -/
def Serve : Prop := ∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) (A : Attacker I Q R α) (c : Code I R α J RG β)
  o a q d h n₁ n₂ n₃, (∀ j, Law.Spends a (c.first j) n₁ fun y _ => Law.Own o a c.host (A.shadow y.1) y.2 n₂) →
  (∀ r s, Law.Calls a (c.last r s) n₃) → let same := ∀ j, Same (c.run A.shadow j) ((A.inside c).shadow j)
  (∀ k, A.Caps o 1 q d h → Law.Pointwise o a k c.host →
    (A.inside c).Within a (Law.Plain a · k) q d (n₁ + n₂ + n₃ + k * h) ∧ same) ∧
  ∀ enc code, A.Meets o (Known o enc) q d h → Forwards o a enc code c.host →
    (A.inside c).Within a (Known a code) q d (n₁ + n₂ + n₃ + h) ∧ same
/-- The same for a layer with private random oracles. Calls of these oracles count. -/
def Lift : Prop := ∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) (A : Attacker I Q R α) (L : Layer I R α J RG β)
  o a q d h n, let mark := Sum.elim a fun _ : L.Z => true
  L.Own o mark A.shadow n → let same := ∀ j, Same (L.run A.shadow j) (aside L.ν ((A.through L).shadow j))
  (∀ k, A.Caps o 1 q d h → Law.Pointwise o mark k L.host →
    (A.through L).Within mark (Law.Plain mark · k) q d (n + k * h) ∧ same) ∧
  ∀ enc code, A.Meets o (Known o enc) q d h → Forwards o mark enc code L.host →
    (A.through L).Within mark (Known mark code) q d (n + h) ∧ same
/-- The reduction `F` lifts to `A`. For each program `p`, the tree `F p` is the code `c` around `p`, so `c` is `F`'s own code and
runs the adversary once. The circuit `A.inside c` keeps the counts and has the distribution of `F` on the shadow.
The cost of `c` is read from the definition of `F`, so the claim says something on cost only for a named `F`. -/
def Lifts (F : (I → Prog Q R α) → J → Prog G RG β) (A : Attacker I Q R α) (a : G → Bool) (ok : Prog G RG A.S.V → Prop)
    (q d n : ℕ) : Prop := ∃ c : Code I R α J RG β, (∀ p j, F p j = c.run p j) ∧ (A.inside c).Within a ok q d n ∧
  ∀ j, Same (F A.shadow j) ((A.inside c).shadow j)

/-! ## Down to the usual model -/
/-- The count of classical calls holds on all branches once the dead ones are cut. -/
def Trims : Prop := ∀ (I Q α : Type) (R : Q → Type) (B : Attacker I Q R α) a ok q d n b, B.Within a ok q d n →
  (B.trimmed a b n).Meets a ok q d n ∧ ∀ i, Same (B.shadow i) ((B.trimmed a b n).shadow i)
/-- Routines of `j` calls cost `2 j` queries in `2 j` layers, if the answers have one-to-one codes in a finite group. -/
def Unrolls : Prop := ∀ (I Q V α : Type) (R : Q → Type) [Fintype V] [AddCommGroup V] (B : Attacker I Q R α) o c enc j q d h,
  (∀ x, o x → Function.Injective (enc x : R x → V)) → B.Meets c (Law.Plain o · j) q d h →
  (B.unrolled o enc j).Meets c (Once o enc) (2 * j * q) (2 * j * d) h ∧
    ∀ i, SameOnTables o (B.shadow i) ((B.unrolled o enc j).shadow i)
/-- Slots with known values cost no further query. -/
def Pads : Prop := ∀ (I Q α : Type) (R : Q → Type) (B : Attacker I Q R α) o c enc q d h, B.Meets c (Known o enc) q d h →
  (B.padded o enc).Meets c (Once o enc) q d h ∧ ∀ i, SameOnTables o (B.shadow i) ((B.padded o enc).shadow i)
/-- Private oracles with uniform values give way to keyed tables that are uniform on each set of `2 j q + n` points. Such
tables exist on finitely many points only (`Polys`), so a reduction with an infinite private domain needs a PRF. The
count of classical calls is kept in the last clause alone. -/
def Unaided : Prop := ∀ (I Q Z κ α : Type) (R : Q → Type) (W : Z → Type) [∀ z, Fintype (W z)] [∀ z, Nonempty (W z)]
  (B : Attacker I (Q ⊕ Z) (Two R W) α) o j q d n (ω : PMF κ) (tab : κ → (z : Z) → W z), let mark := Sum.elim o fun _ : Z => true
  B.Within mark (Law.Plain mark · j) q d n → Wise ω tab (2 * j * q + n) →
  (B.keyed ω tab).Meets (fun _ => false) (Law.Plain o · j) q d 0 ∧
    (∀ i, SameOnTables o (aside (fun z => unif (W z)) (B.shadow i)) ((B.keyed ω tab).shadow i)) ∧
    ∀ enc, B.Meets mark (Known mark enc) q d n → (B.keyed ω tab).Meets o (Known o fun x => enc (.inl x)) q d n

def Claim : Prop := Mixtures ∧ Born ∧ Replace ∧ Around ∧ Serve ∧ Lift ∧ Trims ∧ Unrolls ∧ Pads ∧ Unaided
end Quantum
