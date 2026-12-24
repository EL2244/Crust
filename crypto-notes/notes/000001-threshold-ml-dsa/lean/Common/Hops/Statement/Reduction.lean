import Common.Hops.Statement.Solver
import Common.Hops.Statement.Circuits
import Quantum.Lift.Statement.Lift
/-! # A reduction, read as a quantum algorithm

`Reduction` says that a reduction is the run of a layer, names the routine that answers oracle calls, the data that it reads
and the types of its private oracles, and counts calls. Around a quantum adversary the reduction is, first, an explicit
quantum program: the adversary's own registers, operations, slots and layers, with the routine run in superposition.
It is, second, an algorithm of the usual model, in which a slot adds one answer of one oracle. `Circuits` defines it.

Calls are counted, and work is not. The layer's steps (`first`, its answers to messages, `last`) and the routine are
arbitrary code, so a reader checks them in the reduction's text, or a statement over `Cost` counts their steps. A reader
also checks the list of types and the rule `L.V` that gives each point its type, since that rule is code too. Data are
read at the called point (quantum-accessible memory). The counts take the calls below that `o'` marks and the calls of private
oracles together. Other calls below, such as queries to sign or to decapsulate, are not counted. -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum
variable {I Q α I' Q' α' Z T G : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The answers to the calls that `o` marks have a bounded size. -/
def Small (o : Q → Bool) (R : Q → Type) : Prop := ∃ M, ∀ x, o x → Nonempty (R x ↪ Fin M)
/-- Each private oracle is uniform on one of the listed types. The choice of type may depend on the point in any way, and so carry
up to `log₂` of the list's length in bits of advice at each point. -/
def Uniform (ν : (z : Z) → PMF (V z)) (kinds : List Type) : Prop := Flat ν ∧ ∀ z, V z ∈ kinds
/-- One code for each type, which is one to one on the answers to marked calls. -/
def Codes (o : Q → Bool) (R : Q → Type) (code : (β : Type) → β → G) : Prop := ∀ x, o x → Injective (code (R x))
/-- The circuit `C` is of the usual model, with `q` quantum calls in `d` layers and `h` classical calls, and it acts as `D` once its
private oracles are drawn. It writes answers by `code` and `side`, which are one to one. -/
def Algorithm [AddCommGroup G] (ν : (z : Z) → PMF (V z)) (o' : Q' → Bool) (code : (β : Type) → β → G) (side : (z : Z) → V z → G)
    (q d h : ℕ) (D : I' → Prog Q' R' α') (C : Quantum.Attacker I' (Q' ⊕ Z) (Two R' V) α') : Prop :=
  Codes o' R' code ∧ (∀ z, Injective (side z)) ∧ ∃ e : G ≃+ C.S.V,
    C.Usual (Sum.elim o' fun _ => true) (fun y r => e (codes (fun y => code (R' y)) side y r)) q d h ∧
    ∀ i, SameOnTables o' (D i) (aside ν (C.shadow i))

/-- The reduction `F` is the run of `L`. It answers a marked call by `ans` on its data, with at most `k` calls, no draw and no
change of state. Take an adversary with `q` quantum calls in `d` layers, `h` classical calls and `N` messages. Then `F` has the
distribution of the quantum program `A.wrap x`, whose data meet `fits` and which makes at most `n` classical calls, and the
circuit `general` runs it in the usual model, under some group and code of the answers, with `2 k` calls for each of the adversary's. If the adversary is itself of the
usual model, with one one-to-one code for each type of answer, one of the three `circuits` does so with `c` calls, over a wider group that keeps the adversary's codes. -/
def Reduction (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (kinds : List Type)
    (k w c : ℕ) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ (∀ s x, o x → L.host x s = (·, s) <$> ans (data s) x) ∧ (∀ t x, o x → Law.Plain m (ans t x) k) ∧
  Uniform L.ν kinds ∧ Small o R ∧ Small o' R' ∧
  ∀ (A : Quantum.Attacker I Q R α) q d h N, Sends o A.shadow N → let n := w * (N + 2) + k * h
    (A.Caps o 1 q d h → (∀ i, let x := L.wrap fits ans data i
      Same (F A.shadow i) (aside L.ν ((A.wrap x).shadow ())) ∧ (A.wrap x).Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧
      x.Counted o o' A.shadow (w * (N + 2)) ∧ ((A.wrap x).tree ()).Live m A.start n) ∧
      ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (code : (β : Type) → β → G) (side : (z : L.Z) → L.V z → G), ∀ b,
        Algorithm L.ν o' code side (2 * k * q) (2 * k * d) n (F A.shadow)
          (general L o' A b n k (codes (fun y => code (R' y)) side))) ∧
    ∀ code : (β : Type) → β → A.S.V, Codes o R code → A.Usual o (fun x => code (R x)) q d h →
      ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (code' : (β : Type) → β → A.S.V × G)
        (side : (z : L.Z) → L.V z → A.S.V × G), (∀ x, o x → ∀ r, code' (R x) r = (code (R x) r, 0)) ∧
        ∀ b, ∃ C ∈ circuits L o' (Widen.padded G A) b n k (codes (fun y => code' (R' y)) side),
          Algorithm L.ν o' code' side (c * q) (c * d) n (F A.shadow) C

/-- The layer answers each marked call by a value, or by the answer to one call. -/
def Forwards (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) : Prop := ∀ x s, o x → (∃ r, L.host x s = .ret (r, s)) ∨
  ∃ (y : Q' ⊕ L.Z) (e : Two R' L.V y = R x), Sum.elim o' (fun _ => true) y = true ∧ L.host x s = .ask y fun r => .ret (cast e r, s)
/-- How a layer is shown to be a reduction. Its routine weighs `c`, and each step makes at most `w` calls and keeps the data
under `fits`. A slot of the adversary then costs `2 k` calls in general, `2 k - 1` if routines end by adding, and one call if
the layer forwards. -/
def Reduces : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) [Nonempty α'] (L : Layer I R α I' R' α') o o'
  (data : L.σ → T) fits ans kinds c Inv w m, L.Reads o o' data ans c → L.Steps o (Sum.elim o' fun _ => true) Inv w →
  (∀ s, Inv s → fits (data s)) → Uniform L.ν kinds → Small o R → Small o' R' →
  2 * c 1 ≤ m ∨ (Added o o' ans (c 1) ∧ 2 ≤ c 1 ∧ 2 * c 1 - 1 ≤ m) ∨ (Forwards L o o' ∧ 1 ≤ m) →
  Reduction L o o' L.run data fits ans kinds (c 1) w m
/-- An adversary's group of answers may be widened at no cost. -/
def Widens : Prop := ∀ (I Q α G : Type) (R : Q → Type) [Fintype G] [AddCommGroup G] (A : Quantum.Attacker I Q R α),
  (Widen.padded G A).shadow = A.shadow ∧
    ∀ o enc q d h, A.Usual o enc q d h → (Widen.padded G A).Usual o (fun x r => (enc x r, 0)) q d h
/-- If answers are small, each adversary whose routines make one call acts as one of the usual model, with a code as
`Reduction` asks, at twice the calls. So such codes and adversaries exist. -/
def Usually : Prop := ∀ (I Q α : Type) (R : Q → Type) (A : Quantum.Attacker I Q R α) o q d h, Small o R → A.Caps o 1 q d h →
  ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (code : (β : Type) → β → G), Codes o R code ∧
    let B := A.unrolled o (fun x => code (R x)) 1
    B.Usual o (fun x => code (R x)) (2 * q) (2 * d) h ∧ ∀ i, SameOnTables o (A.shadow i) (B.shadow i)
end Common.Hop
