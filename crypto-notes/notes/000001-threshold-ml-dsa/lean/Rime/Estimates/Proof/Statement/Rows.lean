import Common.Hops.Statement.LastCall
import Rime.Estimates.Proof.Statement.Terms
/-! # Suites 7 and 11: what a row of a solver says

A row names a solver's layer, the data that its routine reads at an oracle call with their cap, its calls for one
call, and its own calls for each move. Gates and time are not counted. Private random functions and access to the data
in superposition are taken as given. A quantum program is chosen after the instance of its problem. Solver has the
weaker form of Common.Hop.Solver, which asks nothing of the private functions, and Flat says apart from it that they
are uniform. -/
noncomputable section
namespace Rime.Estimates.Bound
open Classical Function Shared.Games Common Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
/-- Some routine for an oracle call has a path that calls y. -/
def Reached {Y : Type} {U : Y → Type} (o : Q → Bool) (ans : T → (x : Q) → Prog Y U (R x)) (y : Y) : Prop :=
  ∃ t x, o x ∧ ¬ Law.Calls (fun z => decide (z = y)) (ans t x) 0
/-- The solver F is the run of the layer L. Its routine for an oracle call reads the data alone and makes at most k calls.
Around a quantum adversary A it is the quantum program A.wrap, with A's quantum calls and layers, data that meet fits,
and at most w (N + 2) + k h classical calls that go to private functions or that o' marks. Its other calls, such as queries to sign or to decapsulate, are not
in this count. If adds holds, a routine makes at most one call of the problem's oracle,
and the program has the law of one in the usual model, which adds answers into a register, with 2 k - 1 calls for a
call and layers for a layer. This part holds for each code by type that meets ok and is one to one on the answers that
occur. -/
def Solver (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (k w : ℕ) (adds : Prop) (ok : Clause := fun _ _ _ => True) : Prop :=
  let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ ans c, c 1 = k ∧ L.Reads o o' data ans c ∧
  (adds → ∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) 1) ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    (∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (w * (N + 2)) ∧
      (P.tree ()).Live m A.start (w * (N + 2) + k * h)) ∧
    (adds → ∀ code : (β : Type) → β → A.S.V, ok _ code → (∀ x, o x → Injective (code (R x))) →
      (∀ y, Reached o ans y → Injective (code (Two R' L.V y))) → A.Usual o (fun x => code (R x)) q d h →
      ∃ (B : Quantum.Attacker Unit (Q' ⊕ L.Z) (Two R' L.V) α') (e : A.S.V ≃+ B.S.V) (side : ∀ z, L.V z → A.S.V),
        let enc := Hop.codes (fun y => code (R' y)) side
        (∀ y, Reached o ans y → m y ∧ Injective (enc y)) ∧
        B.Meets (fun _ => false) (Once (decide <| Reached o ans ·) fun y r => e (enc y r)) ((2 * k - 1) * q) ((2 * k - 1) * d) 0 ∧
        Alike (B.tree ()).skel (P.tree ()).skel ∧
        (∀ N, Sends o (fun j => (A.tree j).skel) N → Law.Calls m (B.tree ()).skel (w * (N + 2) + k * h)) ∧
        (∀ (σ : Type) (host : ∀ y, σ → PMF (Two R' L.V y × σ)) t, Still m host →
          lawWith host (B.shadow ()) t = lawWith host (P.shadow ()) t) ∧
        ∀ (ν : ∀ y, PMF (Two R' L.V y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
          lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (P.shadow () >>= K) (fun _ => none) true)
/-- The box keeps no whole table and at most k written points. -/
def Written (k : ℕ) (d : Option Constants.Table × Rest.Core.Cover) : Prop := d.1 = none ∧ {y | d.2 y ≠ none}.encard ≤ k
/-- At most k cells are set. -/
def Cells {P : Type} {V : P → Type} (k : ℕ) (d : (p : P) → Option (V p)) : Prop := {p | d p ≠ none}.encard ≤ k

/-- For N moves the solver makes at most n N calls of its problem's oracle. -/
def Asks (F : (I → Prog Q R α) → I' → Prog Q' R' α') (o : Q → Bool) (n : ℕ → ℕ) : Prop :=
  ∀ A N, Sends o A N → ∀ i, Law.Calls (fun _ => true) (F A i) (n N)
/-- Each law is uniform on a finite type. -/
def Flat {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Prop := ∀ z, ∃ (_ : Fintype (V z)) (_ : Nonempty (V z)), ν z = unif (V z)
end Rime.Estimates.Bound
