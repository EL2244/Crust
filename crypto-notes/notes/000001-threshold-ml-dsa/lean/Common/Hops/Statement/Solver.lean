import Common.Hops.Statement.LastCall
/-! # Codes of answers, and a weaker form of a reduction

`Solver` is a weaker form of `Reduction` (the file of that name), and some claims and proofs use it. -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum
section
variable {Q Q' Z T : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- For each code by type, some codes of private answers make the routines `Sorted` at `j`. -/
def Coded (o : Q → Bool) (o' : Q' → Bool) (ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)) (j : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (code : (β : Type) → β → G), ∃ side : (z : Z) → V z → G,
    ((∀ x, o x → Injective (code (R x))) → ∀ z, Injective (code (V z)) → Injective (side z)) ∧
    Sorted o o' (fun x => code (R x)) (fun y => code (R' y)) side ans j
end
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
/-- Some routine for a call has a path that calls y. -/
def Reached {Y : Type} {U : Y → Type} (o : Q → Bool) (ans : T → (x : Q) → Prog Y U (R x)) (y : Y) : Prop :=
  ∃ t x, o x ∧ ¬ Law.Calls (fun z => decide (z = y)) (ans t x) 0
/-- A weaker form, which hides the routine and asks nothing of private oracles. Its clause under `adds` holds emptily if
the cells that routines reach fit no code in the adversary's group, and a private cell may hold advice of any size.

The reduction F is the run of L. Its routine reads data alone and makes at most k calls. Around a quantum adversary it
is a quantum program P with that adversary's quantum calls and layers, whose data meet fits and which makes at most
w (N + 2) + k h classical calls that go to private oracles or that o' marks. Its other calls, such as queries to sign or to decapsulate, are not in this count.
If adds holds, a routine makes at most one call of the problem's hash, and P has the distribution
of a program B of the usual model with 2 k - 1 calls a slot and layers a layer. This holds for each code by type that is
one to one on the adversary's answers and on the cells that routines reach. B adds the answers of the problem's hash by
the adversary's own code, through e. B keeps P's count of classical calls if the cap on messages holds on all branches. -/
def Solver (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (k w : ℕ) (adds : Prop) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ ans c, c 1 = k ∧ L.Reads o o' data ans c ∧
  (adds → ∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) 1) ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    (∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (w * (N + 2)) ∧
      (P.tree ()).Live m A.start (w * (N + 2) + k * h)) ∧
    (adds → ∀ code : (β : Type) → β → A.S.V, (∀ x, o x → Injective (code (R x))) →
      (∀ y, Reached o ans y → Injective (code (Two R' L.V y))) → A.Usual o (fun x => code (R x)) q d h →
      ∃ (B : Quantum.Attacker Unit (Q' ⊕ L.Z) (Two R' L.V) α') (e : A.S.V ≃+ B.S.V) (side : ∀ z, L.V z → A.S.V),
        let enc := codes (fun y => code (R' y)) side
        (∀ y, Reached o ans y → m y ∧ Injective (enc y)) ∧
        B.Meets (fun _ => false) (Once (decide <| Reached o ans ·) fun y r => e (enc y r)) ((2 * k - 1) * q) ((2 * k - 1) * d) 0 ∧
        Alike (B.tree ()).skel (P.tree ()).skel ∧
        (∀ N, Sends o (fun j => (A.tree j).skel) N → Law.Calls m (B.tree ()).skel (w * (N + 2) + k * h)) ∧
        (∀ (σ : Type) (host : ∀ y, σ → PMF (Two R' L.V y × σ)) t, Still m host →
          lawWith host (B.shadow ()) t = lawWith host (P.shadow ()) t) ∧
        ∀ (ν : ∀ y, PMF (Two R' L.V y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
          lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (P.shadow () >>= K) (fun _ => none) true)
/-- Each private oracle is uniform on a finite type. The type may depend on the point, and so carry advice. -/
def Flat {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Prop := ∀ z, ∃ (_ : Fintype (V z)) (_ : Nonempty (V z)), ν z = unif (V z)
/-- For each code by type, some codes of private answers, one to one as in Coded, make the routines end by adding at j. -/
def Added {Z : Type} {V : Z → Type} (o : Q → Bool) (o' : Q' → Bool) (ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)) (j : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (code : (β : Type) → β → G), ∃ side : (z : Z) → V z → G,
    ((∀ x, o x → Injective (code (R x))) → ∀ z, Injective (code (V z)) → Injective (side z)) ∧
    Adds o o' (fun x => code (R x)) (fun y => code (R' y)) side ans j
end Common.Hop
