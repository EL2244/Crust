import Common.Hops.Statement.Boxes
import Quantum.Statement.Shadow
/-! # Routines whose last call is added to the answer: 2 j - 1 calls in the usual model

`Quantum.Unroll` makes each call of a routine and erases it again. If call number j only adds its code to a value that
the earlier answers fix, it needs no erasing. The bound needs j ≥ 2, so a routine that forwards one call pays three by
this route. The unrolled program is shown to exist. Its operations are those that the proof builds. -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum
variable {I Q α I' Q' α' T G : Type} {R : Q → Type} {R' : Q' → Type} [AddCommGroup G]
/-- The routine draws nothing and makes at most n marked calls. A call made with n = 1 left adds its code to a fixed value. -/
def Ends (o : Q → Bool) (enc : (x : Q) → R x → G) : Prog Q R G → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask x k, n => o x ∧ if n = 1 then ∃ b, ∀ r, k r = .ret (b + enc x r) else 1 < n ∧ ∀ r, Ends o enc (k r) (n - 1)
/-- Unroll at 2 j - 1 calls a slot and layers a layer, with codes in the group of the adversary's own answers. -/
def UnrollLast : Prop := ∀ (I Q α : Type) (R : Q → Type) (A : Quantum.Attacker I Q R α) o o' (j q d h : ℕ)
  (enc : (x : Q) → R x → A.S.V), 2 ≤ j → (∀ x, o x → Injective (enc x)) → mass A.start = 1 →
  (∀ i, (A.tree i).Caps o' (Ends o enc · j) q d h) →
  ∃ (B : Quantum.Attacker I Q R α) (e : A.S.V ≃+ B.S.V), mass B.start = 1 ∧
    (∀ i, (B.tree i).Caps o' (Once o fun x r => e (enc x r)) ((2 * j - 1) * q) ((2 * j - 1) * d) h) ∧
    (∀ i, Alike (B.tree i).skel (A.tree i).skel) ∧
    ∀ i (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) t, Still o host →
      lawWith host (B.shadow i) t = lawWith host (A.shadow i) t
variable {Z : Type} {V : Z → Type} (o : Q → Bool) (o' : Q' → Bool) (enc : (x : Q) → R x → G) (enc' : (y : Q') → R' y → G)
  (side : (z : Z) → V z → G) (ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)) (j : ℕ)
/-- The codes of calls below and of private calls. -/
def codes : (y : Q' ⊕ Z) → Two R' V y → G | .inl y => enc' y | .inr z => side z
/-- Each routine, read through the caller's code, ends by adding. -/
def Adds : Prop := ∀ t x, o x → Ends (Sum.elim o' fun _ => true) (codes enc' side) (enc x <$> ans t x) j
/-- Each routine forwards its call with the same code, or ends by adding on private calls alone. -/
def Sorted : Prop := ∀ t x, o x → (∃ (y : Q') (m : R' y → R x), o' y ∧ ans t x = .ask (.inl y) (fun r => .ret (m r)) ∧ ∀ r, enc x (m r) = enc' y r) ∨
  Ends (onSide fun _ => true) (codes enc' side) (enc x <$> ans t x) j
/-- Sorted gives Adds, and both pass through a layer that is Sorted. A reduction that `Adds` is a quantum program of the usual
model with 2 j - 1 calls a slot. It has the reduction's distribution at each host that keeps still, and so, by the last line, in each
game whose calls are all answered from random tables, as those of MLWE, SelfTargetMSIS and MSIS are. The second part asks a
one-to-one code for every private cell, so it says nothing for a layer with an infinite cell or a cell larger than the
group of answers. `Reduction` widens the group first. -/
def Lasts : Prop :=
  (∀ (Q Q' Z T G : Type) (R : Q → Type) (R' : Q' → Type) (V : Z → Type) [AddCommGroup G] o o' (enc : (x : Q) → R x → G) enc' side
    (ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)) j, 1 ≤ j → Sorted o o' enc enc' side ans j →
    Adds o o' enc enc' side ans j ∧ ∀ (Q'' Z' T' : Type) (R'' : Q'' → Type) (V' : Z' → Type) o'' enc'' side'
      (ans' : T' → (y : Q') → Prog (Q'' ⊕ Z') (Two R'' V') (R' y)),
      let both := fun (t : T × T') x => (ans t.1 x).via (readsBoth ans' t.2)
      (Adds o' o'' enc' enc'' side' ans' j → Adds o o'' enc enc'' (codes side side') both j) ∧
      (Sorted o' o'' enc' enc'' side' ans' j → Sorted o o'' enc enc'' (codes side side') both j)) ∧
  ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' (data : L.σ → T) ans c fits i
    (A : Quantum.Attacker I Q R α) enc enc' side (j q d h : ℕ), L.Reads o o' data ans c → Adds o o' enc enc' side ans j →
    2 ≤ j → (∀ y, Sum.elim o' (fun _ => true) y = true → Injective (codes enc' side y)) → A.Usual o enc q d h →
    let W := A.wrap (L.wrap fits ans data i); let mark := Sum.elim o' fun _ : L.Z => true
    ∃ (B : Quantum.Attacker Unit (Q' ⊕ L.Z) (Two R' L.V) α') (e : A.S.V ≃+ B.S.V),
      B.Meets (fun _ => false) (Once mark fun y r => e (codes enc' side y r)) ((2 * j - 1) * q) ((2 * j - 1) * d) 0 ∧
      Alike (B.tree ()).skel (W.tree ()).skel ∧ (∀ (σ : Type) (host : (y : Q' ⊕ L.Z) → σ → PMF (Two R' L.V y × σ)) t,
        Still mark host → lawWith host (B.shadow ()) t = lawWith host (W.shadow ()) t) ∧
      ∀ [∀ y, Countable (Two R' L.V y)] (ν : (y : Q' ⊕ L.Z) → PMF (Two R' L.V y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
        lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (W.shadow () >>= K) (fun _ => none) true
end Common.Hop
