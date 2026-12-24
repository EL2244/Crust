import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.ExpandA.Game
open Common.Hop
noncomputable section
namespace Rime.Estimates.Wide
open Classical Finset Function Common
variable {I Q α Z O β : Type} {R : Q → Type} {V : Z → Type} {VO : O → Type}
abbrev Kept (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Full) V
def widenFull (Γ : Game I R α) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) :
    Game I (Ask.Reply R (ok := ok)) α :=
  let g : (z : Spot ⊕ Γ.Z) → Prog (Spot ⊕ Γ.Z) (Kept Γ.V) (With Γ.V z) :=
    fun | .inl p => .ask (.inl p) fun u => .ret u.1 | .inr z => .ask (.inr z) .ret
  let W := widen Γ ok τ
  .on (laws (fun _ => unif Full) Γ.ν) ((raise (W.first ())).via g) (fun x s => (raise (W.host x s)).via g) fun a s => (raise (W.last a s)).via g
abbrev Apart (V : Z → Type) : Key ⊕ Z → Type := Two (fun _ => Mat) V
def expands : (y : Key ⊕ Z) → Prog (Spot ⊕ Z) (With V) (Apart V y) | .inl rho => expandA shake rho | .inr z => .ask (.inr z) .ret
structure Slots (Γ : Game I R α) (o : Q → Bool) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z))
    (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat) (σ : (z : Γ.Z) → Prog (Key ⊕ Γ.Z) (Apart Γ.V) (Γ.V z)) (w : ℕ) : Prop where
  count : ∀ z, Countable (Γ.V z)
  some : Nonempty Γ.σ
  through : ∀ z, τ z = (σ z).via expands
  law : ∀ (β : Type) (p : Prog Γ.Z Γ.V β), lazy (laws (fun _ => unif Mat) Γ.ν) (p.via σ) (fun _ => none) = lazy Γ.ν p fun _ => none
  asks : ∀ rho s, ∃ back : Mat → R (ask rho), (raise (Γ.host (ask rho) s)).via σ = .ask (.inl rho) (fun A => .ret (back A, s)) ∧ ∀ A, read rho (back A) = A
  plain : ∀ c s, ok c → o c → ∃ (z : Γ.Z) (m : Γ.V z → R c), (raise (Γ.host c s)).via σ = .ask (.inr z) fun r => .ret (m r, s)
  first : Law.Calls Sum.isLeft ((raise (Γ.first ())).via σ) w
  host : ∀ c s, ¬ o c → Law.Calls Sum.isLeft ((raise (Γ.host c s)).via σ) w
  last : ∀ a s, Law.Calls Sum.isLeft ((raise (Γ.last a s)).via σ) w
def Slotted (P : ∀ {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (_ : Q → Bool) (ok : Q → Prop)
    (_ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) (ask : Key → Q) (_ : (rho : Key) → R (ask rho) → Mat) (_ : ℕ)
    (_ : I → Prog (Ask ok) (Ask.Reply R) α), Prop) : Prop :=
  ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o ok τ ask read σ w A, Slots Γ o ok τ ask read σ w → P Γ o ok τ ask read w A
def Hides' : Prop := Slotted fun Γ o ok τ _ _ w A => ∀ (v : Gains) N, v.Bounds (Ask.isOra o) A → Sends (Ask.isOra o) A N →
  let n := 30 * (w * (N + 2))
  Near ((widen Γ ok τ).chance A) ((widenFull Γ ok τ).chance A) (v.hideX 1 n (1 / 2 ^ 1400)) (v.hideE 1 n (1 / 2 ^ 1400))
abbrev Three (VO : O → Type) : Spot ⊕ Key ⊕ O → Type := Two (fun _ => Full) (Apart VO)
abbrev Seen' (VO : O → Type) : Spot ⊕ Key ⊕ O → Type := With (Apart VO)
def byStreams (P : Key → Prop) : (z : Spot ⊕ Key ⊕ O) → Prog (Spot ⊕ Key ⊕ O) (Three VO) (Seen' VO z)
  | .inl p => .ask (.inl p) fun u => .ret u.1
  | .inr (.inl rho) => if P rho then .ask (.inr (.inl rho)) .ret else expandA (fun p => .ask (.inl p) fun u => .ret u.1) rho
  | .inr (.inr z) => .ask (.inr (.inr z)) .ret
def byMatrix (P : Key → Prop) : (z : Spot ⊕ Key ⊕ O) → Prog (Spot ⊕ Key ⊕ O) (Three VO) (Seen' VO z)
  | .inl p => if P p.1 then .ask (.inl p) fun u => .ret u.1
      else .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (fill (ntt (A p.2.1 p.2.2)) u.1)
  | .inr z => .ask (.inr z) .ret
def Swaps : Prop := ∀ (O β : Type) (VO : O → Type) (ν : (z : O) → PMF (VO z)) P (p : Prog (Spot ⊕ Key ⊕ O) (Seen' VO) β),
  let μ := laws (fun _ : Spot => unif Full) (laws (fun _ : Key => unif Mat) ν)
  lazy μ (p.via (byStreams P)) (fun _ => none) = lazy μ (p.via (byMatrix P)) fun _ => none
def Exact : Prop := Slotted fun {I _ α R} Γ _ ok τ ask read _ A => (widenFull Γ ok τ).chance A = Γ.chance ((narrow I R α ok ask read).run A)
def Off (bad : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Off bad (k b) | .ask x k => ¬ bad x ∧ ∀ r, Off bad (k r)
structure Homed {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (c : Homes V) (home : Key → Z) (put : ∀ rho, Mat → V (home rho))
    (get : ∀ rho, V (home rho) → Mat) : Prop where
  (at' : ∀ rho, c (home rho) = some (rho, put rho)) (only : ∀ z x, c z = some x → z = home x.1)
  (back : ∀ rho A, get rho (put rho A) = A) (law : ∀ rho, (unif Mat).map (put rho) = ν (home rho))
end Rime.Estimates.Wide
