import Quantum.Proof.BaseServe
import Rime.Mldsa87.Proof.Gains
import Rime.Mldsa87.Proof.HashBytes.Plan
import Rime.Mldsa87.Proof.HashBytes.WideSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Keygen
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
  let n := 56 * (w * (N + 2))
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
def Plants : Prop := ∀ G (T : Signer G) c C' ld r (A : Attacker T), (∀ x, Countable (T.A x)) →
  (dealtGame T c C').chance ((toDealt T C' ld r).run ((toMat T).run A)) = (dealtGame T c C').chance ((planted T C' ld r).run A)
def Slotting : Prop := ∀ G (T : Signer G) C' ld w l, Keygen.Fit T C' ld w → Whole.Ending l → ∀ (C : Whole.Coding T) whole,
  ∃ σ, Slots (Whole.game C whole l) Whole.Ask.isOra (Bare C) (bytes C) (.hash <| .a ·) (fun _ A => A) σ (work G w)
def Passing : Prop := ∀ G (T : Signer G),
  (∀ (C : Whole.Coding T) whole A (v : Gains) (g : More) N, Sends (hashes C) A N → let B := (toWide C whole).run A
    Sends mark B N ∧ (v.Bounds (hashes C) A → (v.under (weight whole) 0).Bounds mark B) ∧
    (g.Bounds (hashes C) A → (g.under (weight whole) 0).Bounds mark B) ∧ (g.Marks (hashes C) A → (g.under (weight whole) 0).Marks mark B)) ∧
  (∀ (A : Attacker T) (v : Gains) N, Sends mark A N → let B := (toMat T).run A
    Sends Call.isOra B N ∧ (v.Bounds mark A → (v.under (· + 1) 0).Bounds Call.isOra B)) ∧
  ∀ C' ld w r A (v : Gains) (g : More) N, Keygen.Fit T C' ld w → Sends mark A N →
    let B := (planted T C' ld r).run A; let c := (max · (width G)); let n := (w + 1) * (N + 2)
    Sends Dealt.Call.isOra B (N + 2) ∧ (v.Bounds mark A → (v.under c n).Bounds Dealt.Call.isOra B) ∧
    (g.Bounds mark A → (g.under c n).Bounds Dealt.Call.isOra B) ∧ (g.Marks mark A → (g.under c n).Marks Dealt.Call.isOra B)
def Commutes : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) whole (A : Both C), (Whole.toTyped C whole).run
  ((narrow _ Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A).run A) = (toMat T).run ((toWide C whole).run A)
def Joins : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) whole l c C' ld w (A : Both C) (v : Gains) N rest more,
  Whole.Served C w → Keygen.Fit T C' ld w → Whole.Ending l → Pos v → v.Bounds (hashes C) A → Sends (hashes C) A N →
  let B := (toWide C whole).run A; let D := (toMat T).run B
  (Whole.typed l).chance D ≤ (game T c).chance D + more →
  (∀ r, (dealtGame T c C').chance ((planted T C' ld r).run B) ≤ rest ((planted T C' ld r).run B)) →
  (both C whole l).chance A ≤ terms C whole w c C' ld A v N rest more
end Rime.Mldsa87.Wide
