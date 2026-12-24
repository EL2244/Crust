import Rime.Mldsa87.Statement.Claims
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {G : Setting} {T : Signer G}
def Zero : (z : Ora T) → z.Ans → Prop
  | .h (.pad _), r => ∃ k, k.val = 0 ∧ r k = 0
  | .h (.dealDraw _ (.opening _)), r => r = 0
  | .h (.image ..), r => ∃ k, r.2 k = 0
  | .h (.box ..), r => 0 < G.width ∧ ∀ k, k.val < 32 → r k = 0
  | _, _ => False
structure Face.Marks (Φ : Face T) (watch : Φ.Z → Bool) (rare : (z : Φ.Z) → Set (Φ.V z)) : Prop where
  mass : ∀ z, watch z → (Φ.ν z).toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 256)
  count : ∀ z, Law.Calls watch (Φ.text z) 1
  link : ∀ z, (∀ r, ¬ Zero z r) ∨
    ∃ (y : Φ.Z) (m : Φ.V y → z.Ans), Φ.text z = .ask y (fun r => .ret (m r)) ∧ watch y ∧ ∀ r, Zero z (m r) → r ∈ rare y
def Marked : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Faces fun Φ : Face (signer ρ W) => ∃ watch rare, Φ.Marks watch rare
def Work : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, let w := work (setting ρ W) (Share.work ρ)
  Law.Calls (fun _ => true) (setup (W := W)) w ∧ (∀ x y s, Law.Calls (fun _ => true) (answer (W := W) x y s) w) ∧
  ∀ k least weak f s, Law.Calls (fun _ => true) (final (W := W) k least weak f s) w
inductive Until {Z β : Type} {V : Z → Type} (bad : (z : Z) → V z → Prop) : Prog Z V β → Prog Z V β → Prop
  | ret (a) : Until bad (.ret a) (.ret a)
  | draw {γ : Type} (p : PMF γ) (k k') : (∀ b, Until bad (k b) (k' b)) → Until bad (.draw p k) (.draw p k')
  | ask (z) (k k') : (∀ r, ¬ bad z r → Until bad (k r) (k' r)) → Until bad (.ask z k) (.ask z k')
def Alike : Prop := ∀ (ρ : Row) (W : World ρ.n) e y s, Until Zero (answer (W := W) ⟨false, e⟩ y s) (answer ⟨true, e⟩ y s)
end Rime.Mldsa87.MaskedForm.Model
