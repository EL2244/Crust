import Quantum.Proof.BuiltTableTop
import Quantum.Proof.BuiltSame
import Common.Prog
import Common.Oracle
/-! # Tables drawn whole, for a reduction with no other oracle of its own -/
noncomputable section
namespace Quantum
open Classical Common Function
variable {I Q G Z Z₁ α β σ : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {V : Z → Type} {V₁ : Z₁ → Type}

theorem fixSide_map (g : (z : Z₁) → V₁ z) (f : α → β) (p : Prog (G ⊕ Z₁) (Two RG V₁) α) :
    fixSide g (f <$> p) = f <$> fixSide g p := fixSide_bind g p _
theorem fixSide_up (g : (z : Z₁) → V₁ z) (p : Prog G RG α) : fixSide g (up p) = p := by
  induction p with
  | ret y => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c f ih => exact congrArg (Prog.ask c) (funext ih)
theorem fixSide_serve (g : (z : Z₁) → V₁ z) (h : (x : Q) → σ → Prog (G ⊕ Z₁) (Two RG V₁) (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixSide g (p.serve h s) = p.serve (fun x s => fixSide g (h x s)) s := by
  induction p generalizing s with
  | ret y => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x f ih => simp only [Prog.serve, fixSide_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- Answers all own calls from g. -/
def fixAll (g : (z : Z₁) → V₁ z) : (c : G ⊕ Z₁) → Prog (G ⊕ Z) (Two RG V) (Two RG V₁ c)
  | .inl y => call (R := Two RG V) (.inl y)
  | .inr z => .ret (g z)
theorem thru_fixAll (g : (z : Z₁) → V₁ z) (p : Prog (G ⊕ Z₁) (Two RG V₁) α) :
    thru (fixAll (V := V) g) p = up (fixSide g p) := by
  induction p with
  | ret y => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c f ih =>
    rcases c with y | z
    exacts [congrArg (Prog.ask _) (funext ih), ih _]
/-- Built.whole, where the tables are the only own oracles. -/
theorem Built.whole_one [IsEmpty Z] [Fintype Z₁] {i : DecidableEq Z₁} [∀ z, Fintype (V₁ z)] [∀ z, Nonempty (V₁ z)]
    {ν : (z : Z) → PMF (V z)} {T : Type} {fits : T → Prop} {ans : T → (x : Q) → Prog (G ⊕ Z₁) (Two RG V₁) (R x)}
    {o : Q → Bool} {a : G → Bool} {k k' n : ℕ} {P : C → Prop} {view : C → I → Prog Q R α} {F : C → Prog G RG β}
    {F' : ((z : Z₁) → V₁ z) → C → Prog G RG β} (hpl : ∀ t x, o x → Law.Plain (Sum.elim a fun _ => true) (ans t x) k')
    (b : ∀ g, Built ⟨Z, V, ν, T, fits, fun t x => up (fixSide g (ans t x))⟩ o a k n P view (F' g))
    (hF : ∀ c, Same (F c) (.draw (unif ((z : Z₁) → V₁ z)) fun g => F' g c)) :
    Built ⟨Z₁, V₁, fun z => unif (V₁ z), T, fits, ans⟩ o a k' (n + Fintype.card Z₁) P view F := by
  refine Built.drawn (K' := ⟨Z₁, V₁, fun z => unif (V₁ z), T, fits, ans⟩) (fix := fixAll) (ν := ν)
    (lift := fun | .inl y => call (R := Two RG V₁) (.inl y) | .inr z => isEmptyElim z)
    (read := readOn (fun z => call (R := Two RG V₁) (.inr z)) Finset.univ.toList (Classical.arbitrary _))
    (fun g c => by rcases c with y | z; exacts [rfl, isEmptyElim z])
    (fun g => thru_readOn (fun _ => rfl) _ _ fun z => .inl (by simp)) (fun p => ?_)
    (fun | .inl _ => calls_call _ | .inr z => isEmptyElim z)
    (by rw [← Finset.card_univ, ← Finset.length_toList]; exact calls_readOn (fun _ => calls_call _) _ _) hpl
    (fun g => by simpa only [Keeps.at, thru_fixAll] using b g) hF
  simp only [thru_fixAll, aside_up]
  exact same_whole (i := i) p
end Quantum
