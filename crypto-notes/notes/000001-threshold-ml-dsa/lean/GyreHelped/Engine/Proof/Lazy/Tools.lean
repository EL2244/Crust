import Quantum.Proof.BuiltTableWhole
import Common.Tools.Same
import Common.Tools.Prog
import Common.Tools.Calls
import Common.Tools.Mean
/-! # From a table drawn whole to cells read on demand -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Function Common
open Quantum (fixSide)
variable {Q G Z α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

theorem fix_bind (g : (z : Z) → V z) (p : Prog (G ⊕ Z) (Two RG V) α) (f : α → Prog (G ⊕ Z) (Two RG V) β) :
    fixSide g (p >>= f) = fixSide g p >>= fun a => fixSide g (f a) := Quantum.fixSide_bind g p f
theorem fix_map (g : (z : Z) → V z) (f : α → β) (p : Prog (G ⊕ Z) (Two RG V) α) :
    fixSide g (f <$> p) = f <$> fixSide g p := Quantum.fixSide_map g f p
/-- A program that reads no cell is itself on any cells. -/
theorem fix_via (g : (z : Z) → V z) (p : Prog G RG α) :
    fixSide g (p.via fun x => call (R := Two RG V) (.inl x)) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem via_reads (p : Prog G RG α) : (p.via fun x => call (R := Two RG V) (.inl x)).Calls Sum.isRight 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem bind_congr_leaves {P : α → Prop} {c : Prog G RG α} (h : Leaves P c) {f f' : α → Prog G RG β}
    (e : ∀ a, P a → f a = f' a) : c >>= f = c >>= f' := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
/-- A host that reads cells is, on fixed cells, the host `h`, along states that keep `I`. -/
theorem fix_serve (g : (z : Z) → V z) {lz : (x : Q) → σ → Prog (G ⊕ Z) (Two RG V) (R x × σ)}
    {h : (x : Q) → σ → Prog G RG (R x × σ)} {I : σ → Prop} (e : ∀ x s, I s → fixSide g (lz x s) = h x s)
    (k : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (A : Prog Q R α) {s : σ} (hs : I s) :
    fixSide g (A.serve lz s) = A.serve h s := by
  induction A generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b hs)
  | ask x f ih =>
    refine (fix_bind g (lz x s) _).trans ?_
    rw [e x s hs]
    exact bind_congr_leaves (k x s hs) fun r hr => ih r.1 hr
/-- **Cells on demand.** Let a table be its cells and a rest. If code on fixed cells is the program on each table with these cells,
then the code with cells drawn when first read has the distribution of the program on a uniform table. -/
theorem same_cells {T F : Type} [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [Fintype T] [Nonempty T] [Fintype F]
    [Nonempty F] (e : ((z : Z) → V z) × F ≃ T) (P : T → Prog G RG α) (c : Prog (G ⊕ Z) (Two RG V) α)
    (hc : ∀ g f, fixSide g c = P (e (g, f))) : (aside (fun z => unif (V z)) c).Same (sample (unif T) >>= P) := by
  refine .trans ?_ (Prog.Same.sample_unif_equiv e P)
  rw [unif_prod]
  refine .trans ?_ (Prog.Same.sample_pair (unif ((z : Z) → V z)) (unif F) fun g f => P (e (g, f)))
  refine .trans (Prog.Same.symm (Quantum.same_whole (i := inferInstance) c)) ?_
  refine Prog.Same.sample_right _ fun g _ => ?_
  simp only [← hc]
  exact (Prog.Same.sample_const _ _).symm
theorem same_aside (ν : (z : Z) → PMF (V z)) {p p' : Prog (G ⊕ Z) (Two RG V) α} (e : p.Same p') :
    (aside ν p).Same (aside ν p') := Quantum.aside_congr ν e
end GyreHelped.Engine.Lazy
