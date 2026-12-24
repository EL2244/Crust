import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.Adaptive.MoveBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (cs : Finset (Fin ρ.n) × Fin ρ.n)

theorem back_mvSent (m : Message ρ W) : backSent cs (mvSent cs m) = m := by cases m <;> rfl

section
variable {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : (x : Q) → Prog Q' R' (R x))
theorem via_via (p : Prog Q R β) (g' : (z : Q') → Prog Q'' R'' (R' z)) : (p.via g).via g' = p.via fun z => (g z).via g' := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind g' (g z) _).trans (congrArg _ (funext ih))
theorem via_each {n : ℕ} (p : Fin n → Prog Q R β) : (each n p).via g = each n fun i => (p i).via g := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Hop.via_bind ..).trans (congrArg _ (funext fun _ => (Hop.via_bind ..).trans (congrArg (· >>= _) (ih _))))
theorem via_sample (p : PMF β) : (sample p : Prog Q R β).via g = sample p := rfl
theorem via_ite (c : Prop) [Decidable c] (p q : Prog Q R β) : (if c then p else q).via g = if c then p.via g else q.via g := by
  split <;> rfl
theorem via_elim (o : Option α) (p : Prog Q R β) (f : α → Prog Q R β) :
    (o.elim p f).via g = o.elim (p.via g) fun a => (f a).via g := by cases o <;> rfl
end

theorem drawn_map {Q : Type} {R : Q → Type} (f : α → β) (p : Prog Q R α) :
    drawn (f <$> p) = (fun r : α × List Bytes => (f r.1, r.2)) <$> drawn p := by
  induction p with
  | ret a => rfl
  | draw q k ih =>
    refine congrArg (Prog.draw q) (funext fun c => ?_)
    show (fun r : β × List Bytes => (r.1, coin c :: r.2)) <$> drawn (f <$> k c) =
      (fun r : α × List Bytes => (f r.1, r.2)) <$> (fun r : α × List Bytes => (r.1, coin c :: r.2)) <$> drawn (k c)
    rw [ih c]
    exact (Law.bind_assoc ..).trans (Law.bind_assoc (drawn (k c)) (fun r => .ret (r.1, coin c :: r.2)) fun r => .ret (f r.1, r.2)).symm
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem drawn_ren (p : X (signer ρ W) α) : drawn (p.via (ren cs)) = (drawn p).via (ren cs) := by
  induction p with
  | ret a => rfl
  | draw q k ih =>
    refine congrArg (Prog.draw q) (funext fun c => ?_)
    show (fun r : α × List Bytes => (r.1, coin c :: r.2)) <$> drawn ((k c).via (ren cs)) =
      ((fun r : α × List Bytes => (r.1, coin c :: r.2)) <$> drawn (k c)).via (ren cs)
    rw [ih c, Hop.via_map]
  | ask y k ih => exact congrArg (Prog.ask (mvOra cs y)) (funext fun a => ih _)
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
