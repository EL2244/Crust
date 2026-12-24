import Aggregate.Statement.QuantumWhole
import Aggregate.Proof.QuantumTables
/-! Readers lose no adversary. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common _root_.Quantum
open _root_.Quantum.Extract (Ends)
set_option linter.unusedSectionVars false
section
variable {C V W Q Z α β : Type} [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {A : Q → Type} {E : Z → Type} {p : Program C V W K Q A α}
theorem given_unread (X : (z : Z) → E z) (hp : Plain p) : given X (unread p) = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext fun b => ih b (hp b))
  | ask x k ih => cases x <;> exact congrArg (Tree.ask _) (funext fun b => ih b (hp b))
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun b => ih b (hp b))
  | layer l f k ih => rw [unread, given, if_pos rfl, ih hp.2, funext hp.1]
theorem spends_unread {ok q d n} (hp : p.Caps (·.isRight) ⊤ q d n) : Spends ok (unread (E := E) p) q d n 0 0 := by
  induction p generalizing q d n with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => cases x <;> exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
  | act m op k ih => exact ⟨hp.1.trans (Extract.one_eq _ _), fun i => ih i (hp.2 i)⟩
  | layer l f k ih => exact (if_pos rfl).mpr ⟨hp.2.1, hp.2.2.1, ih hp.2.2.2⟩
theorem calls_unread {o : (Q ⊕ Z) ⊕ C → Bool} (h₁ : ∀ x, o (.inl (.inl x)) = false) (h₂ : ∀ c, o (.inr c) = false) (m) :
    Law.Calls o (unread (E := E) p).skel m := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact fun b _ => ih b
  | ask x k ih => cases x <;> exact ⟨by simp [h₁, h₂], fun r => by simpa [h₁, h₂] using ih r⟩
  | act m op k ih => exact fun i _ => ih i
  | layer l f k ih => exact ih
theorem ends_unread {P : α → Prop} (hp : Ends P p) : Ends P (unread (E := E) p) := by
  induction p with
  | ret a => exact hp
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => cases x <;> exact fun r => ih r (hp r)
  | act m op k ih => exact fun i => ih i (hp i)
  | layer l f k ih => exact ih hp
theorem after_keeps {r : Prog (Q ⊕ C) (Two A fun _ => V) β} {k : β → Program C V W K Q A α} {ok q d n t e m}
    {o : Q ⊕ C → Bool} {P : α → Prop} (h₀ : r.Calls (·.isRight) 0) (h₁ : r.Calls o m)
    (hk : ∀ b, Spends ok (k b) q d n t e ∧ (∀ m, Law.Calls o (k b).skel m) ∧ Ends P (k b)) :
    Spends ok (after r k) q d n t e ∧ Law.Calls o (after r k).skel m ∧ Ends P (after r k) := by
  induction r generalizing m with
  | ret b => exact ⟨(hk b).1, (hk b).2.1 m, (hk b).2.2⟩
  | draw μ f ih => exact ⟨fun b _ => (ih b (h₀ b) (h₁ b)).1, fun b _ => (ih b (h₀ b) (h₁ b)).2.1,
      fun b _ => (ih b (h₀ b) (h₁ b)).2.2⟩
  | ask x f ih =>
    have z : x.isRight.toNat = 0 := Nat.le_zero.1 h₀.1
    have i (y) := ih y (by simpa [z] using h₀.2 y) (h₁.2 y)
    exact ⟨⟨z ▸ Nat.zero_le _, fun y => z ▸ (i y).1⟩, ⟨h₁.1, fun y => (i y).2.1⟩, fun y => (i y).2.2⟩
end

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} (Y : Layout F)
  [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] {W : Type} [Fintype W]
  {K : ℕ} (A : Quantum.Adversary F U W K)
theorem whole : Whole Y A := by
  refine fun q d n L c hA hv hL => ⟨⟨hA.1, hv, fun pk => after_keeps
    (calls_mono (calls_look (c := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) (by simp))
    (calls_mono (calls_look (c := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) (by simp)) fun X =>
      ⟨spends_unread (hA.2 _ _ _).2, calls_unread (fun _ => rfl) fun _ => rfl, ends_unread (hL _ _ _)⟩⟩, ?_⟩
  refine congrArg (Quantum.Adversary.mk A.start) (funext fun pk => funext fun T => funext fun s => ?_)
  have all : only (Y.both T s) Finset.univ.toList = Y.both T s := funext fun z => only_eq _ (by simp)
  simp only [readingAll]
  rw [given_after, look_fix, all, after, both_salt, given_unread _ (hA.2 _ _ _).1]
  rfl
end Aggregate.Quantum.Tables
