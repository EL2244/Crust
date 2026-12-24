import Refine.Flat.Proof.Game.Carry
/-! # Relays that read streams on demand, or hold them -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Iop (Word)

variable {Γ : Scheme} {Place A' : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Play : Type}
  (read : Play → F.Sub × F.proof.Pf) (f : F.proof.Out → ℕ → Word)

/-- Cells are asked of the hash, and streams are given. -/
def askOf (T : A' → ℕ → Word) :
    F.proof.In ⊕ A' → Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) (ℕ → Word) :=
  Sum.rec (fun c => f <$> call (Sum.inr c)) fun α => pure (T α)
theorem askOf_via (G : F.proof.In → F.proof.Out) (T : A' → ℕ → Word) (z) :
    (askOf (U := U) f T z).via (hashedBy G) = pure (Sum.elim (fun c => f (G c)) T z) := by cases z <;> rfl

variable [Fintype (Slice U8)] [Fintype Block] (A : OnBytes F U Play) {n : ℕ}
theorem askOf_calls (Φ : Framing (F.proof.In ⊕ A')) (T : A' → ℕ → Word) {pk} (h : (A pk).Calls (·.isRight) n) :
    (relayed read Φ (fun c => call (Sum.inl c)) (askOf f T) A pk).Calls (·.isRight) n :=
  relayed_calls Φ (fun c => call (Sum.inl c)) (askOf f T) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
    (fun z => by cases z <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) h

variable (Φ : Framing (F.proof.In ⊕ Place)) (f' : D.Entry → ℕ → Word)
/-- The relay that reads each stream from the table when it is asked for. -/
def readerOf : Lazy.Reader F U := fun pk _ => relayed read Φ (fun c => call (Sum.inl (Sum.inl c)))
  (Sum.rec (fun c => f <$> call (Sum.inr c)) fun α => f' <$> call (Sum.inl (Sum.inr α))) A pk
theorem readerOf_whole (pk T s) : (readerOf read f A Φ f').whole pk T s =
    relayed read Φ (fun c => call (Sum.inl c)) (askOf f fun α => f' (T α)) A pk := by
  rw [Lazy.Reader.whole, readerOf, relayed_eq, relayed_eq]
  refine congrArg (Prog.draw _) (funext fun r => ?_)
  refine (via_map _ _ _).trans (congrArg _ ((via_via _ _ _).trans (congrArg (fun k => Prog.via k (A pk)) (funext fun c => ?_))))
  rw [answer_via]
  congr 1
  funext z
  cases z <;> rfl
theorem readerOf_hashes (h : ∀ pk, (A pk).Calls (·.isRight) n) : Hashes (readerOf read f A Φ f').whole n := fun pk T s => by
  rw [readerOf_whole]
  exact askOf_calls read f A Φ _ (h pk)
theorem readerOf_reads (h : ∀ pk, (A pk).Calls (·.isRight) n) {names : F.Sub → List Place} {m : ℕ}
    (hm : ∀ y, (names (read y).1).length ≤ m) : (readerOf read f A Φ f').Reads names n m := fun pk _ =>
  ⟨relayed_calls Φ _ _ (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (fun z => by cases z <;> exact ⟨by simp, fun _ => trivial⟩) (h pk),
    relayed_leaves Φ _ _ hm A pk⟩

end Refine.Flat
