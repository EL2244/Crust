import Refine.SeedEngine.Proof.Program.Sound
/-! # Steps in turn -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

theorem run_bind {α β : Type} (x : Makes α) (f : α → Makes β) (c : Program) : (x >>= f) c = f (x c).1 (x c).2 := rfl
theorem run_pure {α : Type} (a : α) (c : Program) : (pure a : Makes α) c = (a, c) := rfl
theorem run_get (c : Program) : (get : Makes Program) c = (c, c) := rfl
theorem run_modify (f : Program → Program) (c : Program) : (modify f : Makes PUnit) c = (⟨⟩, f c) := rfl
theorem run_ite {α : Type} (p : Prop) {inst : Decidable p} (x y : Makes α) (c : Program) : (if p then x else y) c = if p then x c else y c := by
  split <;> rfl
/-- A loop over a list: I i a c holds before item i, where a lists the results so far. -/
theorem mapM_inv {α β : Type} (f : α → Makes β) (l : List α) (I : ℕ → List β → Program → Prop) (c : Program) (h0 : I 0 [] c)
    (hs : ∀ i (hi : i < l.length) a c, a.length = i → I i a c → I (i + 1) (a ++ [(f l[i] c).1]) (f l[i] c).2) :
    I l.length (l.mapM f c).1 (l.mapM f c).2 ∧ (l.mapM f c).1.length = l.length := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨h0, rfl⟩
  | append_singleton l x ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi a c ha h => by
      have := hs i (by simp; omega) a c ha h
      rwa [List.getElem_append_left hi] at this
    have e : (l ++ [x]).mapM f c = ((l.mapM f c).1 ++ [(f x (l.mapM f c).2).1], (f x (l.mapM f c).2).2) := by
      rw [List.mapM_append]; simp only [List.mapM_cons, List.mapM_nil]; rfl
    rw [e]
    have := hs l.length (by simp) _ _ h2 h1
    simp only [List.getElem_concat_length] at this
    exact ⟨by simpa using this, by simp [h2]⟩

end Refine.SeedEngine.Batch.Build
