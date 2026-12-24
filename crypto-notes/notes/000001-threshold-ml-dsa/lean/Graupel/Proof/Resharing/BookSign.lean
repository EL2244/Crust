import Graupel.Proof.Resharing.BookEff
open Common.Hop
/-! # Graupel across resharing: what a step of signing changes -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Proof.Hops.Tool
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {F : Prims E L kem.CT} {C : Finset (Seat L)} {s : Seat L}
  {a : Now E L kem.CT}

/-- Marks the hash of a task under another name than h. -/
def odd (h : Digest) : Call E → Bool | .hash (.task h' _) => decide (h' ≠ h) | _ => false
abbrev Even (h : Digest) (p : Code E α) : Prop := Law.Calls (odd h) p 0
section
variable {h : Digest}
theorem even_bind {p : Code E α} {f : α → Code E β} (x : Even h p) (y : ∀ a, Even h (f a)) : Even h (p >>= f) := calls_add x y
theorem even_map {p : Code E α} (f : α → β) (x : Even h p) : Even h (f <$> p) := Law.calls_map.2 x
theorem even_each {n : ℕ} {f : Fin n → Code E α} (x : ∀ i, Even h (f i)) : Even h (each n f) := by simpa using calls_each (k := n) x
theorem even_call {x : Call E} (e : odd h x = false) : Even h (call x) := calls_call x (by simp [e])
theorem even_mapM {γ : Type} {f : γ → Code E α} (x : ∀ b, Even h (f b)) : ∀ l : List γ, Even h (l.mapM f)
  | [] => calls_pure _
  | b :: l => by rw [List.mapM_cons]; exact even_bind (x b) fun _ => even_bind (even_mapM x l) fun _ => calls_pure _
theorem even_forEach {n : ℕ} {L : Fin n → Option β} {f : Fin n → β → Code E α} (x : ∀ k v, Even h (f k v)) :
    Even h (forEach L f) := even_each fun k => by cases L k; exacts [calls_pure _, even_map _ (x k _)]
end
theorem even_step (st : State E) (r : ℕ) (x : Input) : Even st.secrets.handle (step st r x) := by
  unfold step commitW gated shareValue shareResponse pickChallenge openAll pad coins digest shake Graupel.hash oracle
  dsimp only
  repeat' first
    | with_reducible exact calls_pure _
    | with_reducible exact calls_sample _
    | ((with_reducible refine even_call ?_); first | exact rfl | exact decide_eq_false fun e => e rfl)
    | with_reducible refine even_mapM (fun _ => ?_) _
    | with_reducible refine even_forEach fun _ _ => ?_
    | with_reducible refine even_map _ ?_
    | with_reducible refine even_each fun _ => ?_
    | with_reducible refine even_bind ?_ fun _ => ?_
    | split
theorem step_secrets (st : State E) (r : ℕ) (x : Input) : Leaves (·.2.secrets = st.secrets) (step st r x) := by
  unfold step
  dsimp only
  repeat' first
    | exact (rfl : st.secrets = st.secrets)
    | with_reducible refine leaves_map _ fun _ => rfl
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
/-- Code of signing lists inputs of the hash and reads values under the stored keys. -/
structure Signed (s : Seat L) (h : Digest) (a b : Now E L kem.CT) : Prop where
  (vault : b.vault = a.vault) (runs : b.trace.runs = a.trace.runs) (base : a.trace.base ⊆ b.trace.base)
  tasks : ∀ h' t, .task h' t ∈ b.trace.base → .task h' t ∈ a.trace.base ∨ h' = h
  reads : ∀ e ∈ b.reads, e ∈ a.reads ∨ ∃ j x, Reading s (a.vault.ring s) (.sign j x) e
theorem paths_signing {h} {P : α → Prop} (p : Code E α) (even : Even h p) (ends : Leaves P p) :
    ∀ b, Signed s h a b → Paths F C s (p.via signing) b fun y c => P y ∧ Signed s h a c := by
  induction p with
  | ret y => exact fun b i => ⟨ends, i⟩
  | draw q k ih => exact fun b i y m => ih y (even y m) (ends y) b i
  | ask x k ih =>
    intro b i
    have next (y c) (j : Signed s h a c) := ih y (by simpa using even.2 y) (ends y) c j
    cases x with
    | oracle z => exact fun y c e => next y c (e ▸ i)
    | hash x =>
      rintro y c ⟨-, rfl⟩
      refine next y _ ⟨i.vault, i.runs, List.subset_cons_of_subset _ i.base, fun h' t m => ?_, i.reads⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr (by simpa [odd] using even.1)
      · exact i.tasks _ _ m
    | prf j x =>
      rintro y c ⟨t, v, rd⟩
      have t : c.trace = b.trace := t
      exact next y c ⟨v.trans i.vault, t ▸ i.runs, t ▸ i.base, t ▸ i.tasks, fun e m => (rd e m).elim (i.reads e) fun z =>
        .inr ⟨j, x, i.vault ▸ z⟩⟩
end Graupel.Reshare.Runs
