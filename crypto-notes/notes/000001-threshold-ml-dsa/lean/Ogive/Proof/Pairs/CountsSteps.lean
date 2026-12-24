import Ogive.Proof.Pairs.CountsBase
/-! # Two pairs: counts for blocks and lists on names -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop Logic
variable {slots : Bool} {Γ : Setting} {α : Type} {A₀ : Mat} {s : Pair}
variable (A : Mat) (t : Vec 6 Fq) (rest : Pair) (i : Γ.Party) (pid : Hash) (S : Seats slots Γ) {k : Keeper slots Γ}
theorem uses_seated (p) : (onSym slots Γ A₀ s).U (seated i pid S p) 0 := next (a := 0) (b := 0) (uses_check _) fun _ => uses_mark _
theorem uses_read (u : Under) (x : Key) : (onCode all).U (u.read (slots := slots) (Γ := Γ) x) 1 := by cases u <;> exact uses_H one _
theorem uses_via (p x u) : (onSym slots Γ A₀ s).U (via pid S p x u) 6 :=
  onIte (fun _ => T.le (uses_run (next (uses_taken one _ _ _ _) fun _ => uses_read u _)) (by omega)) fun _ =>
    next (a := 3) (b := 3) (uses_op _) fun _ => onIte (fun _ => next (a := 0) (uses_mark _) fun _ => uses_op _) fun _ => uses_op _
theorem uses_pairOf (u) : (onSym slots Γ A₀ s).U (pairOf pid S u) 6 := next (a := 3) (b := 3) (uses_op _) fun _ => last (uses_op _) fun _ => trivial
theorem uses_pieceOf (d₁) : (onSym slots Γ A₀ s).U (pieceOf pid S d₁) 10 :=
  next (a := 2) (b := 8) (uses_op _) fun _ => next (a := 2) (b := 6) (uses_op _) fun _ => last (uses_pairOf _ _ _) fun _ => trivial
theorem uses_commitA (h : k.Short) (a K) : (onCode all).T (commitA A i pid k a K) 774 (·.2.Short) := by
  refine T.le (seq (b := 3) (Ogive.uses_commit one A i pid h a K) ?_) (by omega)
  rintro ⟨r, k'⟩ h'
  dsimp only; split
  · exact T.le (next (uses_link one _ _ _) fun _ => last (uses_F one _) fun _ => h') (by omega)
  · exact gives h'
theorem spend {M : Type → Type 1} [Monad M] {L : Logic M} {β : Type} {x : M α} {f : α → M β} {P : β → Prop} (a : ℕ) {m : ℕ} (h : L.U x a)
    (k : ∀ y, L.T (f y) (m - a) P) (l : a ≤ m := by omega) : L.T (x >>= f) m P := (next h k).le (by omega)
theorem uses_commitB (h : k.Short) (a K) : (onSym slots Γ A₀ s).T (commitB i pid k a K) 774 (·.2.Short) := by
  refine onElim (gives h) fun P _ => ?_
  have h' := h.setPool pid { P with next := a + K }
  refine spend 0 (uses_seated _ _ _ _) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => spend 0 (uses_mark _) fun _ => spend 3 (uses_op _) fun _ => ?_
  refine spend 131 (uses_op _ (width_sent ..)) fun _ => onElim (gives h') fun _ _ => ?_
  refine spend (64 * 2) (onEach fun _ => onIte (fun _ => uses_op _) fun _ => ret) fun _ => onIte (fun _ => gives (h'.drop _)) fun _ => ?_
  exact spend 0 (onModify _) fun _ => spend 3 (uses_op _) fun _ => gives (h'.setBlock _ _)
theorem uses_linked (h : k.Short) (a x) {step : Code slots Γ (Option α × Keeper slots Γ)} {m : ℕ} (hs : (onSym slots Γ A₀ s).T step m (·.2.Short)) :
    (onSym slots Γ A₀ s).T (linked pid k a x step) m (·.2.Short) :=
  onElim (gives (h.setBlock _ _)) fun _ _ => onMap (hs.imp fun r hr => by dsimp only; split_ifs; exacts [Keeper.Short.setPool hr _ _, hr])
theorem uses_complete (a K cm sum) : (onSym slots Γ A₀ s).U (complete A pid S a K cm sum) 520 :=
  T.le (next (a := 0) onGet fun _ => next (uses_check _) fun _ =>
    next (void (onEach fun _ => next (uses_op _ (width_sent ..)) fun _ => uses_check _)) fun _ =>
    next (void (onEach (a := 4) fun _ => onIte (fun _ => next (a := 2) (b := 2) (uses_op _) fun _ => next (a := 0) (uses_check _) fun _ =>
      next (a := 0) (onModify _) fun _ => next (a := 2) (b := 0) (uses_op _) fun _ => uses_mark _) fun _ => ret)) fun _ =>
    next (a := 0) (uses_op _) fun _ => next (void (onEach (a := 1) fun _ => next (a := 1) (b := 0) (uses_op _) fun _ =>
      onIte (fun _ => uses_mark _) fun _ => ret)) fun _ => onIte (m := 0) (fun _ => onModify _) fun _ => ret) (by omega)
theorem uses_openB (h : k.Short) (a K cm sum) : (onSym slots Γ A₀ s).T (openB A i pid k a K cm sum) 525 (·.2.Short) := by
  unfold openB
  refine onElse (Inv := Keeper.Short) (h.setBlock _ _) (free (onNeed _) fun P _ => ?_)
  refine spend 0 (onLift onGet) fun _ => free (onTest _) fun _ _ => onLift ?_
  refine spend 0 (uses_seated _ _ _ _) fun _ => spend 1 (uses_run (uses_H one _)) fun ct => spend 0 (onModify _) fun _ => spend 0 onGet fun _ => ?_
  dsimp only
  refine onIte (fun _ => spend 520 (uses_complete _ _ _ _ _ _ _) fun _ => ?_) fun _ => ?_
  all_goals exact spend 0 (uses_mark _) fun _ => spend 1 (uses_op _) fun _ => spend 3 (uses_op _) fun _ => gives (h.setBlock _ _)
theorem uses_place (d₁ mu κ) (l : List Attempt) (n) : (onSym slots Γ A₀ s).U (place A t rest pid S d₁ mu κ l n) (l.length * 40) := by
  induction l generalizing n with
  | nil => exact ret
  | cons x l ih =>
    exact T.le (next (a := 0) onGet fun _ => next (uses_check _) fun _ => next (uses_mark _) fun _ => next (uses_op _ (width_le _)) fun _ =>
      next (uses_op _ (width_le _)) fun _ => next (onElim ret fun _ _ => uses_run (uses_steer ..)) fun _ =>
      next (a := 4) (onElim ret fun _ _ => uses_op _) fun _ => next (uses_mark _) fun _ =>
      next (onElim ret fun _ _ => umap (uses_run (uses_tested one ..))) fun _ => onIte (fun _ => ret) fun _ => umap (ih _))
      (by rw [List.length_cons]; omega)
theorem uses_opening (d₁) {l : Listed (After slots Γ)} (hl : l.places.length ≤ 64) : (onSym slots Γ A₀ s).U (opening A t rest pid S d₁ l) 2574 :=
  T.le (next (uses_run (uses_coinOf one ..)) fun _ => next (uses_mark _) fun _ => next (uses_place _ _ _ _ _ _ _ _ _ _) fun _ => next (a := 0) (uses_op _) fun _ =>
    last (uses_mark _) fun _ => trivial) (by omega)
end Ogive.Pairs.Sym
