import Ogive.Proof.Pairs.CountsSteps
/-! # Two pairs: counts for the chain and the moves on names -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop Logic
variable {slots : Bool} {Γ : Setting} {α : Type} {A₀ : Mat} {s : Pair}
section Steps
variable (A : Mat) (t : Vec 6 Fq) (rest : Pair) (i : Γ.Party) (pid : Hash) (S : Seats slots Γ) {k : Keeper slots Γ} (p : Fin 4) (x : Key) (w : ℕ)
theorem uses_bodiesA (l m used out c) : (onSym slots Γ A₀ s).U (bodiesA A rest pid S p x w l m used out c) (l.length * 26) := by
  induction l generalizing m used out c with
  | nil => exact ret
  | cons y l ih =>
    refine T.le (next (b := 22 + l.length * 26) (uses_run (uses_tested one _ _ _ _ _ _)) ?_) (by rw [List.length_cons]; omega)
    rintro ⟨flag, z⟩
    refine spend 0 (uses_mark _) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => spend 6 (uses_via _ _ _ _ _) fun _ => ?_
    refine spend 7 (uses_run (spend 6 (uses_keys one _ _ _ _ _ _) fun y => uses_H one (.shows c.ch y))) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => ?_
    refine spend 7 (uses_run ?_) fun _ => (ih _ _ _ _).le (by omega)
    exact onIte (fun _ => spend 6 (uses_keys one _ _ _ _ _ _) fun y => uses_H one (.chain c.ch flag y))
      fun _ => spend 0 ret fun y => (uses_H one (.chain c.ch flag y)).le (by omega)
theorem uses_enterA (d₁ c coin) : (onSym slots Γ A₀ s).option.U (enterA pid S p x d₁ c coin) 34 := by
  unfold enterA; split
  · refine spend 14 (onLift (uses_run (uses_coinOf one _ _ _ _))) fun _ => free (onTest _) fun _ _ => onLift ?_
    refine spend 1 (uses_run (uses_H one _)) fun _ => spend 0 (uses_mark _) fun _ => spend 0 (uses_mark _) fun _ => ?_
    exact spend 2 (uses_run (uses_stream one _ _ _ _)) fun _ => spend 6 (uses_via _ _ _ _ _) fun _ => spend 11 (uses_run (uses_begin one _ _ _ _)) fun _ => ret
  · exact ret
  · exact onFail
theorem uses_flagsA (h : k.Short) (d₁ start n coin) : (onSym slots Γ A₀ s).T (flagsA A t rest i k d₁ start n coin) 4096 (·.2.Short) := by
  unfold flagsA
  refine onElse (Inv := Keeper.Short) (h.close _) (free (onNeed _) fun l e => free (onNeed _) fun P _ => free (onTest _) fun _ c => ?_)
  have hl := h _ _ e
  refine spend 0 (onLift (uses_seated _ _ _ _)) fun _ => spend 34 (uses_enterA _ _ _ _ _ _ _) ?_
  rintro ⟨first, ch⟩
  refine onLift (T.le (seq (b := 2000) (uses_run (uses_picks one _ _ _ _ _ _ (by omega))) fun places hp => ?_) (by omega))
  refine spend 2 (uses_run (uses_filled one _ _ _ _ _ _ _)) fun _ => spend (64 * 26) ((uses_bodiesA _ _ _ _ _ _ _ _ _ _ _ _).le (by omega)) ?_
  exact fun _ => gives (h.setList _ fun _ y => Option.some.inj y ▸ hl)
theorem uses_callA (h : k.Short) (d₁ n value) : (onCode all).T (callA A rest k d₁ n value) 4 (·.2.Short) :=
  onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onTest _) fun _ _ =>
    last (uses_up (uses_tested one _ _ _ _ _ _)) fun _ => (h.close _).release _
theorem uses_response (y c) : (onSym slots Γ A₀ s).U (response S y c) 2 := spend 0 (uses_mark _) fun _ => spend 0 (uses_mark _) fun _ => uses_op _
theorem uses_passed (c y full) : (onSym slots Γ A₀ s).U (passed A rest pid S p x c y full) 18 := by
  refine spend 4 (umap (uses_run (uses_tested one _ _ _ _ _ _))) fun _ => spend 0 (uses_mark _) fun _ => spend 0 (uses_mark _) fun _ => onIte (fun _ => ?_) fun _ => ?_
  · exact spend 6 (uses_pairOf _ _ _) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => ret
  · refine onIte (fun _ => spend 7 (uses_op _) fun _ => ?_) fun _ => spend 0 ret fun _ => ?_
    all_goals exact spend 6 (uses_pairOf _ _ _) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => ret
theorem uses_alive (live l m r) : (onSym slots Γ A₀ s).U (alive A rest pid S p x w live l m r) (l.length * 27) := by
  induction l generalizing m r with
  | nil => exact ret
  | cons y l ih =>
    rw [List.length_cons, Nat.succ_mul, alive]
    refine spend 0 (uses_check _) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => spend 6 (uses_via _ _ _ _ _) fun _ => ?_
    refine onIte (fun _ => spend 2 (uses_response _ _ _) fun _ => ?_) fun _ => spend 0 ret fun _ => ?_
    all_goals refine onIte (fun _ => spend 18 (uses_passed _ _ _ _ _ _ _ _ _) fun _ => ?_) fun _ => spend 1 (umap (uses_run (uses_H one _))) fun _ => ?_
    all_goals exact (ih _ _).le (by omega)
theorem uses_dead (l m r) : (onSym slots Γ A₀ s).U (dead pid S p x w l m r) (l.length * 28) := by
  induction l generalizing m r with
  | nil => exact ret
  | cons y l ih =>
    rw [List.length_cons, Nat.succ_mul, dead]
    refine spend 0 (uses_check _) fun _ => spend 8 (uses_op _ (width_le _)) fun _ => spend 0 (uses_mark _) fun _ => spend 4 (uses_op _) fun _ => ?_
    refine spend 2 (uses_op _) fun _ => spend 1 (uses_op _) fun _ => spend 6 (uses_via _ _ _ _ _) fun _ => ?_
    exact onIte (fun _ => spend 7 (uses_op _) fun _ => (ih _ _).le (by omega)) fun _ => spend 0 ret fun _ => (ih _ _).le (by omega)
theorem uses_enterB (d₁ node c coin) : (onSym slots Γ A₀ s).option.U (enterB pid S p x d₁ node c coin) 44 := by
  unfold enterB; split
  · refine spend 10 (onLift (uses_pieceOf _ _ _)) fun _ => free (onTest _) fun _ _ => onLift ?_
    refine spend 1 (uses_run (uses_H one _)) fun _ => spend 14 (uses_run (uses_coinOf one _ _ _ _)) fun _ => spend 0 (uses_mark _) fun _ => ?_
    refine spend 0 (uses_mark _) fun _ => spend 2 (uses_op _) fun _ => spend 6 (uses_via _ _ _ _ _) fun _ => onIte (fun _ => ?_) fun _ => ret
    exact spend 2 (uses_op _) fun _ => spend 2 (uses_op _) fun _ => spend 6 (uses_pairOf _ _ _) fun _ => spend 1 (uses_run (uses_H one _)) fun _ => ret
  · exact ret
  · exact onFail
theorem uses_refuse (e : Test slots Γ) {m : ℕ} (h : (Op.test e).cost ≤ m) {P : α → Prop} : (onSym slots Γ A₀ s).option.T (refuse e) m P :=
  seq (b := 0) (onLift (P := fun _ => True) (next (b := 0) (uses_op _ h) fun _ => uses_check _)) fun _ _ => onFail
theorem uses_flagsB (flat) (h : k.Short) (live d₁ start n coin) : (onSym slots Γ A₀ s).T (flagsB flat A t rest i k live d₁ start n coin) 8192 (·.2.Short) := by
  unfold flagsB
  refine onElse (Inv := Keeper.Short) (h.close _) (free (onNeed _) fun l e => free (onNeed _) fun P _ => ?_)
  have hl := h _ _ e
  refine spend 0 (onLift (uses_seated _ _ _ _)) fun _ => spend 11 (onElim (onElim onFail fun _ _ => uses_refuse _ le_rfl) fun _ _ => ret) fun live => ?_
  refine free (onTest _) fun _ c => spend 44 (uses_enterB _ _ _ _ _ _ _ _) ?_
  rintro ⟨first, ch, node⟩
  refine onLift (T.le (seq (b := 4000) (uses_run (uses_picks one _ _ _ _ _ _ (by omega))) fun places hp => ?_) (by omega))
  refine spend 0 ((onForM (a := 0) fun _ => uses_mark _).le (by omega)) fun _ => spend 14 (uses_run (uses_coinOf one _ _ _ _)) fun _ => ?_
  refine spend 10 (uses_pieceOf _ _ _) fun _ => spend 2 (onIte (fun _ => ret) fun _ => umap (uses_op _)) fun _ => ?_
  refine spend (64 * 27) ((uses_alive _ _ _ _ _ _ _ _ _ _ _).le (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by omega)))) fun _ => ?_
  refine onIte (fun _ => spend 0 (uses_draw _) fun _ => spend 0 ret fun _ => ?_)
    fun _ => spend (64 * 28) ((uses_dead _ _ _ _ _ _ _ _).le (Nat.mul_le_mul_right _ (by rw [List.length_drop]; omega))) fun _ => ?_
  all_goals exact gives (h.setList _ fun _ y => Option.some.inj y ▸ hl)
theorem uses_callB (h : k.Short) (d₁ n value) : (onSym slots Γ A₀ s).T (callB k d₁ n value) 9 (·.2.Short) := by
  unfold callB
  refine onElse (Inv := Keeper.Short) (h.close _) (free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => ?_)
  refine free (onTest _) fun _ _ => spend 7 (onElim (onTest _).any fun _ _ => uses_refuse _ le_rfl) fun _ => ?_
  exact spend 2 (onLift (uses_response _ _ _)) fun _ => gives ((h.close _).release _)
end Steps
def State.Short (σ : State slots Γ) : Prop := ∀ i, (σ.keepers i).Short
theorem uses_at {σ : State slots Γ} (h : σ.Short) (i) {step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)} {m : ℕ}
    (hs : (onSym slots Γ A₀ s).T (step (σ.keepers i)) m (·.2.Short)) : (onSym slots Γ A₀ s).T (σ.at i step) m (·.2.Short) :=
  onMap (hs.imp fun _ hr => short_update h i hr)
variable (flat : Bool) (a : Rho × Mat) (s' : Pair)
theorem uses_listAt {σ : State slots Γ} (h : σ.Short) (i r) : (onSym slots Γ A₀ s).T (listAt a s' σ i r) 8192 (·.2.Short) := by
  unfold listAt
  refine onElse (Inv := State.Short) h (free (onNeed _) fun rest _ => T.le (seq (b := 3000) (mk' (uses_run (Ogive.uses_list one (h i) _ r _ _))) ?_) (by omega))
  rintro ⟨d₁, P, k⟩ hk
  refine onLift (spend 0 (uses_seated _ _ _ _) fun _ => spend 0 (uses_mark _) fun _ => ?_)
  refine onIte (fun _ => spend 2574 (onElim ret fun l e => umap (uses_opening _ _ _ _ _ _ (hk _ _ e))) fun _ => ?_) fun _ => spend 0 ret fun _ => ?_
  all_goals refine spend 0 (uses_mark _) fun _ => onIte (fun _ => spend 2 (uses_op _) fun _ => ?_) fun _ => spend 2 (uses_run (uses_halfOf one _ _ _ _ _)) fun _ => ?_
  all_goals exact spend 6 (uses_via _ _ _ _ _) fun _ => gives (short_update h i hk)
theorem uses_move (m : Move slots Γ) {σ : State slots Γ} (h : σ.Short) : (onSym slots Γ A₀ s).T (answer flat a s' m σ) 8192 (·.2.Short) := by
  cases m with
  | deal rest => refine gives ?_; split_ifs <;> exact h
  | toss i S J =>
    simp only [answer]; split_ifs
    exacts [onto ((uses_draw _).le (by omega)) fun _ => h, gives h]
  | keep n r =>
    refine onElim (gives h) fun _ _ => T.le (a := 1) (uses_at (σ := { σ with runs := σ.runs.set n none }) h _ ?_) (by omega)
    exact onto (uses_run (uses_H one _)) fun _ => (h _).keep _ _
  | commit i pid b K =>
    rw [answer]; refine uses_at h i ?_
    exact onIte (fun _ => (uses_commitB _ _ (h i) _ _).le (by omega)) fun _ => (uses_run (uses_commitA _ _ _ (h i) _ _)).le (by omega)
  | «open» i pid b K cm sum link =>
    refine onIte (fun _ => onMap (T.imp (uses_at h _ (uses_linked _ (h i) _ _ (onIte (fun _ => (uses_openB _ _ _ (h i) _ _ _ _).le (by omega))
      fun _ => (uses_run (Ogive.uses_open one _ _ (h i) _ _ _ _)).le (by omega)))) fun r hr => ?_)) fun _ => gives h
    dsimp only; split_ifs <;> exact hr
  | take i pid b K sd => rw [answer]; refine uses_at h i ?_; exact (uses_run (uses_takeBlock one _ (h i) _ _ _)).le (by omega)
  | list i r => exact uses_listAt _ _ h _ _
  | flags i d₁ start n coin =>
    exact onElim (gives h) fun _ _ => uses_at h _ (onIte (fun _ => uses_flagsB _ _ _ _ _ (h i) _ _ _ _ _) fun _ => (uses_flagsA _ _ _ _ (h i) _ _ _ _).le (by omega))
  | «call» i d₁ n value =>
    exact onElim (gives h) fun _ _ => uses_at h _ (onIte (fun _ => (uses_callB (h i) _ _ _).le (by omega))
      fun _ => (uses_run (uses_callA _ _ (h i) _ _ _)).le (by omega))
theorem uses_verdict (o σ) : (onSym slots Γ A₀ s).U (verdict a s' o σ) 6 :=
  onElim ret fun _ _ => spend 4 (uses_run (uses_wins _ _ _ _)) fun _ => onIte
    (fun _ => spend 2 (uses_run (uses_digest _ _)) fun _ => spend 0 (uses_mark _) fun _ => ret) fun _ => ret
theorem counts : Counts := by
  intro slots Γ 𝒜 q n cnt a s
  refine calls_logged ?_
  rw [whole, Common.via_bind, Common.via_serve]
  refine Law.calls_bind.2 ((spends_serve (o := Sum.isLeft) (fun σ : All slots Γ => σ.1.Short) 8192 8192 (fun x σ h => ?_) (cnt.1 a) (cnt.2 a)
    (fun _ => Keeper.short_empty) (by unfold hashes; omega)).imp fun r m h => ?_)
  · rcases x with z | m
    · exact onto (L := priced slots Γ a.2 s) (T.any (uses_run (uses_answer one z) σ.2)) fun _ => h
    · exact onMap (L := priced slots Γ a.2 s) (uses_move false a s m h σ.2)
  · exact Law.calls_mono (umap (L := priced slots Γ a.2 s) (T.any (uses_verdict a s r.1 r.2.1 r.2.2))).1.law (by omega)
end Ogive.Pairs.Sym
