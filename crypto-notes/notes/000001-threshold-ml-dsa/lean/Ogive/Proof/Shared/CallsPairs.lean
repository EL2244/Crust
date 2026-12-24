import Ogive.Proof.Shared.Calls
import Ogive.Statement.Pairs.Game
/-! # Counts of calls for two pairs -/
noncomputable section
namespace Ogive.Pairs
open Classical Finset Function Common Common.Hop Logic
variable {slots : Bool} {Γ : Setting} {α : Type} {o : Ora (.pairs slots) Γ → Bool} {v : ℕ}

theorem uses_both {g : Fin 2} {x : Fin 4 → Code slots Γ α} {a : ℕ} (h : ∀ j, (onCode o).U (x j) a) : (onCode o).U (both g x) (2 * a) :=
  T.le (next (h _) fun _ => last (h _) fun _ => trivial) (by omega)
variable (hv : Weighs o v) (pid : Hash) (S : Seats slots Γ) (A : Mat) (t : Vec 6 Fq) (s : Fin 2 → Pair) (i : Γ.Party) {k : Keeper slots Γ}
include hv
theorem uses_link (j) : (onCode o).U (link pid S j) (2 * v) := uses_stream hv _ _ _ _
theorem uses_taken (p x) : (onCode o).U (taken pid S p x) v := umap (uses_F hv _)
theorem uses_commit (h : k.Short) (a K) : (onCode o).T (commit pid A i k a K) (774 * v) (·.2.Short) := by
  refine T.le (seq (b := 3 * v) (Ogive.uses_commit hv A i pid h a K) ?_) (by omega)
  rintro ⟨r, k'⟩ h'
  dsimp only; split
  · exact T.le (next (uses_link hv _ _ _) fun _ => last (uses_F hv _) fun _ => h') (by omega)
  · exact gives h'
theorem uses_open (h : k.Short) (a K cm sum x) : (onCode o).T («open» pid i k a K cm sum x) (12 * v) (·.2.Short) :=
  onElim (gives (h.setBlock _ _)) fun _ _ => onMap (T.imp (Ogive.uses_open hv i pid h a K cm sum) fun r hr => by
    dsimp only; split_ifs; exacts [Keeper.Short.setPool hr _ _, hr])
theorem uses_list (h : k.Short) (pk r) : (onStep o).T (list k pk r) (5 * v + 2) (·.2.2.Short) := by
  refine T.le (seq (b := 4 * v) (Ogive.uses_list hv h pk r _ _) ?_) (by omega)
  rintro ⟨d₁, P, k'⟩ h'
  exact uses_up (T.le (next (uses_halfOf hv _ _ _ _ _) fun _ => next (uses_taken hv _ _ _ _) fun _ => last (uses_H hv _) fun _ => h') (by omega))
theorem uses_coinOf (d₁ g) : (onCode o).U (coinOf pid S d₁ g) (14 * v) :=
  T.le (next (uses_both fun _ => next (uses_link hv _ _ _) fun _ => uses_H hv _) fun _ => last (uses_halves hv _ _ _ _) fun _ => trivial) (by omega)
theorem uses_keys (g d n b) : (onCode o).U (keys pid S g d n b) (6 * v) := T.le (uses_both fun _ => next (uses_link hv _ _ _) fun _ => uses_H hv _) (by omega)
theorem uses_begin (g d) : (onCode o).U (begin pid S g d) (11 * v) :=
  T.le (next (uses_both fun _ => uses_stream hv _ _ _ _) fun _ => next (uses_both fun _ => next (uses_link hv _ _ _) fun _ => uses_H hv _) fun _ => uses_H hv _)
    (by omega)
theorem uses_tested (g x c) : (onCode o).U (tested S A s g x c) (4 * v) :=
  T.le (next (uses_nonce hv _ _ _ _ _ _) fun _ => last (uses_stream hv _ _ _ _) fun _ => trivial) (by omega)
theorem uses_bodies (p x w) {how} {a : ℕ} (hh : ∀ y, (onCode o).U (how y) a) (l m used out c) :
    (onCode o).U (bodies pid S p x w how l m used out c) (l.length * (a + 18 * v)) := by
  induction l generalizing m used out c with
  | nil => exact ret
  | cons y l ih =>
    refine T.le (next (b := 18 * v + l.length * (a + 18 * v)) (hh y) ?_) (by rw [List.length_cons, Nat.add_mul l.length]; omega)
    rintro ⟨flag, z⟩
    refine T.le (next (uses_H hv _) fun _ => next (uses_taken hv _ _ _ _) fun _ => next (uses_H hv _) fun _ => next (uses_keys hv _ _ _ _ _ _) fun _ =>
      next (uses_H hv _) fun _ => next (b := 7 * v + l.length * (a + 18 * v)) (uses_H hv _) fun _ => ?_) (by omega)
    cases flag
    · exact T.le (next (a := 0) ret fun _ => next (uses_H hv _) fun _ => ih _ _ _ _) (by omega)
    · exact T.le (next (uses_keys hv _ _ _ _ _ _) fun _ => next (uses_H hv _) fun _ => ih _ _ _ _) (by omega)
theorem uses_enter (p x d₁ c coin) : (onStep o).U (enter pid S p x d₁ c coin) (30 * v) := by
  unfold enter; split
  · exact T.le (next (uses_up (uses_coinOf hv _ _ _ _)) fun _ => free (onTest _) fun _ _ => uses_up (next (uses_H hv _) fun _ =>
      next (uses_stream hv _ _ _ _) fun _ => next (uses_taken hv _ _ _ _) fun _ => next (uses_H hv _) fun _ => last (uses_begin hv _ _ _ _) fun _ => trivial))
      (by omega)
  · exact ret
  · exact onFail
theorem uses_filled (p x d n w) : (onCode o).U (filled pid S p x d n w) (2 * v) := onIte (fun _ => ret) fun _ => umap (uses_stream hv _ _ _ _)
theorem uses_flags (h : k.Short) (d₁ start n coin) : (onCode o).T (flags A t s k d₁ start n coin) (1504 * v + 1024) (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun l e => free (onNeed _) fun P _ => free (onTest _) fun _ c =>
    T.le (next (b := 1474 * v + 1024) (uses_enter hv _ _ _ _ _ _ _) ?_) (by omega)
  have hl := h _ _ e
  rintro ⟨first, ch⟩
  refine uses_up (T.le (seq (b := 1410 * v) (uses_picks hv _ _ _ _ _ _ (by omega)) fun places hp => ?_) (by omega))
  refine T.le (next (uses_filled hv _ _ _ _ _ _ _) fun _ => last (a := 64 * (4 * v + 18 * v))
    (T.le (uses_bodies hv _ _ _ _ _ (fun _ => uses_tested hv _ _ _ _ _ _) _ _ _ _ _) (Nat.mul_le_mul_right _ (by omega))) ?_) (by omega)
  exact fun _ => h.setList _ fun _ y => Option.some.inj y ▸ hl
theorem uses_call (h : k.Short) (d₁ n value) : (onCode o).T («call» A s k d₁ n value) (4 * v) (·.2.Short) :=
  onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onTest _) fun _ _ =>
    last (uses_up (uses_tested hv _ _ _ _ _ _)) fun _ => (h.close _).release _

/-! ## Moves -/
omit hv in
/-- All lists have at most 64 places. -/
def State.Short (σ : State slots Γ) : Prop := ∀ i, (σ.keepers i).Short
omit hv in
theorem short_start : (State.start : State slots Γ).Short := fun _ => Keeper.short_empty
omit hv in
theorem uses_at {σ : State slots Γ} (h : σ.Short) {step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)} {m : ℕ}
    (hs : (onCode o).T (step (σ.keepers i)) m (·.2.Short)) : (onCode o).T (σ.at i step) m (·.2.Short) := onMap (hs.imp fun _ hr => short_update h i hr)
/-- Each move makes at most 1504 v + 1024 calls. -/
theorem uses_move (a x) (m : Move slots Γ) {σ : State slots Γ} (h : σ.Short) : (onCode o).T (answer a x m σ) (1504 * v + 1024) (·.2.Short) := by
  cases m with
  | deal rest => refine gives ?_; split_ifs <;> exact h
  | toss i S J =>
    simp only [answer, toss]; split_ifs
    exacts [onto (onSample _) fun _ => h, gives h]
  | keep n r => 
    refine onElim (gives h) fun _ _ => T.le (a := v) (uses_at (σ := { σ with runs := σ.runs.set n none }) _ (fun j => h j) ?_) (by omega)
    exact onto (uses_H hv _) fun _ => (h _).keep _ _
  | commit i pid b K => rw [answer]; refine uses_at _ h ?_; exact (uses_commit hv _ _ _ (h i) _ _).le (by omega)
  | «open» i pid b K cm sum link =>
    refine onIte (fun _ => onMap (T.imp (uses_at _ h ((uses_open hv _ _ (h i) _ _ _ _ _).le (by omega))) fun r hr => ?_)) fun _ => gives h
    dsimp only; split_ifs <;> exact hr
  | take i pid b K sd => rw [answer]; refine uses_at _ h ?_; exact (uses_takeBlock hv _ (h i) _ _ _).le (by omega)
  | list i r =>
    exact onElse (Inv := State.Short) h <| free (onNeed _) fun _ _ => T.le (seq (b := 0) (uses_list hv (h i) _ _) fun ⟨_, _, _⟩ hk => gives (short_update h i hk))
      (by omega)
  | flags i d₁ start n coin => exact onElim (gives h) fun _ _ => uses_at _ h (uses_flags hv _ _ _ (h i) _ _ _ _)
  | «call» i d₁ n value => exact onElim (gives h) fun _ _ => uses_at _ h ((uses_call hv _ _ (h i) _ _ _).le (by omega))
omit hv in
/-- For each marker, a move makes at most 2^13 calls. -/
theorem uses_move_all (o : Ora (.pairs slots) Γ → Bool) (a x) (m : Move slots Γ) {σ : State slots Γ} (h : σ.Short) :
    (onCode o).T (answer a x m σ) (2 ^ 13) (·.2.Short) := (uses_move (weighs_one o) a x m h).le (by norm_num)
end Ogive.Pairs
