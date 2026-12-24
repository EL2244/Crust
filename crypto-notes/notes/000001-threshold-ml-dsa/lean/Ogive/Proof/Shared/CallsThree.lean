import Ogive.Proof.Shared.Calls
import Ogive.Statement.Three.Game
/-! # Counts of calls for three signers -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common Common.Hop Logic
variable {Γ : Setting} {α β : Type} {o : Ora .three Γ → Bool} {v : ℕ}

theorem uses_own [Zero α] {p : Fin 3} {x : Fin 3 → Code Γ α} {a : ℕ} (h : ∀ g, (onCode o).U (x g) a) : (onCode o).U (own p x) (3 * a) :=
  onEach fun _ => onIte (fun _ => ret) fun _ => h _
theorem uses_staged [Zero α] {l : List β} {x : Fin 64 → β → Code Γ α} {a : ℕ} (h : ∀ m y, (onCode o).U (x m y) a) : (onCode o).U (staged l x) (64 * a) :=
  onEach fun _ => onElim ret fun _ _ => h _ _
variable (hv : Weighs o v) (pid : Hash) (S : Seats Γ) (x : Named Γ) (A : Mat) (t : Vec 6 Fq) (s : Γ.Party → Pair) (i : Γ.Party) {k : Keeper Γ}
include hv
theorem uses_mask (n g) : (onCode o).U (mask pid S x n g) v := onIte (fun _ => uses_F hv _) fun _ => ret
theorem uses_loose (n g) : (onCode o).U (loose pid S x n g) v := onIte (fun _ => uses_F hv _) fun _ => ret
theorem uses_piece (n g) : (onCode o).U (piece pid S x n g) (6 * v) :=
  onIte (fun _ => T.le (next (uses_F hv _) fun _ => next (onEach fun _ => uses_mask hv _ _ _ _ _) fun _ => next (uses_loose hv _ _ _ _ _) fun _ =>
    Logic.last (uses_loose hv _ _ _ _ _) fun _ => trivial) (by omega)) fun _ => T.le (uses_loose hv _ _ _ _ _) (by omega)
theorem uses_list (h : k.Short) (pk r) : (onStep o).T (list k pk r) (7 * v + 2) (·.2.2.Short) := by
  refine T.le (seq (b := 3 * (2 * v)) (Ogive.uses_list hv h pk r _ _) ?_) (by omega)
  rintro ⟨d₁, P, k'⟩ h'
  exact Logic.last (uses_up (uses_own fun _ => uses_halfOf hv _ _ _ _ _)) fun _ => h'
theorem uses_count (y c g) : (onCode o).U (count A s S y c g) (4 * v) :=
  T.le (next (uses_nonce hv _ _ _ _ _ _) fun _ => Logic.last (uses_stream hv _ _ _ _) fun _ => trivial) (by omega)
theorem uses_pieces (P st) : (onCode o).U (pieces pid P st) (1152 * v) := T.le (uses_own fun _ => uses_staged fun _ _ => uses_piece hv _ _ _ _ _) (by omega)
theorem uses_claim (P d st told claimed n) : (onStep o).U (claim pid P d st told claimed n) (1153 * v) :=
  free (onTest _) fun _ _ => T.le (next (uses_up (uses_pieces hv _ _ _)) fun _ => uses_up (uses_H hv _)) (by omega)
theorem uses_enter (d₁ l P r) : (onStep o).U (enter d₁ l P r) (1153 * v) := by
  cases r with
  | first n kit coin =>
    simp only [enter]; split
    · exact T.le (next (uses_up (uses_own fun _ => uses_halves hv _ _ _ _)) fun _ => free (onTest _) fun _ _ => Logic.last (uses_up (uses_H hv _)) fun _ => trivial)
        (by omega)
    · exact onFail
  | later n kit told =>
    simp only [enter]; split
    · exact Logic.last (uses_claim hv _ _ _ _ _ _ _) fun _ => trivial
    · exact onFail
  | release n told => exact onFail
theorem uses_veils (P d₂ places kit g) : (onCode o).U (veils pid P d₂ places kit g) (128 * v) := T.le (uses_staged fun _ _ => uses_stream hv _ _ _ _) (by omega)
theorem uses_score (h : k.Short) (d₁ r) : (onCode o).T (score A t s k d₁ r) (3593 * v + 1024) (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun l e => free (onNeed _) fun P _ =>
    T.le (next (b := 2440 * v + 1024) (uses_enter hv _ _ _ _) ?_) (by omega)
  have hl := h _ _ e
  rintro ⟨n, kit, coin, d₂, d, done⟩
  refine free (onTest _) fun _ c => uses_up ?_
  refine T.le (next (uses_H hv _) fun _ => next (uses_picks hv _ _ _ _ _ _ (by omega)).any fun _ => next (uses_H hv _) fun _ =>
    next (uses_own fun _ => uses_staged fun _ _ => next (uses_mask hv _ _ _ _ _) fun _ => Logic.last (uses_count hv _ _ _ _ _ _) fun _ => trivial) fun _ =>
    next (uses_own fun _ => uses_stream hv _ _ _ _) fun _ => next (uses_veils hv _ _ _ _ _ _) fun _ => next (uses_veils hv _ _ _ _ _ _) fun _ =>
    Logic.last (uses_pieces hv _ _ _) fun _ => ?_) (by omega)
  exact (h.setPool _ _).setList _ fun _ y => by cases y; exact hl
theorem uses_sealOf (p lb) : (onCode o).U (sealOf S p lb) (2 * v) := T.le (next (uses_F hv _) fun _ => Logic.last (uses_F hv _) fun _ => trivial) (by omega)
theorem uses_covered (p lb) : (onCode o).U (covered pid S p lb) (9 * v) :=
  T.le (onEach fun _ => onIte (fun _ => ret) fun _ => next (uses_F hv _) fun _ => Logic.last (uses_stream hv _ _ _ _) fun _ => trivial) (by omega)
theorem uses_release (h : k.Short) (d₁ n told) : (onCode o).T (release A s i k d₁ n told) (1175 * v) (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun l e => free (onNeed _) fun P _ => ?_
  have hl := h _ _ e
  split
  · refine free (onTest _) fun _ _ => free (onNeed _) ?_
    rintro ⟨called, y, pk⟩ -
    refine T.le (next (uses_claim hv _ _ _ _ _ _ _) fun _ => uses_up (next (uses_H hv _) fun _ => next (uses_H hv _) fun _ => next (uses_sealOf hv _ _ _) fun _ =>
      next (uses_own fun _ => umap (uses_nonce hv _ _ _ _ _ _)) fun _ => next (uses_F hv _) fun _ => next (uses_H hv _) fun _ => next (uses_H hv _) fun _ =>
      Logic.last (uses_covered hv _ _ _ _) fun _ => ?_)) (by omega)
    exact h.setList _ fun _ y => by cases y; exact hl
  · exact onFail
omit hv in
theorem short_reclaim (h : k.Short) (d₁ value) : (reclaim k d₁ value).2.Short := by
  unfold reclaim; split
  · split_ifs; exacts [(h.close _).release _, h.close _]
  · exact h.close _

/-! ## Moves -/
omit hv in
/-- All lists have at most 64 places. -/
def State.Short (σ : State Γ) : Prop := ∀ i, (σ.keepers i).Short
omit hv in
theorem short_start : (State.start : State Γ).Short := fun _ => Keeper.short_empty
omit hv in
theorem uses_at {σ : State Γ} (h : σ.Short) {step : Keeper Γ → Code Γ (α × Keeper Γ)} {m : ℕ}
    (hs : (onCode o).T (step (σ.keepers i)) m (·.2.Short)) : (onCode o).T (σ.at i step) m (·.2.Short) := onMap (hs.imp fun _ hr => short_update h i hr)
/-- Each move makes at most 3593 v + 1024 calls. -/
theorem uses_move (a y) (m : Move Γ) {σ : State Γ} (h : σ.Short) : (onCode o).T (answer a y m σ) (3593 * v + 1024) (·.2.Short) := by
  cases m with
  | deal rest => refine gives ?_; split_ifs <;> exact h
  | pool S J J' => exact onIte (fun _ => onto (onSample _) fun _ j => h j) fun _ => gives h
  | toss pid named => exact onElim (gives h) fun _ _ => onto (onSample _) fun _ j => h j
  | keep i pid =>
    refine gives ?_; split
    · dsimp only; split_ifs; exacts [short_update h i ((h i).keep _ _), h]
    · exact h
  | commit i pid b K => rw [answer]; refine uses_at _ h ?_; exact (uses_commit hv _ _ _ (h i) _ _).le (by omega)
  | «open» i pid b K cm sum => rw [answer]; refine uses_at _ h ?_; exact (uses_open hv _ _ (h i) _ _ _ _).le (by omega)
  | take i pid b K sd => rw [answer]; refine uses_at _ h ?_; exact (uses_takeBlock hv _ (h i) _ _ _).le (by omega)
  | list i r =>
    exact onElse (Inv := State.Short) h <| free (onNeed _) fun _ _ => T.le (seq (b := 0) (uses_list hv (h i) _ _) fun ⟨_, _, _⟩ hk => gives (short_update h i hk))
      (by omega)
  | score i d₁ r => refine onElim (gives h) fun _ _ => uses_at _ h ?_; exact uses_score hv _ _ _ (h i) _ _
  | release i d₁ n told => refine onElim (gives h) fun _ _ => uses_at _ h ?_; exact (uses_release hv _ _ _ (h i) _ _ _).le (by omega)
  | reclaim i d₁ value => rw [answer]; refine uses_at _ h ?_; exact gives (short_reclaim (h i) _ _)
omit hv in
/-- For each marker, a move makes at most 2^13 calls. -/
theorem uses_move_all (o : Ora .three Γ → Bool) (a y) (m : Move Γ) {σ : State Γ} (h : σ.Short) :
    (onCode o).T (answer a y m σ) (2 ^ 13) (·.2.Short) := (uses_move (weighs_one o) a y m h).le (by norm_num)
end Ogive.Three
