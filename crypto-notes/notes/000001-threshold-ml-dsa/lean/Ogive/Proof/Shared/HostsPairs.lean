import Ogive.Proof.Shared.CallsFront
import Ogive.Proof.Shared.CallsPairs
import Ogive.Statement.Pairs.Bound
/-! # Two pairs: the calls of the hash of FIPS 204 by the front -/
noncomputable section
namespace Ogive.Pairs
open Classical Finset Function Common Common.Hop Logic
open Ogive.Front (onFront uses_run uses_core uses_draw each_zero)
variable {slots : Bool} {Γ : Setting} {α : Type}
namespace Front
variable (slots Γ) in
abbrev counts := onFront (.pairs slots) (model slots Γ)
variable (A : Mat) (t : Vec 6 Fq) (i : Γ.Party) (pid : Hash) (live : Option (List Bool)) {k : Keeper slots Γ}
theorem uses_commit (h : k.Short) (a K) : (counts slots Γ).T (commit A i pid k a K) 0 (·.2.Short) := by
  refine free (Ogive.Front.uses_commit _ _ _ _ h _ _) ?_
  rintro ⟨r, k'⟩ h'
  dsimp only; split
  · exact uses_run (next (uses_link weighs_fips _ _ _) fun _ => Logic.last (uses_F weighs_fips _) fun _ => h')
  · exact gives h'
theorem uses_open (h : k.Short) (a K cm sum x) : (counts slots Γ).T («open» A i pid k a K cm sum x) 0 (·.2.Short) :=
  onElim (gives (h.setBlock _ _)) fun _ _ => onMap (T.imp (Ogive.Front.uses_open _ _ _ _ (fun _ => void (Ogive.Front.uses_toss _ _)) h _ _ _ _ _)
    fun r hr => by dsimp only; split_ifs; exacts [Keeper.Short.setPool hr _ _, hr])
theorem uses_released (x) : (counts slots Γ).U (released x) 0 := free onGet fun _ _ => umap (uses_core rfl)
theorem uses_flags (h : k.Short) (d₁ start n coin) : (counts slots Γ).T (flags A t live k d₁ start n coin) 1024 (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun l e => free (onNeed _) fun P _ => free (onNeed _) fun _ _ => free (onTest _) fun _ c =>
    free (umk (uses_run (onRun (uses_enter weighs_fips _ _ _ _ _ _ _)))) ?_
  have hl := h _ _ e
  rintro ⟨first, ch⟩ -
  refine onLift (seq (b := 0) (uses_run (uses_picks weighs_fips _ _ _ _ _ _ (by omega))) fun places _ =>
    free (uses_run (onEach fun _ => uses_coinOf weighs_fips _ _ _ _)) fun _ _ =>
    free (each_zero fun _ => onElim ret fun _ _ => onIte (fun _ => uses_released _) fun _ => ret) fun _ _ => ?_)
  dsimp only
  split_ifs
  all_goals
    refine free (P := fun _ => True) (by first | exact ret | exact umap (uses_draw _)) fun _ _ =>
      free (uses_run (T.le (uses_bodies weighs_fips _ _ _ _ _ (a := 0) (fun _ => ret) _ _ _ _ _) (by simp))) ?_
    rintro ⟨out, ch'⟩ -
    exact free (uses_draw _) fun _ _ => gives (h.setList _ fun _ y => by cases y; exact hl)
theorem uses_call (h : k.Short) (d₁ n value) : (counts slots Γ).T («call» k d₁ n value) 0 (·.2.Short) :=
  onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onNeed _) fun _ _ => free (onTest _) fun _ _ =>
    Logic.last (onLift (uses_released _)) fun _ => (h.close _).release _
def State.Short (σ : State slots Γ) : Prop := ∀ i, (σ.keepers i).Short
theorem uses_at {σ : State slots Γ} (h : σ.Short) {step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)} {m : ℕ}
    (hs : (counts slots Γ).T (step (σ.keepers i)) m (·.2.Short)) : (counts slots Γ).T (σ.at i step) m (·.2.Short) :=
  onMap (hs.imp fun _ hr => short_update h i hr)
theorem uses_plain (a) (m : Move slots Γ) {σ : State slots Γ} (h : σ.Short) : (counts slots Γ).T (plain a m σ) 1024 (·.2.Short) :=
  onMap (uses_run (uses_move weighs_fips a none m h))
theorem uses_move (a) (m : Move slots Γ) {σ : State slots Γ} (h : σ.Short) : (counts slots Γ).T (answer a m σ) 1024 (·.2.Short) := by
  cases m with
  | deal rest => exact onIte (fun _ => gives h) fun _ => onto (uses_core rfl) fun _ j => h j
  | toss i S J => exact uses_plain _ _ h
  | keep n r => exact uses_plain _ _ h
  | take i pid b K sd => exact uses_plain _ _ h
  | commit i pid b K =>
    refine onIte (fun _ => uses_at _ h ?_) fun _ => uses_plain _ _ h
    exact (uses_commit _ _ _ (h i) _ _).le (by omega)
  | «open» i pid b K cm sum link =>
    refine onIte (fun _ => onIte (fun _ => onMap (T.imp (uses_at _ h ?_) fun r hr => ?_)) fun _ => gives h) fun _ => uses_plain _ _ h
    · exact (uses_open _ _ _ (h i) _ _ _ _ _).le (by omega)
    · dsimp only; split_ifs <;> exact hr
  | list i r =>
    refine onElse (Inv := State.Short) h <| free (onNeed _) fun _ _ => T.le (seq (b := 0) (mk' (uses_run (uses_list weighs_fips (h i) _ _))) ?_) (by omega)
    rintro ⟨reply, d₁, k⟩ hk
    refine onLift ?_
    dsimp only
    split_ifs
    · exact Logic.last (onElim ret fun _ _ => free (uses_run (onEach fun _ => uses_coinOf weighs_fips _ _ _ _)) fun _ _ =>
        onRun (Ogive.Front.uses_place _ _ _ (fun _ _ => umap (uses_run (uses_tested weighs_fips _ _ _ _ _ _))) _ _)) fun _ => short_update h i hk
    · exact free ret fun _ _ => gives (short_update h i hk)
  | flags i d₁ start n coin =>
    refine onElim (gives h) fun _ _ => uses_at _ h ?_
    exact onIte (fun _ => uses_flags _ _ _ (h i) _ _ _ _) fun _ => uses_run (Pairs.uses_flags weighs_fips _ _ _ (h i) _ _ _ _)
  | «call» i d₁ n value =>
    refine onElim (gives h) fun _ _ => uses_at _ h ?_
    exact T.le (onIte (fun _ => uses_call (h i) _ _ _) fun _ => uses_run (Pairs.uses_call weighs_fips _ _ (h i) _ _ _)) (by omega)
end Front
/-- The first part of Hosts. -/
theorem hosts_front (slots) (Γ : Setting) (𝒜 : Adversary slots Γ) (q n) (h : Counted 𝒜 q n) (a) :
    Law.Calls Core.Call.isHash (front 𝒜 a) (hashes q n) := by
  refine Law.calls_map.2 (Law.calls_mono (calls_serve (fun σ => σ.1.Short) 1024 ?_ (h.1 a) (h.2 a) fun _ => Keeper.short_empty) (by unfold hashes; omega))
  rintro (z | m) ⟨σ, s⟩ hσ
  · exact onto (uses_run (uses_answer weighs_fips z) s) fun _ => hσ
  · exact onMap (Front.uses_move a m hσ s)
end Ogive.Pairs
