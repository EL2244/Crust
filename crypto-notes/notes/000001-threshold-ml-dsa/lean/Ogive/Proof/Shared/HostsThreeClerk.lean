import Ogive.Proof.Shared.Calls
import Ogive.Statement.Three.Clerk
import Common.Tools.Prog
/-! # Counts for the clerk of three signers -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop Logic

/-- The count of the calls below a host. -/
def Logic.served {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} (o : Q' → Bool) (h : (x : Q) → τ → Prog Q' R' (R x × τ)) : Logic (Prog Q R) where
  t p m P := ∀ s, (prog o).T (p.serve h s) m fun r => P r.1
  pure' k _ := gives k
  bind' k k' s := by rw [serve_seq]; exact seq (k s) fun y hy => k' y.1 hy y.2
  map' k s := by rw [serve_map]; exact onMap (k s)
  void' {α x _ _} k s := by
    show (prog o).T (((fun _ => ()) <$> x).serve h s) _ _
    rw [serve_map]; exact onMap ((k s).imp fun _ _ => trivial)
  mono' k l e s := (prog o).mono' (k s) l fun y => e y.1
namespace Three.Clerk
variable {Γ : Setting} {α : Type} {L : Logic (Code Γ)} {W : ℕ}
/-- A call for Score names at most 64 places. -/
def Small : Op Γ → Prop | .score _ _ r => r.sizes.1 ≤ 64 | _ => True
/-- All lists have at most 64 places. -/
def State.Short (σ : State Γ) : Prop := ∀ i, (σ.keepers i).Short
theorem short_start : (start : State Γ).Short := fun _ => Keeper.short_empty
theorem uses_at {σ : State Γ} (h : σ.Short) {i : Γ.Party} {step : Desk Γ → Code Γ (α × Desk Γ)} {m : ℕ}
    (hs : L.T (step (σ.keepers i)) m (·.2.Short)) : L.T (σ.at i step) m (·.2.Short) := onMap (hs.imp fun _ hr => short_update h i hr)
variable (hx : ∀ x, Small x → L.U (ask x) W) (i : Γ.Party) {k : Desk Γ} (h : k.Short)
include hx h
theorem uses_commit (pid a K) : L.T (commit i k pid a K) W (·.2.Short) := onElim (gives h) fun _ _ => onto (hx (.commit ..) trivial) fun
  | none => h.setPool _ _ | some none => (h.setPool _ _).drop _ | some (some _) => (h.setPool _ _).setBlock _ _
theorem uses_open (pid a K cm sum) : L.T («open» i k pid a K cm sum) W (·.2.Short) :=
  onElse (Inv := Keeper.Short) (h.setBlock _ _) <| free (onTest _) fun _ _ => Logic.last (umk (hx (.open ..) trivial)) fun _ => h.setBlock _ _
theorem uses_take (pid a K sd) : L.T (take i k pid a K sd) W (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.setBlock _ _) <| free (onNeed _) fun P _ => ?_
  split
  · exact free (onTest _) fun _ _ => Logic.last (umk (hx (.take ..) trivial)) fun _ => (h.setBlock _ _).release _
  · exact onFail
theorem uses_list (r) : L.T (list i k r) (W + W) (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) h <| free (onNeed _) fun _ _ => free (onTest _) fun _ t => free (onNeed _) fun l e => free (onTest _) fun _ _ => ?_
  have hl : l.length ≤ 64 := (length_mapM e).trans_le t.2.1
  refine next (onLift (hx (.name ..) trivial)) ?_
  rintro ⟨mu, d₁⟩
  refine free (onTest _) fun _ _ => Logic.last (onLift (hx (.list ..) trivial)) fun _ => ?_
  have := h.setList d₁ (l := some ⟨r.pid, mu, l, Turn.listed⟩) fun _ y => by cases y; exact hl
  dsimp only
  refine this.of_lists ?_
  simp only [Keeper.setList]
theorem uses_score (d₁ r) : L.T (score i k d₁ r) (W + W) (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun l e => free (onNeed _) fun P _ => next ?_ fun done => ?_
  · split
    · exact T.le (next (b := 0) (onLift (hx (.coin ..) trivial)) fun _ => free (onTest _) fun _ _ => ret) (by omega)
    · exact free (onTest _) fun _ _ => ret
    · exact onFail
  · have hl := h _ _ e
    refine free (onTest _) fun _ c => Logic.last (onLift (hx (.score i d₁ r) (by show _ ≤ 64; omega))) fun _ => ?_
    exact (h.setPool _ _).setList _ fun _ y => by cases y; exact hl
theorem uses_release (d₁ n told) : L.T (release i k d₁ n told) W (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.close _) <| free (onNeed _) fun l e => free (onTest _) fun _ _ => ?_
  have hl := h _ _ e
  split
  · refine free (onTest _) fun _ _ => free (onNeed _) fun _ _ => Logic.last (onLift (hx (.release ..) trivial)) fun _ => ?_
    exact h.setList _ fun _ y => by cases y; exact hl
  · exact onFail
theorem uses_reclaim (d₁ value) : L.T (reclaim i k d₁ value) W (·.2.Short) := by
  unfold reclaim; split
  · refine onto (hx (.shows ..) trivial) fun b => ?_
    split_ifs; exacts [(h.close _).release _, h.close _]
  · exact gives (h.close _)
omit h
/-- A move makes at most two calls of the vault. -/
theorem uses_move (hs : L.U (sample (unif Hash)) 0) (m : Move Γ) {σ : State Γ} (h : σ.Short) : L.T (answer m σ) (W + W) (·.2.Short) := by
  cases m with
  | deal rest => exact onIte (fun _ => gives h) fun _ => T.le (onto (hx (.deal _) trivial) fun _ i => h i) (by omega)
  | pool S J J' => exact onIte (fun _ => T.le (onto hs fun _ i => h i) (by omega)) fun _ => gives h
  | toss pid named => exact onElim (gives h) fun _ _ => T.le (onto (hx (.toss ..) trivial) fun _ i => h i) (by omega)
  | keep i pid =>
    refine gives ?_; split
    · dsimp only; split_ifs; exacts [short_update h i ((h i).keep _ _), h]
    · exact h
  | commit i pid b K => simp only [answer]; refine uses_at h ?_; exact (uses_commit hx _ (h i) _ _ _).le (by omega)
  | «open» i pid b K cm sum => simp only [answer]; refine uses_at h ?_; exact (uses_open hx _ (h i) _ _ _ _ _).le (by omega)
  | take i pid b K sd => simp only [answer]; refine uses_at h ?_; exact (uses_take hx _ (h i) _ _ _ _).le (by omega)
  | list i r => simp only [answer]; refine uses_at h ?_; exact uses_list hx _ (h i) _
  | score i d₁ r => simp only [answer]; refine uses_at h ?_; exact uses_score hx _ (h i) _ _
  | release i d₁ n told => simp only [answer]; refine uses_at h ?_; exact (uses_release hx _ (h i) _ _ _).le (by omega)
  | reclaim i d₁ value => simp only [answer]; refine uses_at h ?_; exact (uses_reclaim hx _ (h i) _ _).le (by omega)
omit hx
/-- Under a host of the vault that pays 1 for a call ora and W for each other small call, a run of the clerk pays q + 2 W n. -/
theorem calls_served {Q τ : Type} {R : Q → Type} {o : Q → Bool} {v : (x : Op Γ) → τ → Prog Q R (x.Reply × τ)}
    (ora : ∀ z s, (v (.ora z) s).Calls o 1) (rest : ∀ x s, Small x → (v x s).Calls o W) {𝒜 : Adversary Γ} {q n : ℕ} (c : Counted 𝒜 q n) (a) (s : τ) :
    Law.Calls o ((clerk 𝒜 a).serve v s) (q + (W + W) * n) := by
  unfold clerk
  rw [serve_map, serve_serve_pair]
  refine Law.calls_map.2 (Law.calls_map.2 (calls_serve (·.1.Short) (W + W) ?_ (c.1 a) (c.2 a) short_start))
  rintro (z | m) ⟨σ, t⟩ h
  · refine onMap ?_
    show (prog o).T (((·, σ) <$> ask (.ora z)).serve v t) 1 _
    rw [serve_map]
    refine onto (of_calls ?_) fun _ => h
    rw [ask, serve_call]; exact ora z t
  · refine onMap (uses_move (L := served o v) (fun x k s => ?_) (fun s => of_calls fun _ => trivial) m h t)
    rw [ask, serve_call]; exact of_calls (rest x s k)
end Three.Clerk
end Ogive
