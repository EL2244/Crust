import Nunatak.Proof.StrongMask.Step
/-! # What the strong test never reads of one attempt

The test of a strong hybrid reads the pieces that an attempt used only for attempts whose forgery must not come near,
and a signature only where the attempt showed an accepted outcome. After attempt `τ` of the hop, whose test is that the
forgery is not its own triple, the rest of the run reads of it what it shows, and its signature only if accepted
(`val_eraseAt`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- An attempt with the pieces that it used forgotten, and its signature if it showed no accepted outcome. -/
def AttemptRec.eraseS (t : AttemptRec) : AttemptRec :=
  { t with X := fun _ => 0, P := fun _ => Classical.ofNonempty, sig := if t.rel.isSome then t.sig else none }
/-- Attempt `τ` forgotten as `eraseS` does, and the others kept. -/
def eraseIdx (τ j : ℕ) (t : AttemptRec) : AttemptRec := if j = τ then t.eraseS else t
/-- The state with the nonces' hidden pieces and what attempt `τ` used forgotten. -/
def State.eraseAt (τ : ℕ) (s : State) : State :=
  ⟨s.nonces.map NonceRec.canon, s.attempts.mapIdx (eraseIdx τ), s.log, s.stopped⟩

theorem AttemptRec.eraseS_eraseS (t : AttemptRec) : t.eraseS.eraseS = t.eraseS := by
  simp only [AttemptRec.eraseS]
  split_ifs <;> simp_all
theorem eraseIdx_eraseIdx (τ j : ℕ) (t : AttemptRec) : eraseIdx τ j (eraseIdx τ j t) = eraseIdx τ j t := by
  unfold eraseIdx; split_ifs
  · exact t.eraseS_eraseS
  · rfl
theorem State.eraseAt_eraseAt (τ : ℕ) (s : State) : (s.eraseAt τ).eraseAt τ = s.eraseAt τ := by
  simp only [State.eraseAt, List.map_map, List.mapIdx_mapIdx, State.mk.injEq, and_true]
  refine ⟨List.map_congr_left fun r _ => NonceRec.canon_canon r, ?_⟩
  exact congrArg (List.mapIdx · s.attempts) (funext fun j => funext fun t => eraseIdx_eraseIdx τ j t)
theorem State.eraseAt_length (τ : ℕ) (s : State) : (s.eraseAt τ).attempts.length = s.attempts.length :=
  List.length_mapIdx ..
theorem State.eraseAt_nonces_get (τ : ℕ) (s : State) (n : ℕ) :
    (s.eraseAt τ).nonces[n]? = s.nonces[n]?.map NonceRec.canon := List.getElem?_map ..
theorem State.eraseAt_attempts_get (τ : ℕ) (s : State) (a : ℕ) :
    (s.eraseAt τ).attempts[a]? = s.attempts[a]?.map (eraseIdx τ a) := List.getElem?_mapIdx ..

theorem State.eraseAt_afterAttempt (τ : ℕ) (s : State) (n : ℕ) (r : NonceRec) (msg : Bytes)
    (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
    ((s.eraseAt τ).afterAttempt n r.canon msg res).eraseAt τ = (s.afterAttempt n r msg res).eraseAt τ := by
  simp only [State.eraseAt, State.afterAttempt, List.map_set, List.map_map, List.mapIdx_append, List.mapIdx_mapIdx,
    List.mapIdx_cons, List.mapIdx_nil, List.length_mapIdx, State.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · congr 1
    exact List.map_congr_left fun r _ => NonceRec.canon_canon r
  · congr 1
    exact congrArg (List.mapIdx · s.attempts) (funext fun j => funext fun t => eraseIdx_eraseIdx τ j t)

theorem State.eraseAt_reveal (τ : ℕ) (s : State) (a : ℕ) :
    (((s.eraseAt τ).reveal a).1, ((s.eraseAt τ).reveal a).2.eraseAt τ) = ((s.reveal a).1, (s.reveal a).2.eraseAt τ) := by
  unfold State.reveal
  rw [State.eraseAt_attempts_get]
  rcases s.attempts[a]? with _ | t
  · simp only [Option.map_none, State.eraseAt_eraseAt]
  · simp only [Option.map_some]
    have hn : (eraseIdx τ a t).nonce = t.nonce := by unfold eraseIdx; split_ifs <;> rfl
    rw [hn, State.eraseAt_nonces_get]
    rcases s.nonces[t.nonce]? with _ | r
    · simp only [Option.map_none, State.eraseAt_eraseAt]
    · simp only [Option.map_some]
      by_cases hc : r.spent = false ∧ r.last = some a
      · have hc' : r.canon.spent = false ∧ r.canon.last = some a := hc
        rw [if_pos hc', if_pos hc]
        have hv : (eraseIdx τ a t).view = t.view := by unfold eraseIdx; split_ifs <;> rfl
        have hr : (eraseIdx τ a t).rel = t.rel := by unfold eraseIdx; split_ifs <;> rfl
        have hs : (eraseIdx τ a t).stops = t.stops := by unfold eraseIdx; split_ifs <;> rfl
        have hm : (eraseIdx τ a t).msg = t.msg := by unfold eraseIdx; split_ifs <;> rfl
        have hsig : (if t.rel.isSome then [((eraseIdx τ a t).msg, (eraseIdx τ a t).sig)] else []) =
            (if t.rel.isSome then [(t.msg, t.sig)] else []) := by
          split_ifs with h
          · unfold eraseIdx; split_ifs
            · simp [AttemptRec.eraseS, h]
            · rfl
          · rfl
        simp only [hv, hr, hs, hsig]
        simp only [State.eraseAt, List.map_set, List.map_map, List.mapIdx_mapIdx, Prod.mk.injEq, true_and,
          State.mk.injEq, and_true]
        refine ⟨?_, ?_⟩
        · congr 1
          · exact List.map_congr_left fun r _ => NonceRec.canon_canon r
          · simp only [NonceRec.canon, canon_canon]
        · exact congrArg (List.mapIdx · s.attempts) (funext fun j => funext fun t => eraseIdx_eraseIdx τ j t)
      · have hc' : ¬ (r.canon.spent = false ∧ r.canon.last = some a) := hc
        rw [if_neg hc', if_neg hc]
        simp only [State.eraseAt_eraseAt]

section Lazy
variable (H : Bytes → Out) (pk : PK) (F : Body)

theorem lazy_eraseAt_step (τ : ℕ) (x : Empty ⊕ Ask) (s : State) :
    (host H pk (lazy F) x s).map (fun r => (r.1, r.2.eraseAt τ)) =
      (host H pk (lazy F) x (s.eraseAt τ)).map (fun r => (r.1, r.2.eraseAt τ)) := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    rw [host_nonce, host_nonce, PMF.map_comp, PMF.map_comp]
    congr 1
    funext x
    simp only [Function.comp, State.eraseAt, List.map_append, List.map_map, List.map_cons, List.map_nil, Prod.mk.injEq,
      true_and, State.mk.injEq, and_true, List.mapIdx_mapIdx]
    refine ⟨?_, ?_⟩
    · congr 1
      exact List.map_congr_left fun r _ => by simp only [Function.comp, NonceRec.canon_canon]
    · exact (congrArg (List.mapIdx · s.attempts) (funext fun j => funext fun t => eraseIdx_eraseIdx τ j t)).symm
  | attempt n P msg =>
    rw [host_attempt, host_attempt, State.eraseAt_nonces_get]
    rcases s.nonces[n]? with _ | r
    · simp only [Option.map_none, PMF.pure_map, State.eraseAt_eraseAt]
    · simp only [Option.map_some]
      show _ = PMF.map _ (if r.spent = true then _ else _)
      split_ifs
      · simp only [PMF.pure_map, State.eraseAt_eraseAt]
      · rw [PMF.map_comp, PMF.map_comp, State.eraseAt_length]
        simp only [NonceRec.canon]
        rw [law_lazy_canon]
        congr 1
        funext res
        simp only [Function.comp]
        have := State.eraseAt_afterAttempt τ s n r msg res
        simp only [NonceRec.canon] at this
        rw [this]
  | reveal a =>
    rw [host_reveal, host_reveal, PMF.pure_map, PMF.pure_map]
    exact congrArg PMF.pure (State.eraseAt_reveal τ s a).symm

/-- The rest of a run reads nothing that `State.eraseAt τ` forgets, for a last test that reads nothing of it. -/
theorem val_eraseAt (τ : ℕ) {last : Bytes × Sig → State → ℝ≥0∞} (hl : ∀ o s, last o (s.eraseAt τ) = last o s) (p : Run)
    (s : State) : val H pk (lazy F) last p s = val H pk (lazy F) last p (s.eraseAt τ) := by
  have e1 := lawWith_abs (h := host H pk (lazy F)) (State.eraseAt τ) (h' := fun x t => (host H pk (lazy F) x t).map
    fun r => (r.1, r.2.eraseAt τ)) (fun x t => lazy_eraseAt_step H pk F τ x t) p s
  have e2 := lawWith_abs (h := host H pk (lazy F)) (State.eraseAt τ) (h' := fun x t => (host H pk (lazy F) x t).map
    fun r => (r.1, r.2.eraseAt τ)) (fun x t => lazy_eraseAt_step H pk F τ x t) p (s.eraseAt τ)
  rw [State.eraseAt_eraseAt] at e2
  unfold val
  rw [← mean_congr _ fun r _ => hl r.1 r.2, ← mean_congr (lawWith _ p (s.eraseAt τ)) fun r _ => hl r.1 r.2]
  have m1 := congrArg (mean · fun r => last r.1 r.2) e1
  have m2 := congrArg (mean · fun r => last r.1 r.2) e2
  simp only [mean_map] at m1 m2
  rw [m1, m2]
end Lazy

end Nunatak
