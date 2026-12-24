import RobustTables.Proof.Batches.Over.Eager.Early
import RobustTables.Proof.Batches.Over.Eager.Moves
import RobustTables.Proof.Batches.Over.Eager.Touch

/-! # Early draws: cells, and the moves that read them -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
namespace Early
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key}

/-- Two draws agree on all cells that were not read. -/
def Off (r : Right Y E) (ω ω' : Drawn F) : Prop :=
  (∀ rid S, r.1.rounds rid S = none → ω.1 rid S = ω'.1 rid S) ∧ ∀ rid, r.1.func.records rid = none → ω.2 rid = ω'.2 rid
theorem Off.mono {r r' : Right Y E} {ω ω'} (h : Off r ω ω') (a : ∀ rid S, r'.1.rounds rid S = none → r.1.rounds rid S = none)
    (b : Stands r.1.func r'.1.func) : Off r' ω ω' := ⟨fun rid S e => h.1 rid S (a rid S e), fun rid e => h.2 rid (b rid e)⟩

/-! ## A name appears -/
section Touch
variable (v : Raw F) (r : Right Y E) (rid : F.Dg) (S : Finset p.Party)
theorem touched_old {z} (h : r.1.rounds rid S = some z) : touched key false v r rid S = r := if_pos (by rw [h]; rfl)
theorem touched_rounds (rid' S') (h : (touched key false v r rid S).1.rounds rid' S' = none) : r.1.rounds rid' S' = none ∧ ¬ (rid' = rid ∧ S' = S) := by
  unfold touched at h
  split_ifs at h with e
  · exact ⟨h, fun ⟨a, b⟩ => by rw [← a, ← b, h] at e; cases e⟩
  all_goals
    have h : update r.1.rounds rid (update (r.1.rounds rid) S (some _)) rid' S' = none := h
    by_cases a : rid' = rid
    · subst a
      rw [update_self] at h
      by_cases b : S' = S
      · subst b; rw [update_self] at h; cases h
      · rw [update_of_ne b] at h; exact ⟨h, fun c => b c.2⟩
    · rw [update_of_ne a] at h; exact ⟨h, fun c => a c.1⟩
theorem touched_records : (touched key false v r rid S).1.func.records = r.1.func.records := by unfold touched; split <;> rfl
theorem touched_inv (h : Inv r) : Inv (touched key false v r rid S) := by
  have up (rid' S') (e : (r.1.rounds rid' S').isSome ∨ rid' = rid ∧ S' = S) : ((touched key false v r rid S).1.rounds rid' S').isSome := by
    rw [Option.isSome_iff_ne_none]
    intro n
    obtain ⟨a, b⟩ := touched_rounds v r rid S rid' S' n
    rcases e with e | e
    · rw [a] at e; cases e
    · exact b e
  by_cases e : (r.1.rounds rid S).isSome
  · rwa [touched, if_pos e]
  refine ⟨by rw [touched, if_neg e]; exact h.1, fun y hy => ?_⟩
  rw [touched, if_neg e] at hy
  rcases hy with ⟨a, hy⟩ | hy
  · exact ⟨rid, S, a, up _ _ (.inr ⟨rfl, rfl⟩), hy⟩
  · obtain ⟨rid', S', a, u, hy⟩ := h.2 y hy
    exact ⟨rid', S', a, up _ _ (.inl u), hy⟩
theorem touched_off {ω ω' : Drawn F} (h : Off r ω ω') : touched key false (ω.1 rid S) r rid S = touched key false (ω'.1 rid S) r rid S := by
  cases e : r.1.rounds rid S with
  | none => rw [h.1 rid S e]
  | some z => rw [touched_old _ _ _ _ e, touched_old _ _ _ _ e]
/-- The draws with one cell set. -/
def setRaw (ω : Drawn F) (v : Raw F) : Drawn F := (update ω.1 rid (update (ω.1 rid) S v), ω.2)
theorem off_setRaw {r : Right Y E} (h : r.1.rounds rid S ≠ none) (ω) : Off r (setRaw rid S ω v) ω := ⟨fun rid' S' e => by
  by_cases a : rid' = rid
  · subst a; simp only [setRaw, update_self]; exact update_of_ne (by rintro rfl; exact h e) ..
  · simp only [setRaw, update_of_ne a], fun _ _ => rfl⟩
theorem touch_cell (G : Right Y E → Drawn F → ℝ≥0∞) (h : ∀ r' v ω, r'.1.rounds rid S ≠ none → G r' (setRaw rid S ω v) = G r' ω) :
    mean (unif (Drawn F)) (fun ω => G (touched key false (ω.1 rid S) r rid S) ω) =
      mean (unif (Raw F)) fun v => mean (unif (Drawn F)) (G (touched key false v r rid S)) := by
  cases e : r.1.rounds rid S with
  | some z => simp only [touched_old _ _ _ _ e, mean_const]
  | none =>
    exact cell (fun ω : Drawn F => ω.1 rid S) (setRaw rid S) (fun _ _ => by simp [setRaw]) (fun _ _ => by simp [setRaw])
      (fun v => G (touched key false v r rid S)) fun b v ω => h _ v ω fun n => (touched_rounds b r rid S rid S n).2 ⟨rfl, rfl⟩
theorem fresh (names : Y.Ok) (h : Inv r) (e : r.1.rounds rid S = none) (a y) (at' : Y.At rid S a y) : y ∉ r.2.2.1.desk.book.made := fun m => by
  obtain ⟨rid', S', a', u, at''⟩ := h.2 y m
  have : Y.name rid S a = Y.name rid' S' a' := by
    rcases at' with rfl | rfl | rfl <;> rcases at'' with e | e | e <;> first | exact Item.attempt.inj e | exact Item.kit.inj e | exact Item.coin.inj e | cases e
  obtain ⟨rfl, rfl, -⟩ := names.names _ _ _ _ _ _ this
  rw [e] at u; cases u
end Touch

/-! ## A start -/
variable (X) in
/-- The end of a start, with the stream h for the copy. -/
def ending (r r' : Right Y E) (j : p.Party) (rid : F.Dg) (o : Request F) (h : F.Sources × F.Values) (a : E.Answer × Copy Y E) : E.Answer × Right Y E :=
  let s := if r.1.func.records rid = none ∧ a.2.func.records rid ≠ none then dealt X a.2 rid o h else a.2
  (a.1, match a.1 with
    | .started rid _ => { s with home := { r.1.home with runs := update r.1.home.runs j (update (r.1.home.runs j) (r.1.home.salts j) (some (rid, o))) } }
    | _ => s, r'.2)
theorem ending_keeps (r r' : Right Y E) (j rid o h a) : let z := (ending X r r' j rid o h a).2
    z.1.rounds = a.2.rounds ∧ z.1.key = a.2.key ∧ z.1.func.records = a.2.func.records ∧ z.2 = r'.2 := by
  unfold ending
  dsimp only
  split <;> split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem ahead_start (ω : Drawn F) (j t) (r : Right Y E) : ahead X N g key false ω (.start j t) r =
    if r.1.home.fixed.isSome ∧ r.1.key ≠ none then (X.request t).elim (.pure (.refused, r)) fun o =>
      let rid : F.Dg := g.hash (.inl (.name (.inr t))); let r' := touched key false (ω.1 rid o.crew) r rid o.crew
      (engOn X g.hash r'.1 (.inr (.start j (.inr t) ()))).map (ending X r r' j rid o (ω.2 rid))
    else .pure (.refused, r) := rfl
theorem right_start (ok : F.Ok) (names : Y.Ok) (j t) (r : Right Y E) (i : Inv r) : right X N g key (.start j t) r =
    if r.1.home.fixed.isSome ∧ r.1.key ≠ none then (X.request t).elim (.pure (.refused, r)) fun o =>
      let rid : F.Dg := g.hash (.inl (.name (.inr t)))
      (unif (Raw F)).bind fun v => let r' := touched key false v r rid o.crew
        (engOn X g.hash r'.1 (.inr (.start j (.inr t) ()))).bind fun a => (unif (F.Sources × F.Values)).map fun h => ending X r r' j rid o h a
    else .pure (.refused, r) := by
  simp only [right, Copy.move, runR_ite]
  split_ifs with c
  swap
  · exact PMF.pure_map ..
  cases X.request t with
  | none => exact PMF.pure_map ..
  | some o =>
    simp only [Option.elim_some, runR_bind, runR_inner, fixed_call, PMF.pure_map, PMF.pure_bind]
    rw [touch_law ok names _ _ _ _ (i.1 c.2) (fresh r _ _ names i), PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    simp only [comp]
    rw [runR_engine, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [comp, ending, runR_ite]
    split_ifs
    · simp only [runR_bind, Copy.deal, runR_map, runR_sample, runR_pure, PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
      rfl
    · simp only [runR_bind, runR_pure, PMF.pure_bind, PMF.pure_map]
      exact (PMF.map_const ..).symm
theorem right_read (ok : F.Ok) (names : Y.Ok) (rid S) (r : Right Y E) (i : Inv r) : right X N g key (.read rid S) r =
    if r.1.home.fixed.isSome ∧ r.1.key ≠ none ∧ p.T ≤ #S then (unif (Raw F)).map fun v =>
      let r' := touched key false v r rid S; ((r'.1.rounds rid S).map (·.1), r') else .pure (none, r) := by
  simp only [right, Copy.move, runR_ite]
  split_ifs with c
  · rw [runR_map, touch_law ok names _ _ _ _ (i.1 c.2.1) (fresh r _ _ names i), PMF.map_comp, PMF.map_comp]; rfl
  · exact PMF.pure_map ..
theorem ahead_other (ω : Drawn F) (x : Turn Y E) (h : (∀ rid S, x ≠ .read rid S) ∧ ∀ j t, x ≠ .start j t) (r : Right Y E) :
    ahead X N g key false ω x r = right X N g key x r := by
  cases x with
  | read rid S => exact (h.1 rid S rfl).elim
  | start j t => exact (h.2 j t rfl).elim
  | fix k marks beside =>
    simp only [ahead, right, Copy.move, runR_ite]
    by_cases c : r.1.home.fixed.isSome
    · rw [if_pos c, if_pos c, runR_pure, PMF.pure_map]
    · rw [if_neg c, if_neg c, runR_map, runR_engine, PMF.map_comp, PMF.map_comp]; rfl
  | _ => rfl
theorem kinds (x : Turn Y E) : (∃ rid S, x = .read rid S) ∨ (∃ j t, x = .start j t) ∨ ((∀ rid S, x ≠ .read rid S) ∧ ∀ j t, x ≠ .start j t) := by
  cases x <;> simp

end Early

end RobustTables.Batch.Over
