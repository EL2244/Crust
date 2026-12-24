import LargeTables.Proof.Join.Bad.LateStart

/-! # A pass on a filled state -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

/-- The change after a pass. -/
def post (C' : Finset p.Party) (key : KeyOnly.Key) (f : F.setting.Func) (i : p.Party) (n : ℕ) (u : F.setting.Func) : F.setting.Func :=
  match u.passed i n with
  | some g => if f.made g = none ∧ orderOf f i n = some .first then setKey C' key u g else u
  | none => u
theorem post_fill (c c' : Cells F) (f : F.setting.Func) (i n u) : post C' key (fillF C' c f) i n (fillF C' c' u) = fillF C' c' (post C' key f i n u) := by
  unfold post; rw [orderOf_fillF]
  change (match u.passed i n with | some g => if f.made g = none ∧ _ then _ else _ | none => _) = _
  cases u.passed i n with
  | none => rfl
  | some g => simp only; split_ifs <;> rfl
theorem engine_pass (f : F.setting.Func) (d : F.Dg → Option (Items F)) (i n e a y) : engineM C C' X key (.inr (.pass i n e a y)) (f, d) =
    let fin (u : F.setting.Func) := ((), post C' key f i n u, d)
    match f.joined i n, (f.joined i n).bind f.records with
    | some rid, some R => if f.passed i n = none ∧ ∀ j ∉ C, (R.priv j).isSome then onPrime (descend e 0 rid) >>= fun g =>
        if R.first = some g then pure (fin { f with passed := put f.passed i n (some g) })
        else if R.first = none ∧ f.made g = none ∧ R.prog.Within a then
          (fun piece => fin (firstAt f i n rid g R (R.prog.outs C' (valuesOf C' f R piece a) y))) <$> sample R.prog.pieces
        else pure (fin f)
      else pure (fin f)
    | _, _ => pure (fin f) := by
  have e₀ : engineM C C' X key (.inr (.pass i n e a y)) (f, d) =
      (fun r => ((), post C' key f i n r.2, d)) <$> onPrime (adversary C C' (.pass i n e a y) f) := by
    simp only [engineM, copyBy, Functor.map_map]; congr 1; funext r
    unfold post; cases r.2.passed i n with
    | none => rfl
    | some g => simp only; split_ifs <;> rfl
  rw [e₀]; simp only [adversary, onPrime]
  cases f.joined i n with
  | none => rfl
  | some rid =>
    simp only [Option.bind_some]
    cases f.records rid with
    | none => rfl
    | some B =>
      simp only
      split_ifs
      · simp only [via_bind, map_bind]
        refine bind_congr fun g => ?_
        split_ifs
        · rfl
        · simp only [via_map, via_sample, Functor.map_map]; rfl
        · rfl
      · rfl
theorem first_fill (c c' : Cells F) (f : F.setting.Func) (i n rid g) (B : F.setting.Record) (o) :
    firstAt (fillF C' (mix rid c c') f) i n rid g (hide C' (mix rid c c') rid B) o = fillF C' c' (firstAt (fillF C' c f) i n rid g (hide C' c rid B) o) := by
  unfold firstAt fillF; congr 1; funext r
  by_cases e : r = rid
  · subst e
    simp only [update_self, Option.map_some, Option.some.injEq]
    rw [if_neg (by simp [Hides]), hide_congr (mix r c c') c r B fun _ _ => if_pos rfl]
  · simp only [update_of_ne e]
    change (f.records r).map (hide C' (mix rid c c') r) = ((f.records r).map (hide C' c r)).map (hide C' c' r)
    rw [Option.map_map]; congr 1; funext B'
    exact (hide_congr _ c' r B' fun _ _ => if_neg e).trans (hide_hide ..).symm

theorem stable_pass (i n e a y) (s : Mid F) : Stable C' fun c => mid C C' N X ν key (.engine (.pass i n e a y)) (fill C' c s) := by
  obtain ⟨H, f, d⟩ := s
  have plain (u : F.setting.Func) : Stable (A := Unit) C' fun c => pure ((), H, post C' key (fillF C' c f) i n (fillF C' c u), d) :=
    .of_map (pure ((), H, post C' key f i n u, d)) fun c => by rw [post_fill]; rfl
  simp only [mid_engine, fill, engine_pass]
  change Stable C' fun c => _ <$> (match f.joined i n, (f.joined i n).bind (fillF C' c f).records with | some rid, some R => _ | _, _ => _)
  cases f.joined i n with
  | none => exact plain f
  | some rid =>
    simp only [Option.bind_some, fillF_records]
    cases f.records rid with
    | none => exact plain f
    | some B =>
      simp only [Option.map_some, hide_first, hide_prog]
      by_cases ok : f.passed i n = none ∧ ∀ j ∉ C, (B.priv j).isSome
      swap
      · have ok' (c) : ¬ ((fillF C' c f).passed i n = none ∧ ∀ j ∉ C, ((hide C' c rid B).priv j).isSome) :=
          fun h => ok ⟨h.1, fun j hj => (hide_some c rid B j).symm.trans (h.2 j hj)⟩
        simp only [if_neg (ok' _)]; exact plain f
      have ok' (c) : (fillF C' c f).passed i n = none ∧ ∀ j ∉ C, ((hide C' c rid B).priv j).isSome :=
        ⟨ok.1, fun j hj => (hide_some c rid B j).trans (ok.2 j hj)⟩
      simp only [if_pos (ok' _), map_bind]
      refine Stable.after _ fun g => ?_
      by_cases h₁ : B.first = some g
      · simp only [if_pos h₁]; exact plain { f with passed := put f.passed i n (some g) }
      simp only [if_neg h₁]
      by_cases h₂ : B.first = none ∧ f.made g = none ∧ B.prog.Within a
      swap
      · have h₂' (c) : ¬ (B.first = none ∧ (fillF C' c f).made g = none ∧ B.prog.Within a) := h₂
        simp only [if_neg (h₂' _)]; exact plain f
      have h₂' (c) : B.first = none ∧ (fillF C' c f).made g = none ∧ B.prog.Within a := h₂
      simp only [if_pos (h₂' _), Functor.map_map]
      refine .of_mix rid fun c c' => ?_
      rw [Functor.map_map]; congr 1; funext piece
      have v : valuesOf C' (fillF C' (mix rid c c') f) (hide C' (mix rid c c') rid B) piece a = valuesOf C' (fillF C' c f) (hide C' c rid B) piece a := by
        rw [hide_congr (mix rid c c') c rid B fun _ _ => if_pos rfl]; rfl
      rw [v, first_fill, post_fill]
      have w : post C' key (fillF C' c f) i n = post C' key f i n := by funext u; unfold post; rw [orderOf_fillF]; rfl
      rw [w]; rfl

end LargeTables.Run.Over.Bad
