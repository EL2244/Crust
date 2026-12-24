import RobustTables.Proof.Ahead.Feigned.Plan

/-! # The simulation on fixed cells -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires Lates rearBy wireBy)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ β : Type} {h : Hasher τ} {g : Values X}

variable (h g) in
/-- The host of the code of the game. -/
abbrev wholeBy := After.beside (V := Firm.Ahead.Val) (rearBy h (wiresOf g) (latesOf g)) (aheadOf g)
theorem fixed_lowCell (z : Table X.R) : fixed g (lowCell true z) = .pure (wiresOf g z) := by
  cases z with
  | pads l =>
    cases l with
    | commit a => exact fixed_every g (f := fun e => cell .pad (.wire a e)) (v := fun e => g (.pad, .wire a e)) fun _ => rfl
    | _ => rfl
  | _ => rfl
theorem fixed_spread (c : X.Whole β) (t : τ) : fixed g (spread h true c t) = lawWith (wholeBy h g) c t := by
  rw [spread, Common.fixed_serve]
  refine congrArg (lawWith · c t) (funext₂ fun z t => ?_)
  rcases z with ((z | z) | z) | z | z
  · exact fixed_sample g _
  · exact (Ahead.fixed_map g _ _).trans (by rw [fixed_lowCell, PMF.pure_map]; rfl)
  · rfl
  · rfl
  · exact (Ahead.fixed_map g _ _).trans (by rw [fixed_allKeys, PMF.pure_map]; rfl)
theorem law_inside (c : X.AheadCode β) (s : Spare × X.Held × Vault p) (t : τ) : lawWith (wholeBy h g) (inside C C' Q ν key c s) t =
    (lawWith (aheadBy C C' Q ν key h g) c (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [inside, lawWith_serve]
  refine congrArg (fun k => (lawWith k c (s, t)).map fun r => ((r.1, r.2.1), r.2.2)) (funext₂ fun z u => ?_)
  rcases z with (z | z) | z
  · simp only [After.beside, After.left, under, After.midHost, lawWith_map, Pairs.law_lift]
  · simp only [After.beside, After.left, under, After.midHost, Pairs.law_lift]
  · simp only [After.beside, lawWith_map]
    rw [Pairs.gives_own (aheadOf g) z, PMF.pure_map, PMF.pure_map]
theorem law_mapM {Z Z' σ α : Type} {V : Z → Type} {V' : Z' → Type} {k : (z : Z) → V z} {H : (z : Z') → σ → PMF (V' z × σ)} {f : α → Prog Z V β}
    {f' : α → Prog Z' V' β} {u : σ} (e : ∀ a, lawWith H (f' a) u = (fixed k (f a)).map (·, u)) (l : List α) :
    lawWith H (l.mapM f') u = (fixed k (l.mapM f)).map (·, u) := by
  induction l with
  | nil => exact (PMF.pure_map (·, u) []).symm
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, lawWith_seq, e, PMF.bind_map, Ahead.fixed_seq, PMF.map_bind]
    refine congrArg _ (funext fun b => ?_)
    rw [comp_apply, lawWith_seq, ih, PMF.bind_map, Ahead.fixed_seq, PMF.map_bind]
    exact congrArg _ (funext fun c => (PMF.pure_map (·, u) (b :: c)).symm)
theorem fixed_plain (x : X.Move) (s : Far X τ) : fixed g (plain C C' Q ν key h (.inr x) s) =
    (lawWith (aheadBy C C' Q ν key h g) (aheadMove C C' x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [plain, Ahead.fixed_map, fixed_spread, runHost, lawWith_map, law_inside, PMF.map_comp, PMF.map_comp]; rfl

theorem sem : Sem := fun p X C C' Q ε ν key τ h _ g x s => by
  rcases x with z | x
  · show fixed g (plain C C' Q ν key h (.inl z) s) = _
    simp only [plain, Ahead.fixed_map, fixed_spread, runHost, far, under, aheadAt, lawWith_map, Pairs.law_lift, lawWith_call, After.beside, After.left,
      After.midHost, PMF.map_comp]
    rfl
  cases x with
  | lock j b =>
    simp only [salted, far, under, aheadAt]
    split_ifs
    · rw [Ahead.fixed_seq, lawWith_seq, law_mapM (k := g) (f := fun a => do pure (a, (← cell .salt (.salt j a) : Salt), ← sample (unif Dig)))
        (fun a => by
          rw [lawWith_map, lawWith_sample, PMF.map_comp, Ahead.fixed_seq, fixed_cell, PMF.pure_bind, bind_pure_comp, Ahead.fixed_map, fixed_sample,
            PMF.map_comp]; rfl),
        PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun rows => ?_)
      rw [comp_apply, Pairs.gives_seq (by_early _), lawWith_pure, PMF.pure_map]; rfl
    · exact (PMF.pure_map (fun r : (Option Dig × X.Grove) × After.Left X τ => (r.1.1, r.1.2, r.2)) ((none, s.1), s.2)).symm
  | _ => exact fixed_plain _ s

end RobustTables.Ahead.Feigned
