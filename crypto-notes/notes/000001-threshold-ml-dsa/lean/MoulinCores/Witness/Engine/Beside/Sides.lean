import MoulinCores.Witness.Engine.Beside.Plan

/-! # Each move acts on one side -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {N : Counts}
  {hash : (z : (F.setting C C').Hash) → Hash.Ans _ z} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key : Key}
  {m : Own F C C'} {s : F.Home C C'} {u : (F.setting C C').Real}

theorem stepIn_turn {Q Z β σ : Type} {A : Q → Type} {R : Z → Type} {E : Ports F C C' Q A Z β R} {h : (z : Q) → σ → PMF (A z × σ)} (x s) (u : σ) :
    stepIn N H T E h key (.inr x) (s, u) = (lawWith h (plainOn H T (turn N E key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem both_game {x} (hx : ∀ j ∈ C, mover x ≠ some j) : both X N hash H T key x (m, s, u) =
    (onMail X N hash H T key x (s, u)).map fun r => (r.1, m, r.2) := by
  have one : lawWith (onMail X N hash H T key) ((·, m) <$> mail x) (s, u) = (onMail X N hash H T key x (s, u)).map fun r => ((r.1, m), r.2) := by
    rw [lawWith_map, mail, askOn, lawWith_call]
  show (lawWith (onMail X N hash H T key) (mimic X N key.pub x m) (s, u)).map _ = _
  cases x with
  | inl z => rw [mimic, one, PMF.map_comp]; rfl
  | inr x => rw [mimic, if_neg (fun ⟨j, a, b⟩ => hx j a b), one, PMF.map_comp]; rfl
theorem game_engine (z : F.Mail C C') : onMail X N hash H T key (.inr (.engine z)) (s, u) = (parties X hash z.call u).map fun r => (r.1, s, r.2) := by
  rw [onMail, stepIn_turn, turn, plainOn_map, plainOn_port, lawWith_map, PMF.map_comp]; erw [lawWith_call]; rfl
theorem game_hash (z) : onMail X N hash H T key (.inl z) (s, u) = .pure (H z, s, u) := by
  show (lawWith _ (plainOn H T ((·, s) <$> hashed z)) u).map _ = _
  rw [plainOn_map, plainOn, hashed, via_call]; exact PMF.pure_map ..
theorem game_look (z) : onMail X N hash H T key (.inr (.hash z)) (s, u) = .pure (if s.desk.Answers z then some (T (.hash z)) else none, s, u) := by
  rw [onMail, stepIn_turn, turn]; split_ifs
  · rw [plainOn_map, plainOn, Wire.look, via_call]; exact PMF.pure_map ..
  · exact PMF.pure_map ..
theorem law_engine {α : Type} (q : Prog (F.setting C C').Hash (Hash.Ans _) α) :
    lawWith (onMail X N hash H T key) (q.via fun y => mail (.inr (.engine (.hash y)))) (s, u) = (fixed hash q).map (·, s, u) := by
  induction q with
  | ret b => exact (PMF.pure_map (·, s, u) b).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have e : lawWith (onMail X N hash H T key) (mail (.inr (.engine (.hash z)))) (s, u) = .pure (hash z, s, u) := by
      rw [mail, askOn, lawWith_call, game_engine]; exact PMF.pure_map ..
    refine (lawWith_seq ..).trans ?_
    erw [e, PMF.pure_bind]
    exact ih _
theorem law_inside {α : Type} (q : F.Code (F.setting C C').Call (Call.Ans _) α) (a) : lawWith (onMail X N hash H T key) (q.serve (inside X) a) (s, u) =
    (lawWith (owned X hash) (plainOn H (seen T s.desk) q) a).map fun r => (r, s, u) := by
  induction q using Prog.induction_do generalizing a with
  | hp b => simp only [plainOn, via_pure, serve_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih =>
    simp only [plainOn, via_bind, via_sample, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind] at ih ⊢
    simp only [ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, plainOn_bind, lawWith_seq, lawWith_seq, PMF.map_bind, plainOn, via_call]
    rcases x with (x | x) | x | x | x
    · rw [inside, law_engine, lawWith_call, PMF.bind_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
    · rw [inside, lawWith_map, mail, askOn, lawWith_call, game_hash, PMF.pure_map, PMF.pure_bind]; erw [PMF.pure_bind]; exact ih _ _
    · rw [inside, lawWith_map, mail, askOn, lawWith_call, game_look, PMF.pure_map, PMF.pure_bind]; erw [PMF.pure_bind]
      refine (congrArg (fun y => lawWith _ ((k y).serve _ a) _) ?_).trans (ih _ _)
      simp only [seen]; split_ifs <;> rfl
    · rw [inside]; erw [PMF.pure_bind, PMF.pure_bind]; exact ih _ _
    · rw [inside]; erw [PMF.pure_bind, PMF.pure_bind]; exact ih _ _
theorem both_own {x j} (hj : j ∈ C) (hx : mover x = some j) : both X N hash H T key x (m, s, u) =
    (onOwn X N hash H T key s.desk x m).map fun r => (r.1, r.2, s, u) := by
  show (lawWith (onMail X N hash H T key) (mimic X N key.pub x m) (s, u)).map _ = _
  cases x with
  | inl z => cases hx
  | inr x => rw [mimic, if_pos ⟨j, hj, hx⟩, lawWith_map, law_inside, PMF.map_comp, PMF.map_comp, onOwn, stepIn_turn, PMF.map_comp]; rfl

end MoulinCores.Run.Mixed
