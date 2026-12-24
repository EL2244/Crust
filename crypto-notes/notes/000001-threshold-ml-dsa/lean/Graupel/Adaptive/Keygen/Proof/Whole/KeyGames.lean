import Graupel.Adaptive.Keygen.Proof.Whole.KeyLaws
/-! # Many sessions under keys: both games read one run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Lines Coins)
open Graupel.Keygen.Links.Tables (Clash)
open Keyed (Keeps keeps_all pairOf renamed halves law_left ro_right hits broken_le hits_le mean_at one_value card_Digest kept_eq)
open Net (Seat Base mean_draws)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Rounds.Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ}
  {K : Keys m} (s : Crs (Base N))

theorem over_under (x : SessionsKeyed.Call T J m F) {u} (t : Tidy K u) :
    (layered loads n Q s (keyed K) x u).via (under J m K) = (layered loads n Q s (looks K) x u).via (reading K) := by
  obtain ⟨b, u⟩ := u
  unfold layered keyed looks
  cases x with
  | pair k y =>
    rw [SessionsKeyed.passing, SessionsKeyed.passing, serve_map, serve_map, serve_ite, serve_ite]
    split_ifs with ne
    · rfl
    erw [serve_map, serve_move, inner_look s (t.2.1 ▸ shown_pair ne), serve_side]
    show Prog.ask (R := Cell.Ans) (.inr (.inr (.inl (.inl (k, J.late.hashed y))))) _ =
      Prog.ask (.inr (.inr (.inl (.inl ((name K b.fallen (pairOf y) k).elim (K.1 (pairOf y)) id, J.late.hashed y))))) _
    rw [name_key]; rfl
  | own k d =>
    rw [SessionsKeyed.passing, SessionsKeyed.passing, serve_map, serve_map, serve_ite, serve_side]
    split_ifs with e
    · rw [serve_map, serve_move, inner_look s (t.2.1 ▸ shown_own e.1), ← e.2]; rfl
    · rw [serve_side]; rfl
  | tag k y =>
    rw [SessionsKeyed.passing, SessionsKeyed.passing, serve_map, serve_map, serve_ite, serve_ite]
    split_ifs with ne
    · rfl
    rw [serve_map, serve_move, inner_tag s ne, serve_side]
    show Prog.ask (R := Cell.Ans) (.inr (.inr (.inr (k, hashed J y)))) _ =
      Prog.ask (.inr (.inr (.inr ((name K b.fallen (between y) k).elim (K.1 (between y)) id, hashed J y)))) _
    rw [name_key]; rfl
  | fall j =>
    simp only [SessionsKeyed.passing, serve_map, via_map]
    erw [serve_move, serve_move, up_under]
  | move x =>
    rcases x with ⟨a, x | x | x | ⟨i, _ | _⟩ | x | x | _⟩ | _ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;>
      first | rfl | (simp only [SessionsKeyed.passing, SessionsKeyed.moving, serve_map, via_map]; erw [serve_move, serve_move, up_under])
variable (A : SessionsKeyed.Adversary T J m F)
theorem keyed_law (hN : N ≤ 128) (t) : lawWith (ro Cell.law) ((body loads c n Q s (keyed K) A).via (under J m K)) t =
    lawWith (ro Cell.law) ((body loads c n Q s (looks K) A).via (reading K)) t := by
  rw [body, body, via_bind, via_bind, lawWith_seq, lawWith_seq, via_serve, via_serve, lawWith_serve, lawWith_serve,
    lawWith_congr (Inv := fun u : (Book (N := N) m × SessionsKeyed.Stage T J m F) × Tab Cell.Ans => Tidy K u.1)
      (h' := Common.under (ro Cell.law) fun x u => (layered loads n Q s (looks K) x u).via (reading K))]
  · simp only [up_under]; rfl
  · exact fun x u t => by simp only [over_under s x t]; rfl
  · intro x u t r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [over_under s x t] at hy
    exact ((stays_looks s hN x t).via (G' := fun _ => True) fun _ _ => stays (keeps_all _)).mem y hy
  · exact tidy_start
variable (loads c n Q K) in
/-- The run of the reduction for the keys K and the string s, on one table. -/
def run := lawWith (ro (whole J m)) (body loads c n Q s (looks K) A) fun _ => none
omit s in
theorem forge_eq : SessionsKeyed.forge T J m loads F c n Q A = (Env.random Cell.law).Pr (sample (unif (Keys m)) >>= fun K =>
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (body loads c n Q s (keyed K) A).via (under J m K)) := by
  unfold SessionsKeyed.forge
  refine congrArg (fun f => (Env.random Cell.law).Pr (sample (unif (Keys m)) >>= f)) (funext fun K => ?_)
  refine (congrArg (Prog.via (under J m K)) (played_body (keyed K) A)).trans ?_
  rw [via_bind, via_draws]
omit s in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws body in
theorem forge_le (hN : N ≤ 128) : .ofReal (SessionsKeyed.forge T J m loads F c n Q A) ≤ mean (unif (Keys m)) fun K => mean (strings N) fun s =>
    mean (run loads c n Q K s A) fun r => ind (r.1 ∨ Keygen.Links.Tables.Clash (spot K) r.2) := by
  rw [forge_eq, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans_le ((mean_bind ..).trans_le (mean_mono _ fun K _ => (mean_draws ..).trans_le (mean_mono _ fun s _ => ?_)))
  refine (congrArg (mean · _) (keyed_law s A hN _)).trans_le ?_
  unfold run
  refine renamed (spot K) (value K) ?_ _
  rintro (((z | x | z | d) | z) | u) <;> exact PMF.map_id _

theorem side_law (X : Asks T J m F Own (fun _ => Coins) (Rounds.Nonces N × Forgery types)) :
    mean (lawWith (ro (ground J m)) ((aside (fun _ => unif Coins) X).serve (SessionsKeyed.inner T J m loads F n Q s) (.start T J m F) >>=
      fun r => ending c r.1 r.2) fun _ => none) (fun r => ind r.1) =
    mean (lawWith (ro (whole J m)) (X.serve (beside loads n Q s) (.start T J m F) >>= fun r => up J m (ending c r.1 r.2)) fun _ => none)
      fun r => ind r.1 := by
  have e := lawWith_abs (h := Common.under (ro (whole J m)) (beside (T := T) (F := F) loads n Q s))
    (h' := Common.under (ro (ground J m)) fun x (u : Tab (fun _ : Own => Coins) × SessionsKeyed.Stage T J m F) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps (fun _ => unif Coins) x u.1).serve (SessionsKeyed.inner T J m loads F n Q s) u.2)
    (fun u => (((halves u.2).1, u.1), (halves u.2).2)) (by
      rintro (x | z) ⟨u, t⟩
      · have := congrArg (PMF.map fun r => (r.1.1, (r.2.1, r.1.2), r.2.2)) (law_left (ν := ground J m) (ν' := fun _ : Own => unif Coins)
          (SessionsKeyed.inner T J m loads F n Q s x u) t)
        simp only [PMF.map_comp] at this
        simp only [Common.under, keeps, serve_map, serve_call, lawWith_map, PMF.map_comp]
        exact this
      · have := congrArg (PMF.map fun r => (r.1, (r.2.1, u), r.2.2)) (ro_right (ν := ground J m) (ν' := fun _ : Own => unif Coins) z t)
        simp only [PMF.map_comp] at this
        simp only [Common.under, beside, lawWith_map, lawWith_call, PMF.map_comp]
        refine this.trans ?_
        cases l : (halves t).1 z
        · rw [ro_none _ l]; simp only [keeps, l, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
        · rw [ro_some _ l]; simp only [keeps, l, serve_pure, lawWith_pure, PMF.pure_map]; rfl) X (.start T J m F, fun _ => none)
  rw [aside, serve_map, serve_serve_pair, Functor.map_map, bind_map_left, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_seq,
    mean_lawWith_serve]
  erw [← e, mean_map]
  refine mean_congr _ fun r _ => ?_
  have := congrArg (mean · fun r => ind r.1) (law_left (ν := ground J m) (ν' := fun _ : Own => unif Coins) (ending c r.1 r.2.1) r.2.2)
  simp only [mean_map] at this
  exact this.symm
omit s A in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws ManyRounds.ownMoves ManyRounds.below ManyRounds.won Env.Pr in
theorem many_eq (X : ManyRounds.Adversary T (joint J m) F) : ManyRounds.forge T (joint J m) loads F c n Q X = (Env.random (ground J m)).Pr
    (Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (X s).serve (SessionsKeyed.inner T J m loads F n Q s) (.start T J m F) >>=
      fun r => ending c r.1 r.2) := by
  unfold ManyRounds.forge
  refine congrArg _ ((congrArg (fun g => Prod.fst <$> Prog.serve g _ _) (show _ = pot from funext₂ fun x t => by cases x <;> rfl)).trans ?_)
  rw [serve_seq, serve_draws, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  have e : SessionsKeyed.inner T J m loads F n Q s = fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (ManyRounds.ownMoves T _ F n s x u.1.1).serve (ManyRounds.below T _ loads F Q) u.1.2).serve pot u.2 := by
    funext x u; rw [inner_eq, serve_map, Functor.map_map]
  dsimp only
  rw [serve_seq, serve_serve_pair (ManyRounds.ownMoves T _ F n s), serve_map, serve_serve_pair, Functor.map_map, bind_map_left,
    _root_.map_bind, e]
  exact congrArg _ (funext fun r => (congrArg _ (cells_pot _ r.2.2)).trans ((Functor.map_map ..).trans (id_map _)))
omit s in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws SessionsKeyed.inner ending in
theorem rounds_eq : .ofReal (ManyRounds.forge T (joint J m) loads F c n Q (SessionsKeyed.unkeyed T J m F A)) = mean (unif (Keys m)) fun K =>
    mean (strings N) fun s => mean (run loads c n Q K s A) fun r => ind r.1 := by
  rw [many_eq, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_draws ..).trans (Eq.trans ?_ (mean_comm ..)))
  refine mean_congr _ fun s _ => (mean_bind ..).trans (mean_congr _ fun K _ => (side_law s (SessionsKeyed.looking T J m F K A s)).trans ?_)
  rw [run, body, looking_eq, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  rfl
end Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
