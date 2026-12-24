import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Laws
/-! # All rounds under keys: both games read one run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Lines Coins)
open Keyed (keeps_all pairOf renamed halves law_left ro_right)
open Net (Base mean_draws)
open Rounds (Joint)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} (K : Keys m)
  (s : Crs (Base N))

/-! ## The game under keys -/
def spot : Inner J m ⊕ Own → Cell N
  | .inl (.inl (.inl z)) => .inl z | .inl (.inl (.inr (.inl x))) => .inr (.inl x)
  | .inl (.inl (.inr (.inr (.inl z)))) => .inr (.inr (.inl (.inl (z.1.1.elim (K.1 (pairOf z.2)) id, J.late.hashed z.2))))
  | .inl (.inl (.inr (.inr (.inr d)))) => .inr (.inr (.inl (.inr (K.2 (label J m d).2.1 (label J m d).1, (label J m d).2))))
  | .inl (.inr z) => .inr (.inr (.inr (z.1.1.elim (K.1 (between z.2)) id, hashed J z.2)))
  | .inr u => .inr (.inr (.inl (.inr u)))
def value : (z : Inner J m ⊕ Own) → Cell.Ans (spot K z) → Two (Inner.Ans J m) (fun _ => Coins) z
  | .inl (.inl (.inl _)) | .inl (.inl (.inr (.inl _))) | .inl (.inl (.inr (.inr (.inl _)))) | .inl (.inl (.inr (.inr (.inr _))))
  | .inl (.inr _) | .inr _ => id
def reading (z : Inner J m ⊕ Own) : Prog (Cell N) Cell.Ans (Two (Inner.Ans J m) (fun _ => Coins) z) :=
  .ask (spot K z) fun v => .ret (value K z v)
variable {K}
theorem up_under {α : Type} (p : Prog (Inner J m) (Inner.Ans J m) α) : (up J m p).via (under J m K) = (up J m p).via (reading K) := by
  rw [up, up, via_via, via_via]
  refine congrArg (Prog.via · p) (funext ?_)
  rintro ((z | x | z | d) | z) <;> rfl
theorem over_under (x : Call T J m F) {u} (t : Tidy K u) :
    (layered loads n s (keyed K) x u).via (under J m K) = (layered loads n s (looks K) x u).via (reading K) := by
  obtain ⟨b, u⟩ := u
  unfold layered keyed looks
  cases x with
  | pair k y =>
    rw [passing, passing, serve_map, serve_map, serve_ite, serve_ite]
    split_ifs with ne
    · rfl
    erw [serve_map, serve_move, inner_look s (t.2.1.2.2 ▸ shown_pair ne), serve_side]
    show Prog.ask (R := Cell.Ans) (.inr (.inr (.inl (.inl (k, J.late.hashed y))))) _ =
      Prog.ask (.inr (.inr (.inl (.inl ((name K b.fallen (pairOf y) k).elim (K.1 (pairOf y)) id, J.late.hashed y))))) _
    rw [name_key]; rfl
  | own k d =>
    rw [passing, passing, serve_map, serve_map, serve_ite, serve_side]
    split_ifs with e
    · rw [serve_map, serve_move, inner_look s (t.2.1.2.2 ▸ shown_own e.1), ← e.2]; rfl
    · rw [serve_side]; rfl
  | tag k y =>
    rw [passing, passing, serve_map, serve_map, serve_ite, serve_ite]
    split_ifs with ne
    · rfl
    rw [serve_map, serve_move, inner_tag s ne, serve_side]
    show Prog.ask (R := Cell.Ans) (.inr (.inr (.inr (k, hashed J y)))) _ =
      Prog.ask (.inr (.inr (.inr ((name K b.fallen (between y) k).elim (K.1 (between y)) id, hashed J y)))) _
    rw [name_key]; rfl
  | fall j =>
    simp only [passing, serve_map, via_map]
    erw [serve_move, serve_move, up_under]
  | move x =>
    rcases x with (x | x | x | ⟨i, _ | _⟩ | x | x | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | (simp only [passing, moving, serve_map, via_map]; erw [serve_move, serve_move, up_under])
variable (A : Adversary T J m F)
theorem keyed_law (t) : lawWith (ro Cell.law) ((body loads c n s (keyed K) A).via (under J m K)) t =
    lawWith (ro Cell.law) ((body loads c n s (looks K) A).via (reading K)) t := by
  rw [body, body, via_bind, via_bind, lawWith_seq, lawWith_seq, via_serve, via_serve, lawWith_serve, lawWith_serve,
    lawWith_congr (Inv := fun u : (Book (N := N) m × Stage T J m F) × Tab Cell.Ans => Tidy K u.1)
      (h' := Common.under (ro Cell.law) fun x u => (layered loads n s (looks K) x u).via (reading K))]
  · simp only [up_under]; rfl
  · exact fun x u t => by simp only [over_under s x t]; rfl
  · intro x u t r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [over_under s x t] at hy
    exact ((stays_looks s x t).via (G' := fun _ => True) fun _ _ => stays (keeps_all _)).mem y hy
  · exact tidy_start
variable (J m) in
abbrev whole := laws (laws (Wire.Cell.law (joint J m).late) fun _ : Rounds.Tag (joint J m) => unif Key) fun _ : Own => unif Coins
variable (loads c n K) in
/-- The run of the reduction for the keys K and the string s, on one table. -/
def run := lawWith (ro (whole J m)) (body loads c n s (looks K) A) fun _ => none
abbrev strings (N : ℕ) := Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))
theorem via_draws {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (p : Moulin.Engine.M α) :
    (Moulin.Engine.draws p).via g = Moulin.Engine.draws p := by
  rw [Moulin.Engine.draws, via_via]
  exact congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl)
omit s in
theorem forge_eq : forge T J m loads F c n A = (Env.random Cell.law).Pr (sample (unif (Keys m)) >>= fun K =>
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (body loads c n s (keyed K) A).via (under J m K)) := by
  unfold forge
  refine congrArg (fun f => (Env.random Cell.law).Pr (sample (unif (Keys m)) >>= f)) (funext fun K => ?_)
  refine (congrArg (Prog.via (under J m K)) (played_body (keyed K) A)).trans ?_
  rw [via_bind, via_draws]
omit s in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws body in
theorem forge_le : .ofReal (forge T J m loads F c n A) ≤ mean (unif (Keys m)) fun K => mean (strings N) fun s =>
    mean (run (loads := loads) (c := c) (n := n) K s A) fun r => ind (r.1 ∨ Keygen.Links.Tables.Clash (spot K) r.2) := by
  rw [forge_eq, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans_le ((mean_bind ..).trans_le (mean_mono _ fun K _ => (mean_draws ..).trans_le (mean_mono _ fun s _ => ?_)))
  refine (congrArg (mean · _) (keyed_law s A _)).trans_le ?_
  unfold run
  refine renamed (spot K) (value K) ?_ _
  rintro (((z | x | z | d) | z) | u) <;> exact PMF.map_id _

/-! ## The game of Rounds -/
abbrev ground (J : Joint N) (m : ℕ) := laws (Wire.Cell.law (joint J m).late) fun _ : Rounds.Tag (joint J m) => unif Key
theorem side_law (X : Asks T J m F Own (fun _ => Coins) (Forgery types)) :
    mean (lawWith (ro (ground J m)) ((aside (fun _ => unif Coins) X).serve (inner T J m loads F n s) (.start T J m F) >>=
      fun r => ending c r.1 r.2) fun _ => none) (fun r => ind r.1) =
    mean (lawWith (ro (whole J m)) (X.serve (beside loads n s) (.start T J m F) >>= fun r => up J m (ending c r.1 r.2)) fun _ => none)
      fun r => ind r.1 := by
  have e := lawWith_abs (h := Common.under (ro (whole J m)) (beside (T := T) (F := F) loads n s))
    (h' := Common.under (ro (ground J m)) fun x (u : Tab (fun _ : Own => Coins) × Stage T J m F) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps (fun _ => unif Coins) x u.1).serve (inner T J m loads F n s) u.2)
    (fun u => (((halves u.2).1, u.1), (halves u.2).2)) (by
      rintro (x | z) ⟨u, t⟩
      · have := congrArg (PMF.map fun r => (r.1.1, (r.2.1, r.1.2), r.2.2)) (law_left (ν := ground J m) (ν' := fun _ : Own => unif Coins)
          (inner T J m loads F n s x u) t)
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
omit s in
theorem serve_draws {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Moulin.Engine.M α) (u) :
    (Moulin.Engine.draws p).serve g u = (·, u) <$> Moulin.Engine.draws p := by
  induction p with
  | ret a => rfl
  | coin k f ih => exact congrArg _ (funext ih)
  | ask x f ih =>
    cases x with
    | hash y => exact ih _
    | _ => exact congrArg _ (funext ih)
omit s A in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws Rounds.tracked Rounds.below pot in
theorem opened_eq (X : Rounds.Adversary T (joint J m) F) : Prod.fst <$> (Rounds.opened T (joint J m) loads F c n X).serve pot (.init _) =
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (X s).serve (inner T J m loads F n s) (.start T J m F) >>= fun r => ending c r.1 r.2 := by
  rw [Rounds.opened, serve_seq, serve_draws, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  have e : inner T J m loads F n s = fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (Rounds.tracked n (Rounds.own T _ F s) x u.1.1).serve (Rounds.below T _ loads F) u.1.2).serve pot u.2 := by
    funext x u; rw [inner_eq, serve_map, Functor.map_map]
  dsimp only
  rw [serve_seq, serve_serve_pair (Rounds.tracked n (Rounds.own T _ F s)), serve_map, serve_serve_pair, Functor.map_map, bind_map_left,
    _root_.map_bind, e]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨f, ⟨a, b, v, w, g, l⟩, z⟩ := r
  exact (congrArg _ (cells_pot _ z)).trans ((Functor.map_map ..).trans (id_map _))
omit s A in
attribute [local irreducible] Rounds.opened Prog.serve Env.Pr in
theorem forge_pot (X : Rounds.Adversary T (joint J m) F) : Rounds.forge T (joint J m) loads F c n X =
    (Env.random (ground J m)).Pr (Prod.fst <$> (Rounds.opened T (joint J m) loads F c n X).serve pot (.init _)) := by
  unfold Rounds.forge
  congr 3
  funext x t
  cases x <;> rfl
omit s in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws inner ending in
theorem rounds_eq : .ofReal (Rounds.forge T (joint J m) loads F c n (unkeyed T J m F A)) = mean (unif (Keys m)) fun K =>
    mean (strings N) fun s => mean (run (loads := loads) (c := c) (n := n) K s A) fun r => ind r.1 := by
  rw [forge_pot, opened_eq, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_draws ..).trans (Eq.trans ?_ (mean_comm ..)))
  refine mean_congr _ fun s _ => (mean_bind ..).trans (mean_congr _ fun K _ => (side_law s (looking T J m F K A s)).trans ?_)
  rw [run, body, looking_eq, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  rfl
end Graupel.Adaptive.Keygen.RoundsKeyed
