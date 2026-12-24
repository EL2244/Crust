import MoulinHelped.Adaptive.Proof.CheckHostA
/-! # Replies under a move of the table -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

universe u
theorem lookup_bump {w : World G} {J : SessionId G} (h : (w.tables.lookup J).isSome) : ((w.bump I D).tables.lookup J).isSome := by
  let _ := Bad.of (G := G) ∅
  by_cases e : J = I
  · subst e
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h
    rw [show (w.bump J D).tables.lookup J = _ from Stop.lookup_map_eq D w.tables hT]; rfl
  · rw [show (w.bump I D).tables.lookup J = _ from Stop.lookup_map_ne D e w.tables]; exact h
/-- The run lies in another session, or D moves none of its streams. -/
def Apart (I : SessionId G) (D : Table G) (a : PrepRun G) : Prop := a.transcript.sid ≠ some I ∨ ∀ j, D a.party j = 0 ∧ D j a.party = 0
section
variable [Bad] {w w' : World G}
theorem step_committed (h : w.StepF Task.plan w') : w.committed <+: w'.committed := by
  cases h with
  | same => exact List.prefix_refl _
  | begun => exact List.prefix_refl _
  | quiet => exact List.prefix_refl _
  | @reply μ c r p _ =>
    rcases hh : w.hears c r p with _ | (b | q)
    · rw [answer_reply_none _ μ w hh]; exact List.prefix_refl _
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word _ μ w ha hh]; exact List.prefix_refl _
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply_id μ ha hh]
      obtain ⟨J, hJ⟩ : ∃ J, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some J :=
        Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
      rw [← (drawn_form μ (w := w) _ J hJ).2.2.1]
      rcases (settle_form μ (W := w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (c := c)
        (b := heard a r p (if Draws a then μ.dither (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2))
        q).2.2.2 with ⟨e, -⟩ | ⟨_, _, _, -, -, -, e⟩ <;> rw [e]
      exact List.prefix_append _ _
variable {m : Type → Type u} [Monad m] {μ : Mode G m}
theorem settle_go (nd : ∀ κ, k ≠ .done κ) : w.settle μ c a k = pure (go w c a k) := by
  cases k with
  | done κ => exact absurd rfl (nd κ)
  | send s K => rfl
  | fail => rfl
  | ask y _ => exact y.elim
/-- The draws do not read the world. -/
structure Still (μ : Mode G m) : Prop where
  table : ∀ w w', μ.table w = μ.table w'
  dither : ∀ w w' a, μ.dither w a = μ.dither w' a
  first : ∀ w w' a κ, μ.firstCommit w a κ = μ.firstCommit w' a κ
theorem real_still : Still (real G) := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
variable [LawfulMonad m]
theorem answer_draw (_hμ : Still μ) (ha : w.runs[c]? = some a) (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
    (hh : w.hears c r p = some (.inr k)) (hT : w.tables.lookup I = none) : answer Task.plan μ (.reply c r p) w =
      μ.table w >>= fun T => answer Task.plan μ (.reply c r p) { w with tables := (I, T) :: w.tables } := by
  rw [answer_reply _ _ _ ha hh]
  simp only [World.drawn, hI, hT, Option.isSome_none, Bool.false_eq_true, if_false, bind_map_left]
  congr 1; funext T
  rw [answer_reply _ _ { w with tables := (I, T) :: w.tables } ha hh]
  simp [World.drawn, hI]
omit [Monad m] [LawfulMonad m] in
theorem streams_bump {j : Party G} (h : D a.party j = 0 ∧ D j a.party = 0) : ((w.bump I D).own a).streams j = (w.own a).streams j := by
  by_cases e : a.transcript.sid = some I
  swap
  · rw [Stop.own_bump_ne w D e]
  rcases hT : w.tables.lookup I with _ | T
  · have : w.tables.map (fun y => if y.1 = I then (y.1, y.2 + D) else y) = w.tables :=
      (List.map_congr_left fun y hy => if_neg fun e => Stop.lookup_ne_none' (List.mem_map.2 ⟨y, hy, e⟩) hT).trans (List.map_id _)
    simp only [World.own, World.bump, this]
  · simp only [World.own, World.bump, e, Option.bind_some, Stop.lookup_map_eq D w.tables hT, hT, Option.getD_some, Pi.add_apply, h.1, h.2, add_zero]
omit [Monad m] [LawfulMonad m] in
theorem own_bump (h : Apart I D a) : (w.bump I D).own a = w.own a := by
  rcases h with h | h
  · exact Stop.own_bump_ne w D h
  · have : ((w.bump I D).own a).streams = (w.own a).streams := funext fun j => streams_bump (h j)
    exact congrArg (fun s => (⟨s, a.own.1.received, a.own.2⟩ : PartyState G)) this
theorem commit_bump (hμ : Still μ) (h : Apart I D a) (κ : PrepResult G) :
    (w.bump I D).commit μ a κ = (fun y : Response G × World G => (y.1, y.2.bump I D)) <$> w.commit μ a κ := by
  rcases e : a.transcript.sid with _ | J
  · rw [pass_none _ _ e, pass_none _ _ e, map_pure]
  have first : (w.bump I D).firstAt μ J a κ = (fun w' : World G => w'.bump I D) <$> w.firstAt μ J a κ := by
    have hp : (w.bump I D).committed = w.committed := rfl
    simp only [World.firstAt, hp, hμ.first (w.bump I D) w]
    split_ifs
    · rw [map_pure]
    · rw [Functor.map_map]; rfl
  rw [pass_eq _ _ e, pass_eq _ _ e, first, _root_.map_bind, bind_map_left]
  congr 1
  funext w'
  rw [show (w'.bump I D).entryAt J a κ = w'.entryAt J a κ by simp only [World.entryAt, own_bump h]; rfl, Functor.map_map]
theorem settle_bump (hμ : Still μ) (h : Apart I D a) (q : PreCommit G (PrepResult G)) :
    (w.bump I D).settle μ c a q = (fun y : Response G × World G => (y.1, y.2.bump I D)) <$> w.settle μ c a q := by
  cases q with
  | send s k => rw [settle_fly, settle_fly, map_pure, World.flown, World.flown, own_bump h]; rfl
  | fail => rw [settle_fail, settle_fail, map_pure]; rfl
  | done κ =>
    rw [settle_done, settle_done]
    exact commit_bump (w := { w with runs := w.runs.set c { a with result := some κ } }) (a := { a with result := some κ }) hμ h κ
  | ask y k => exact y.elim
theorem drawn_bump (hμ : Still μ) (hT : (w.tables.lookup I).isSome) (d : Transcript G) :
    World.drawn μ (w.bump I D) d = (fun w' : World G => w'.bump I D) <$> World.drawn μ w d := by
  unfold World.drawn
  rcases d.sid with _ | J
  · rw [map_pure]
  by_cases hJ : J = I
  · subst hJ
    simp only [if_pos hT, if_pos (lookup_bump hT), map_pure]
  have hl : (w.bump I D).tables.lookup J = w.tables.lookup J := Stop.lookup_map_ne D hJ w.tables
  simp only [hl, hμ.table (w.bump I D) w]
  split_ifs
  · rw [map_pure]
  · rw [Functor.map_map]
    congr 1
    funext T
    simp only [World.bump, List.map_cons, if_neg hJ]
theorem answer_bump (hμ : Still μ) (hT : (w.tables.lookup I).isSome)
    (h : ∀ a k, w.runs[c]? = some a → w.hears c r p = some (.inr k) → Apart I D (took a r)) :
    answer Task.plan μ (.reply c r p) (w.bump I D) =
      (fun y : Response G × World G => (y.1, y.2.bump I D)) <$> answer Task.plan μ (.reply c r p) w := by
  rcases hh : w.hears c r p with _ | (b | q)
  · rw [answer_reply_none _ _ (w.bump I D) hh, answer_reply_none _ _ w hh, map_pure]
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word _ _ (w.bump I D) ha hh, answer_reply_word _ _ w ha hh, map_pure]
    rfl
  · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
    rw [answer_reply _ _ (w.bump I D) ha hh, answer_reply _ _ w ha hh, drawn_bump hμ hT, bind_map_left, _root_.map_bind]
    congr 1
    funext w₁
    rw [hμ.dither (w₁.bump I D) w₁, _root_.map_bind]
    congr 1
    funext u
    exact settle_bump (a := heard a r p u) hμ (h a q ha hh) q
end
theorem history_bump {j : Party G} (h : ∀ i, D j i = 0 ∧ D i j = 0) : (bump z I D).history j = z.history j := by
  simp only [Stand.history, bump, World.bump, List.filter_map, List.map_map]
  congr 1
  rw [List.filter_congr (q := fun y => decide (j ∈ y.1.1.parties ∪ y.1.1.receivers)) fun y _ => by
    simp only [Function.comp]; split_ifs <;> rfl]
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp]
  split_ifs
  · simp only [Pi.add_apply, (h _).1, (h _).2, add_zero]
  · rfl
theorem without_bump {j : Party G} (h : ∀ i, D j i = 0 ∧ D i j = 0) : (bump z I D).without j = bump (z.without j) I D := by
  let _ := Bad.of z.fallen
  have key (a : PrepRun G) (i : Party G) (e : i = j ∨ a.party = j) : ((z.w.bump I D).own a).streams i = (z.w.own a).streams i := by
    refine streams_bump ?_
    rcases e with rfl | e
    · exact ⟨(h _).2, (h _).1⟩
    · rw [e]; exact h i
  have : z.w.runs.map ((bump z I D).leave j) = z.w.runs.map (z.leave j) := List.map_congr_left fun a _ => by
    simp only [Stand.leave]
    congr 3
    funext i
    split_ifs with e
    · exact congrArg some (key a i e.2)
    · rfl
  show ({ (bump z I D).without j with w := { z.w.bump I D with runs := z.w.runs.map ((bump z I D).leave j) } } : Stand G) = _
  rw [this]; rfl
theorem map_congr' {α β : Type} {P : PMF α} {f f' : α → β} (h : ∀ y ∈ P.support, f y = f' y) : P.map f = P.map f' := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ P.support
  · simp only [Function.comp, h y hy]
  · rw [PMF.mem_support_iff, not_not] at hy
    rw [hy, zero_mul, zero_mul]
end MoulinHelped.Adaptive.Chk
