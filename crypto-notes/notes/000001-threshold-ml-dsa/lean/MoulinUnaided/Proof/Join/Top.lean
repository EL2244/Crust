import MoulinUnaided.Proof.Join.Gate
open Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout
open Moulin.Engine (prior Tossed Fair After)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β : Type} (last : α → State G → X Bool)

theorem law_step (p : X (β × State G × Tossed (eng G))) (T) :
    distM 0 ((after last).step p T) = (run p T).map fun r => (r.1.1, r.1.2, r.2) :=
  Bridge.lawM_ofLaw _ _
theorem law_call (x : Ask G) (w : (after last).upper.σ) :
    distM 0 ((Coin.Prog.ask x .ret).serve (after last).upper.answer w) =
      (run (answer x w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) :=
  (congrArg _ (bind_pure ((after last).upper.answer x w))).trans (law_step last _ _)
theorem refused (rid) (a : Account (eng G)) (u out) (w : State G × Tossed (eng G)) (ht : ¬ Takes a.t w.1) :
    answer (.gate rid a u out) w = pure (none, w) := by
  rw [answer, translate]
  unfold Takes at ht
  split <;> rename_i hk <;> rw [hk] at ht
  · have : ∀ N : Named G, (synced w).canKeygen N = none := fun N => by
      simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_none_iff]
      exact fun _ _ _ _ => if_neg fun h => ht h.1
    rw [serve_call, Box.answer, this]; rfl
  · split_ifs with h
    · subst h
      rw [serve_call, Box.answer, show State.canBatch _ _ _ _ _ = none from ?_]
      · rfl
      · simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_none_iff]
        exact fun _ _ _ _ => if_neg fun h => ht ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · rfl
  · split_ifs with h
    · subst h
      rw [serve_call, Box.answer, show State.canReshare _ _ _ _ = none from ?_]
      · rfl
      · simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_none_iff]
        exact fun _ _ _ _ => if_neg fun h => ht ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · rfl
def coinEquiv : Toss ≃ CoinE := ⟨downCoin, upCoin, up_down, fun g => funext₂ fun l i => congrArg (g l) (spotNo_at i)⟩
def somed (r : Firsts G × State G) : Firsts G × State G := (some (r.1.getD fun _ => none), r.2)
theorem somed_start (s : State G) (u f g) : somed (s.start u f g) = s.start u f g := rfl
theorem enter_some (rid) (e : Entered G) (s : State G) (h : Takes e.t s) : somed <$> enter rid e s = enter rid e s := by
  rw [enter, if_pos h]
  split <;> simp only [_root_.map_bind, map_pure, State.addKeygen, State.addBatch, State.addReshare, somed_start]
theorem entered_none (rid) (e : Entered G) (w : State G × Tossed (eng G)) (h : ¬ Takes e.t w.1) :
    entered w rid e = pure (none, w) := by rw [entered, enter, if_neg h]; rfl
theorem entered_some (rid) (e : Entered G) (w : State G × Tossed (eng G)) (T) (h : Takes e.t w.1) :
    ∀ r ∈ (run (entered w rid e) T).support, r.1.1.isSome := fun r hr => by
  rw [entered, ← enter_some rid e w.1 h, Functor.map_map, run, lazyT_map] at hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl
theorem run_beside (p : X (β × State G)) (c c' : Tossed (eng G)) (T) :
    (run ((fun r => (r.1, r.2, c)) <$> p) T).map (fun r => (r.1.1, r.1.2, r.2)) =
      ((run ((fun r => (r.1, r.2, c')) <$> p) T).map fun r => (r.1.1, r.1.2, r.2)).map fun r => (r.1, (r.2.1.1, c), r.2.2) := by
  simp only [run, lazyT_map, PMF.map_comp]
  rfl
theorem run_coin (ρ v) (w : State G × Tossed (eng G)) (T) : (run (answer (.coin ρ v) w) T).map (fun r => (r.1.1, r.1.2, r.2)) =
    if w.2.length < (eng G).R then (unif CoinE).map fun g => (some g, (w.1, (ρ, v, g) :: w.2), T) else .pure (none, w, T) := by
  rw [answer]
  split_ifs
  · rw [← unif_map_equiv coinEquiv, run, lazyT_map, PMF.map_comp, PMF.map_comp]
    exact PMF.map_comp _ _ _
  · exact PMF.pure_map _ _
theorem start_congr (s : State G) (u : Box.Run G) {f f' : Box.Party G → First} {g g' : Box.Party G → Stage G}
    (hf : ∀ j ∈ u.parties \ G.C, f j = f' j) (hg : ∀ j ∉ G.C, g j = g' j) : s.start u f g = s.start u f' g' := by
  unfold State.start
  congr 2
  · exact funext fun j => ite_congr rfl (fun h => congrArg some (hf j h)) fun _ => rfl
  · exact congrArg _ (funext fun j => congrArg _ (ite_congr rfl (fun _ => rfl) (hg j)))
theorem enter_honest (rid) (s : State G) (e e' : Entered G) (h1 : e.t = e'.t) (h2 : e.told = e'.told)
    (h3 : ∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j ∧ e.wide j = e'.wide j) (h4 : e.t.to.isSome → e.given = e'.given) :
    enter rid e s = enter rid e' s := by
  obtain ⟨⟨k⟩, told, sh, gv, wd⟩ := e
  obtain ⟨_, _, sh', gv', wd'⟩ := e'
  cases h1; cases h2
  dsimp only at h3
  unfold enter
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  cases k with
  | make ρ =>
    cases h4 rfl
    refine congrArg pure (start_congr _ _ (fun j hj => ?_) fun j hj => ite_congr rfl (fun hj' => ?_) fun _ => rfl)
    · simp only [madeOf, (h3 j hj).1, (h3 j hj).2]
    · simp only [madeOf, (h3 j (mem_sdiff.2 ⟨hj', hj⟩)).1]
  | batch P home no K =>
    refine bind_congr fun A => bind_congr fun π => bind_congr fun dth => congrArg pure
      (start_congr _ _ (fun j hj => ?_) fun j hj => ite_congr rfl (fun hj' => ?_) fun _ => rfl)
    · simp only [batchOf, (h3 j hj).1]
    · simp only [batchOf, (h3 j (mem_sdiff.2 ⟨hj', hj⟩)).1]
  | hand P home no ρ =>
    cases h4 rfl
    refine bind_congr fun π => congrArg pure
      (start_congr _ _ (fun j hj => ?_) fun j hj => ite_congr rfl (fun hj' => ?_) fun _ => rfl)
    · simp only [reshareOf, (h3 j hj).1, (h3 j hj).2]
    · simp only [reshareOf, (h3 j (mem_sdiff.2 ⟨hj', hj⟩)).1]
attribute [local irreducible] enter
theorem lawful_of (hM : KeygenOnEngine) (hB : BatchOnEngine) (hH : ReshareOnEngine) : Lawful := fun G α last hG hP => by
  have ent (v e) (w : (after last).upper.σ) : distM 0 ((after last).upper.enter v e w) =
      (run (entered w.1 v e) w.2).map fun r => (r.1.1, r.1.2, r.2) := law_step last _ _
  have no (v e) (w : (after last).upper.σ) (h : ¬ Takes e.t w.1.1) :
      distM 0 ((after last).upper.enter v e w) = .pure (none, w) := by
    exact (ent v e w).trans ((congrArg (fun p => (run p w.2).map _) (entered_none v e w.1 h)).trans (PMF.pure_map _ _))
  have ref (v a u out) (w : (after last).upper.σ) (h : ¬ Takes a.t w.1.1) : distM 0
      (((face G).box (some v) (.final a u out)).serve (after last).upper.answer w) = .pure (none, w) := by
    refine (law_call last (.gate v a u out) w).trans ?_
    exact (congrArg (fun p => (run p w.2).map _) (refused v a u out w.1 h)).trans (PMF.pure_map _ _)
  refine ⟨(·.2), fun w c => (w.1, c), fun t w => Takes t w.1, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => ?_, ?_, fun v e w c => ?_, fun v e w => ⟨no v e w, fun h r hr => ?_⟩, fun ρ v w => ?_,
    fun v a u out w h1 h2 h3 h4 h5 h6 => ?_, ref, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => rfl⟩
  · rw [show distM 0 (after last).upper.init = .pure ((), (State.init, []), fun _ => none) from
      (law_step last _ _).trans (PMF.pure_map _ _)] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · rintro _ w c ⟨y, rfl⟩
    exact (law_step last _ _).trans ((run_beside _ c w.1.2 w.2).trans (congrArg _ (law_step last _ _)).symm)
  · exact (ent ..).trans ((run_beside _ c w.1.2 w.2).trans (congrArg _ (ent ..)).symm)
  · rw [ent] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact entered_some v e w.1 w.2 h z hz
  · exact (law_call last (.coin ρ v) w).trans (run_coin ρ v w.1 w.2)
  · by_cases ht : Takes a.t w.1.1
    · have hp : Passed G placing a u out := ⟨hG, hP _ h2.2.1, h1, h2, h4, h5⟩
      refine (law_call last (.gate v a u out) w).trans ?_
      refine Eq.trans (congrArg _ ?_) ((PMF.map_bind ..).trans (congrArg _ (funext fun u' => (ent v (a.entry u' out) w).symm)))
      cases hk : a.t.kind with
      | make ρ => exact gate_make _ _ _ hp h3 ht hM hk h6
      | batch P home no K => exact gate_batch _ _ _ hp h3 ht hB hk
      | hand P home no ρ => exact gate_hand _ _ _ hp h3 ht hH hk h6
    · exact (ref v a u out w ht).trans ((congrArg _ (funext fun u' => no v (a.entry u' out) w ht)).trans (PMF.bind_const _ _)).symm
  · show (after last).step (entered w.1 v e) w.2 = (after last).step (entered w.1 v e') w.2
    rw [show entered w.1 v e = entered w.1 v e' from congrArg (beside w.1 <$> ·) (enter_honest v w.1.1 e e' h1 h2 h3 h4)]
end MoulinUnaided.Join
