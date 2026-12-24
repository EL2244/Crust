import Freshet.Dealing.Proof.RealLazy.Moves
import Freshet.Dealing.Proof.Eager
import Freshet.Dealing.Proof.LazyViews.Trace
/-! # `RealToLazy` from the steps

The real game equals the real game with reads ahead, and the eager game equals the lazy game, at every fixed oracle and so
under drawn oracles. Move by move, the first is coupled with the second until the eager state is bad, and a bad state at
the end makes `badR` true. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-! ## Equal at every fixed oracle -/
theorem noDraw_end (A : Mat) (κ : Fin G.U) (l : Party G) (c salts y o pl rt) :
    NoDraw (finish A κ l c salts y o pl rt) := by
  refine Hop.noDraw_bind (Hop.noDraw_each fun j => ?_) fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_pure _
  split_ifs
  · exact Hop.noDraw_call _
  · exact Hop.noDraw_pure _
theorem noDraw_ahead (A : Mat) (x : Move G) (s : State G) : NoDraw (ahead A x s) := by
  unfold ahead
  split
  · split_ifs
    · refine Hop.noDraw_map _ (Hop.noDraw_bind (Hop.noDraw_call _) fun c => Hop.noDraw_bind
        (Hop.noDraw_each fun _ => Hop.noDraw_call _) fun _ => Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_call _)
        fun _ => Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_call _) fun _ =>
        Hop.noDraw_bind (Hop.noDraw_each fun _ => ?_) fun _ => Hop.noDraw_bind (Hop.noDraw_each fun _ => ?_) fun _ =>
        noDraw_end ..) <;> split_ifs <;> first | exact Hop.noDraw_pure _ | exact Hop.noDraw_call _
    · exact Hop.noDraw_pure _
  · exact Hop.noDraw_pure _
theorem fixed_drop (g : (z : Point G) → z.Ans) {α β : Type} {p : O G α} (hp : NoDraw p) (q : O G β) :
    fixed g (p >>= fun _ => q) = fixed g q := by
  rw [Hop.fixed_bind, Hop.fixed_eval g hp, PMF.pure_bind]
/-- **Reads ahead change nothing** at a fixed oracle. -/
theorem fixed_ahead (g : (z : Point G) → z.Ans) (a : Rho × Mat) (𝒜 : Adversary G) :
    fixed g (play a 𝒜) = fixed g (aheadPlay a 𝒜) := by
  unfold play aheadPlay
  rw [Hop.fixed_bind, Hop.fixed_bind]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  dsimp only
  rw [via_serve]
  refine fixed_serve_eq g (fun x s _ k' => ?_) _ _ _
  unfold aheadHost
  rw [LawfulMonad.bind_assoc, fixed_drop g (noDraw_ahead _ _ _)]
theorem fixed_eagerHost (hL : SentLaw G) (g : (z : Point G) → z.Ans) (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G)
    (st : LState G) : fixed g (eagerHost a sk x st) = fixed g (lHost a sk x st) := by
  cases x with
  | ask κ l y =>
    cases y with
    | deal =>
      simp only [eagerHost, lHost]
      by_cases hl : l ∈ G.C
      · rw [if_neg (by tauto), if_pos hl]
      rw [if_neg hl]
      by_cases hd : st.s.dealt κ l
      · rw [if_neg (by tauto)]
        simp only [lazyAct, StateT.run_bind, StateT.run_get, pure_bind, if_pos hd]; rfl
      · rw [if_pos ⟨hl, hd⟩]
        have e : (lazyAct κ a l .deal).run st =
            (fun r => (some (outOf r.1), afterDeal r.2 κ l r.1)) <$> (drawSent κ l).run st := by
          simp only [lazyAct, StateT.run_bind, StateT.run_get, pure_bind, if_neg hd]
          rw [← bind_pure_comp]; rfl
        rw [e, Hop.fixed_map, Hop.fixed_map, hL g a.2 κ l st, PMF.map_comp]; rfl
    | _ => rfl
  | _ => rfl
/-- **The eager game is the lazy game** at a fixed oracle, with their traces. -/
theorem fixed_eager (hL : SentLaw G) (g : (z : Point G) → z.Ans) (a : Rho × Mat) (𝒜 : Adversary G) :
    fixed g (eagerPlayT a 𝒜) = fixed g (lPlayT a 𝒜) := by
  unfold eagerPlayT lPlayT
  rw [Hop.fixed_bind, Hop.fixed_bind]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  refine fixed_serve_eq g (fun x s _ k' => ?_) _ _ _
  unfold eagerHostT lHostT
  rw [Hop.fixed_bind, Hop.fixed_bind, Hop.fixed_map, Hop.fixed_map, fixed_eagerHost hL]

/-! ## A bad end makes `badR` true -/
/-- What holds on any run of the eager game: a dealer that sent has dealt, and a root of an honest link in the own table
was called by the adversary. -/
def EInv (st : LState G × Trace G) : Prop :=
  SentDealt st.1 ∧ ∀ z : Point G, z.isLink = true → st.1.own z ≠ none → ∃ j, calledAt st.2 j z
theorem noDraw_endReads : NoDraw (endReads (G := G)) := by
  refine Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => Hop.noDraw_call _)
    fun _ => Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => Hop.noDraw_call _)
    fun _ => Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => ?_)
    fun _ => Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => Hop.noDraw_each fun _ => Hop.noDraw_call _)
    fun _ => Hop.noDraw_pure _
  split_ifs
  · exact Hop.noDraw_call _
  · exact Hop.noDraw_pure _
theorem noDraw_badR (e : LEndingT G) : NoDraw (badR e) := Hop.noDraw_map _ noDraw_endReads
theorem badR_of_bad {e : LEndingT G} {T : Tb G} (hb : Bad (e.last, T)) (hi : EInv (e.last, e.trace)) :
    ∀ r ∈ (lawWith orc (badR e) T).support, r.1 := by
  intro r hr
  let g : (z : Point G) → z.Ans := fun z => (r.2 z).getD (Point.law z).support_nonempty.choose
  have hg : ∀ z v, T z = some v → g z = v := fun z v h => by simp only [g, grows_run _ _ r hr z v h, Option.getD_some]
  rw [eval_of_mem (noDraw_badR e) hr g fun z v h => by simp only [g, h, Option.getD_some]]
  unfold badR
  rw [Hop.eval_map]
  have ev : Hop.eval g (endReads (G := G)) = (fun κ i a => g (.draw (κ, i, a) 0), fun κ i a => g (.list κ i 0 a),
      fun κ i => if h : 0 < G.Λ then g (.list κ i 1 ⟨0, h⟩) else 0, fun κ i l => g (.salt κ i l)) := by
    simp only [endReads, Hop.eval_bind, Hop.eval_each, Hop.eval_pure, read, Hop.eval_call]
    congr 3; funext κ i; split_ifs <;> rfl
  rw [ev]
  rcases hb.2 with hc | ⟨z, hz, ho⟩
  · exact Or.inl (Or.inl hc)
  cases z with
  | commit x op =>
    obtain ⟨κ, i, b⟩ := x; obtain ⟨h1, h2, h3, y, h4, rfl⟩ := hz
    exact Or.inl (Or.inr (Or.inl ⟨κ, i, b, h1, hi.1 κ i h2, h3, by dsimp only; rw [hg _ _ h4]; exact ho⟩))
  | draw x σ =>
    obtain ⟨κ, i, b⟩ := x; obtain ⟨h1, h2, h3, h4⟩ := hz
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨κ, i, b, h1, hi.1 κ i h2, h3, by dsimp only; rw [hg _ _ h4]; exact ho⟩)))
  | list κ i m b =>
    obtain ⟨h1, h2, -, h3, h0, h4⟩ := hz
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨κ, i, b, h1, hi.1 κ i h2, h3, by
      dsimp only; rw [dif_pos h0, hg _ _ h4]; exact ho⟩)))
  | root κ i l s h m =>
    obtain ⟨h1, h2, h3, h4⟩ := hz
    obtain ⟨j, hj⟩ := hi.2 _ (by simp [Point.isLink, h1, h2]) ho
    exact Or.inr ⟨κ, i, l, j, h, m, h1, h2, hi.1 κ i h3, by dsimp only; rw [hg _ _ h4]; exact hj⟩
  | _ => exact hz.elim

/-! ## The coupling of whole runs -/
section Run
variable (hG : G.Valid) (hD : DealStep G) (hP : PrepStep G) (hP' : StepsPrep G) (hS : SparesStep G) (hA : ActStep G)
  (hA' : StepsAct G)
theorem under_eagerT (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (t : (LState G × Trace G) × Tb G) :
    under orc (eagerHostT a sk) x t =
      (run (eagerHost a sk x) (t.1.1, t.2)).map fun r => (r.1, (r.2.1, t.1.2 ++ [⟨x, r.1⟩]), r.2.2) := by
  unfold under run eagerHostT; rw [lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
include hP' hA' in
theorem einv_run (a : Rho × Mat) (sk : Party G → G.Γ.SK) {α : Type} (p : Prog (Move G) Move.Reply α) (T : Tb G) :
    ∀ r ∈ (lawWith (under orc (eagerHostT a sk)) p ((LState.empty, []), T)).support, EInv r.2.1 := by
  refine lawWith_inv (Inv := fun t : (LState G × Trace G) × Tb G => EInv t.1) (fun x t hi r hr => ?_) p
    ⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
  rw [under_eagerT] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have k := eager_move hP' hA' x _ y hy
  refine ⟨k.sent hi.1, fun z hz ho => ?_⟩
  rcases k.links z hz ho with h | h
  · obtain ⟨j, m, hm, e⟩ := hi.2 z hz h
    refine ⟨j, m, ?_, e⟩
    have hj : j < t.1.2.length := (List.getElem?_eq_some_iff.1 hm).1
    show (t.1.2 ++ _)[j]? = some m
    rw [List.getElem?_append_left hj]; exact hm
  · exact ⟨t.1.2.length, ⟨x, y.1⟩, by show (t.1.2 ++ _)[_]? = _; simp, h⟩
include hG hD hP hP' hS hA hA' in
theorem serve_coupled (a : Rho × Mat) (sk : Party G → G.Γ.SK) {α : Type} (p : Prog (Move G) Move.Reply α) {T T' : Tb G}
    (h : Rel a.2 (State.empty, T) (LState.empty, T')) :
    Cp (fun r r' => EInv r'.1.2 ∧ (Bad (r'.1.2.1, r'.2) ∨ (r.1.1 = r'.1.1 ∧ Rel a.2 (r.1.2, r.2) (r'.1.2.1, r'.2))))
      (lawWith orc (p.serve (aheadHost a sk) .empty) T) (lawWith orc (p.serve (eagerHostT a sk) (.empty, [])) T') := by
  rw [lawWith_serve, lawWith_serve]
  refine Coupled.map ?_
  have c := run_bad (h := under orc (aheadHost a sk)) (h' := under orc (eagerHostT a sk))
    (Inv := fun u (t : (LState G × Trace G) × Tb G) => Rel a.2 u (t.1.1, t.2)) (Bad := fun t => Bad (t.1.1, t.2))
    (o := fun _ => false) (fun x u t _ hr => by
      rw [under_eagerT]
      exact Coupled.map (move hG hD hP hS hA hA' x hr)) (fun x t hb r hr => by
      rw [under_eagerT] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (eager_move hP' hA' x _ y hy).bad hb) (Prog.Calls.none p 0) (s := (State.empty, T))
      (t := ((LState.empty, []), T')) h
  exact (c.and_right (einv_run hP' hA' a sk p T')).imp fun r r' e => ⟨e.2, e.1⟩
theorem calls_passes (a : Rho × Mat) (pub : Keys G) (F : Forgery G) : (passes a pub F).Calls Point.unshared 0 := by
  have hh : ∀ x, (read (.h x) : O G Out).Calls Point.unshared 0 := fun x =>
    Prog.Calls.call_zero (unshared_eq_false.2 ⟨rfl, id⟩) _
  refine Prog.Calls.bind_le (a := G.D * 0) (b := 0) (Prog.Calls.each fun i => calls_h _) (fun _ => ?_) (by simp)
  exact Prog.Calls.bind_le (a := 4 * 0) (b := 0) (Prog.Calls.accepts hh _ _ _ _) (fun _ => Prog.Calls.pure _ _) (by simp)
theorem relE_empty (A : Mat) (W) : RelE A W (fun _ => none : Tb G) (LState.empty, fun _ => none) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => (nomatch h), fun _ _ _ _ =>
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩⟩
instance : Nonempty (Rec G) :=
  ⟨⟨⟨fun _ => (0, 0), 0, 0, (0, 0), 0, fun _ => (0, 0), fun _ => (0, 0)⟩, fun _ => (Classical.arbitrary _, 0), fun _ _ => 0,
    ⟨0, 0, 0, 0, fun _ => ⟨0, 0, 0, 0, 0, []⟩, fun _ => (0, 0), 0, ⟨fun _ => (0, 0), fun _ => (0, 0)⟩, fun _ => (0, 0)⟩⟩⟩
/-- The event of the claim: a forgery with an honest vouch. -/
def Won (e : Ending G) : Prop := e.Forged ∧ e.Vouched
/-- A run of a traced game with `badR` at its end. -/
def withBad (p : O G (LEndingT G)) : O G (LEndingT G × Prop) := p >>= fun e => (e, ·) <$> badR e
include hG hD hP hP' hS hA hA' in
/-- **The coupling of the two games.** -/
theorem play_coupled (a : Rho × Mat) (𝒜 : Adversary G) :
    Cp (fun r r' => Won r.1 → Won r'.1.1.toEnding ∨ r'.1.2) (lawWith orc (aheadPlay a 𝒜) fun _ => none)
      (lawWith orc (withBad (eagerPlayT a 𝒜)) fun _ => none) := by
  unfold withBad aheadPlay eagerPlayT
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [lawWith_seq, lawWith_seq]
  let W : Fin G.U → Party G → Rec G := fun _ _ => Classical.arbitrary _
  refine Cp.bind ((relE_empty a.2 W).shared_run (by simpa using Prog.Calls.each fun _ => calls_h G.Γ.keygen))
    fun k k' ⟨e1, e2⟩ => ?_
  rw [← e1, lawWith_seq, lawWith_seq]
  have h0 : Rel a.2 (State.empty, k.2) (LState.empty, k'.2) :=
    ⟨W, e2, ⟨fun _ _ _ => ⟨0, 0, 0, 0, 0, []⟩, by
      show State.empty = State.reHold State.empty _
      unfold State.reHold State.empty Process.reHold Process.empty; simp⟩,
      fun _ _ => ⟨False.elim, fun h => (h rfl).elim⟩, ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => nomatch h⟩,
      fun _ _ _ _ _ h => nomatch h⟩
  refine Cp.bind (serve_coupled hG hD hP hP' hS hA hA' a _ _ h0) fun r r' ⟨hi, e⟩ => ?_
  rcases e with hb | ⟨e3, W', hW⟩
  · refine Coupled.of_forall _ fun y hy _ _ => Or.inr ?_
    obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact badR_of_bad (Bad.mono (t := (r'.1.2.1, r'.2)) (t' := (r'.1.2.1, x.2)) (Same.refl _) (grows_run _ _ x hx)
      (Grows.refl _) hb) hi w hw
  · rw [lawWith_seq, lawWith_seq, ← e3]
    refine Cp.bind (hW.tabs.shared_run (calls_passes a _ _)) fun x x' ⟨e4, _⟩ => ?_
    refine Cp.pure_left fun y hy w => Or.inl ?_
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨H, hH⟩ := hW.state
    dsimp only at hH ⊢
    rw [hH, ← e4]; exact w
end Run

theorem lazy_true {α : Type} (p : O G α) (E : α → Prop) :
    lazy Point.law (E <$> p) (fun _ => none) True = mean (lawWith orc p fun _ => none) fun r => ind (E r.1) := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]
  exact mean_lawWith_map orc (fun r => ind r.1) E p _

/-- **`RealToLazy` from the steps.** -/
theorem realToLazy_of (h : ∀ G : Setting, G.Valid →
    SentLaw G ∧ DealStep G ∧ PrepStep G ∧ StepsPrep G ∧ SparesStep G ∧ ActStep G ∧ StepsAct G) : RealToLazy := by
  intro G fit 𝒜
  obtain ⟨hL, hD, hP, hP', hS, hA, hA'⟩ := h G fit.1
  let pA : O G (Ending G) := sample (unif (Rho × Mat)) >>= fun a => aheadPlay a 𝒜
  let pE : O G (LEndingT G × Prop) := sample (unif (Rho × Mat)) >>= fun a => withBad (eagerPlayT a 𝒜)
  have c : Cp (fun r r' => Won r.1 → Won r'.1.1.toEnding ∨ r'.1.2) (lawWith orc pA fun _ => none)
      (lawWith orc pE fun _ => none) :=
    Cp.bind (Coupled.refl _) fun a a' e => by subst e; exact play_coupled fit.1 hD hP hP' hS hA hA' a 𝒜
  have le := c (fun r => ind (Won r.1)) (fun r => ind (Won r.1.1.toEnding) + ind r.1.2) (fun _ => ind_le_one _)
    fun r r' e => (ind_mono e).trans (ind_or_le _ _)
  rw [one_mul, add_zero, mean_add, ← lazy_true pA Won, ← lazy_true pE fun e => Won e.1.toEnding,
    ← lazy_true pE fun e => e.2] at le
  have e1 : lazy Point.law (Won <$> pA) (fun _ => none) = lazy Point.law (Won <$> game 𝒜) (fun _ => none) :=
    lazy_eq_of_fixed _ fun g => by
      simp only [pA, game, Hop.fixed_map, Hop.fixed_bind, fixed_ahead]
  have e2 : lazy Point.law ((fun e => Won e.1.toEnding) <$> pE) (fun _ => none) =
      lazy Point.law (Won <$> lazyGame 𝒜) (fun _ => none) :=
    lazy_eq_of_fixed _ fun g => by
      simp only [pE, withBad, lazyGame, ← LazyViews.lPlayT_toEnding, Hop.fixed_map, Hop.fixed_bind, fixed_eager hL,
        PMF.map_bind, Hop.fixed_eval g (noDraw_badR _), PMF.pure_map]
      simp only [PMF.map_comp]; rfl
  have e3 : lazy Point.law ((fun e => e.2) <$> pE) (fun _ => none) =
      lazy Point.law ((do lPlayT (← sample (unif (Rho × Mat))) 𝒜) >>= badR) (fun _ => none) :=
    lazy_eq_of_fixed _ fun g => by
      simp only [pE, withBad, Hop.fixed_map, Hop.fixed_bind, fixed_eager hL, PMF.map_bind, PMF.map_comp, PMF.bind_bind]
      exact congrArg _ (funext fun a => congrArg _ (funext fun e => PMF.map_id _))
  rw [e1, e2, e3] at le
  exact toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) le
end Freshet.Dealing.RealLazy
