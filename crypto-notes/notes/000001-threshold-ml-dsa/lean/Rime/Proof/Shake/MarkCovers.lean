import Rime.Proof.Shake.MarkMove
open Common.Hop Rime.Model.Key Rime.Shake Rime.Shake.Mk
noncomputable section
namespace Rime
namespace Model
namespace Shake
namespace Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
open Shared.Games.Roster.Core.Sim (lawWith_bind lawWith_map lawWith_call)
open scoped ENNReal
section
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem _root_.Rime.Shake.Mk.val_via (h : (x : Q') → τ → PMF (R' x × τ)) (fin : α → τ → ℝ≥0∞) (r : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    ∀ t, Hop.val h fin (p.via r) t = Hop.val (fun x t => lawWith h (r x) t) fin p t := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun t => (val_draw ..).trans ((congrArg _ (funext fun b => ih b t)).trans (val_draw ..).symm)
  | ask x k ih =>
    exact fun t => (Sim.val_bind h fin (r x) _ t).trans ((congrArg _ (funext fun u : R x × τ => ih u.1 u.2)).trans
      (val_ask (fun x t => lawWith h (r x) t) fin x k t).symm)
theorem _root_.Rime.Shake.Mk.val_lift {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (u : τ → σ) (last : ∀ a t, fin a (u t) = fin' a t) (step : ∀ x t, h x (u t) = (h' x t).map fun r => (r.1, u r.2)) (p : Prog Q R α) :
    ∀ t, Hop.val h fin p (u t) = Hop.val h' fin' p t := by
  induction p with
  | ret a => exact fun t => (val_ret ..).trans ((last a t).trans (val_ret ..).symm)
  | draw q k ih => exact fun t => (val_draw ..).trans ((congrArg _ (funext fun b => ih b t)).trans (val_draw ..).symm)
  | ask x k ih => exact fun t => by rw [val_ask, val_ask, step, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
end
variable {ρ : Row} {W : World ρ.n} (x : Tests) (C : Whole.Coding (signer ρ W)) (G : (z : Hash) → Ans C.L z)
theorem _root_.Rime.Shake.Mk.plain : (fixedScheme W C.L).Each Drawless := ⟨fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
def _root_.Rime.Shake.Mk.toRun : Run (setting ρ W) → Shake.Run ρ W W.identity.Sig | .two run rs vw e mine => .two run rs vw e mine | a => .other a
theorem _root_.Rime.Shake.Mk.toRun_of {a : Run (setting ρ W)} (h : NotTwo a) : toRun a = .other a := by
  cases a <;> first | rfl | exact (h _ _ _ _ _ rfl).elim
theorem _root_.Rime.Shake.Mk.sg_eq (seed c m rnd) : sg C G (fixedScheme W C.L) seed (context c) (B.bytes m) rnd = Live.val (tab C G) (identitySign seed c m rnd) :=
  (val_sign ..).symm
section
variable (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
theorem _root_.Rime.Shake.Mk.round_eq (a r) : sval C G (Shake.round x C (fixedScheme W C.L) p seed i (toRun a) r) =
    (Live.val (tab C G) (round x p seed i a (sameReply r))).map fun y => (sameSent y.1, y.2.map toRun) := by
  have three (a e l) : sval C G (Shake.round x C (fixedScheme W C.L) p seed i (.other a) (.three e l)) =
      (Live.val (tab C G) (round x p seed i a (.three e l))).map fun y => (sameSent y.1, y.2.map toRun) := by
    rw [sround_three]
    cases h : Live.val (tab C G) (round x p seed i a (.three e l)) with
    | none => rfl
    | some y =>
      obtain ⟨op, c, rfl, hc⟩ := round_three _ _ _ _ _ _ _ _ _ h
      simp only [Option.bind_some, Option.map_some, toRun_of hc]; rfl
  cases a <;> cases r <;> first | exact three .. | rfl | skip
  · refine (sround_one ..).trans (Eq.trans ?_ (congrArg _ (Mk.round_one ..).symm))
    rw [Option.map_bind]
    exact Key.bind_eq rfl fun y => by rw [sg_eq]; dsimp only [comp_def]; cases Live.val .. <;> rfl
  · refine (sround_two ..).trans (Eq.trans ?_ (congrArg _ (round_two ..).symm))
    rw [apply_ite (Option.map _)]
    refine if_congr .rfl ?_ rfl
    cases h : Live.val (tab C G) (toThree ..) with
    | none => rfl
    | some y => simp only [Option.map_some, toRun_of (three_of _ _ _ _ _ _ _ _ _ _ h)]; rfl
  · refine (sround_four ..).trans (Eq.trans ?_ (congrArg _ (round_four ..).symm))
    rw [Option.map_bind]
    exact Key.bind_eq rfl fun y => by rw [sg_eq]; dsimp only [comp_def]; cases Live.val .. <;> rfl
theorem _root_.Rime.Shake.Mk.check_same (r) : sval C G (Shake.check C (fixedScheme W C.L) p r) = Live.val (tab C G) (Rime.check p (sameRec r)) := by
  rw [Mk.val_check, sval_check]; exact if_congr .rfl rfl rfl
theorem _root_.Rime.Shake.Mk.recover_same (r) : sval C G (Shake.recover C (fixedScheme W C.L) p seed i r) = Live.val (tab C G) (Rime.recover p seed i (sameRec r)) := by
  rw [Mk.val_recover, sval_recover, check_same]; rfl
end
def _root_.Rime.Shake.Mk.above (t : State ρ W) : Shake.State ρ W W.identity.Sig := ⟨strip t, fun m => (t.runs[m]?.bind (·.2)).map toRun⟩
theorem _root_.Rime.Shake.Mk.answer_same (y t) : fixed G (Shake.answer x C (fixedScheme W C.L) y (Mk.above t)) =
    (fixed (tab C G) (answer x (sameMove y) t)).map fun r => (sameBack y r.1, Mk.above r.2) := by
  cases y with
  | name p =>
    simp only [Shake.answer, sameMove, Mk.above, fixed_map, fixed_text, answer, fixed_pure, PMF.pure_map]
    congr 2
    by_cases c : t.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, t.vk j = some (p.keys j)
    · rw [if_pos c]; congr 1; exact if_pos c
    · rw [if_neg c]; congr 1; exact if_neg c
  | request m y =>
    simp only [Shake.answer, sameMove, Mk.above, fixed_map, fixed_text, request_strip, PMF.map_comp]
    refine PMF.ext fun z => ?_
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ (fixed (tab C G) (answer x (.request m y) t)).support
    · simp only [comp_def, (request_keeps x m y t u hu).2.2]; rfl
    · rw [PMF.mem_support_iff, not_not] at hu; rw [hu, zero_mul, zero_mul]
  | start j =>
    simp only [Shake.answer, sameMove, answer]
    rw [show (Mk.above t).base.description = t.description from rfl]
    cases e : t.description with
    | none => symm; exact PMF.pure_map _ (none, t)
    | some p =>
      by_cases hj : j ∈ W.C
      · simp only [hj, not_true, if_false]; symm; exact PMF.pure_map _ (none, t)
      simp only [hj, not_false_eq_true, if_true, Hop.fixed_bind, fixed_round1, fixed_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map]
      refine PMF.ext fun z => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun o => ?_
      by_cases ho : o ∈ (fixed (tab C G) (round1 p (t.seed j) j).run).support
      swap
      · rw [PMF.mem_support_iff, not_not] at ho; erw [ho]; rw [zero_mul, zero_mul]
      obtain ⟨_, rfl, run, rs, m, rfl⟩ := gives_round1 p _ j o ho
      simp only [comp_def, Mk.above, strip, List.map_append, List.length_map, e]
      congr 5
      funext k
      rcases lt_trichotomy k t.runs.length with c | c | c
      · rw [update_of_ne c.ne, List.getElem?_append_left c]
      · subst c; rw [update_self, List.getElem?_concat_length]; rfl
      · rw [update_of_ne c.ne', List.getElem?_eq_none c.le, List.getElem?_eq_none (by simp; omega)]
  | ack j gid =>
    simp only [Shake.answer, sameMove, answer]
    by_cases hj : j ∈ W.C
    · simp only [hj, not_true, if_false]; symm; exact PMF.pure_map _ (none, t)
    simp only [hj, not_false_eq_true, if_true, Hop.fixed_bind, PMF.map_bind]
    refine congrArg₂ PMF.bind rfl (funext fun rnd => ?_)
    rw [fixed_map, fixed_map, fixed_of_noDraw G (still_sign C (plain C) _ _ _ _), fixed_of_noDraw _ (sure_sign _ _ _ _),
      PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact congrArg (fun o => PMF.pure (o, Mk.above t)) ((sval_sign C G _ _ _ _ _).trans (sg_eq ..))
  | recover j r =>
    simp only [Shake.answer, sameMove, answer]
    rw [show (Mk.above t).base.description = t.description from rfl]
    cases e : t.description with
    | none => symm; exact PMF.pure_map _ (false, t)
    | some p =>
      by_cases hj : j ∈ W.C
      · simp only [hj, not_true, if_false]; symm; exact PMF.pure_map _ (false, t)
      simp only [hj, not_false_eq_true, if_true, Hop.fixed_bind, fixed_pure]
      rw [fixed_of_noDraw G (still_recover C p _ j (plain C) r), fixed_of_noDraw _ (sure_recover ..), PMF.pure_bind, PMF.pure_bind,
        PMF.pure_map]
      have a := recover_same C G p (t.seed j) j r
      rw [Live.val, sval] at a
      erw [a]
      simp only [Mk.above, strip, e]; rfl
  | deliver m r =>
    simp only [Shake.answer, sameMove, answer]
    rw [show (Mk.above t).base.description = t.description from rfl,
      show (Mk.above t).base.runs[m]? = t.runs[m]?.map fun y => (y.1, none) from List.getElem?_map,
      show (Mk.above t).live m = (t.runs[m]?.bind (·.2)).map toRun from rfl]
    cases e : t.description with
    | none => symm; exact PMF.pure_map _ (none, t)
    | some p =>
      rcases e₂ : t.runs[m]? with _ | ⟨j, _ | a⟩
      · symm; exact PMF.pure_map _ (none, t)
      · symm; exact PMF.pure_map _ (none, t)
      simp only [Option.map_some, Option.bind_some, Hop.fixed_bind, fixed_pure]
      rw [fixed_of_noDraw G (still_round C x p _ j (plain C) _ r), fixed_of_noDraw _ (Key.sure_round ..), PMF.pure_bind, PMF.pure_bind,
        PMF.pure_map]
      have b := Mk.round_eq x C G p (t.seed j) j a r
      rw [Live.val, sval] at b
      erw [b]
      obtain ⟨lt, e₃⟩ := List.getElem?_eq_some_iff.1 e₂
      generalize ev (tab C G) (round x p (t.seed j) j a (sameReply r)).run = o
      congr 2
      · cases o <;> rfl
      simp only [Mk.above, strip, e]
      congr 2
      · rw [List.map_set]
        refine List.ext_getElem? fun k => ?_
        rw [List.getElem?_set]
        split
        · subst_vars; simp [lt, e₃]
        · rfl
      · funext k
        by_cases hk : k = m
        · subst hk; rw [update_self, List.getElem?_set_self lt]; cases o <;> rfl
        · rw [update_of_ne hk, List.getElem?_set_ne (Ne.symm hk)]
theorem _root_.Rime.Shake.Mk.final_same (k least weak f t) : fixed G (Shake.final C (fixedScheme W C.L) k least weak f (Mk.above t)) =
    fixed (tab C G) (final k least weak (⟨sameRec f.record, f.ctx, f.msg, f.sig⟩, 0) t) := by
  simp only [Shake.final, final]
  rw [show (Mk.above t).base.description = t.description from rfl]
  cases t.description with
  | none => rfl
  | some p =>
    simp only [Option.elim_some, Hop.fixed_bind]
    rw [fixed_of_noDraw G (still_check C p (plain C) _), fixed_of_noDraw _ (sure_check ..), PMF.pure_bind, PMF.pure_bind]
    have a := check_same C G p f.record
    rw [Live.val, sval] at a
    erw [a]
    cases ev (tab C G) (Rime.check p (sameRec f.record)).run with
    | none => rfl
    | some g =>
      simp only [Option.elim_some, Hop.fixed_bind, fixed_pure, Mk.above, within_strip, Nat.zero_le, and_true]
      rw [fixed_pointOf]; rfl
theorem _root_.Rime.Shake.Mk.opening_same : fixed G (opening C (fixedScheme W C.L)) = (fixed (tab C G) setup).map fun y => (y.1, Mk.above y.2) := by
  simp only [opening, setup, Hop.fixed_bind, PMF.map_bind, fixed_pure, PMF.pure_map]
  refine congrArg₂ PMF.bind rfl (funext fun seed => ?_)
  rw [fixed_of_noDraw G (noDraw_each fun j => ?_), fixed_of_noDraw (tab C G) (noDraw_each fun j => ?_), PMF.pure_bind,
    PMF.pure_bind, ev_each, ev_each]
  · have e : (fun j => ev G (if j ∉ W.C then some <$> (text C (.h (.identity (seed j))) >>= (fixedScheme W C.L).key) else pure none)) =
        fun j => (ev (tab C G) (if j ∉ W.C then (H (T := signer ρ W) (.identity (seed j))).run else pure none)).map fun y => (W.identity.gen y).1 := by
      funext j; split
      · rw [ev_map, ev_bind]; rfl
      · rfl
    rw [e]; rfl
  · split
    · exact Sure.H _
    · trivial
  · split
    · exact Live.noDraw_map _ (Live.noDraw_bind (noDraw_text C _) fun _ => trivial)
    · trivial
end Mk
open Rime.Shake.Mk Rime.Live Shared.Games Shared.GamesRime Common in
theorem _root_.Rime.Shake.covers : Covers := fun ρ W C x k least weak A => by
  rw [chance, game, Shake.game, chance_on, chance_on]
  have : ∀ z, Countable (Ans C.L z) := fun | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr _ => inferInstanceAs (Countable (B _))
  have e (G : (z : Hash) → Ans C.L z) : fixed G (play (opening C (fixedScheme W C.L)) (Shake.host x C (fixedScheme W C.L))
      (Shake.final C (fixedScheme W C.L) k least weak) A) true =
      fixed G (play (setup.via (text C)) (host x (full C)) (fun f s => (final k least weak f s).via (text C))
        fun vk => (·, 0) <$> same C A vk) true := by
    refine (Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl).trans (Eq.trans ?_ (Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl).symm)
    rw [opening_same, fixed_text, avg_map]
    refine congrArg _ (funext fun y => ?_)
    simp only [same, Sim.val_map, val_via, Function.comp_def]
    refine val_lift Mk.above (fun f t => ?_) (fun z t => ?_) _ _
    · rw [final_same, fixed_text]
    · rcases z with z | z
      · symm
        exact (congrArg (PMF.map fun r : Ans C.L z × State ρ W => (r.1, Mk.above r.2)) (PMF.pure_bind (G z, t) PMF.pure)).trans
          (PMF.pure_map _ (G z, t))
      · refine (answer_same x C G z t).trans ?_
        rw [Roster.Core.Sim.lawWith_map, Roster.Core.Sim.lawWith_call, PMF.map_comp, ← fixed_text]; rfl
  exact congrArg ENNReal.toReal (le_antisymm (Sim.lazy_mono (Shake.law C.L) fun G => (e G).le) (Sim.lazy_mono (Shake.law C.L) fun G => (e G).ge))
end Shake
end Model
end Rime
