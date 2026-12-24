import Rime.Proof.Shake.Mark
import Rime.Reasons.Proof.Base
import Rime.Reasons.Proof.Shake.MarkMove
import Rime.Reasons.Proof.Shake.Plan
open Common.Hop Rime.Model Rime.Reasons Rime.Shake.Reasons Rime.Shake.Shown
noncomputable section
namespace Rime.Shake.Mk
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (x : Tests) {C : Whole.Coding (signer ρ (marked W₀ lab σ))}
  {G : (z : Hash) → Ans C.L z} {S : Coded C.L VK σ}
namespace Shown
theorem still_spillRun {W : World ρ.n} (x p seed) (j : Party (setting ρ W)) (a : Run ρ W σ) (r) : Sure (shownByRun x p seed j a r) := by
  have sp (a : Rime.Run (setting ρ W)) (r) : Sure (attempt (Run.spill (T := signer ρ W) j a r) >>= fun o => pure (shownBy o)) :=
    (sure_attempt (sure_spill ..)).bind fun _ => .pure _
  rcases a with _ | a
  · cases r <;> exact .failure
  cases r with
  | three e l => exact sp ..
  | four e =>
    cases a <;> try exact .failure
    exact (sure_attempt (sure_toCert ..)).bind fun _ => (Sure.test _).bind fun _ => sp ..
  | _ => cases a <;> exact .failure
theorem still_shows {W : World ρ.n} (x) {C : Whole.Coding (signer ρ W)} {S : Coded C.L W.identity.VK σ} (h : S.Each Drawless) (y s) :
    NoDraw ((Shown.shows x C S).tell y s) := by
  refine Hop.noDraw_map _ ?_
  cases y
  case deliver => exact Still.up ((Sure.need _).bind fun _ => (Sure.need _).bind fun _ => (Sure.need _).bind fun _ => still_spillRun ..)
  case recover =>
    exact Still.bind (Still.up (Sure.need _)) fun p => Still.bind (Still.up (Sure.test _)) fun _ =>
      Still.bind (Still.bind (still_check C p h _) fun _ => Still.up (sure_unbox _ _ _ _)) fun _ => Still.pure _
  all_goals trivial
theorem fixed_told {W : World ρ.n} {D : Type} (x) {C : Whole.Coding (signer ρ W)} (G : (z : Hash) → Ans C.L z) {S : Coded C.L W.identity.VK σ}
    (τ : Reasons.Tell ρ W σ C.L D) (h : ∀ y s, NoDraw (τ.tell y s)) (y s) : fixed G (Reasons.answer x C S τ y s) =
    (fixed G (answer x C S y s)).map fun r => ((r.1, if Reasons.refuses y r.1 then ev G (τ.tell y s) else τ.quiet), r.2) := by
  rw [Reasons.answer, Hop.fixed_bind, PMF.map]
  congr 1; funext r
  rw [fixed_map, comp_apply]
  split
  · rw [fixed_of_noDraw G (h y s), PMF.pure_map]
  · exact PMF.pure_map ..
theorem lw_told (x) (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (G : (z : Hash) → Ans C.L z) (S : Coded C.L VK σ) (y t) :
    lw (α := no_index (Rime.Reasons.Told ShownValues y)) x C G S (Shown.moved y) t = (fixed (tab C G) (Model.answer x y t)).map fun r =>
      ((r.1, if Rime.Reasons.refuses y r.1 then ev (tab C G) ((secrets _).tell y t) else .none), r.2) :=
  (lw_moved ..).trans (Reasons.fixed_told _ _ still_secrets x y t)
theorem spill_agrees (x) (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (G : (z : Hash) → Ans C.L z) (S : Coded C.L VK σ) (p seed)
    (j : Fin ρ.n) {st b b'} (h : Runs C G p j st (some b) (some b')) (r) :
    let r' := ev G (markReply C S p j st r); let o := (Live.val (tab C G) (Model.round x p seed j b' r')).map (·.1)
    Shown.passing r (if o.isNone then shownBy (Live.val (tab C G) (Run.spill (T := signer ρ (marked W₀ lab σ)) j b' r')) else .none) =
      if (settled C G S seed r o).1.isNone then (Live.val (tab C G) (shownByRun x p seed j b r)).getD .none else .none := by
  have sp (a : Rime.Run (setting ρ (marked W₀ lab σ))) (r) : Live.val (tab C G) (attempt (Run.spill (T := signer ρ (marked W₀ lab σ)) j a r) >>=
      fun o => pure (shownBy o)) = some (shownBy (Live.val (tab C G) (Run.spill (T := signer ρ (marked W₀ lab σ)) j a r))) := by
    rw [val_bind, val_attempt]; rfl
  cases st with
  | off => cases h
  | wait e s mr =>
    obtain ⟨run, rs, m, a, a', -⟩ := h
    cases a; cases a'
    cases r <;> exact (ite_self _).symm
  | live =>
    obtain ⟨c, a, a', -⟩ := h
    cases a; cases a'
    cases r with
    | one e => cases b' <;> exact (ite_self _).symm
    | two e => cases b' <;> exact (ite_self _).symm
    | three e l =>
      dsimp only
      change (if ((Live.val (tab C G) (Model.round x p seed j b' (.three e l))).map (·.1)).isNone then _ else _) =
        if (settled C G S seed _ ((Live.val (tab C G) (Model.round x p seed j b' (.three e l))).map (·.1))).1.isNone then _ else _
      cases u : Live.val (tab C G) (Model.round x p seed j b' (.three e l)) with
      | none => exact (congrArg (·.getD ShownValues.none) (sp b' (.three e l))).symm
      | some y => obtain ⟨op, c, rfl, -⟩ := round_three _ _ _ _ _ _ _ _ _ u; rfl
    | four e =>
      cases b' <;> try exact rfl
      rename_i run rs v₂ v₃ rho sid e₃ ps got mine
      dsimp only
      change (if ((Live.val (tab C G) (Model.round x p seed j (.four run rs v₂ v₃ rho sid e₃ ps got mine) (.four e))).map (·.1)).isNone then _ else _) =
        if (settled C G S seed _ ((Live.val (tab C G) (Model.round x p seed j (.four run rs v₂ v₃ rho sid e₃ ps got mine) (.four e))).map (·.1))).1.isNone then _ else _
      rw [round_four, shownByRun, val_bind, val_attempt, Option.bind_some, val_bind, test_bind, sp]
      cases Live.val (tab C G) (toCert ..) with
      | none => simp only [Option.isNone_none, if_true, Option.getD_some]; rfl
      | some y =>
        rw [Option.bind_some]; erw [val_mark]
        simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, if_false, Option.getD_none, ite_self]
theorem relay_told (x) {C : Whole.Coding (signer ρ (marked W₀ lab σ))} {G : (z : Hash) → Ans C.L z} {S : Coded C.L VK σ}
    (hS : S.Each Drawless) (y) {s n t} (h : Rel C G s n t) : lw x C G S (Shown.relay C S y n) t =
    (Mk.lw x C G S (relay C S y n) t).map fun r => (((r.1.1, if Reasons.refuses y r.1.1 then
      ev G ((Shown.shows (W := marked W₀ lab σ) x C S).tell y s) else .none), r.1.2), r.2) := by
  obtain ⟨b, lv⟩ := s; obtain ⟨vk, pa, ru⟩ := n
  obtain rfl : b = strip t := h.base
  have e : t.description = pa := h.params.symm
  cases y with
  | name p => simp only [Shown.relay, relay, lw_map, Mk.lw_map, lw_told, Mk.lw_moved, PMF.map_comp]; rfl
  | start j =>
    have q : ev G ((Shown.shows (W := marked W₀ lab σ) x C S).tell (.start j) ⟨strip t, lv⟩) = .none := rfl
    simp only [Shown.relay, relay, lw_map, Mk.lw_map, lw_told, Mk.lw_moved, PMF.map_comp, q, ite_self]; rfl
  | request m y =>
    have q : ev G ((Shown.shows (W := marked W₀ lab σ) x C S).tell (.request m y) ⟨strip t, lv⟩) = .none := rfl
    simp only [Shown.relay, relay, lw_map, Mk.lw_map, lw_told, Mk.lw_moved, PMF.map_comp, q, ite_self]; rfl
  | ack j gid =>
    have q : ev G ((Shown.shows (W := marked W₀ lab σ) x C S).tell (.ack j gid) ⟨strip t, lv⟩) = .none := rfl
    simp only [Shown.relay, relay, lw_bind, Mk.lw_bind, lw_told, Mk.lw_moved, PMF.bind_map, PMF.map_bind, comp_def, lw_map, Mk.lw_map,
      PMF.map_comp, q, ite_self]
    by_cases hj : j ∈ W₀.C
    · simp only [Model.answer, hj, not_true, if_false, fixed_pure, PMF.pure_bind]; rfl
    refine congrArg _ (funext fun ⟨o, u⟩ => ?_)
    cases o with
    | none => rfl
    | some mr => rw [Option.elim_some, Option.elim_some, lw_wanted x C G hS hj, Mk.lw_wanted x C G hS hj]
  | recover j r =>
    simp only [Shown.relay, relay]
    cases pa with
    | none =>
      refine Eq.trans ?_ (PMF.pure_map ..).symm
      simp only [Shown.shows, Shown.shownAt, strip, e]; rfl
    | some p =>
      simp only [lw_bind, Mk.lw_bind, lw_map, Mk.lw_map, lw_hashed x C G S (noDraw_markRec C p hS r), Mk.lw_hashed x C G S (noDraw_markRec C p hS r),
        PMF.pure_bind, lw_told, Mk.lw_moved, PMF.map_comp, ev_markRec]
      refine congrArg (PMF.map · _) (funext fun o => congrArg (fun d => (((_, d), _), _)) (if_congr .rfl ?_ rfl))
      refine (ev_map ..).trans (Eq.trans (congrArg (fun o : Option ShownValues => o.getD ShownValues.none) ?_)
        (ev_map G (Shown.shownAt (W := marked W₀ lab σ) x C S (.recover j r) ⟨strip t, lv⟩).run fun o => o.getD ShownValues.none).symm)
      show Live.val (tab C G) (Reasons.shownAt _ t) = sval C G (Shown.shownAt x C S _ _)
      simp only [Reasons.shownAt, Shown.shownAt, Reasons.unboxed, unboxed, strip, e, sval_bind, sval_up, sval_pure, val_bind, val_need, val_pure,
        Option.bind_some, check_eq]
      rfl
  | deliver m r =>
    have seat : (ru[m]?).map (·.1) = (t.runs[m]?).map (·.1) := by
      rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (·[m]?) h.seats
    have idle (u : Live.val (tab C G) (do
        let p ← need t.description; let (j, _) ← need (strip t).runs[m]?; shownByRun x p (t.seed j) j (← need (lv m)) r) = none) :
        lw x C G S (pure (((none : Option (Sent ρ (marked W₀ lab σ) σ)), ShownValues.none), (⟨vk, pa, ru⟩ : Notes ..))) t =
        (Mk.lw x C G S (pure (none, ⟨vk, pa, ru⟩)) t).map fun o => (((o.1.1, if Reasons.refuses (.deliver m r) o.1.1 then
          ev G ((Shown.shows (W := marked W₀ lab σ) x C S).tell (.deliver m r) ⟨strip t, lv⟩) else .none), o.1.2), o.2) := by
      refine Eq.trans ?_ (PMF.pure_map ..).symm
      exact congrArg (fun d => PMF.pure (((none, d), _), t))
        ((ev_map ..).trans (congrArg (fun o : Option ShownValues => o.getD ShownValues.none) ((sval_up ..).trans u))).symm
    simp only [Shown.relay, relay]
    cases pa with
    | none => exact idle (by rw [e]; rfl)
    | some p =>
      rcases e₁ : ru[m]? with _ | ⟨j, st⟩ <;> rcases e₂ : t.runs[m]? with _ | ⟨j', a'⟩ <;> rw [e₁, e₂] at seat <;> cases seat
      · exact idle (by simp only [e, strip, List.getElem?_map, e₂]; rfl)
      have rn := h.runs p e m j st e₁
      rw [e₂] at rn
      by_cases c : st = .off
      · subst c
        simp only [if_true]
        exact idle (by simp only [e, strip, List.getElem?_map, e₂, show lv m = none from rn]; rfl)
      obtain ⟨b, b', hb, rfl, -⟩ := agrees C G S x p (t.seed j) j rn c r
      have hj := h.honest _ (List.mem_of_getElem? e₂)
      have up : ev G ((Shown.shows (W := marked W₀ lab σ) x C S).tell (.deliver m r) ⟨strip t, lv⟩) =
          (Live.val (tab C G) (shownByRun x p (t.seed j) j b r)).getD .none :=
        (ev_map ..).trans (congrArg (fun o : Option ShownValues => o.getD ShownValues.none) ((sval_up ..).trans (by
          simp only [e, strip, List.getElem?_map, e₂, show lv m = some b from hb]; rfl)))
      have low (r') : ev (tab C G) ((secrets _).tell (.deliver m r') t) =
          shownBy (Live.val (tab C G) (Run.spill (T := signer ρ (marked W₀ lab σ)) j b' r')) := by
        refine (ev_map ..).trans ?_
        show (Live.val (tab C G) (Reasons.shownAt _ t)).getD _ = _
        simp only [Reasons.shownAt, e, e₂, val_bind, val_need, val_pure, Option.bind_some, test_bind, Option.isSome_some, if_true,
          val_attempt, Option.getD_some]
      simp only [if_neg c, lw_bind, Mk.lw_bind, lw_hashed x C G S (noDraw_markReply C p j hS st r),
        Mk.lw_hashed x C G S (noDraw_markReply C p j hS st r), PMF.pure_bind, lw_told, Mk.lw_moved, Model.answer, e, e₂, Hop.fixed_bind,
        fixed_pure, PMF.bind_bind, PMF.map_bind, PMF.pure_map, lw_settle x C G hS hj, Mk.lw_settle x C G hS hj, lw_pure, Mk.lw_pure, up, low]
      rw [fixed_of_noDraw _ (Key.sure_round ..), PMF.pure_bind, PMF.pure_bind]
      exact congrArg (fun d => PMF.pure (((_, d), _), _)) (spill_agrees x C G S p (t.seed j) j (hb ▸ rn) r)
theorem keeps (x) {C : Whole.Coding (signer ρ (marked W₀ lab σ))} {G : (z : Hash) → Ans C.L z} {S : Coded C.L VK σ}
    (hS : S.Each Drawless) (y s n t) (h : Rel C G s n t) : Couples C G
    (fixed G (Reasons.answer (W := marked W₀ lab σ) x C S (Shown.shows x C S) y s)) (lw x C G S (Shown.relay C S y n) t) := fun F F' le => by
  rw [fixed_told x G _ (still_shows x hS), relay_told x hS y h, avg_map, avg_map]
  exact Mk.keeps x hS y s n t h _ _ fun _ _ _ _ u => le _ _ _ _ u
end Shown
variable (hS : S.Each Drawless)
include hS
namespace Shown
theorem last_le (k least weak f s n t) (h : Rel C G s n t) : fixed G (final C S k least weak f s) true ≤
    Hop.val (Sim.bare fun c t => fixed G (mid x C S c t)) (fun f t => fixed G ((Model.final k least weak (f, 0) t).via (text C)) true)
      ((Shown.marker C S).last f n) t := by
  obtain ⟨b, lv⟩ := s; obtain ⟨vk, pa, ru⟩ := n
  obtain rfl : b = strip t := h.base
  obtain rfl : pa = t.description := h.params
  simp only [final, Shown.marker, Sim.val_map]
  rw [show (strip t).description = t.description from rfl]
  cases e : t.description with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ nofun) zero_le
  | some p =>
    refine le_of_eq (Eq.trans ?_ (congrArg (avg · _) (lw_hashed x C G S (noDraw_markRec C p hS f.record) t)).symm)
    rw [avg_pure]
    dsimp only
    rw [fixed_text, ev_markRec]
    simp only [Model.final, e, Option.elim_some, Hop.fixed_bind]
    rw [fixed_of_noDraw G (still_check C p hS _), fixed_of_noDraw _ (sure_check ..), PMF.pure_bind, PMF.pure_bind]
    have a := check_eq C G S p f.record
    rw [Live.val, sval] at a
    erw [a]
    cases ev G (check C S p f.record).run with
    | none => rfl
    | some g =>
      simp only [Option.elim_some, Hop.fixed_bind, fixed_pure, within_strip, Nat.zero_le, and_true]
      rw [fixed_pointOf]; rfl
end Shown
end Rime.Shake.Mk
namespace Rime.Shake
namespace Shown
open Rime.Shake.Mk Rime.Live Shared.Games Shared.GamesRime Common in
theorem marks_le : Shake.Plan.Shown.Marks := fun ρ _ W₀ VK σ lab w S c _ ok x k least weak A => by
  change (Game.on _ _ _ _).chance A ≤ (Game.on _ _ (Shake.Mk.Shown.mid x (code w) S) _).chance _
  rw [chance_on, chance_on]
  have : ∀ z, Countable (Ans (code w).L z) := fun | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr _ => inferInstanceAs (Countable (B _))
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Sim.lazy_mono _ fun G => ?_)
  rw [Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl, Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl, fixed_map, avg_map]
  refine avg_le_avg fun y hy => ?_
  refine le_of_le_of_eq ?_ ((Sim.val_aside (fun c t => fixed G (Shake.Mk.Shown.mid x (code w) S c t)) (marker (code w) S).ν
    (fun f t => fixed G ((Model.final k least weak (f, 0) t).via (text (code w))) true) _ _).trans (Sim.val_serve _ (marker (code w) S).host (marker (code w) S).last _ (A y.1)
    ⟨y.1, none, []⟩ y.2.base)).symm
  refine (simulates _ _ _ _ _ _ _ _ _ (A y.1)).1 (fun s (u : Notes .. × Model.State ..) => Mk.Rel (code w) G s u.1 u.2)
    (fun f s u r => Shake.Mk.Shown.last_le x ok.plain k least weak f s u.1 u.2 r) (fun z s u F F' r le => ?_) _ _ ?_
  · refine le_of_le_of_eq ?_ (avg_map ..).symm
    rcases z with z | z
    · have e : lawWith (Sim.bare fun c t => fixed G (Shake.Mk.Shown.mid x (code w) S c t)) ((marker (code w) S).host (.inl z) u.1) u.2 =
        .pure ((G z, u.1), u.2) := PMF.pure_bind (G z, u.2) _
      exact (Couples.pure (r := G z) r F _ fun a s n t h => le a s (n, t) h).trans_eq (congrArg (avg · _) e).symm
    · exact Shake.Mk.Shown.keeps x ok.plain z s u.1 u.2 r F _ fun a s n t h => le a s (n, t) h
  · simp only [opening, Hop.fixed_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨_, -, _, -, hy⟩ := hy
    cases (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, rfl, rfl, rfl, nofun, fun _ => rfl, nofun⟩
end Shown
end Rime.Shake
