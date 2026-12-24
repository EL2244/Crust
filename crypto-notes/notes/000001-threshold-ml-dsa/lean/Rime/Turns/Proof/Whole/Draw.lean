import Rime.Proof.Sessions.DrawTop
import Rime.Proof.Sessions.SplitBirth
import Rime.Turns.Proof.Whole.Final
/-! # The third win: from the game after key generation to stored values -/
open Common.Hop
noncomputable section
namespace Rime.Turns.Whole
open Classical Shared.Games Shared.GamesRime Common Rime.Share Rime.Share.Draw
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type} (C' : PieceSet (Gs ρ W))
def lastL (o : Dealt.Output) (s : Dealt.State (Sg ρ W) × Calls ρ W) : O ρ W Bool := (· && decide (Calls.Apart s.2)) <$> wholeLast o s.1
def logged : Play ρ W := .on Dealt.Ora.law ((fun r => (r.1, r.2, [])) <$> Share.start) (noted C') lastL
theorem splits (B : Share.Player ρ W) : (wholeGame C').chance B ≤ (logged C').chance B + (Share.logged C' true true).chance B := by
  let f : O ρ W (Dealt.Input (Gs ρ W) × Dealt.State (Sg ρ W) × Calls ρ W) := (fun r => (r.1, r.2, [])) <$> Share.start
  let l₀ (o) (s : Dealt.State (Sg ρ W) × Calls ρ W) : O ρ W (Bool × Calls ρ W) := (·, s.2) <$> wholeLast o s.1
  have e0 : (wholeGame C').chance B = (Game.on Dealt.Ora.law f (noted C') fun o s => Prod.fst <$> l₀ o s).chance B := by
    have e (o s) : Prod.fst <$> l₀ o s = wholeLast o s.1 := (Law.bind_assoc ..).trans (Rule.bind_ret _)
    simp only [e]
    rw [chance_on, play_proj Prod.fst (noted_proj C'), chance_eq]
    have : (fun x s => raise ((wholeGame C').host x s)) = Dealt.answer C' := funext fun x => funext fun s => raise_lower _
    have l : (fun o s => raise ((wholeGame C').last o s)) = wholeLast := funext fun x => funext fun s => raise_lower _
    unfold Game.play
    rw [this, l]
    rfl
  have e1 : (logged C').chance B = (Game.on Dealt.Ora.law f (noted C') fun o s =>
      (fun b => b.1 && decide (Calls.Apart b.2)) <$> l₀ o s).chance B :=
    on_last _ _ _ B fun o s T => by rw [map_map']; rfl
  have e2 : (Share.logged C' true true).chance B = (Game.on Dealt.Ora.law f (noted C') fun o s =>
      (fun b => decide ¬ Calls.Apart b.2) <$> l₀ o s).chance B :=
    on_last _ _ _ B fun o s T => by rw [map_map']; exact (lazy_const _ (wholeLast o s.1) (decide ¬ Calls.Apart s.2) T).symm
  rw [e0, e1, e2]
  exact on_split _ _ _ _ B _ _ _ fun b h => by by_cases a : Calls.Apart b.2 <;> simp [h, a]

variable {g : Fix ρ W} {g' : Table ρ W}
theorem forged_via {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (G : Group (Gs ρ W)) (l o) :
    forged hash G l o = (forged call G l o : P Bool).via hash := by
  have point (msg y) : pointOf hash G.pk msg y = (pointOf call G.pk msg y : P _).via hash := by
    unfold pointOf
    cases Strong.sigDecode y <;> simp [verify, recompute, digest]
  rw [forged, forged, point, Hop.via_map]
theorem wholeLast_eq (o) (s : Dealt.State (Sg ρ W)) : wholeLast o s = if s.lost then pure false else s.group.elim (pure false) fun g =>
    (earlyRead o.2.2.2).elim (forged (fun y => call (Dealt.Ora.f y)) g s.log o) (opens g s) := by unfold wholeLast forged; rfl
theorem sure_via {i k} {T : Own ρ} {p : Masked.Z ρ W α} (h : Sure g i k T p) :
    lawWith (hostO g) (p.via (Dealt.serves (T := Sg ρ W) i k)) T = .pure (eval (tab g i k T) p, T) := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact h.elim
  | ask x f ih =>
    have : lawWith (hostO g) (Dealt.serves (T := Sg ρ W) i k x) T = .pure (tab g i k T x, T) := by
      cases x with
      | h x => exact PMF.pure_bind ..
      | f y => exact PMF.pure_bind ..
      | pair j u =>
        simp only [Dealt.serves, tab, pairAt, Honest, true_and]
        split_ifs
        · exact PMF.pure_bind ..
        · rfl
      | own u =>
        obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h.1 u rfl)
        simp only [Dealt.serves, call, lawWith, hostO, e, tab, PMF.pure_bind, Option.getD_some]
    refine (lawWith_bind ..).trans ?_
    rw [this, PMF.pure_bind]; exact ih _ h.2
def finL (g : Fix ρ W) (o : Dealt.Output) (u : Left ρ W) : ℝ≥0∞ := avg (lawWith (hostO g) (lastL o u.1) u.2) fun r => indB r.1
def finR (g : Fix ρ W) (g' : Table ρ W) (o : Dealt.Output) (t : Share.State ρ W) : ℝ≥0∞ := avg (fixed (mix g g') (final early false o t)) indB
theorem finL_dead (o) (u : Left ρ W) (d : Dead u) : finL g o u = 0 := by
  rw [finL, lastL, lawWith_map, Draw.avg_map]
  exact avg_zero _ fun r _ => by simp [indB, show ¬ Calls.Apart u.1.2 from d]
theorem fin_le (o) (u : Left ρ W) (t : Share.State ρ W) (h : Draw.Rel g u t) : finL g o u ≤ finR g g' o t := by
  have el : t.base.lost = u.1.1.lost := by rw [h.1]
  have eg : t.base.group = u.1.1.group := by rw [h.1]
  have en : t.base.log = u.1.1.log := by rw [h.1]
  have no (c : ℝ≥0∞) : (avg (lawWith (hostO g) (pure false : O ρ W Bool) u.2) fun r => indB (r.1 && decide (Calls.Apart u.1.2))) ≤ c :=
    (avg_pure ..).trans_le (by simp [indB])
  rw [finL, lastL, lawWith_map, Draw.avg_map, finR, final, closing, wholeLast_eq, el, eg, en]
  split_ifs
  · exact no _
  rcases hG : u.1.1.group with _ | G
  · exact no _
  simp only [Option.elim_some]
  rcases earlyRead (ρ := ρ) o.2.2.2 with _ | p
  · simp only [Option.elim_none]
    rw [forged_via,
      law_fips (g' := g') (noDraw_forged noDraw_call ..), fixed_map,
      fixed_onF _ (fun _ => rfl) (noDraw_forged noDraw_call ..), PMF.pure_map, avg_pure, avg_pure]
    cases eval (mix g g').f (forged call G u.1.1.log o) <;> simp [indB]
    split_ifs <;> simp
  simp only [Option.elim_some, opens]
  split
  swap; · exact no _
  next E k hd salt hs hl =>
    obtain ⟨used, spent, fit⟩ := h.2 G fun G' m => by rw [hG] at m; exact (Option.some.inj m).symm
    obtain ⟨-, -, a, e, holds⟩ := fit.live p.1 hd salt none hl
    obtain ⟨s₁, s₂⟩ := values_sure (k := k) (ks := u.1.1.ks p.1.1) (E := E) holds
    rw [show waits (t.links p.1) = some a.cm by simp only [waits, e]]
    refine le_of_eq_of_le (congrArg (avg · _) ((lawWith_bind ..).trans
      (c := .pure (decide ((g (.s (.commit G.gid p.1.1 p.2))).1 = a.cm), u.2)) ?_)) ?_
    · rw [sure_via s₁, s₂, PMF.pure_bind]; exact PMF.pure_bind ..
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      show _ ≤ indB (decide ((g (.s (.commit G.gid p.1.1 p.2))).1 = a.cm) && true)
      cases decide ((g (.s (.commit G.gid p.1.1 p.2))).1 = a.cm) <;> simp [indB]
      split_ifs <;> simp

theorem run_le (B : Share.Player ρ W) :
    avg (lawWith (hostO g) (play ((fun r => (r.1, r.2, [])) <$> Share.start) (noted C') lastL B) fun _ => none) (fun r => indB r.1) ≤
    avg (fixed (mix g g') (play begin (Share.answer C' early) (final early false) B)) indB := by
  have one (i) (s : Dealt.State (Sg ρ W)) (n : s.group = none) (l : s.links = fun _ => ⟨none, none⟩) :
      avg (lawWith (hostO g) ((B i).serve (noted C') (s, []) >>= fun r => lastL r.1 r.2) fun _ => none) (fun r => indB r.1) ≤
      avg (fixed (mix g g') ((B i).serve (Share.answer C' early) ⟨s, fun _ => ⟨none, none⟩, .empty⟩ >>= fun r =>
        final early false r.1 r.2)) indB := by
    rw [fixed_bind, Draw.avg_bind', fixed_serve]
    refine ((congrArg (avg · _) (lawWith_bind ..)).trans (Draw.avg_bind' ..)).trans_le ?_
    rw [lawWith_serve, Draw.avg_map]
    refine val_le_dead (h := Draw.hostL g C') (h' := hostR g g' C') (fin := finL g) (fin' := finR g g') (Draw.Rel g) Dead
      finL_dead keep fin_le Draw.host_le (B i) ((s, []), fun _ => none) _ ⟨rfl, fun G _ => ⟨fun _ _ _ => False, fun _ => False, ?_⟩⟩
    rw [l]
    constructor <;> simp
  simp only [play, begin, Share.start, LawfulMonad.bind_assoc, _root_.map_bind, map_pure, pure_bind]
  refine (Draw.avg_bind' ..).trans_le (le_of_le_of_eq (avg_le_avg _ fun rho _ => ?_) (Draw.avg_bind' ..).symm)
  refine (Draw.avg_bind' ..).trans_le (le_of_le_of_eq (avg_le_avg _ fun A _ => ?_) (Draw.avg_bind' ..).symm)
  refine (Draw.avg_bind' ..).trans_le (le_of_le_of_eq (avg_le_avg _ fun ks _ => ?_) (Draw.avg_bind' ..).symm)
  exact one _ _ rfl rfl
theorem draws (T : Tools) (B : Share.Player ρ W) : (logged C').chance B ≤ (stored C' false early false).chance B := by
  let ν := laws (Dealt.Ora.law (T := Sg ρ W)) (Share.Low.law (ρ := ρ) (W := W) false)
  rw [logged, stored, (T.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, (T.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← T.tables.1 _ _ _ _ _ _ (laws ν fun c : Fin ρ.n × Use => c.2.law) toLeft ofLeft _
      (fun a b h => by cases a <;> cases b <;> simp_all [toLeft]) (fun z => by cases z <;> exact PMF.map_id _),
    ← T.tables.1 _ _ _ _ _ _ ν toRight ofRight _ (fun a b h => by cases a <;> cases b <;> simp_all [toRight])
      (fun z => by cases z; exacts [PMF.map_id _, PMF.map_id _, PMF.map_id _, PMF.map_id _, rfl]), ← avg_ind, ← avg_ind]
  refine le_of_eq_of_le (congrArg (fun p : PMF Bool => ∑' b, p b * indB b) ?_)
    (averaged _ _ _ _ ν (aside (fun c : Fin ρ.n × Use => c.2.law) ((play ((fun r => (r.1, r.2, [])) <$> Share.start) (noted C')
      lastL B).via fun z => ofLeft z <$> call (toLeft z))) _ indB indB fun t => ?_)
  · refine Eq.trans ?_ (moved _ _ _ _ _ ν _ _ _ _).symm
    congr 1
    · funext z; cases z <;> rfl
    · funext z; cases z <;> rfl
  · rw [aside, fixed_map, fixed_left, fixed_right]
    exact (Draw.avg_map ..).trans_le (run_le C' B)
end Rime.Turns.Whole
