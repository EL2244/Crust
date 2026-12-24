import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.Game.End
import Rime.Proof.Game.KeyMove
import Rime.Proof.Game.SessAll
import Rime.Proof.Game.SimTop
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Reasons.Proof.Base
import Rime.Reasons.Statement.Claims
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control
open Common.Hop (avg_map avg_le_avg)
open Shared.Games.Roster.Core.Sim (lawWith_map)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (g : Model.Table ρ W)

def told (y : Move ρ W) (s : Model.State ρ W) (r : y.Reply) : ShownValues :=
  if refuses y r then ev g ((secrets W).tell y s) else (secrets W).quiet
theorem told_val (y : Move ρ W) (s r) : told g y s r = if refuses y r then (Live.val g (shownAt y s)).getD .none else .none := by
  unfold told; split
  · exact ev_map ..
  · rfl
variable {g}
theorem shown_step (hs : Model.Sound W) {s L b} (h : Model.Rel g s L b) (m r) :
    ∀ q ∈ (fixed g (Rime.answer (T := signer ρ W) (.step m r) b)).support, shownBy q.1 = told g (.deliver m r) s (q.1.bind seen) := by
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  intro q hq
  simp only [Rime.answer] at hq
  rw [told_val]
  simp only [shownAt, val_bind, val_need, val_test]
  cases pa' with
  | none => cases (PMF.mem_support_pure_iff _ _).1 hq; simp [shownBy]
  | some p =>
    rcases e : ru'[m]? with _ | ⟨j, _ | a⟩ <;> rw [e] at hq
    · cases (PMF.mem_support_pure_iff _ _).1 hq; simp [shownBy]
    · cases (PMF.mem_support_pure_iff _ _).1 hq; simp [shownBy]
    have mem := List.mem_of_getElem? e
    have hj := h.seats _ mem
    have hk : p.keys j = hostKey g (sd' j) := Option.some.inj ((h.named p rfl j hj).symm.trans (h.hosts j hj))
    have v := Key.step_val g p (sd' j) j hs hk a r (h.signed _ mem a rfl)
    dsimp only at hq
    rw [fixed_of_noDraw g (Live.noDraw_bind (sure_step (T := signer ρ W) p (sd' j) j a r) fun o =>
      Live.noDraw_map _ (noDraw_elim (sure_spill (T := signer ρ W) j a r) _ o)), PMF.mem_support_pure_iff, ev_bind, ev_map] at hq
    subst hq
    unfold Live.val at v
    generalize ev g (Run.step (T := signer ρ W) p (sd' j) j a r).run = o at v ⊢
    cases o with
    | none =>
      obtain ⟨ks, x, ps, u⟩ := val_spill (T := signer ρ W) g j a r
      have u' : ev g (Run.spill (T := signer ρ W) j a r).run = some (.failed ks x ps) := u
      simp only [Option.elim_none, u', Option.isSome_some, if_true, Option.bind_some, val_attempt, u, val_pure]
      rfl
    | some y =>
      obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.1 v
      have c : seen y.1 = some z.1 := (congrArg Prod.fst hz).symm
      simp only [Option.elim_some, ev_pure, Option.bind_some, c, refuses, Option.isNone_some, Bool.false_eq_true, if_false]
      rcases y with ⟨_ | _ | _ | _ | _ | _, _⟩ <;> first | rfl | cases c
theorem shown_recover {s L b} (h : Model.Rel g s L b) (j r) :
    ∀ q ∈ (fixed g (Rime.answer (T := signer ρ W) (.recover j r) b)).support, (⟨[], 0, [], q.1.2⟩ : ShownValues) = told g (.recover j r) s q.1.1 := by
  obtain ⟨lk, l, rfl⟩ := h.shape
  obtain ⟨seed, vk, pa, runs, procs, kept, log⟩ := s
  intro q hq
  simp only [Rime.answer] at hq
  rw [told_val]
  simp only [shownAt, val_bind, val_need, val_test]
  cases pa with
  | none => cases (PMF.mem_support_pure_iff _ _).1 hq; rfl
  | some p =>
    dsimp only at hq
    by_cases c : j ∉ W.C
    · rw [if_pos (show Honest (G := setting ρ W) j from c), fixed_of_noDraw g (Live.noDraw_bind (sure_recover (T := signer ρ W) p (seed j) j r) fun o =>
        Live.noDraw_map _ (by cases o; exacts [sure_unboxed (T := signer ρ W) p (seed j) j r, trivial])), PMF.mem_support_pure_iff, ev_bind,
        ev_map] at hq
      subst hq
      generalize ev g (recover (T := signer ρ W) p (seed j) j r).run = o
      cases o with
      | none =>
        simp only [Option.elim_none, refuses, Option.isSome_none, Bool.not_false, if_true, Option.bind_some, if_pos c, val_pure]
        unfold Live.val
        cases ev g (unboxed (T := signer ρ W) p (seed j) j r).run <;> rfl
      | some y => rfl
    · rw [if_neg (show ¬ Honest (G := setting ρ W) j from c)] at hq
      cases (PMF.mem_support_pure_iff _ _).1 hq
      simp only [Option.bind_some, if_neg c]; rfl
theorem relay_told (hs : Model.Sound W) (γ : (o : O) → Rep o) {s L b} (h : Model.Rel g s L b) (y : Move ρ W)
    (F : (Told ShownValues y × Links) × Low ρ W → ℝ≥0∞) : avg (lawWith (Model.low g γ) (relay y L) b) F =
      avg (lawWith (Model.low g γ) (Model.relay y L) b) fun q => F (((q.1.1, told g y s q.1.1), q.1.2), q.2) := by
  have same {β : Type} {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, F b = F' b) : avg p F = avg p F' :=
    le_antisymm (avg_le_avg fun b hb => (h b hb).le) (avg_le_avg fun b hb => (h b hb).ge)
  have quiet (y : Move ρ W) (e : Live.val g (shownAt y s) = none) (F : (Told ShownValues y × Links) × Low ρ W → ℝ≥0∞) :
      avg (lawWith (Model.low g γ) (quietly y L) b) F =
      avg (lawWith (Model.low g γ) (Model.relay y L) b) fun q => F (((q.1.1, told g y s q.1.1), q.1.2), q.2) := by
    rw [quietly, Roster.Core.Sim.lawWith_map, avg_map]
    refine congrArg _ (funext fun q => ?_)
    rw [told_val, e, Option.getD_none, ite_self]; rfl
  cases y
  case deliver m r =>
    refine (Key.avg_send γ (.step m r) _ b F).trans ((same fun q hq => ?_).trans (Key.avg_send γ (.step m r)
      (fun r : Option (Message (setting ρ W)) => (r.bind seen, L)) b _).symm)
    exact congrArg (fun d => F (((q.1.bind seen, d), L), q.2)) (shown_step hs h m r q hq)
  case recover j r =>
    refine (Key.avg_send γ (.recover j r) _ b F).trans ((same fun q hq => ?_).trans (Key.avg_send γ (.recover j r)
      (fun r : Bool × Bytes => (r.1, L)) b _).symm)
    exact congrArg (fun d => F (((q.1.1, d), L), q.2)) (shown_recover h j r q hq)
  all_goals exact quiet _ rfl F

variable (g) (a : (o : O) → Rep o)
def upper {D : Type} (τ : Tell ρ W D) (x : Tests) : (y : O ⊕ Move ρ W) → Model.State ρ W → PMF (Upper ρ W D Rep y × Model.State ρ W)
  | .inl o, s => .pure (a o, s)
  | .inr y, s => fixed g (answer τ x y s)
theorem host_step (hs : Model.Sound W) {k : Counts} (all : ∀ y, Moves g k y) (x : O ⊕ Move ρ W) (s : Model.State ρ W) (u : Links × Low ρ W)
    (F : Upper ρ W ShownValues Rep x × Model.State ρ W → ℝ≥0∞) (F' : Upper ρ W ShownValues Rep x × Links × Low ρ W → ℝ≥0∞) (h : Model.Rel g s u.1 u.2)
    (hF : ∀ r s (u : Links × Low ρ W), Model.Rel g s u.1 u.2 → F (r, s) ≤ F' (r, u)) (dF : ∀ r s, Over k s → F (r, s) = 0) :
    avg (upper g a (secrets W) strict x s) F ≤ avg (Sim.nested (Model.low g a) (down ρ W Rep).host x u) F' := by
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  rcases x with o | y
  · refine (avg_pure _ _).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (Model.low g a) ((down ρ W Rep).host (.inl o) u.1) u.2 = .pure ((a o, u.1), u.2) := PMF.pure_bind ..
    exact ((congrArg (avg · (F' ∘ fun r => (r.1.1, r.1.2, r.2))) e).trans (avg_pure _ _)).symm
  · refine le_of_le_of_eq ?_ (relay_told hs a h y _).symm
    rw [upper, fixed_told g _ still_secrets, avg_map]
    exact all y O Rep a s u.1 u.2 _ _ h (fun r s' L b e => hF (r, told g y s r) s' (L, b) e) fun r s' e => dF _ s' e
theorem val_down (fin : Forgery (setting ρ W) → Low ρ W → ℝ≥0∞) (A : Model.Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W ShownValues Rep) (Output ρ W))
    (vk) (t : Low ρ W) : Hop.val (Sim.lower g a) fin ((down ρ W Rep).run A vk) t =
      Hop.val (Sim.nested (Sim.bare (Sim.lower g a)) (down ρ W Rep).host) (fun f u => fin (Sim.forgery f) u.2) (A vk) (Sim.start, t) := by
  refine (Sim.val_aside _ _ fin _ t).trans ((Sim.val_serve _ (down ρ W Rep).host (down ρ W Rep).last fin (A vk) Sim.start t).trans ?_)
  exact congrArg (Hop.val _ · _ _) (funext₂ fun f u => val_ret ..)
theorem Shown.same : Shown.Same := fun ρ hρ W Φ k weak A st so un => by
  have := st.1
  have every := Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack Plan.offer Plan.commit Plan.reveal Plan.sign
  rw [chance, game, Model.below, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Sim.lazy_mono _ fun G => ?_)
  choose g hg using fun z => Sim.Drawless.pure G (st.2.2 z)
  choose a ha using fun o => Sim.Drawless.pure G (st.2.1 o)
  have e {σ : Type} (o) (s : σ) : fixed G ((·, s) <$> Φ.shown o) = .pure (a o, s) :=
    (fixed_map ..).trans (by rw [ha]; exact PMF.pure_map ..)
  refine (Sim.fixed_play (H := upper g a (secrets W) strict) (L := fun f s => fixed g (final k False weak f s) true) (Sim.fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => Sim.fixed_via hg _) fun _ _ => congrArg (· true) (Sim.fixed_via hg _)).trans_le ?_
  refine le_of_le_of_eq ?_ (Sim.fixed_play (H := Sim.lower g a)
    (L := fun f t => fixed g (raise ((Rime.game (signer ρ W) (claim weak)).last f t)) true) (Sim.fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => Sim.fixed_via hg _) fun _ _ => congrArg (· true) (Sim.fixed_via hg _)).symm
  simp only [Sim.val_map, val_down]
  refine Plan.opening' ρ hρ W g k so un _ _ _ fun vk s b h => ?_
  rw [Sim.bare_lower]
  refine Roster.Core.Sim.live _ _ _ _ (fun s (u : Links × Low ρ W) => Model.Rel g s u.1 u.2) (Over k)
    (fun f s d => Plan.loses ρ hρ W g k so un weak (f, 0) s d) ?_ (fun f s u r => Plan.final' ρ hρ W g k so un weak f 0 s u.1 u.2 r)
    (host_step g a so (every ρ hρ W g k so un)) (A vk) s (Links.first, b) h
  rintro (o | y) s d r hr
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  · rw [upper, fixed_told g _ still_secrets, PMF.mem_support_map_iff] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact Plan.stays ρ hρ W g k so un _ y s d q hq
end Rime.Reasons
