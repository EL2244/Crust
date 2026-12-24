import Ml87.Glaze.Moulin.Proof.Engine.BaseSame
import Ml87.Glaze.Moulin.Proof.Engine.RunHubWait
import Ml87.Glaze.Moulin.Proof.Engine.RunShape
-- A copy of `Moulin.Proof.Engine.RunAlone`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {i : ℕ}
  {s : Crs G} {μ : Mode F} {φ : Payoff U α}
theorem flows_dead {β : Type} (exact : Bool) (p : PartyProg G β) (l) (g : β × Option (Log G) × Option (Paused U α) → ℝ≥0∞)
    (hg : ∀ b l, g (b, l, none) = 0) : mean (flows exact (hubAt H U ρ i).logged p (l, none)) g = 0 := by
  induction p generalizing l with
  | ret b => exact (mean_pure _ _).trans (hg _ _)
  | coin n k ih => rw [flows, mean_bind]; simp only [ih, mean_const]
  | ask x k ih =>
    cases x with
    | draw l' => rw [flows, mean_bind]; simp only [ih, mean_const]
    | send m => rw [flows, mean_bind, Network.logged, hubAt, mean_map, mean_pure]; exact ih _ _
theorem leads_old {a : Run G} (h : a.Leads) : a.party ∈ a.dg.1.old :=
  (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? h))).1
section
variable (hμ : μ.Hides) (hcode : ∀ c ≠ i, ∀ D j x m k, Next (μ.code c D j x).run (.inr (m, k)) → m.echo = none)
  (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
  (hφ : ∀ f (w : World G) u x k, φ f (w.swap i x k) u = φ f w u)
  (pay : Scene G → Party G → (Option (Kept G) × Option (Log G)) × Option (Paused U α) → ℝ≥0∞)
  (h0 : ∀ D j l y, pay D j ((none, l), y) = 0) (h1 : ∀ D j o, pay D j (o, none) = 0)
  (h2 : ∀ D j kept (y : Paused U α), y.Fit ρ i s μ D j → pay D j ((some kept, y.a.log), some y) = ending H U ρ i φ kept y)
include hμ hcode hφ0 hφ h0 h1 h2
theorem resume_eq {D j} (x : FirstDraws G) (p : PartyProg G (Option (Kept G))) (k : Cont G) (y : Paused U α) (hy : y.Fit ρ i s μ D j) :
    resume H ρ i s μ φ y x k p = mean (flows (μ.exact i) (hubAt H U ρ i).logged p (y.a.log, some y)) fun r =>
      pay D j ((r.1, r.2.1), r.2.2) := by
  induction p generalizing k y with
  | coin n f ih =>
    rw [resume, advance, lawU_coin, mean_bind, flows, mean_bind]; exact congrArg _ (funext fun c => ih c k y hy)
  | ret o =>
    obtain ⟨b, hb, -⟩ := hy.there
    have hi : i < y.w.runs.length := (List.getElem?_eq_some_iff.1 hb).1
    have dead (A) : earns H U ρ s μ φ A { y.w with runs := y.w.runs.set i { y.a with wait := none } } y.u = 0 ∧
        earns H U ρ s μ φ A (World.swap { y.w with runs := y.w.runs.set i { y.a with wait := none } } i x k) y.u = 0 :=
      have h : (y.w.runs.set i { y.a with wait := none })[i]? = some { y.a with wait := none } := by simp [hi]
      ⟨earns_dead hφ0 (hy.sane (.inl none)) h rfl hy.kept _ _,
        earns_dead hφ0 (hy.sane (.inl none)).swap (swap_get h) rfl hy.kept _ _⟩
    rw [resume, advance, lawU_pure, mean_pure, flows, mean_pure, after_swap_end hμ]
    cases o with
    | none => exact (dead _).2.trans (h0 _ _ _ _).symm
    | some kept =>
      rw [h2 D j kept y hy, ending, hy.str, hy.mode]
      by_cases hs : μ.stops y.a kept
      · simp only [World.after, hs, if_true]; exact (dead _).2.trans (dead _).1.symm
      · simp only [World.after, hs, if_false]
        exact earns_swap (a := { y.a with wait := none, kept := kept }) hμ hφ (by simp [hi]) hy.leads rfl rfl _ _
  | ask q f ih =>
    cases q with
    | draw l =>
      rw [resume, advance, lawU_bind, lawU_draw, mean_bind, mean_map, flows, mean_bind]
      exact congrArg _ (funext fun c => ih c k y hy)
    | send m =>
      obtain ⟨b, hb, -⟩ := hy.there
      have hi : i < y.w.runs.length := (List.getElem?_eq_some_iff.1 hb).1
      let b : Run G := { y.a with wait := some (m.echo, noCont), first := if y.a.dg.2 = [] then m.body.ring else y.a.first }
      have hw : Pending ρ i (y.w.after μ i y.a (.inr (m, noCont))).2 b m.echo :=
        ⟨hy.sane _, by simp [World.after, hi, b], hy.leads, _, rfl⟩
      rw [resume, advance, lawU_pure, mean_pure, after_swap_fly m noCont f, flows, mean_bind, Network.logged, hubAt,
        mean_map, hy.str, hy.mode]
      refine (awaits_value hμ hφ0 hφ x f _ hw).trans (mean_congr _ ?_)
      rintro ⟨got, _ | y'⟩ hr
      · exact (flows_dead _ _ _ _ fun _ _ => h1 _ _ _).symm
      obtain ⟨hn, hc⟩ := awaits_next hcode _ hw hr
      obtain ⟨r, hbody, ha⟩ := hn.run
      have hcoin : (if m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three then m.coin.getD got.coin
          else got.coin) = got.coin := by
        split
        next he =>
          obtain ⟨n, hn, hg, hj⟩ : ∃ n, m.echo = some n ∧ n ≠ .final ∧ y.a.party ∈ n.senders y.a.dg.1 := by
            have := leads_old hy.leads
            rcases he with h | h | h <;> exact ⟨_, h, nofun, by simp [Echo.senders, this]⟩
          have hl : (honest y.a.dg.1.old).head? = some y.a.party := hy.leads
          rw [hc n hn hg]
          simp only [World.coin, World.tag, World.after, b, hl, hn, Option.filter, hj, decide_true, if_true]
          cases m.coin <;> simp [World.tag]
        next => rfl
      have hlog : (y.a.log <|> some (got.body.ring, m.body.ring, got.rest)) = y'.a.log := by
        by_cases hd : y.a.dg.2 = []
        · simp [Run.log, Run.sums, ha, b, hd, hbody]
        · have := hn.rest hd
          obtain ⟨r', l, hl⟩ := List.exists_cons_of_ne_nil hd
          simp [Run.log, Run.sums, ha, b, hl, this, List.getLast?_cons_cons]
      simp only [Option.elim_some, hcoin, hlog]
      exact ih got f y' ⟨hn.str, hn.mode, by rw [ha]; exact hy.seat, by rw [ha]; exact hy.scene, by rw [ha]; exact hy.leads,
        ⟨_, hn.there, hy.leads⟩, by rw [ha]; exact hy.kept, by simp [ha], hn.sane⟩
theorem before_eq (own : Code G) (A : Att F α) {w : World G} (u : U.σ) (hs : w.Sane ρ) (hw : ∀ a ∈ w.runs[i]?, ¬ a.Leads) :
    earns H U ρ s (μ.at i own) φ A w u = mean (before H U ρ i s μ A w u) (·.elim 0 fun y =>
      mean (flows (μ.exact i) (hubAt H U ρ i) (logged do own y.1 y.2.1 (← drawn y.2.1)) y.2.2) (pay y.1 y.2.1)) := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, before, mean_pure]; exact hφ0 f w u hs fun a ha h => (hw a ha h).elim
  | coin n f ih => rw [earns_coin, before, mean_bind]; exact congrArg _ (funext fun c => ih c u hs hw)
  | ask x K ih =>
    rw [earns_ask, before]
    by_cases hx : ∃ j t, x = .start j t ∧ w.runs.length = i ∧ w.Starts ρ j t ∧ (honest t.old).head? = some j
    · obtain ⟨j, t, rfl, rfl, h3, h4⟩ := hx
      rw [begins, if_pos ⟨rfl, h3, h4⟩, Option.elim_some, mean_pure, Option.elim_some, flows_logged, mean_map, lawMove,
        answer_start ρ s _ h3, lawU_bind, (Quiet.drawn j).lawU, mean_bind, mean_map, decide_eq_true h4, Bool.true_and]
      dsimp only
      rw [liftM_eq, run_lift_bind, flows_quiet_bind _ (Quiet.drawn j), mean_bind]
      refine congrArg _ (funext fun x => ?_)
      let y : Paused U α := ⟨s, μ, K, w.push (.fresh j t noSec), .fresh j t noSec, u⟩
      refine Eq.trans ?_ (resume_eq hμ hcode hφ0 hφ pay h0 h1 h2 x _ noCont y
        ⟨rfl, rfl, rfl, rfl, h4, ⟨.fresh j t noSec, by simp [y, World.push], h4⟩, rfl, fun _ => rfl, hs.started h3 _⟩)
      simp only [resume, y]
      rw [settle_eq, lawU_map, mean_map, push_swap j t noSec rfl, decide_eq_true (p := (Run.fresh j t x).Leads) h4, Bool.true_and,
        Mode.steps, if_pos h4]
      simp only [Mode.at, if_true]
      refine congrArg _ (funext fun r => earns_at own ?_ _ _)
      obtain ⟨b, τs, h, -⟩ := after_parts (μ := μ) (w.push (.fresh j t x)) w.runs.length (.fresh j t x) r.1
      exact (h ▸ by simp [World.push] :
        w.runs.length < ((w.push (.fresh j t x)).after μ w.runs.length (.fresh j t x) r.1).2.runs.length)
    · have hb : begins U ρ i s μ x K w u = none := by
        cases x with
        | start j t => exact if_neg fun h => hx ⟨j, t, rfl, h⟩
        | _ => rfl
      rw [hb, Option.elim_none, mean_bind, lawMove, answer_at own x fun j t h3 h4 h5 h6 => hx ⟨j, t, h3, h4, h5, h6⟩]
      refine mean_congr _ fun r hr => ?_
      have hm := moves_of_law hr
      refine ih _ _ (hs.moves hm) fun a ha hl => ?_
      rcases lt_or_ge i w.runs.length with hi | hi
      · obtain ⟨b, hb, h⟩ := hm.grows.runs i _ (List.getElem?_eq_getElem hi)
        cases hb.symm.trans ha
        exact hw _ (List.getElem?_eq_getElem hi) (by rw [Run.Leads, ← h.task, ← h.seat]; exact hl)
      · obtain ⟨h3, h4, h5⟩ := hm.new hi ha
        exact hx ⟨_, _, h4, h3.symm, h5, hl⟩
theorem isolate (own : Code G) (A : Att F α) (u : U.σ) : earns H U ρ s (μ.at i own) φ A .empty u =
    mean (before H U ρ i s μ A .empty u) (·.elim 0 fun y =>
      mean (flows (μ.exact i) (hubAt H U ρ i) (logged do own y.1 y.2.1 (← drawn y.2.1)) y.2.2) (pay y.1 y.2.1)) :=
  before_eq hμ hcode hφ0 hφ pay h0 h1 h2 own A u sane_empty (by simp [World.empty])
end
end Moulin.Engine
