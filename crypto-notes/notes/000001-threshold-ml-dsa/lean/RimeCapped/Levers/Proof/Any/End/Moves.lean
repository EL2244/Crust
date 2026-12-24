import RimeCapped.Levers.Proof.Any.End.Terms
/-! # Any T of N: each step is a move -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some hro_none mem_hro Loaded ball)
open Levers.End (Tidy fill fill_off len_input ball_update)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {u : Joint S} {T : Table}

theorem look_grows {s : Sim.State G} {y : Bytes} {r} (hr : r ∈ (look s y T).support) : Grows T y r.2 := by
  unfold look at hr
  cases e : s.written y <;> rw [e] at hr
  · cases e' : T y with
    | none => exact .inr ⟨e', _, mem_hro hr⟩
    | some v => rw [Option.elim_none, hro_some e'] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl rfl
theorem sow_facts {z : Aiming G} {cs i n} : ∀ w ∈ (sow z cs i n).2.2.1, z.t.val.arm.isSome ∧ ∃ j, z.y j = w.1 := fun w hw => by
  obtain ⟨p, hp, rfl⟩ := Option.mem_map.1 hw
  refine ⟨?_, p.1, rfl⟩
  revert hp
  cases z.t.val.arm
  · simp [Levers.Sim.plant]
  · exact fun _ => rfl
theorem att_update {b : Party G → Books G.ρ} {i : Party G} {v : Books G.ρ} (h : v.att = (b i).att) (j : Party G) :
    (update b i v j).att = (b j).att := by
  by_cases e : j = i
  · subst e; rw [update_self, h]
  · rw [update_of_ne e]

theorem move_of_mem (hp : Tidy G.ρ) (h : Sound (u, T)) {c : Core.Call G} {r} (hr : r ∈ (step a shown img c (u, T)).support) : Move shown c u T r.2 := by
  have still {c : Core.Call G} : Move shown c u T (u, T) := .idle u.b.books u.b.src fun _ => rfl
  have idle : ∀ {c : Core.Call G} {z : c.Reply} {r}, r ∈ (PMF.pure (z, u, T)).support → Move shown c u T r.2 := fun h => by
    rw [(PMF.mem_support_pure_iff _ _).1 h]; exact still
  cases c with
  | hash y =>
    rw [step_hash] at hr
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .hash y _ (look_grows hx)
  | deal rest =>
    rw [step_deal] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
    split_ifs; exacts [still, .deal _]
  | books i => rw [step_books] at hr; exact idle hr
  | slot i =>
    rw [step_slot] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
    split_ifs; exacts [.idle _ _ (att_update rfl), still]
  | close i ℓ =>
    rw [step_close] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
    split_ifs; exacts [.idle _ _ (att_update rfl), still]
  | draw i ℓ join =>
    rw [step_draw a shown img u T h.loaded] at hr
    cases e : u.s.key <;> rw [e] at hr
    · exact idle hr
    rw [Option.elim_some] at hr
    split_ifs at hr with f
    · exact idle hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨keys, -, o, -, hr⟩ := hr
    unfold place at hr
    split_ifs at hr
    · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .draw i ℓ join keys k o _ rfl f
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .lose
  | refine n how =>
    rw [step_refine] at hr
    rcases ev : (u.s.log.attempts n).filter (·.stage = .drawn) with _ | v <;> rw [ev] at hr
    · exact idle hr
    obtain ⟨ev, es⟩ := Option.filter_eq_some_iff.1 ev
    have old : ¬ Sent v.stage := by rw [of_decide_eq_true es]; unfold Sent; decide
    have new (k) : ¬ Sent (refined v k).stage := by unfold refined Sent; dsimp only; split_ifs <;> decide
    have early (k) (_ : Early (refined v k).stage) : Early v.stage := by rw [of_decide_eq_true es]; unfold Early; decide
    rw [Option.elim_some] at hr
    rcases ec : u.s.log.choose v how with _ | _ | x <;> rw [ec] at hr
    · exact idle hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .put n v _ _ ev rfl old (new _) (early _) (.inl rfl)
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine .put n v _ _ ev rfl old (new _) (early _) ?_
    rw [box_refine _ _ h.plan] at hy
    rcases ee : (u.b.entries n).filter (·.refined = none) with _ | e <;> rw [ee] at hy
    · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .inl rfl
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact .inr ⟨e, _, (Option.filter_eq_some_iff.1 ee).1, rfl⟩
  | reveal n aim =>
    rcases ez : aimedAt u.s n aim with _ | z
    · rw [step_calm a shown img u T ez] at hr
      obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      unfold calm
      generalize ev : (u.s.log.attempts n).filter _ = w
      rcases w with _ | v
      · exact still
      obtain ⟨ev, es⟩ := Option.filter_eq_some_iff.1 ev
      have old : ¬ Sent v.stage := by have := of_decide_eq_true es; revert this; unfold Sent; cases v.stage <;> decide
      have new : ¬ Sent (if v.kept.isSome then .shown else .done) ∧ ¬ Early (if v.kept.isSome then .shown else .done) := by
        unfold Sent Early; split_ifs <;> decide
      simp only [Option.elim_some]
      generalize (if v.kept.isSome then Core.Stage.shown else .done) = g at new
      split_ifs with c
      · exact .fail n v _ ev rfl old new.1 new.2
      · exact .put n v { v with stage := g } _ ev rfl old new.1 (fun e => (new.2 e).elim) (.inl rfl)
    · rw [step_aim a shown img hp h.loaded h.table ez] at hr
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨ν, -, os, -, i, -, coins, -, rfl⟩ := hr
      exact .aim n aim z _ coins _ os rfl ez sow_facts
  | flag n =>
    rw [step_flag] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
    rcases ex : u.s.log.member n .shown with _ | x
    exacts [still, .flag n x rfl ex]
  | respond n =>
    rw [step_respond] at hr
    rcases ex : u.s.log.member n .flagged with _ | x <;> rw [ex] at hr
    · exact idle hr
    rw [Option.elim_some] at hr
    rcases ee : ready u.b n x.2.1.val.c with _ | e <;> rw [ee] at hr
    · exact idle hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .respond n x e z rfl ex ee (mem_summed _ _ hz)
end RimeCapped.Levers.Any.End
