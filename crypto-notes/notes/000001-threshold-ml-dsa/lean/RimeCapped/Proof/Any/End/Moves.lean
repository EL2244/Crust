import RimeCapped.Proof.Any.End.Terms
/-! # Any T of N: each step is a move -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro hro_some hro_none mem_hro)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {u : Joint S} {T : Table}

theorem look_grows {s : Sim.State G} {y : Bytes} {r} (hr : r ∈ (look s y T).support) : Grows T y r.2 := by
  unfold look at hr
  cases e : s.written y <;> rw [e] at hr
  · cases e' : T y with
    | none => exact .inr ⟨e', _, mem_hro hr⟩
    | some v => rw [Option.elim_none, hro_some e'] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl rfl
theorem mem_challenge {s : Sim.State G} {t : Team G} {y : Bytes} {r} (hr : r ∈ (challenge g s t y T).support) :
    (t.val.o.isSome → r.1 = t.val.c) ∧ Grows T y r.2 := by
  unfold challenge at hr
  split_ifs at hr with h
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨fun _ => rfl, .inl rfl⟩
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨fun h' => (h h').elim, look_grows hx⟩
theorem att_update {b : Party G → Books G.ρ} {i : Party G} {v : Books G.ρ} (h : v.att = (b i).att) (j : Party G) :
    (update b i v j).att = (b j).att := by
  by_cases e : j = i
  · subst e; rw [update_self, h]
  · rw [update_of_ne e]

theorem move_of_mem (h : Sound g (u, T)) {c : Core.Call G} {r} (hr : r ∈ (step a shown img c (u, T)).support) : Move g a.2 shown c u T r.2 := by
  have still {c : Core.Call G} : Move g a.2 shown c u T (u, T) := .idle u.b.books u.b.src fun _ => rfl
  have idle : ∀ {c : Core.Call G} {z : c.Reply} {r}, r ∈ (PMF.pure (z, u, T)).support → Move g a.2 shown c u T r.2 := fun h => by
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
    obtain ⟨keys, -, coins, -, τ, hτ, hr⟩ := hr
    unfold place at hr
    split_ifs at hr
    · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .draw i ℓ join keys k coins τ _ rfl f hτ
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .lose
  | refine n how =>
    rw [step_refine] at hr
    rcases ev : (u.s.log.attempts n).filter (·.stage = .drawn) with _ | v <;> rw [ev] at hr
    · exact idle hr
    obtain ⟨ev, es⟩ := Option.filter_eq_some_iff.1 ev
    have old : ¬ Sent v.stage := by rw [of_decide_eq_true es]; unfold Sent; decide
    have new (k) : ¬ Sent (refined v k).stage := by unfold refined Sent; dsimp only; split_ifs <;> decide
    rw [Option.elim_some] at hr
    rcases ec : u.s.log.choose a.2 v how with _ | _ | x <;> rw [ec] at hr
    · exact idle hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .put n v _ _ ev rfl old (new _) (.inl rfl)
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine .put n v _ _ ev rfl old (new _) ?_
    rw [box_refine _ _ h.plan] at hy
    rcases ee : (u.b.entries n).filter (·.refined = none) with _ | e <;> rw [ee] at hy
    · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .inl rfl
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact .inr ⟨e, _, (Option.filter_eq_some_iff.1 ee).1, rfl⟩
  | reveal n aim =>
    rw [step_reveal a shown img u T h.loaded] at hr
    rcases ez : aiming a.2 u.s.log n aim with _ | z <;> rw [ez] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr, plain]
      generalize ev : (u.s.log.attempts n).filter _ = w
      rcases w with _ | v
      · exact still
      obtain ⟨ev, es⟩ := Option.filter_eq_some_iff.1 ev
      refine .put n v { v with stage := if v.kept.isSome then .shown else .done } _ ev rfl ?_ ?_ (.inl rfl)
      · have := of_decide_eq_true es
        revert this; unfold Sent; cases v.stage <;> decide
      · unfold Sent; dsimp only; split_ifs <;> decide
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .aim n aim z _ _ rfl ez (mem_challenge hx).1 (mem_challenge hx).2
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
end RimeCapped.Any.End
