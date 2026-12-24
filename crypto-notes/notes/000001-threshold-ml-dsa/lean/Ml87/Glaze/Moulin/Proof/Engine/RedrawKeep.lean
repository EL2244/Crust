import Ml87.Glaze.Moulin.Proof.Engine.RedrawKeepAgree
import Ml87.Glaze.Moulin.Proof.Engine.RedrawKeepLost
import Ml87.Glaze.Moulin.Proof.Engine.RedrawKeepState
-- A copy of `Moulin.Proof.Engine.RedrawKeep`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
theorem Keep.lookup_cons' {β γ : Type} [BEq β] [LawfulBEq β] (a k : β) (g : γ) (l : List (β × γ)) :
    ((k, g) :: l).lookup a = if a = k then some g else l.lookup a := by
  simp only [List.lookup]; split <;> simp_all
theorem Keep.passed_of_moves {μ : Mode F} {x : Move F} {w w' : World G} (h : Moves ρ s μ x w w') :
    w'.passed = w.passed ∨ ∃ c v, x = .pass c v ∧ w'.passed = c :: w.passed := by
  cases h with
  | stay => exact .inl rfl
  | @start _ j t x y =>
    obtain ⟨b, τ, e, -⟩ := after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [e]; exact .inl rfl
  | @reply _ c a _ _ r _ off _ w' y _ _ _ h4 _ =>
    obtain ⟨b, τ, e, -⟩ := after_spec μ w' c (w'.heard μ a _ r off) y
    rw [e]; exact .inl (fourth_if h4).2.2.1
  | refuse => exact .inl rfl
  | audit => exact .inl rfl
  | four _ _ _ h4 => exact .inl h4.frame.2.2.1
  | @pass _ c _ v => exact .inr ⟨c, v, rfl, rfl⟩
variable {x : Move F} {y : World G × U.σ} {b : Bool} (C : Ctx ρ H U base coins takes) (h : Inv ρ s π i u U base y)
include C h
theorem inv_step : ∀ r ∈ (step ρ s π i u H U b x y).support, Inv ρ s π i u U base r.2 := by
  obtain ⟨w, σ⟩ := y
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hm := moves_mode (b' := false) (moves_of_law hz)
  refine ⟨h.1.step hm, ?_⟩
  have keep {d g} (hd : w.fours.lookup d = some g) (e : z.1.2.fours.lookup d = some g) : ∃ v, (d.1.to.getD 0, v, g) ∈ (base σ) ∧
      v none = z.1.2.points ρ s d none ∧ ∀ j ∈ d.1.new \ G.C, v (some j) = z.1.2.holds d j := by
    obtain ⟨v, hv, h1, h2⟩ := h.2.2 d g hd
    obtain ⟨-, e1, e2⟩ := points_stay h.1 hm (ready_of_four h.1 C.ok hd)
    exact ⟨v, hv, by rw [e1, h1], fun j hj => by rw [e2 j hj, h2 j hj]⟩
  rcases Keep.coins_step C h hz with ⟨e1, e2⟩ | ⟨d, g, hd, hn, e1, e2⟩
  · refine ⟨by rw [e1, e2, h.2.1], fun d' g' hd' => ?_⟩
    rw [e1]; rw [e2] at hd'; exact keep hd' (by rw [e2]; exact hd')
  · refine ⟨by rw [e1, e2, List.length_cons, List.length_cons, h.2.1], fun d' g' hd' => ?_⟩
    rw [e2]
    rw [e1, Keep.lookup_cons'] at hd'
    split_ifs at hd' with hdd
    · cases hd'; subst hdd
      obtain ⟨-, e3, e4⟩ := points_stay h.1 hm hd
      exact ⟨_, List.mem_cons_self, e3.symm, fun j hj => (e4 j hj).symm⟩
    · obtain ⟨v, hv, h1, h2⟩ := keep hd' (by rw [e1, Keep.lookup_cons', if_neg hdd]; exact hd')
      exact ⟨v, List.mem_cons_of_mem _ hv, h1, h2⟩
theorem stay_step (hd : i ∉ y.1.passed) (hs : ¬ Stop i U takes x y) :
    ∀ r ∈ (step ρ s π i u H U b x y).support, i ∉ r.2.1.passed := by
  obtain ⟨w, σ⟩ := y
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases Keep.passed_of_moves (moves_of_law hz) with e | ⟨c, v, rfl, e⟩
  · exact e ▸ hd
  by_cases hc : c = i
  swap
  · rw [e, List.mem_cons]; exact fun k => k.elim (fun k => hc k.symm) hd
  subst hc
  exfalso
  have same : z.1.2 = w := by
    unfold lawMove at hz
    cases ha : w.runs[c]? with
    | none => simp only [answer, ha, lawU_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
    | some a =>
      simp only [answer, ha] at hz
      split_ifs at hz with h1
      · rw [lawU_map] at hz
        obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        have hg : AtGate w c a := ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩
        have hp : ¬ Passes takes a.dg.1 (a.kept.bind (·.out)) σ := fun hp => hs ⟨v, a, rfl, hg, h1.2.2.1, hp⟩
        have e0 : z'.1 = none := by
          change z' ∈ (lawU H U ((if c < c ∨ c = c ∧ b = true then w.finalCall ρ s a else (real ρ s).pass w c a) v) σ).support at hz'
          split_ifs at hz'
          · rw [boxed_law C h hg] at hz'
            obtain ⟨_, -, hz'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz'
            rw [enters_refused C v (past ρ s w a) _ _ hp, PMF.mem_support_pure_iff] at hz'
            rw [hz']
          · rw [real_law C h.1 hg, enters_refused C v (past ρ s w a) _ _ hp, PMF.mem_support_pure_iff] at hz'
            rw [hz']
        dsimp only; rw [e0]; rfl
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
  rw [same] at e
  exact List.cons_ne_self _ _ e.symm
theorem real_step (hs : Stop i U takes x y) : step ρ s π i u H U false x y = land ρ s π i H U x y u := by
  obtain ⟨w, σ⟩ := y
  obtain ⟨v, a, rfl, hg, hd, -⟩ := hs
  have ha := hg.1
  unfold step lawMove land
  have hc : a.Leads ∧ a.kept.isSome = true ∧ i ∉ w.passed ∧ w.Tagged .final a.dg := ⟨hg.2.1, hg.2.2.1, hd, hg.2.2.2⟩
  have eg : (mode ρ s π i u false).pass w i a v = (real ρ s).pass w i a v := by simp [mode, hybrid]
  simp only [answer, ha, Option.bind_some]
  rw [if_pos hc, lawU_map, PMF.map_comp, eg, real_law C h.1 hg, hid_eq h.1 hg]
  rfl
theorem box_step (hs : Stop i U takes x y) :
    step ρ s π i u H U true x y = (anew ρ s i U y u).bind (land ρ s π i H U x y) := by
  obtain ⟨w, σ⟩ := y
  obtain ⟨v, a, rfl, hg, hd, -⟩ := hs
  have ha := hg.1
  unfold step lawMove land anew
  have hc : a.Leads ∧ a.kept.isSome = true ∧ i ∉ w.passed ∧ w.Tagged .final a.dg := ⟨hg.2.1, hg.2.2.1, hd, hg.2.2.2⟩
  have eg : (mode ρ s π i u true).pass w i a v = w.finalCall ρ s a v := by simp [mode, hybrid]
  simp only [answer, ha, Option.bind_some, Option.elim_some]
  rw [if_pos hc, lawU_map, PMF.map_comp, eg, boxed_law C h hg, hid_eq h.1 hg, PMF.map_bind]
  rfl
omit C h in
theorem lost_step (hl : Lost ρ i u u' y.1) : ∀ r ∈ (step ρ s π i u H U b x y).support, Lost ρ i u u' r.2.1 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact Keep.lost_moves (moves_of_law hz) hl
theorem agreed_of_anew (hs : Stop i U takes x y) (hn : anew ρ s i U y u u' ≠ 0) : Agreed ρ i u u' y.1 := by
  obtain ⟨v, a, -, hg, -, -⟩ := hs
  have k0 := keeps_self C.ok h.1 hg
  rw [hid_eq h.1 hg] at k0
  rw [anew, hg.1, Option.elim_some] at hn
  exact Keep.agreed_of_keeps h.1 hg k0 ((Base.mem_support_given ⟨u, mem_support_prior u, k0⟩).1 ((PMF.mem_support_iff _ _).2 hn)).1
omit C in
theorem not_lost (ha : Agreed ρ i u u' y.1) : ¬ Lost ρ i u u' y.1 := Keep.not_lost_of_agreed h.1 ha
omit C in
theorem won_step (hw : Won ρ i u u' U y) : ∀ r ∈ (step ρ s π i u H U b x y).support, Won ρ i u u' U r.2 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hm := moves_of_law hz
  exact ⟨hm.grows.passed.subset hw.1, Keep.agreed_moves h.1 hm hw.1 hw.2⟩
end Moulin.Engine.Redraw
