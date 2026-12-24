import Ml87.Glaze.Moulin.Proof.Engine.RedrawGate
import Ml87.Glaze.Moulin.Proof.Engine.RedrawGateBox
import Ml87.Glaze.Moulin.Proof.Engine.RunCap
-- A copy of `Moulin.Proof.Engine.RedrawKeepState`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Redraw.Keep
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
variable {β : Type} {w : World G} {σ : U.σ} {μ : Mode F}
theorem coins_fixed {lay} (hU : IdealRules H U base coins takes lay) {p : U.σ → PMF (β × U.σ)}
    (hp : ∀ w c, p (coins w c) = (p w).map fun r => (r.1, coins r.2 c)) {r} (hr : r ∈ (p σ).support) :
    (base r.2) = (base σ) := by
  have h0 := hp σ (base σ)
  rw [(hU.set σ []).2.2.1] at h0
  rw [h0] at hr
  obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [(hU.set _ _).1]
theorem settle_state {c : ℕ} {a : Run G} {p : Steps G (Kept G)} {r} (hr : r ∈ (lawU H U (w.settle μ c a p) σ).support) :
    r.2 = σ ∧ r.1.2.fours = w.fours := by
  rw [settle_eq, lawU_map] at hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine ⟨(advance_support hz).1, ?_⟩
  obtain ⟨b, τ, e, -⟩ := after_spec μ w c a z.1
  simp only [e]
theorem four_state {lay} (hU : IdealRules H U base coins takes lay) {d : Digest G} {r} (hr : r ∈ (lawU H U (w.four μ d) σ).support)
    (hc : w.fours.lookup d.near = none → (base σ).length < G.R) :
    (w.fours.lookup d.near = some r.1.1 ∧ r.1.2 = w ∧ r.2 = σ) ∨
      (w.fours.lookup d.near = none ∧ r.1.2 = { w with fours := (d.near, r.1.1) :: w.fours } ∧
        (base r.2) = (d.1.to.getD 0, μ.points w d, r.1.1) :: (base σ)) := by
  unfold World.four at hr
  split at hr
  · next g hg => rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨hg, rfl, rfl⟩
  · next hg =>
    rw [lawU_map, lawU_inTop, hU.toss, if_pos (hc hg), PMF.map_comp] at hr
    obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .inr ⟨hg, rfl, by simp only [Function.comp, (hU.set _ _).1]; rfl⟩
variable (ρ s base) in
def Grew (w : World G) (σ : U.σ) (cs' : List (ℕ × Points G × Coin)) (fs' : List (Digest G × Coin)) : Prop :=
  (cs' = (base σ) ∧ fs' = w.fours) ∨ ∃ d g, Ready w d ∧ w.fours.lookup d = none ∧
    fs' = (d, g) :: w.fours ∧ cs' = (d.1.to.getD 0, w.points ρ s d, g) :: (base σ)
theorem coins_step (C : Ctx ρ H U base coins takes) (h : Inv ρ s π i u U base (w, σ)) {b : Bool} {x : Move F} {r}
    (hr : r ∈ (lawMove H U ρ s (mode ρ s π i u b) x w σ).support) : Grew ρ s base w σ (base r.2) r.1.2.fours := by
  obtain ⟨hR, hL⟩ := h
  have cap {d : Digest G} (hd : Ready w d) (hn : w.fours.lookup d.near = none) : (base σ).length < G.R := by
    rw [hL.1]; exact hR.fours_lt_coin C.ok (opening_mode false) (once_mode false) hd.1 hd.2.1 hd.2.2 hn
  have four {d : Digest G} (hd : Ready w d) {z} (hz : z ∈ (lawU H U (w.four (mode ρ s π i u b) d) σ).support) :
      Grew ρ s base w σ (base z.2) z.1.2.fours := by
    by_cases hn : w.fours.lookup d.near = none
    · rcases four_state C.law hz (fun _ => cap hd hn) with ⟨hl, -, -⟩ | ⟨-, e3, e4⟩
      · rw [hn] at hl; cases hl
      · exact .inr ⟨d.near, z.1.1, hd.of_near (by rw [Digest.near_near]), hn, by rw [e3],
          by rw [e4, Digest.near_fst, World.points_near]; rfl⟩
    · rcases four_state C.law hz (fun h' => absurd h' hn) with ⟨-, e3, e4⟩ | ⟨hl, -, -⟩
      · exact .inl ⟨by rw [e4], by rw [e3]⟩
      · exact absurd hl hn
  unfold lawMove at hr
  cases x with
  | base x =>
    simp only [answer] at hr
    split_ifs at hr with hx
    · rw [lawU_map, lawU_base] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inl ⟨coins_fixed C.law (p := fun σ => distM H (U.answer x σ)) (fun w c => C.law.outer x w c hx) hz, rfl⟩
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | look => rw [answer, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ s _ hs, lawU_bind, lawU_advance_quiet (Quiet.drawn j), PMF.bind_map] at hr
      obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨e1, e2⟩ := settle_state hr
      exact .inl ⟨by rw [e1], e2⟩
    · rw [answer_start_not ρ s _ hs, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idle ρ s _ m held off hi, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ s _ m held off ha hw] at hr
    split_ifs at hr with hA
    · rw [lawU_bind] at hr
      obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨e1, e2⟩ := settle_state hr
      unfold World.fourFor at hz
      split_ifs at hz with h4
      · subst h4; rw [e1, e2]; exact four (ready_of_reply hR C.ok ha hw hA) hz
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact .inl ⟨by rw [e1], e2⟩
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | audit c =>
    rw [answer, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr
    refine .inl ⟨rfl, ?_⟩
    cases (w.runs[c]?.filter fun a => a.kept.isNone) <;> rfl
  | coin e d =>
    simp only [answer] at hr
    split_ifs at hr with h1 h2
    · subst h2
      rw [lawU_map] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact four ⟨h1.1, World.Tagged.near h1.2.1, h1.2.2 rfl⟩ hz
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [answer, ha, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
    | some a =>
      simp only [answer, ha] at hr
      split_ifs at hr with h1
      · rw [lawU_map] at hr
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        have hg : AtGate w c a := ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩
        refine .inl ⟨?_, by dsimp only; split_ifs <;> rfl⟩
        change z ∈ (lawU H U ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ s a else (real ρ s).pass w c a) v) σ).support at hz
        split_ifs at hz
        · rw [boxed_law C ⟨hR, hL⟩ hg] at hz
          obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
          exact enters_coins C v _ σ z hz
        · rw [real_law C hR hg] at hz
          exact enters_coins C v _ σ z hz
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
end Moulin.Engine.Redraw.Keep
