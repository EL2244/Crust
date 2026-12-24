import Moulin.Proof.Engine.RedrawKeepState
import MoulinUnaided.Carries.Proof.Engine.RedrawGate
import MoulinUnaided.Carries.Proof.Engine.RunCap
open Common
noncomputable section
namespace Moulin.Engine.Redraw.Keep
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
variable {β : Type} {w : World G} {σ : U.σ} {μ : Mode F}
theorem coins_stepC (C : Ctx ρ H U base coins takes) (h : InvC ρ s π i u U base (w, σ)) {b : Bool} {x : Move F} {r}
    (hr : r ∈ (lawMoveC H U ρ s (modeC ρ s π i u b) x w σ).support) : Grew ρ s base w σ (base r.2) r.1.2.fours := by
  obtain ⟨hR, hL⟩ := h
  have cap {d : Digest G} (hd : Ready w d) (hn : w.fours.lookup d.near = none) : (base σ).length < G.R := by
    rw [hL.1]; exact hR.fours_lt_coin C.ok (opening_modeC false) (once_modeC false) hd.1 hd.2.1 hd.2.2 hn
  have four {d : Digest G} (hd : Ready w d) {z} (hz : z ∈ (lawU H U (w.four (modeC ρ s π i u b) d) σ).support) :
      Grew ρ s base w σ (base z.2) z.1.2.fours := by
    by_cases hn : w.fours.lookup d.near = none
    · rcases four_state C.law hz (fun _ => cap hd hn) with ⟨hl, -, -⟩ | ⟨-, e3, e4⟩
      · rw [hn] at hl; cases hl
      · exact .inr ⟨d.near, z.1.1, hd.of_near (by rw [Digest.near_near]), hn, by rw [e3],
          by rw [e4, Digest.near_fst, World.points_near]; rfl⟩
    · rcases four_state C.law hz (fun h' => absurd h' hn) with ⟨-, e3, e4⟩ | ⟨hl, -, -⟩
      · exact .inl ⟨by rw [e4], by rw [e3]⟩
      · exact absurd hl hn
  unfold lawMoveC at hr
  cases x with
  | base x =>
    simp only [answerC, answer] at hr
    split_ifs at hr with hx
    · rw [lawU_map, lawU_base] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inl ⟨coins_fixed C.law (p := fun σ => distM H (U.answer x σ)) (fun w c => C.law.outer x w c hx) hz, rfl⟩
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | look => rw [answerC_look, answer, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_startC ρ s _ hs, lawU_bind, lawU_advance_quiet (Quiet.drawn j), PMF.bind_map] at hr
      obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨e1, e2⟩ := settle_state hr
      exact .inl ⟨by rw [e1], e2⟩
    · rw [answer_start_notC ρ s _ hs, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idleC ρ s _ m held off hi, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_replyC ρ s _ m held off ha hw] at hr
    split_ifs at hr with hA
    · rw [lawU_bind] at hr
      obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨e1, e2⟩ := settle_state hr
      unfold World.fourFor at hz
      split_ifs at hz with h4
      · subst h4; rw [e1, e2]; exact four (ready_of_replyC hR C.ok ha hw hA) hz
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact .inl ⟨by rw [e1], e2⟩
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | audit c =>
    rw [answerC_audit, answer, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr
    refine .inl ⟨rfl, ?_⟩
    cases (w.runs[c]?.filter fun a => a.kept.isNone) <;> rfl
  | coin e d =>
    simp only [answerC, answer] at hr
    split_ifs at hr with h1 h2
    · subst h2
      rw [lawU_map] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact four ⟨h1.1, World.Tagged.near h1.2.1, h1.2.2 rfl⟩ hz
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
    · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [answerC, answer, ha, lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
    | some a =>
      simp only [answerC, answer, ha] at hr
      split_ifs at hr with h1
      · rw [lawU_map] at hr
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        have hg : AtGate w c a := ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩
        refine .inl ⟨?_, by dsimp only; split_ifs <;> rfl⟩
        change z ∈ (lawU H U ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ s a else (realC ρ s).pass w c a) v) σ).support at hz
        split_ifs at hz
        · rw [boxed_lawC C ⟨hR, hL⟩ hg] at hz
          obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
          exact enters_coins C v _ σ z hz
        · rw [real_lawC C hR hg] at hz
          exact enters_coins C v _ σ z hz
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl ⟨rfl, rfl⟩
end Moulin.Engine.Redraw.Keep
