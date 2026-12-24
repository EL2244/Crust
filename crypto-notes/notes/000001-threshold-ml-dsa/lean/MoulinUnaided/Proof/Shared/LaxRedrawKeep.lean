import Moulin.Proof.Engine.RedrawKeep
import MoulinUnaided.Proof.Shared.LaxRedrawGate
open _root_.Common Moulin.Base Moulin.Engine Moulin.Engine.Redraw
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw.Lax
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ}
  {u u' : Secrets} {H : Bytes → Out} {U : Upper F} {clean : U.σ → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop}
def rinse (clean : U.σ → U.σ) (r : β × World G × U.σ) : β × World G × U.σ := (r.1, r.2.1, clean r.2.2)
variable (ρ S π i u H U clean) in
def washed (b : Bool) : Step (Move.Reply (F := F)) (World G × U.σ) := fun x y =>
  (step ρ S π i u H U b x y).map (rinse clean)
variable (ρ S π i H U clean) in
def landed (x : Move F) (y : World G × U.σ) (u : Secrets) : PMF (x.Reply × World G × U.σ) :=
  (land ρ S π i H U x y u).map (rinse clean)
theorem washed_eq (b : Bool) (x : Move F) (w : World G) (z : U.σ) : washed ρ S π i u H U clean b x (w, z) =
    ((lawU H U (answer ρ S (mode ρ S π i u b) x w) z).map (wash clean)).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [washed, step, lawMove, PMF.map_comp, PMF.map_comp]; rfl
variable (C : Ctx ρ H U clean takes)
include C

theorem tame_real (w : World G) (c : ℕ) (a : Run G) (v : F.W) : Tame H U clean ((real ρ).pass w c a v) := by
  change Tame H U clean ((w.entry ρ noStr a).elim _ _)
  cases w.entry ρ noStr a with
  | none => exact .pure C _
  | some e => intro z; rw [Option.elim_some, lawU_enter, lawU_enter]; exact C.law.enter v e z
variable {w : World G} (h : Reach ρ S (mode (F := F) ρ S π i u false) w)
include h
theorem tame_answer (b : Bool) (x : Move F) : Tame H U clean (answer ρ S (mode ρ S π i u b) x w) := by
  by_cases hp : Peeks w x
  · cases x with
    | coin e d => rw [answer_early ρ S _ hp]; exact .pure C _
    | _ => exact hp.elim
  rw [answer_late ρ S _ hp]
  cases x with
  | base x =>
    simp only [Moulin.Engine.answer]
    split_ifs with hx
    exacts [(tame_base C hx).map C _, .pure C _]
  | look => exact .pure C _
  | audit c => exact .pure C _
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [Moulin.Engine.answer_start ρ _ _ hs]
      exact (tame_advance C _ _).bind fun | .inl _ => tame_settle C _ _ _ _ _ | .inr _ => .pure C _
    · rw [Moulin.Engine.answer_start_not ρ _ _ hs]; exact .pure C _
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [Moulin.Engine.answer_reply_idle ρ _ _ m held off hi]; exact .pure C _
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [Moulin.Engine.answer_reply ρ _ _ m held off ha hw]
    split_ifs
    · refine Tame.bind ?_ fun _ => tame_settle C _ _ _ _ _
      unfold World.fourFor
      split_ifs
      exacts [tame_four C _ _ _, .pure C _]
    · exact .pure C _
  | coin e d =>
    simp only [Moulin.Engine.answer]
    split_ifs
    exacts [(tame_four C _ _ _).map C _, .pure C _, .pure C _]
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [Moulin.Engine.answer, ha]; exact .pure C _
    | some a =>
      simp only [Moulin.Engine.answer, ha]
      split_ifs with h1
      · refine Tame.map C ?_ _
        change Tame H U clean ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ (S a.dg.1) a else (real ρ).pass w c a) v)
        split_ifs
        exacts [tame_boxed C h ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩ v, tame_real C w c a v]
      · exact .pure C _
omit C in
theorem reach_step {b : Bool} {x : Move F} {z : U.σ} :
    ∀ r ∈ (step ρ S π i u H U b x (w, z)).support, Reach ρ S (mode (F := F) ρ S π i u false) r.2.1 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h.step (moves_mode (b' := false) (moves_of_law hz))
omit h in
theorem val_washed (b : Bool) {g : α → World G × U.σ → ℝ≥0∞} (hg : ∀ f w z, g f (w, clean z) = g f (w, z)) (A : Att F α) :
    ∀ w z, Reach ρ S (mode (F := F) ρ S π i u false) w →
      Redraw.val (step ρ S π i u H U b) g A (w, z) = Redraw.val (washed ρ S π i u H U clean b) g A (w, clean z) := by
  induction A with
  | ret f => intro w z _; exact (hg f w z).symm
  | coin n k ih => intro w z h; exact mean_congr _ fun j _ => ih j w z h
  | ask x k ih =>
    intro w z h
    rw [Redraw.val, Redraw.val, washed_eq, ← tame_answer C h b x z, ← washed_eq, washed, mean_map]
    exact mean_congr _ fun r hr => ih r.1 r.2.1 r.2.2 (reach_step h r hr)

variable {x : Move F} {z : U.σ} {b : Bool}
theorem stay_step (hd : i ∉ w.passed) (hs : ¬ Stop i U takes x (w, z)) :
    ∀ r ∈ (step ρ S π i u H U b x (w, z)).support, i ∉ r.2.1.passed := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases Redraw.Keep.passed_of_moves (moves_of_law hy).base with e | ⟨c, v, rfl, e⟩
  · exact e ▸ hd
  by_cases hc : c = i
  swap
  · rw [e, List.mem_cons]; exact fun k => k.elim (fun k => hc k.symm) hd
  subst hc
  exfalso
  have same : y.1.2 = w := by
    unfold lawMove at hy
    cases ha : w.runs[c]? with
    | none => simp only [answer_gate, Moulin.Engine.answer, ha, lawU_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
    | some a =>
      simp only [answer_gate, Moulin.Engine.answer, ha] at hy
      split_ifs at hy with h1
      · rw [lawU_map] at hy
        obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        have hg : AtGate w c a := ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩
        have hp : ¬ Redraw.Passes takes a.dg.1 (a.kept.bind (·.out)) z := fun hp => hs ⟨v, a, rfl, hg, h1.2.2.1, hp⟩
        have e0 : y'.1 = none := by
          change y' ∈ (lawU H U ((if c < c ∨ c = c ∧ b = true then w.finalCall ρ (S a.dg.1) a else
            (real ρ).pass w c a) v) z).support at hy'
          split_ifs at hy'
          · have hw := (PMF.mem_support_map_iff (wash clean) _ _).2 ⟨y', hy', rfl⟩
            rw [boxed_law C h hg] at hw
            obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
            rw [enters_refused C v (past ρ (S a.dg.1) w a) _ _ hp, PMF.pure_map, PMF.mem_support_pure_iff] at hw
            exact (Prod.ext_iff.1 hw).1
          · rw [real_law C h hg, enters_refused C v (past ρ (S a.dg.1) w a) _ _ hp, PMF.mem_support_pure_iff] at hy'
            rw [hy']
        dsimp only; rw [e0]; rfl
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
  rw [same] at e
  exact List.cons_ne_self _ _ e.symm
theorem real_step (hs : Stop i U takes x (w, z)) : step ρ S π i u H U false x (w, z) = land ρ S π i H U x (w, z) u := by
  obtain ⟨v, a, rfl, hg, hd, -⟩ := hs
  have ha := hg.1
  unfold step lawMove land
  have hc : a.Leads ∧ a.kept.isSome = true ∧ i ∉ w.passed ∧ w.Tagged .final a.dg := ⟨hg.2.1, hg.2.2.1, hd, hg.2.2.2⟩
  have eg : (mode ρ S π i u false).pass w i a v = (real ρ).pass w i a v := by simp [mode, hybrid]
  simp only [answer_gate, Moulin.Engine.answer, ha, Option.bind_some]
  rw [if_pos hc, lawU_map, PMF.map_comp, eg, real_law C h hg, hid_eq h hg]
  rfl
theorem box_step (hs : Stop i U takes x (w, z)) : washed ρ S π i u H U clean true x (w, z) =
    (anew ρ S i U (w, z) u).bind (landed ρ S π i H U clean x (w, z)) := by
  obtain ⟨v, a, rfl, hg, hd, -⟩ := hs
  have ha := hg.1
  have hc : a.Leads ∧ a.kept.isSome = true ∧ i ∉ w.passed ∧ w.Tagged .final a.dg := ⟨hg.2.1, hg.2.2.1, hd, hg.2.2.2⟩
  have eg : (mode ρ S π i u true).pass w i a v = w.finalCall ρ (S a.dg.1) a v := by simp [mode, hybrid]
  let f (r : Option F.T × U.σ) : Option F.T × World G × U.σ :=
    (r.1, if r.1.isSome then { w with passed := i :: w.passed } else w, r.2)
  have left : washed ρ S π i u H U clean true (.pass i v) (w, z) =
      ((lawU H U (w.finalCall ρ (S a.dg.1) a v) z).map (wash clean)).map f := by
    rw [washed_eq]
    simp only [answer_gate, Moulin.Engine.answer, ha]
    rw [if_pos hc, lawU_map, eg, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  rw [left, boxed_law C h hg, hid_eq h hg, PMF.map_bind]
  unfold anew landed land
  simp only [ha, Option.bind_some, Option.elim_some, PMF.map_comp]
  rfl
end MoulinUnaided.Engine.Shared.Redraw.Lax
