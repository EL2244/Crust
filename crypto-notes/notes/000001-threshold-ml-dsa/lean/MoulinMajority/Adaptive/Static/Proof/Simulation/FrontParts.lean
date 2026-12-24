-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FrontParts`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {β γ : Type}

theorem laws_bind (p : Laws U β) (f : β → Laws U γ) (s : U.σ) : (p >>= f) s = (p s).bind fun r => f r.1 r.2 := rfl
theorem laws_pure (b : β) (s : U.σ) : (pure b : Laws U β) s = PMF.pure (b, s) := rfl
theorem laws_map (f : β → γ) (p : Laws U β) (s : U.σ) : (f <$> p) s = (p s).map fun r => (f r.1, r.2) := rfl
theorem pick_apply (p : PMF β) (s : U.σ) : U.pick p s = p.map (·, s) := rfl

theorem pmf_pure (b : β) : (pure b : PMF β) = PMF.pure b := rfl
theorem pmf_bind (p : PMF β) (f : β → PMF γ) : p >>= f = p.bind f := rfl

theorem drawn_plain (h : μ.Plain) (w : World G) (d : Transcript G) (s : U.σ) : w.drawn μ d s = (w.draw d).map (·, s) := by
  unfold World.drawn World.draw
  cases d.sid with
  | none => simp only [laws_pure, pmf_pure, PMF.pure_map]
  | some I =>
    dsimp only
    split_ifs
    · simp only [laws_pure, pmf_pure, PMF.pure_map]
    · rw [laws_map, h.table, pick_apply, PMF.map_comp, PMF.map_comp]; rfl

theorem pass_plain (h : μ.Plain) (w₀ w : World G) (c r p) (a : PrepRun G) (κ : PrepResult G) (s : U.σ) :
    (w.commit μ a κ s).map (fun y => (y.1.1, y.1.2, y.2)) =
      MoveOutcome.rest w₀ μ s (MoveOutcome.pass w a κ id : MoveOutcome (.reply c r p)) := by
  simp only [MoveOutcome.rest]
  cases hI : a.transcript.sid with
  | none => rw [pass_none (h := hI)]; simp only [laws_pure, pmf_pure, PMF.pure_map, Option.elim, id]
  | some I =>
    rw [pass_eq (h := hI), laws_bind, PMF.map_bind]
    simp only [Option.elim, World.firstAt]
    split_ifs
    · simp only [laws_pure, pmf_pure, PMF.pure_bind, laws_map, h.enter, PMF.map_comp]; rfl
    · simp only [laws_map, PMF.bind_map, h.enter, PMF.map_comp, Function.comp_def]; rfl

theorem settle_plain (h : μ.Plain) (w₀ w : World G) (c r p) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (s : U.σ) :
    (w.settle μ c a k s).map (fun y => (y.1.1, y.1.2, y.2)) = MoveOutcome.rest w₀ μ s (w.land c r p a k) := by
  cases k with
  | fail => rw [settle_fail, laws_pure, PMF.pure_map]; rfl
  | send f k => rw [settle_fly, laws_pure, PMF.pure_map]; rfl
  | ask x _ => exact x.elim
  | done κ => rw [settle_done]; exact pass_plain h w₀ _ c r p _ κ s

theorem step_parts (h : μ.Plain) (x : Move G) (w : World G) (s : U.σ) :
    step Task.plan μ x (w, s) = (w.ahead (U.takes · · s) x).bind (MoveOutcome.rest w μ s) := by
  unfold step
  simp only [StateT.run]
  cases x with
  | online y =>
    rw [answer_after, laws_map, h.after, PMF.map_comp]
    simp only [World.ahead, pmf_pure, PMF.pure_bind]; rfl
  | look => rw [answer_look]; simp only [World.ahead, pmf_pure, PMF.pure_bind, laws_pure, PMF.pure_map]; rfl
  | abort c =>
    rw [answer_stop]
    simp only [World.ahead, pmf_pure, PMF.pure_bind, laws_pure, PMF.pure_map]
    cases w.runs[c]? <;> rfl
  | start j t =>
    rw [answer_start, laws_bind, h.takes]
    simp only [World.ahead, pmf_pure, PMF.pure_bind, laws_pure, PMF.pure_map]
    split_ifs <;> rfl
  | reply c r p =>
    cases hc : w.runs[c]? with
    | none =>
      have : w.hears c r p = none := by simp [World.hears, hc]
      rw [answer_reply_none (h := this)]
      simp only [World.ahead, hc, pmf_pure, PMF.pure_bind, laws_pure, PMF.pure_map]; rfl
    | some a =>
      rcases hh : w.hears c r p with _ | x | k
      · rw [answer_reply_none (h := hh)]
        simp only [World.ahead, hc, hh, pmf_pure, PMF.pure_bind, laws_pure, PMF.pure_map]; rfl
      · rw [answer_reply_word (ha := hc) (h := hh)]
        simp only [World.ahead, hc, hh, pmf_pure, PMF.pure_bind, laws_pure, PMF.pure_map]; rfl
      · rw [answer_reply (ha := hc) (h := hh), laws_bind, drawn_plain h, PMF.bind_map, PMF.map_bind]
        simp only [World.ahead, hc, hh, pmf_pure, pmf_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        congr 1; funext w₁
        rw [laws_bind, PMF.map_bind]
        split_ifs
        · rw [h.dith, pick_apply, PMF.bind_map, PMF.bind_bind]
          congr 1; funext v
          rw [PMF.pure_bind]
          exact settle_plain h w w₁ c r p _ k s
        · rw [laws_pure, PMF.pure_bind, PMF.pure_bind]
          exact settle_plain h w w₁ c r p _ k s

theorem ahead_put (w : World G) (tk : Task G → Party G → Bool) (x : Move G) (q : List (SessionId G × (Party G → OutputShares))) :
    World.ahead { w with committed := q } tk x = (w.ahead tk x).map (MoveOutcome.put q) := by
  cases x with
  | online y => simp only [World.ahead, pmf_pure, PMF.pure_map]; rfl
  | look => simp only [World.ahead, pmf_pure, PMF.pure_map]; rfl
  | abort c =>
    simp only [World.ahead, pmf_pure, PMF.pure_map]
    cases w.runs[c]? <;> rfl
  | start j t =>
    simp only [World.ahead, pmf_pure, PMF.pure_map]
    by_cases h : w.Starts j t (tk t j)
    · rw [if_pos h, if_pos (show World.Starts { w with committed := q } j t (tk t j) from h)]; rfl
    · rw [if_neg h, if_neg (show ¬ World.Starts { w with committed := q } j t (tk t j) from h)]; rfl
  | reply c r p =>
    have e : World.hears { w with committed := q } c r p = w.hears c r p := rfl
    simp only [World.ahead, e]
    rcases w.runs[c]? with _ | a
    · simp only [pmf_pure, PMF.pure_map]; rfl
    rcases w.hears c r p with _ | x | k
    · simp only [pmf_pure, PMF.pure_map]; rfl
    · simp only [pmf_pure, PMF.pure_map]; rfl
    · have d (D : Transcript G) : World.draw { w with committed := q } D = (w.draw D).map fun w₁ => { w₁ with committed := q } := by
        unfold World.draw
        cases D.sid with
        | none => simp only [pmf_pure, PMF.pure_map]
        | some I =>
          dsimp only
          split_ifs
          · simp only [pmf_pure, PMF.pure_map]
          · rw [PMF.map_comp]; rfl
      simp only [d, pmf_pure, pmf_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      congr 1; funext w₁
      have land (v) : World.land { w₁ with committed := q } c r p (heard a r p v) k =
          (w₁.land c r p (heard a r p v) k).put q := by cases k <;> rfl
      split_ifs <;> simp only [land, PMF.map_bind, PMF.pure_map]

theorem parts : Parts := fun _ => ⟨fun _ _ x w s h => step_parts h x w s, ahead_put⟩
end MoulinMajority.Adaptive
