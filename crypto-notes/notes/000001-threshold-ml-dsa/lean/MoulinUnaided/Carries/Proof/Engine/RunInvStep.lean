import Moulin.Proof.Engine.RunInvStep
import MoulinUnaided.Carries.Proof.Engine.RunLaw
open Common Shared.Circuit
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type}

variable (ρ : Rules G) (s : Crs G) (μ : Mode F)
def Mode.stepsC (c : ℕ) (j : Party G) (t : Task G) (x : FirstDraws G) : Steps G (Kept G) :=
  if (honest t.old).head? = some j then μ.code c (scene ρ s t) j x
  else if j ∈ t.old then (scene ρ s t).partyC j x else newcomer j (t.to.getD 0)
theorem answer_startC {w : World G} {j : Party G} {t : Task G} (h : w.Starts ρ j t) : answerC ρ s μ (.start j t) w =
    advance (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j) >>= fun
      | .inl x => (w.push (.fresh j t x)).settle μ w.runs.length (.fresh j t x) (μ.stepsC ρ s w.runs.length j t x)
      | .inr _ => pure (none, w) :=
  (if_pos h).trans (congrArg (_ >>= ·) (funext fun | .inl _ | .inr _ => rfl))
theorem answer_start_notC {w : World G} {j : Party G} {t : Task G} (h : ¬ w.Starts ρ j t) :
    answerC ρ s μ (.start j t) w = pure (none, w) := if_neg h
theorem answer_replyC {w : World G} {c : ℕ} {a : Run G} {e k} (r held off) (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) :
    answerC ρ s μ (.reply c r held off) w = if w.Admits c a e r then w.fourFor μ e a.dg >>= fun y =>
      y.2.settle μ c (y.2.heard μ a e r off) (k (y.2.got μ a e r held off y.1)) else pure (none, w.drop c a) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, wait, a8⟩ := a
  obtain rfl : wait = some (e, k) := hw
  simp only [answerC, answer, ha]
  by_cases h : w.Admits c ⟨a1, a2, a3, a4, a5, a6, some (e, k), a8⟩ e r
  · rw [if_pos h]; refine (if_pos h).trans ?_
    unfold World.fourFor
    by_cases h4 : e = some .four
    · rw [if_pos h4, if_pos h4]; rfl
    · rw [if_neg h4, if_neg h4]; rfl
  · rw [if_neg h]; exact if_neg h
theorem answer_reply_idleC {w : World G} {c : ℕ} (r held off) (h : ∀ a ∈ w.runs[c]?, a.wait = none) :
    answerC ρ s μ (.reply c r held off) w = pure (none, w) := by
  cases ha : w.runs[c]? with
  | none => simp only [answerC, answer, ha]
  | some a => simp only [answerC, answer, ha, h a ha]

inductive MovesC : Move F → World G → World G → Prop
  | stay (x w) : MovesC x w w
  | start {w j t x y} : w.Starts ρ j t →
      x ∈ (lawD (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j)).support →
      Next (μ.stepsC ρ s w.runs.length j t x).run y →
      MovesC (.start j t) w ((w.push (.fresh j t x)).after μ w.runs.length (.fresh j t x) y).2
  | reply {w c a e k r held off g w' y} : w.runs[c]? = some a → a.wait = some (e, k) → w.Admits c a e r →
      (if e = some .four then w.Fourth a.dg g w' else g = 0 ∧ w' = w) → Next (k (w'.got μ a e r held off g)).run y →
      MovesC (.reply c r held off) w (w'.after μ c (w'.heard μ a e r off) y).2
  | refuse {w c a r held off} : w.runs[c]? = some a → a.wait.isSome → MovesC (.reply c r held off) w (w.drop c a)
  | audit {w c a} : w.runs[c]? = some a → a.kept = none → MovesC (.audit c) w (w.drop c a)
  | four {w d g w'} : (d.1.new \ G.C).Nonempty → w.Tagged .four d → w.NearTagged .one d.rid →
      w.Fourth d g w' → MovesC (.coin .four d) w w'
  | pass {w c a v} : w.runs[c]? = some a → a.Leads → a.kept.isSome → c ∉ w.passed → w.Tagged .final a.dg →
      MovesC (.pass c v) w { w with passed := c :: w.passed }
variable {ρ s μ} {H : Bytes → Out} {U : Upper F}
theorem moves_of_lawC {x : Move F} {w u r} (h : r ∈ (lawMoveC H U ρ s μ x w u).support) : MovesC ρ s μ x w r.1.2 := by
  have stay (e : r.1.2 = w) : MovesC ρ s μ x w r.1.2 := e ▸ .stay _ _
  have hl : Leaf (answerC ρ s μ x w) r.1 := leaf_of_lawU H U h
  unfold lawMoveC at h
  cases x with
  | base x =>
    simp only [answerC, answer] at hl
    split_ifs at hl
    · obtain ⟨_, -, e⟩ := leaf_map.1 hl; exact stay (by rw [e])
    · exact stay (by rw [leaf_pure.1 hl])
  | look => exact stay (by rw [leaf_pure.1 hl])
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_startC ρ s μ hs, lawU_bind, lawU_advance_quiet (Quiet.drawn j), PMF.bind_map] at h
      obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨y, hy, e⟩ := next_of_settle h
      rw [e]; exact .start hs hx hy
    · rw [answer_start_notC ρ s μ hs] at hl; exact stay (by rw [leaf_pure.1 hl])
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idleC ρ s μ m held off hi] at hl; exact stay (by rw [leaf_pure.1 hl])
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_replyC ρ s μ m held off ha hw] at h hl
    split_ifs at h hl with hA
    · rw [lawU_bind] at h
      obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨y, hy, e'⟩ := next_of_settle h
      rw [e']
      refine .reply ha hw hA ?_ hy
      unfold World.fourFor at hz
      split_ifs at hz ⊢
      · exact fourth_of_law hz
      · rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact ⟨rfl, rfl⟩
    · rw [leaf_pure.1 hl]; exact .refuse ha (by rw [hw]; rfl)
  | audit c =>
    rw [leaf_pure.1 hl]
    cases ha : w.runs[c]? with
    | none => exact .stay _ _
    | some a =>
      cases hk : a.kept with
      | none => rw [Option.filter_some, if_pos (by rw [hk]; rfl)]; exact .audit ha hk
      | some k => simp only [Option.filter, hk, Option.isNone_some]; exact .stay _ _
  | coin e d =>
    simp only [answerC, answer] at h hl
    split_ifs at h hl with h1 h2
    · subst h2
      rw [lawU_map] at h
      obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      rw [← e]; exact .four h1.1 h1.2.1 (h1.2.2 rfl) (fourth_of_law hz)
    · exact stay (by rw [leaf_pure.1 hl])
    · exact stay (by rw [leaf_pure.1 hl])
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [answerC, answer, ha] at hl; exact stay (by rw [leaf_pure.1 hl])
    | some a =>
      simp only [answerC, answer, ha] at hl
      split_ifs at hl with h1
      · obtain ⟨z, -, e⟩ := leaf_map.1 hl
        rw [e]; dsimp only; split_ifs
        · exact .pass ha h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        · exact .stay _ _
      · exact stay (by rw [leaf_pure.1 hl])

end Moulin.Engine
