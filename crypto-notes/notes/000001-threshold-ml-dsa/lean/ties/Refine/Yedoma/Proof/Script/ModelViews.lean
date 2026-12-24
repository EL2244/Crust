import Refine.Yedoma.Proof.Script.ModelTail
/-! The invariant that ties a state to its view. -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical Script
open _root_.ExactSeeds (Reply Step tail Shut Decided BandPasses doubt sure PerSlot RunReq unmarked)
open Common (Vec Fq q)

namespace Core
variable (t : List ℕ) (k : Core)
def short : Bool := k.p.flat ∧ k.minds.length = 1
def tops (a : ℕ) : Vec 6 (ZMod 16) := vector 16 6 k.minds[a]!.w1
def es (a : ℕ) : Vec 6 ℤ := hintShifts t k.minds[a]!.c
def tailOf : List ℕ → ℕ → List Reply → Step := tail k.p.model k.gates k.short k.tops (k.es t)
def lead (due : Prop) : List Reply := match k.stage with
  | .check 1 => if k.short ∨ ¬ due then [] else [.tick]
  | .low => Model.pre k.short
  | .band | .release => [.pass]
  | _ => []
def clear (φ : List (ℕ → PerSlot (ZMod 2))) : List ℕ := (List.range k.minds.length).filter fun a => ∀ x ∈ φ, x a = 0
/-- The count was taken on the present attempt and has not closed it. -/
def Counted : Prop := Residues q 1536 k.v ∧ k.shifts = .ofFn (k.es t k.current) ∧
  k.count = tally k.v k.shifts k.minds[k.current]!.w1 k.p.range 55 ∧ k.count ≠ .closed
/-- The replies since check 1 on the present attempt began. -/
def Phase (due : Prop) (more : List ℕ) (loc : List Reply) : Prop :=
  let T := k.tailOf t (k.current :: more) (k.begun - 1)
  match k.stage with
  | .check 1 | .low => loc = k.lead due
  | .check 2 => loc = Model.pre k.short ++ [.low (vector q 6 k.v)] ∧ k.Counted t
  | .band => loc = Model.pre k.short ++ [.low (vector q 6 k.v), .pass] ∧ k.Counted t ∧ ∃ sure d, k.count = .band sure d
  | .check 3 => T loc = .verdict .third k.current (k.begun - 1) ∧ T (loc ++ [.pass]) = .release k.current
  | .release => T loc = .release k.current
  | _ => False
/-- After the last Mark. -/
def Late (due : Prop) (v : List Reply) : Prop := ∃ x φ x' φ' rest more loc,
  v = .tops k.tops :: .shifts x :: .marks φ :: .shifts x' :: .marks φ' :: rest ∧ k.alive = k.current :: more ∧ 0 < k.begun ∧
  k.begun ≤ k.gates ∧ (∀ u, k.tailOf t (k.clear [φ, φ']) 0 (rest ++ u) = k.tailOf t (k.current :: more) (k.begun - 1) (loc ++ u)) ∧
  k.Phase t due more loc
def At (due : Prop) (v : List Reply) : Prop := match k.stage with
  | .top => v = [] ∧ k.begun = 0 ∧ k.alive = k.clear []
  | .fetch 0 | .shift 0 => v = [.tops k.tops] ∧ k.begun = 0 ∧ k.alive = k.clear []
  | .mark 0 => (∃ x, v = [.tops k.tops, .shifts x]) ∧ k.begun = 0 ∧ k.alive = k.clear []
  | .fetch 1 | .shift 1 => ∃ x φ, v = [.tops k.tops, .shifts x, .marks φ] ∧ k.begun = 0 ∧ k.alive = k.clear [φ] ∧ k.alive ≠ []
  | .mark 1 => ∃ x φ x', v = [.tops k.tops, .shifts x, .marks φ, .shifts x'] ∧ k.alive = k.clear [φ] ∧ k.alive ≠ [] ∧
      if k.minds.length = 1 then k.begun = 1 ∧ k.current = 0 else k.begun = 0
  | .fetch _ | .shift _ | .mark _ => False
  | _ => k.Late t due v
structure Seen (due : Prop) (v : List Reply) : Prop where
  valid : k.p.Valid
  hints : k.limits.hints.val = 55
  gates : 0 < k.gates
  long : ∀ x ∈ k.minds, x.w1.length = 1536
  small : k.stage ≠ .top → ∀ a < k.minds.length, Residues 16 1536 k.minds[a]!.w1
  stage : k.At t due v
end Core

namespace Model
variable {t : List ℕ} {k : Core} {due : Prop} {v : List Reply}
theorem current_lt {more} (h : k.alive = k.current :: more) : k.current < k.minds.length := by
  have : k.current ∈ k.alive := by simp [h]
  exact List.mem_range.1 (List.mem_filter.1 this).1

/-- What a count that has not closed says in the words of the model. -/
theorem counted_cases (hp : k.p.Valid) (hw : Residues 16 1536 k.minds[k.current]!.w1) (h : k.Counted t) :
    let (B, W, e, V) := ((k.p.model.setting.B : ℤ), k.tops k.current, k.es t k.current, ExactSeeds.lift (vector q 6 k.v))
    ¬ Shut B W e V ∧ (Decided B W e V ∧ k.count = .decided ∨ ¬ Decided B W e V ∧
      k.count = .band (sure B W e V).card ((doubtList k.p.range W e (vector q 6 k.v)).map (·.val))) := by
  obtain ⟨hv, he, hc, ne⟩ := h
  have := tally_cases hp hv hw (k.es t k.current)
  rw [he] at hc
  simp only at this
  rw [← hc] at this
  simp only [Core.tops]
  split_ifs at this with h1 h2
  · exact (ne this).elim
  · exact ⟨h1, .inl ⟨h2, this⟩⟩
  · exact ⟨h1, .inr ⟨h2, this⟩⟩

variable [X : Engine]
theorem short_eq (s : Script) : s.short = s.core.short := by
  unfold Script.short Core.short; exact decide_eq_decide.2 (by simp [Script.single, Script.core])
theorem lead_eq (s : Script) : s.lead = s.core.lead s.Due := by
  unfold Script.lead Core.lead
  rw [short_eq]
  rw [show s.core.stage = s.stage from rfl]
  rcases s.stage with _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;> rfl
theorem es_eq (s : Script) : s.shiftsOf t = s.core.es t := funext fun a => by simp only [shiftsOf, Core.es, mind_get]; rfl
omit X in
theorem unmarked_eq {N} {r : RunReq N} (h1 : r.attempts.length = k.minds.length) (φ) : unmarked r φ = k.clear φ := by
  simp only [unmarked, h1, Core.clear]; exact List.filter_congr fun _ _ => by simp
omit X in
theorem step_late {r : RunReq k.p.model.N} (h1 : r.attempts.length = k.minds.length) (h2 : r.gates.length = k.gates) x φ x' φ' rest :
    ExactSeeds.step k.p.model r (k.es t) (.tops k.tops :: .shifts x :: .marks φ :: .shifts x' :: .marks φ' :: rest) =
      k.tailOf t (k.clear [φ, φ']) 0 rest := by
  have : k.p.model.short r = k.short := by
    rw [Bool.eq_iff_iff]; simp [ExactSeeds.Profile.short, Core.short, h1, Profile.model]
  simp only [ExactSeeds.step, Core.tailOf, h2, this, unmarked_eq h1]

/-- At its view, the stage is the step of the model. -/
theorem step_eq {s : Script} (hp : s.p.Valid) (h : s.core.Seen t s.Due v) (r : RunReq s.p.model.N)
    (h1 : r.attempts.length = s.tries.length) (h2 : r.gates.length = s.gates) :
    ExactSeeds.step s.p.model r (s.shiftsOf t) v = s.stepOf := by
  have h1' : r.attempts.length = s.core.minds.length := by simpa [Script.core] using h1
  have un : ∀ φ, unmarked r φ = s.core.clear φ := unmarked_eq h1'
  have late : s.core.Late t s.Due v → ExactSeeds.step s.p.model r (s.shiftsOf t) v = s.stepOf := by
    rintro ⟨x, φ, x', φ', rest, more, loc, rfl, ha, b0, b1, hT, ph⟩
    rw [es_eq]
    refine (step_late (k := s.core) h1' h2 ..).trans ?_
    have hT := hT []
    simp only [List.append_nil] at hT
    rw [hT]
    have hg : s.core.begun - 1 < s.core.gates := by omega
    have hw := fun e => h.small e _ (current_lt ha)
    unfold Core.Phase at ph
    unfold stepOf
    rw [short_eq, show s.current = s.core.current from rfl, show s.begun = s.core.begun from rfl]
    change match s.stage with | .check 1 | .low => _ | .check 2 => _ | .band => _ | .check 3 => _ | .release => _ | _ => _ at ph
    split at ph
    · next e =>
      subst ph
      simp only [e, Core.lead, show s.core.stage = _ from e, Core.tailOf]
      cases hs : s.core.short
      · by_cases d : s.Due
        · simp only [d]; simpa using (tail_tick hg).trans rfl
        · simp only [d]; simpa using (tail_nil (sh := false) hg).trans rfl
      · simpa using (tail_nil (sh := true) hg).trans rfl
    · next e => subst ph; simp only [e, Core.lead, show s.core.stage = _ from e]; exact tail_pre hg
    · next e =>
      obtain ⟨rfl, c⟩ := ph
      simp only [e]
      exact tail_second hg (counted_cases hp (hw (by simp [Script.core, e])) c).1
    · next e =>
      obtain ⟨rfl, c, sure, d, hc⟩ := ph
      obtain ⟨n1, ⟨_, n2⟩ | ⟨n2, n3⟩⟩ := counted_cases hp (hw (by simp [Script.core, e])) c
      · rw [hc] at n2; cases n2
      · simp only [e]
        refine (tail_band hg n1 n2).trans ?_
        refine congrArg _ (Finset.ext fun i => ?_)
        simp only [doubts, show s.count = _ from n3, doubtList, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map_of_injective Fin.val_injective, Finset.mem_sort]
        rw [show s.core.p = s.p from rfl, range_eq hp]
    · next e => simp only [e]; exact ph.1
    · next e => simp only [e]; exact ph
    · exact ph.elim
  have st := h.stage
  unfold Core.At at st
  change match s.stage with
    | .top => _ | .fetch 0 | .shift 0 => _ | .mark 0 => _ | .fetch 1 | .shift 1 => _ | .mark 1 => _ | .fetch _ | .shift _ | .mark _ => _
    | _ => _ at st
  split at st
  all_goals try exact st.elim
  all_goals try exact late st
  all_goals rename_i e
  · rw [st.1]; simp [stepOf, e, ExactSeeds.step]
  · rw [st.1]; simp [stepOf, e, ExactSeeds.step]
  · rw [st.1]; simp [stepOf, e, ExactSeeds.step]
  · obtain ⟨⟨x, rfl⟩, _⟩ := st; simp [stepOf, e, ExactSeeds.step]
  · obtain ⟨x, φ, rfl, _, a1, a2⟩ := st; simp [stepOf, e, ExactSeeds.step, un, ← a1, a2]
  · obtain ⟨x, φ, rfl, _, a1, a2⟩ := st; simp [stepOf, e, ExactSeeds.step, un, ← a1, a2]
  · obtain ⟨x, φ, x', rfl, a1, a2, _⟩ := st; simp [stepOf, e, ExactSeeds.step, un, ← a1, a2]

end Model
end Refine.Yedoma.Sign
