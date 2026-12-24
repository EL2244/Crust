import MoulinUnaided.Carries.Proof.Honest.EnterObey
import MoulinUnaided.Carries.Proof.Honest.EnterReply
import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Proof.EngineWitness.EnterRoll
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}

theorem play_rollC {l : List (Party G)} (hl : l.Nodup) (d : β) (f : ℕ → Party G → Relay F β) (I : ℕ → World G × Tossed G → Prop)
    (Q : ℕ → β → World G × Tossed G → Prop) (step : ∀ c j st, l[c]? = some j → I c st → ∃ y st', CanC H U base coins ρ s (f c j) st y st' ∧
      I (c + 1) st' ∧ Q c y st' ∧ ∀ c' < c, ∀ y', Q c' y' st → Q c' y' st') {st} (h0 : I 0 st) :
    ∃ r st', CanC H U base coins ρ s (roll l d f) st r st' ∧ I l.length st' ∧ ∀ c j, l[c]? = some j → Q c (r j) st' := by
  have aux : ∀ (l₂ : List (Party G)) n st, (∀ k, l₂[k]? = l[n + k]?) → n + l₂.length = l.length → I n st → ∃ ys st',
      CanC H U base coins ρ s ((l₂.zipIdx n).mapM fun x => f x.2 x.1) st ys st' ∧ I l.length st' ∧
      ys.length = l₂.length ∧ (∀ k y, ys[k]? = some y → Q (n + k) y st') ∧ ∀ c' < n, ∀ y', Q c' y' st → Q c' y' st' := by
    intro l₂
    induction l₂ with
    | nil => exact fun n st _ hn h => ⟨[], st, can_pureC _ _, by simpa using hn ▸ h, rfl, by simp, fun _ _ _ => id⟩
    | cons j l₂ ih =>
      intro n st hk hn h
      obtain ⟨y, st₁, h1, h2, h3, h4⟩ := step n j st (by simpa using (hk 0).symm) h
      obtain ⟨ys, st₂, g1, g2, g3, g4, g5⟩ := ih (n + 1) st₁ (fun k => by simpa [add_assoc, add_comm 1] using hk (k + 1))
        (by simp at hn; omega) h2
      refine ⟨y :: ys, st₂, ?_, g2, by simp [g3], fun k y' hy => ?_, fun c' hc y' hq => g5 c' (by omega) y' (h4 c' hc y' hq)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact h1.bind (g1.bind (can_pureC _ _))
      · cases k with
        | zero => obtain rfl := Option.some.inj hy; exact g5 n (by omega) _ h3
        | succ k => simpa [add_assoc, add_comm 1] using g4 k y' (by simpa using hy)
  obtain ⟨ys, st', h1, h2, h3, h4, -⟩ := aux l 0 st (by simp) (by simp) h0
  refine ⟨_, st', h1.bind (can_pureC _ _), h2, fun c j hj => ?_⟩
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := h4 c (ys[c]'(h3 ▸ hc)) (by simp)
  simpa [hl.idxOf_getElem, List.getD, h3, hc] using this

theorem obeys_crewC {D : Scene G} {n} (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) {j} (hj : j ∈ D.t.old ∪ D.t.new) :
    Obeys (j ∈ D.t.old) (crewC D j) ((List.range' 0 (n + 7)).map (echoAt D.t n j)) Keeps := by
  unfold crewC
  by_cases ho : j ∈ D.t.old
  · rw [if_pos ho, liftM_eq]
    refine obeys_lift (Quiet.drawn j) fun x => ?_
    convert obeys_memberC ho D hL hP j x using 1
    rw [show n + 7 = 3 + (n + 4) by omega, ← List.range'_append_1, ← List.range'_append_1, List.map_append, List.map_append,
      show (List.range' (0 + 3) n).map (echoAt D.t n j) = List.replicate n none from List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        have := List.mem_range'_1.1 hi
        rw [echoAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩]
    simp [early, echoAt, List.range', ho, show 3 + n = n + 3 by omega]
  · have hn := (mem_union.1 hj).resolve_left ho
    obtain rfl := (hP.hand fun h => ho (h hn)).1
    have ht : D.t.to.isSome = true := by
      cases e : D.t.to with
      | none => simp [Task.new, e] at hn
      | some _ => rfl
    rw [if_neg ho, eq_false ho]
    convert obeys_newcomer j _ using 1
    simp [echoAt, List.range', ho, ht]

variable {t : Moulin.Engine.Task G} {L : Layout G} {m m' : Party G → Body G}
theorem carries_congr (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : carries t m = carries t m' := by
  funext p
  unfold carries
  rw [sum_congr rfl fun j hj => by rw [h j (mem_union_left _ hj)]]
theorem cells_congrC (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : cellsC t m = cellsC t m' := by
  funext p c
  unfold cellsC
  rw [carries_congr h, sum_congr rfl fun j hj => by rw [h j (mem_union_left _ hj)]]
theorem common_congrC (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : commonC t L m = commonC t L m' := by
  have ho : ∀ j ∈ t.old, m j = m' j := fun j hj => h j (mem_union_left _ hj)
  unfold commonC sums
  rw [cells_congrC h, sum_congr rfl fun j hj => congrArg Body.ring (ho j hj), sum_congr rfl fun j hj => congrArg Body.pr (ho j hj),
    sum_congr rfl fun j hj => congrArg Body.y (h j (mem_union_right _ hj)),
    sup_congr rfl fun j hj => congrArg (·.vals.length) (ho j hj)]
  congr 2
  funext i
  exact sum_congr rfl fun j hj => by simp only [ho j hj]
theorem held_congrC (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : heldC t L m = heldC t L m' := by
  unfold heldC
  rw [carries_congr h]
end MoulinUnaided.Engine.Witness.Enter
