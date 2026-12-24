import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterObey
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterReply
-- A copy of `MoulinUnaided.Proof.EngineWitness.EnterRoll`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}

theorem play_roll {l : List (Party G)} (hl : l.Nodup) (d : β) (f : ℕ → Party G → Relay F β) (I : ℕ → World G × Tossed G → Prop)
    (Q : ℕ → β → World G × Tossed G → Prop) (step : ∀ c j st, l[c]? = some j → I c st → ∃ y st', Can H U base coins ρ s (f c j) st y st' ∧
      I (c + 1) st' ∧ Q c y st' ∧ ∀ c' < c, ∀ y', Q c' y' st → Q c' y' st') {st} (h0 : I 0 st) :
    ∃ r st', Can H U base coins ρ s (roll l d f) st r st' ∧ I l.length st' ∧ ∀ c j, l[c]? = some j → Q c (r j) st' := by
  have aux : ∀ (l₂ : List (Party G)) n st, (∀ k, l₂[k]? = l[n + k]?) → n + l₂.length = l.length → I n st → ∃ ys st',
      Can H U base coins ρ s ((l₂.zipIdx n).mapM fun x => f x.2 x.1) st ys st' ∧ I l.length st' ∧
      ys.length = l₂.length ∧ (∀ k y, ys[k]? = some y → Q (n + k) y st') ∧ ∀ c' < n, ∀ y', Q c' y' st → Q c' y' st' := by
    intro l₂
    induction l₂ with
    | nil => exact fun n st _ hn h => ⟨[], st, can_pure _ _, by simpa using hn ▸ h, rfl, by simp, fun _ _ _ => id⟩
    | cons j l₂ ih =>
      intro n st hk hn h
      obtain ⟨y, st₁, h1, h2, h3, h4⟩ := step n j st (by simpa using (hk 0).symm) h
      obtain ⟨ys, st₂, g1, g2, g3, g4, g5⟩ := ih (n + 1) st₁ (fun k => by simpa [add_assoc, add_comm 1] using hk (k + 1))
        (by simp at hn; omega) h2
      refine ⟨y :: ys, st₂, ?_, g2, by simp [g3], fun k y' hy => ?_, fun c' hc y' hq => g5 c' (by omega) y' (h4 c' hc y' hq)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact h1.bind (g1.bind (can_pure _ _))
      · cases k with
        | zero => obtain rfl := Option.some.inj hy; exact g5 n (by omega) _ h3
        | succ k => simpa [add_assoc, add_comm 1] using g4 k y' (by simpa using hy)
  obtain ⟨ys, st', h1, h2, h3, h4, -⟩ := aux l 0 st (by simp) (by simp) h0
  refine ⟨_, st', h1.bind (can_pure _ _), h2, fun c j hj => ?_⟩
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := h4 c (ys[c]'(h3 ▸ hc)) (by simp)
  simpa [hl.idxOf_getElem, List.getD, h3, hc] using this

def echoAt (t : Moulin.Engine.Task G) (n : ℕ) (j : Party G) (i : ℕ) : Option Echo :=
  if i = 1 then some .one else if t.to.isSome ∧ i = 2 then some .four
  else if j ∈ t.old ∧ i = n + 3 then some .two else if j ∈ t.old ∧ i = n + 5 then some .three else none
theorem echoAt_spec {t : Moulin.Engine.Task G} {n j i e} (h : echoAt t n j i = some e) : ∀ j' ∈ e.senders t, echoAt t n j' i = some e := by
  unfold echoAt at h ⊢
  by_cases h1 : i = 1
  · rw [if_pos h1] at h; cases h; exact fun _ _ => if_pos h1
  rw [if_neg h1] at h
  by_cases h2 : t.to.isSome ∧ i = 2
  · rw [if_pos h2] at h; cases h; exact fun _ _ => by rw [if_neg h1, if_pos h2]
  rw [if_neg h2] at h
  by_cases h3 : j ∈ t.old ∧ i = n + 3
  · rw [if_pos h3] at h; cases h; exact fun _ hj => by rw [if_neg h1, if_neg h2, if_pos ⟨hj, h3.2⟩]
  rw [if_neg h3] at h
  split at h
  · rename_i h4
    cases h
    exact fun _ hj => by rw [if_neg h1, if_neg h2, if_neg fun h => h3 ⟨h4.1, h.2⟩, if_pos ⟨hj, h4.2⟩]
  · cases h
theorem echoAt_one {t : Moulin.Engine.Task G} {n j i} : echoAt t n j i = some .one ↔ i = 1 :=
  ⟨fun h => by unfold echoAt at h; split_ifs at h <;> simp_all, fun h => if_pos h⟩
theorem echoAt_four {t : Moulin.Engine.Task G} {n j i} (h : echoAt t n j i = some .four) : i = 2 := by
  unfold echoAt at h; split_ifs at h <;> simp_all
theorem obeys_crew {D : Scene G} {n} (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) {j} (hj : j ∈ D.t.old ∪ D.t.new) :
    Obeys (j ∈ D.t.old) (crew D j) ((List.range' 0 (n + 7)).map (echoAt D.t n j)) Keeps := by
  unfold crew
  by_cases ho : j ∈ D.t.old
  · rw [if_pos ho, liftM_eq]
    refine obeys_lift (Quiet.drawn j) fun x => ?_
    convert obeys_member ho D hL hP j x using 1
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

theorem Deaf.apply {old e} {k : Got G → β} (h : Deaf old e k) (r : Got G) {x c} (hx : e = some .one → x = r.given)
    (hc : old → e ≠ none → e ≠ some .four → c = r.coin) : k { r with given := x, coin := c } = k r := by
  have h1 : k { r with given := x, coin := c } = k { r with coin := c } := by
    by_cases he : e = some .one
    · rw [hx he]
    · exact h.1 he { r with coin := c } x
  rw [h1]
  by_cases hd : ¬ old ∨ e = none ∨ e = some .four
  · exact h.2 hd r c
  · rw [hc (by tauto) (by tauto) (by tauto)]
variable {t : Moulin.Engine.Task G} {L : Layout G} {m m' : Party G → Body G}
theorem cells_congr (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : cells t m = cells t m' := by
  funext p
  unfold cells
  rw [sum_congr rfl fun j hj => by rw [h j (mem_union_left _ hj)]]
theorem common_congr (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : common t L m = common t L m' := by
  have ho : ∀ j ∈ t.old, m j = m' j := fun j hj => h j (mem_union_left _ hj)
  unfold common sums
  rw [cells_congr h, sum_congr rfl fun j hj => congrArg Body.ring (ho j hj), sum_congr rfl fun j hj => congrArg Body.pr (ho j hj),
    sum_congr rfl fun j hj => congrArg Body.y (h j (mem_union_right _ hj)),
    sup_congr rfl fun j hj => congrArg (·.vals.length) (ho j hj)]
  congr 2
  funext i
  exact sum_congr rfl fun j hj => by simp only [ho j hj]
theorem held_congr (h : ∀ j ∈ t.old ∪ t.new, m j = m' j) : held t L m = held t L m' := by
  unfold held
  rw [cells_congr h]
end MoulinUnaided.Engine.Witness.Enter
