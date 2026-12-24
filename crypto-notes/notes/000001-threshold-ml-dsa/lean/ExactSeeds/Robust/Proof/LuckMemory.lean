import ExactSeeds.Robust.Statement.Parties
import ExactSeeds.Robust.Proof.RulesParts
import ExactSeeds.SlotRuns.Proof.LuckMemory
/-! The rules on items and runs make no call, and most of them keep the values, the requests and the joins. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine
open ExactSeeds.Proof (leaves_bind leaves_then leaves_map leaves_mono)
open SlotRuns.Proof (quiet_then quiet_fold quiet_each quiet_several)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q : Type} {R : Q → Type} {o : Q → Bool} {cap : ℕ}
  {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {st st' st'' : State Γ (Held ρ)}

theorem quiet_go (A b r z n h) : ((trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s).go b r z n h).Calls o 0 :=
  quiet_then (quiet_several ..) fun _ => quiet_then (quiet_several ..) fun _ => quiet_then (quiet_several ..) fun _ =>
    .sample_bind fun _ => quiet_then (Prog.Calls.map (quiet_each fun _ => quiet_then (quiet_several ..) fun _ =>
      quiet_then (quiet_several ..) fun _ => quiet_then (quiet_several ..) fun _ => trivial)) fun _ => trivial
theorem quiet_settle (A r) (st : State Γ (Held ρ)) : (settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s) r st).Calls o 0 :=
  quiet_fold (fun _ _ => by split_ifs <;> trivial) _ _
theorem memory_calls_none (x) (st : State Γ (Held ρ)) :
    (memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s x st).Calls o 0 := by
  cases x
  all_goals
    simp only [memory, host, challenges_eq _ fun _ => rfl, pure_bind]
    repeat' first
      | exact trivial
      | exact (quiet_settle ..).map
      | exact quiet_then (quiet_go ..) fun _ => trivial
      | refine Prog.Calls.ite ?_ ?_
      | split

/-- The values, the requests of batches and who has joined them stay. -/
def Still (st st' : State Γ (Held ρ)) : Prop := st'.values = st.values ∧ (∀ b, reqOf st' b = reqOf st b) ∧
  ∀ j b, (st'.party j).joined b = none ↔ (st.party j).joined b = none
theorem Still.refl (st : State Γ (Held ρ)) : Still st st := ⟨rfl, fun _ => rfl, fun _ _ => .rfl⟩
theorem Still.trans (h : Still st st') (h' : Still st' st'') : Still st st'' :=
  ⟨h'.1.trans h.1, fun b => (h'.2.1 b).trans (h.2.1 b), fun j b => (h'.2.2 j b).trans (h.2.2 j b)⟩
theorem Still.joined {D b} (h : Still st st') : Joined D st' b → Joined D st b := fun ⟨r, e, c, k⟩ =>
  ⟨r, h.2.1 b ▸ e, c, fun j hj hc => mt (h.2.2 j b).2 (k j hj hc)⟩
theorem still_of {i p} (v : st'.values = st.values) (r : ∀ b, reqOf st' b = reqOf st b) (e : st'.party = update st.party i p)
    (h : ∀ b, p.joined b = none ↔ (st.party i).joined b = none) : Still st st' := ⟨v, r, fun j b => by
  rw [e]
  by_cases q : j = i
  · rw [q, update_self]; exact h b
  · rw [update_of_ne q]⟩
theorem reqOf_set {b B B'} (h : st.batches[b]? = some B) (e : st'.batches = st.batches.set b B') (q : B'.req = B.req) (c : ℕ) :
    reqOf st' c = reqOf st c := by
  unfold reqOf
  rw [e]
  by_cases k : b = c
  · subst k; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h]; simp [q]
  · rw [List.getElem?_set_ne k]
theorem still_settle (A r) (st : State Γ (Held ρ)) :
    Leaves (Still st) (settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s) r st) := by
  unfold settle
  generalize r.attempts = as
  induction as generalizing st with
  | nil => exact .refl _
  | cons x as ih =>
    rw [List.foldlM_cons]
    split_ifs
    · exact leaves_mono (ih { st with settled := update st.settled x (some r.msg), signed := r.msg :: st.signed }) fun _ h => h
    · exact ih _
/-- The asks to the rules that keep all this. -/
def Plain : Robust.Ask Γ ρ → Prop
  | .name _ | .join .. | .go .. | .top _ | .look .. | .audited .. => False
  | _ => True
theorem still_memory {x} (h : Plain x) (st : State Γ (Held ρ)) :
    Leaves (fun r => Still st r.2) (memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s x st) := by
  have put {i p} (h : ∀ b, p.joined b = none ↔ (st.party i).joined b = none) :
      Still st { st with party := update st.party i p } := still_of rfl (fun _ => rfl) rfl h
  have sets {st' : State Γ (Held ρ)} (k : Still st st') (r) (c : Prop) [Decidable c] : Leaves (fun r => Still st r.2)
      (if c then (Robust.Answer.done (ρ := ρ), ·) <$> settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ a.2 s) r st'
        else pure (.done, st')) := by
    split_ifs
    · exact leaves_map (still_settle ..) fun _ => k.trans
    · exact k
  cases x with
  | name | join | go | top | look | audited => exact h.elim
  | approve i msg => exact put fun _ => by rfl
  | spoil b =>
    simp only [memory, host]; split
    · rename_i e; exact ⟨rfl, reqOf_set e rfl rfl, fun _ _ => .rfl⟩
    · exact .refl _
  | verdict i b pass =>
    simp only [memory, host]; split
    · rename_i e'
      split_ifs with k
      · refine still_of rfl (reqOf_set e' rfl rfl) rfl fun c => ?_
        by_cases e : c = b
        · simp [Local.verdict, e, k.2.1]
        · simp [Local.verdict, e]
      · exact .refl _
    · exact .refl _
  | start i r =>
    simp only [memory, host]
    by_cases k : i ∉ G.corrupt ∧ MayStart st i r
    · rw [if_pos k]; exact sets (put fun _ => by rfl) _ _
    · rw [if_neg k]; exact .refl _
  | reply i n x =>
    simp only [memory, challenges_eq _ fun _ => rfl, pure_bind]; split
    · split
      · exact still_of rfl (fun _ => rfl) rfl fun _ => by rw [act_joined]
      · exact put fun _ => by rw [act_joined]
    · exact .refl _
  | audit i l =>
    simp only [memory, host]; split_ifs
    · exact put fun _ => by rfl
    · exact .refl _
  | closeRun i n =>
    simp only [memory, host]; split
    · split_ifs
      · exact put fun _ => by rfl
      · exact .refl _
    · exact .refl _
  | closeAttempt i y =>
    simp only [memory, host]; split_ifs
    · exact put fun _ => by rfl
    · exact .refl _
  | drop i k y =>
    simp only [memory, host]; split_ifs
    · exact put fun _ => by rfl
    · exact .refl _
  | restart i => exact put fun _ => by simp
/-- A join changes who has joined its own batch only. -/
theorem join_memory (i b) (st : State Γ (Held ρ)) :
    Leaves (fun r => r.2.values = st.values ∧ ∀ c ≠ b, Joined G.corrupt r.2 c → Joined G.corrupt st c)
      (memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s (.join i b) st) := by
  simp only [memory, host]; split
  · split_ifs
    · refine ⟨rfl, fun c n ⟨r, e, l, k⟩ => ⟨r, e, l, fun j hj hc => ?_⟩⟩
      have := k j hj hc
      by_cases q : j = i
      · subst q; simpa [n] using this
      · simpa [q] using this
    · exact ⟨rfl, fun _ _ => id⟩
  · exact ⟨rfl, fun _ _ => id⟩
end ExactSeeds.Robust.Proof.Setup.Luck
