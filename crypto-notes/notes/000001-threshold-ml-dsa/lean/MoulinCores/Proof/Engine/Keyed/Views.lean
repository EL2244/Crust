import MoulinCores.Statement.Engine.KeyedSecond
import MoulinCores.Proof.Engine.First.Owned

/-! # Second kind on keys: the noted views follow the book -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical Run.Frame AfterMessage
open MoulinCores.Wire (Label Desk Rings)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : SeedEngine.Sets p.Party p.f}

/-- The noted stage and view of a signer in a phase. The kit is zero before the last stage. -/
def Viewed (p : Profile) (noted : ℕ × View) : Phase → View → Prop
  | .after n, v => noted = (n, v) ∧ (n ≠ p.last → v.kit = 0)
  | .releasing, v => noted.2 = v
  | _, v => v.kit = 0
def Views (B : Book p) (view : Name → p.Party → ℕ × View) : Prop := ∀ j a s v, B.phase j a = some (s, v) → Viewed p (view a j) s v
/-- A step that sets one phase and at most one noted view. -/
theorem Views.set [Draws] {B B' : Book p} {view view'} (h : Views B view) {j a u} (e : B'.phase = (B.setPhase j a u).phase)
    (other : ∀ l b, ¬ (l = j ∧ b = a) → view' b l = view b l) (hu : ∀ s v, u = some (s, v) → Viewed p (view' a j) s v) : Views B' view' := by
  intro l b s v z
  rw [e, phase_set] at z
  split_ifs at z with w
  · obtain ⟨rfl, rfl⟩ := w; exact hu s v z
  · rw [other l b w]; exact h l b s v z
theorem noted_other (view : Name → p.Party → ℕ × View) (a j y) (l b) (w : ¬ (l = j ∧ b = a)) : update view a (update (view a) j y) b l = view b l := by
  by_cases e : b = a
  · subst e; rw [update_self, update_of_ne fun z => w ⟨z, rfl⟩]
  · rw [update_of_ne e]
variable {R : Rings p} (W : Desk R) (named marks)
/-- The message that is due after a step, with its request. -/
def due (B : Book p) (x : MoulinCores.Call p) (r : x.Reply) : Option ((p.Party × Label) × MoulinCores.Request p) :=
  (W.note named marks B x r).2.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·)
theorem step_track (t : Notes F C C') (x r l) : (t.step x r l).toTrack = t.toTrack ∧ (t.step x r l).keyed = t.keyed := by
  unfold Notes.step; split <;> exact ⟨rfl, rfl⟩
/-- The sender of a message that is due, the phase after an opening, and the marks. -/
theorem note_cases (B : Book p) (x : MoulinCores.Call p) (r : x.Reply) : match (W.note named marks B x r).2 with
    | none => (W.note named marks B x r).1.marks = W.marks
    | some (j, l) => sender x = some j ∧ match l with
      | .top .. => (W.note named marks B x r).1.marks = W.marks
      | .stage a s v => (W.note named marks B x r).1.marks = W.marks ∧ B.phase j a = some (.after s, v)
      | .release a v => x = .act a.1 (.release a.2 j) ∧
        (W.note named marks B x r).1.marks = update W.marks a (update (W.marks a) v (some ((W.marks a v).getD marks))) := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact rfl
  cases x <;> rcases r with _ | r <;> try first | exact rfl | exact ⟨rfl, rfl⟩ | exact ⟨rfl, rfl, rfl⟩
  rename_i i j κ
  simp only [Desk.note]
  rcases e : B.phase j (n, i) with _ | ⟨_ | _ | _ | s | _, v⟩ <;> first | exact rfl | exact ⟨rfl, rfl, e⟩ | trivial
variable [Draws]
theorem views_effect (t : Notes F C C') (B : Book p) (c : Chal) (x : MoulinCores.Call p) (h : Views B t.view) :
    Views (effect C B c x).2 (t.step x (effect C B c x).1 ((due W named marks (effect C B c x).2 x (effect C B c x).1).map (·.1.2))).view := by
  rcases x with _ | _ | ⟨n, x⟩ | ⟨l, y⟩ | l
  · exact h
  · exact h
  · simp only [effect]
    rcases B.key with _ | k
    · cases x <;> exact h
    rcases hr : B.requests[n]? with _ | r
    · cases x <;> exact h
    dsimp only
    cases x <;> simp only [acted] <;> try exact h
    case top i l msg => split_ifs <;> first | exact h | exact h.set rfl (fun _ _ _ => rfl) (by rintro _ _ ⟨⟩; rfl)
    case hear i l w =>
      split
      · next v e => split_ifs; exacts [h.set rfl (fun _ _ _ => rfl) (by rintro _ _ ⟨⟩; exact (h l (n, i) _ v e : v.kit = 0)), h.set (u := none) rfl (fun _ _ _ => rfl) nofun]
      · exact h
    case «open» i l κ =>
      split
      swap
      · exact h
      rename_i s v e
      by_cases w : (∀ b, p.stage b = s → B.held l (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → B.Free l r.crew (.kit κ))
      swap
      · rw [if_neg w]; exact h
      rw [if_pos w]
      simp only [due, Desk.note, Book.setPhase, update_self, Option.bind_some, Label.attempt, Book.mark, hr, Option.map_some, Notes.step]
      refine h.set (j := l) (a := (n, i)) rfl (noted_other _ _ _ _) ?_
      rintro _ _ ⟨⟩
      exact ⟨by simp only [update_self], fun z => by rw [if_neg z]; exact h _ _ _ _ e⟩
    case tell i l ψ D =>
      split
      swap
      · exact h
      rename_i s v e
      have := h _ _ _ _ e
      simp only [Notes.step, this.1]
      split_ifs with w₁ w₂ <;> refine h.set rfl (noted_other _ _ _ _) ?_
      · rintro _ _ ⟨⟩; simp only [Viewed, update_self]
      · rintro _ _ ⟨⟩; exact this.2 w₂
      · nofun
    case release i l =>
      split
      · split_ifs <;> first | exact h | exact h.set rfl (fun _ _ _ => rfl) nofun
      · exact h
    case close i l => exact h.set rfl (fun _ _ _ => rfl) nofun
  · simp only [effect]
    split <;> first | exact h | exact h.set rfl (fun _ _ _ => rfl) nofun
  · intro j a s v z
    by_cases w : j = l
    · subst w; simp [effect] at z
    · exact h j a s v (by simpa [effect, w] using z)
/-- A message has its request. -/
theorem due_some (B : Book p) (c : Chal) (x : MoulinCores.Call p) {j l}
    (e : (W.note named marks (effect C B c x).2 x (effect C B c x).1).2 = some (j, l)) (h : B.requests[l.attempt.1]? ≠ none) :
    due W named marks (effect C B c x).2 x (effect C B c x).1 ≠ none := by
  rw [due, e, Option.bind_some, (keeps_effect C B c x).requests]
  simpa using h

end MoulinCores.Run.Keyed
