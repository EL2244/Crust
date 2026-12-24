import MoulinCores.Proof.Engine.First.SendsMoves

/-! # A step after the message on the books and desks of the first kind -/
noncomputable section
namespace MoulinCores.Run.Sends
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame Over Core Client AfterMessage
open Wire.First (Lot Label Tag Twin Named tagKey tagOf testing)
variable [D : Draws] {p : Profile} {R : Wire.Rings p} (C : Finset p.Party) {x : MoulinCores.Call p}

omit D in
theorem note_desk (W : Wire.First.Desk R) (hx : Late x) (a b B r) : (W.note a b B x r).1 = { W with book := B, tested := (W.note a b B x r).1.tested } := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | exact hx.elim | rfl | skip
  cases x <;> first | exact hx.elim | (cases r <;> rfl)
omit D in
theorem note_tested (W : Wire.First.Desk R) (W' : Wire.Desk R) (h : W'.tested = W.tested) (a b a' b' B B' r) :
    (W'.note a' b' B' x r).1.tested = (W.note a b B x r).1.tested := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact h
  cases x <;> cases r <;> first | exact h | exact congrArg (insert _) h
theorem note_graft (W W' : Wire.First.Desk R) (a b B B' r) : (W'.note a b (graft B B') x r).2 = (W.note a b B x r).2 ∧
    testing (graft B B') x r = testing B x r := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact ⟨rfl, rfl⟩
  cases x <;> cases r <;> exact ⟨rfl, rfl⟩
variable (W : Wire.First.Desk R) (a b) (B : Book p) (c : Chal)
/-- The state in which a message leaves. -/
def From (B : Book p) (j : p.Party) : Label R → Prop
  | .top n _ => ∃ v, B.phase j n = some (.topped, v)
  | .stage n t v => B.phase j n = some (.after t, v)
  | .open n v => B.releases n j = some v
  | .answer .. => False
theorem sends_from {j l} (e : (W.note a b (effect C B c x).2 x (effect C B c x).1).2 = some (j, l)) : From (effect C B c x).2 j l := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try (simp [Wire.First.Desk.note] at e; done)
  generalize h : effect C B c (.act n x) = o at e ⊢
  obtain ⟨r, B'⟩ := o
  cases x <;> rcases r with _ | r <;> try (simp [Wire.First.Desk.note] at e; done)
  case top.some i j' msg =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    simp only [effect] at h
    split at h
    · simp only [acted] at h
      split_ifs at h <;> cases h <;> exact ⟨_, (phase_set ..).trans (if_pos ⟨rfl, rfl⟩)⟩
    · cases h
  case open.some i j' κ =>
    simp only [Wire.First.Desk.note] at e
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); assumption
    · cases e
  case release.some i j' =>
    obtain ⟨v, h, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h
/-- A signer comes to stand after a stage by the message of this stage alone. -/
theorem after_from {j n t v} (e : (effect C B c x).2.phase j n = some (.after t, v)) :
    B.phase j n = some (.after t, v) ∨ (W.note a b (effect C B c x).2 x (effect C B c x).1).2 = some (j, .stage n t v) := by
  have set {B' : Book p} {l m u} (h : B'.phase = (B.setPhase l m u).phase) (e : B'.phase j n = some (.after t, v)) (hu : u ≠ some (.after t, v)) :
      B.phase j n = some (.after t, v) := by
    rw [h, phase_set] at e
    split_ifs at e
    exacts [absurd e hu, e]
  rcases x with _ | _ | ⟨m, x⟩ | ⟨l, y⟩ | l <;> try exact .inl e
  · by_cases op : ∃ i l κ, x = .open i l κ
    · obtain ⟨i, l, κ, rfl⟩ := op
      have two : effect C B c (.act m (.open i l κ)) = (none, B) ∨ ∃ r u, (effect C B c (.act m (.open i l κ))).1 = some r ∧
          (effect C B c (.act m (.open i l κ))).2.phase = (B.setPhase l (m, i) u).phase := by
        simp only [effect]
        split
        swap
        · exact .inl rfl
        simp only [acted]
        split
        · split_ifs <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
        · exact .inl rfl
      rcases two with z | ⟨r, u, z, z'⟩
      · rw [z] at e; exact .inl e
      by_cases w : j = l ∧ n = (m, i)
      · obtain ⟨rfl, rfl⟩ := w
        exact .inr (by simp only [z, Wire.First.Desk.note, e])
      · rw [z', phase_set, if_neg w] at e; exact .inl e
    refine .inl ?_
    simp only [effect] at e
    split at e
    swap
    · exact e
    cases x <;> simp only [acted] at e <;> try exact e
    case top => split_ifs at e <;> first | exact e | exact set rfl e (by simp)
    case hear =>
      split at e
      · dsimp only at e; split_ifs at e <;> exact set rfl e (by simp)
      · exact e
    case «open» => exact (op ⟨_, _, _, rfl⟩).elim
    case tell =>
      split at e
      · dsimp only at e; split_ifs at e <;> exact set rfl e (by simp)
      · exact e
    case release =>
      split at e
      · split_ifs at e <;> first | exact e | exact set rfl e (by simp)
      · exact e
    case close => exact set rfl e (by simp)
  · simp only [effect] at e
    split at e <;> first | exact .inl e | exact .inl (set rfl e (by simp))
  · by_cases z : j = l
    · subst z; simp [effect] at e
    · exact .inl (by simpa [effect, z] using e)
/-- Check follows the last stage. -/
theorem testing_from (hB : ∀ a j, B.opens a p.last j ≠ none → Ended B j a) {j n v}
    (e : testing (effect C B c x).2 x (effect C B c x).1 = some (n, j, v)) : ∃ v₀, B.phase j n = some (.after p.last, v₀) := by
  rcases x with _ | _ | ⟨m, x⟩ | _ | _ <;> try (simp [testing] at e; done)
  generalize h : effect C B c (.act m x) = o at e ⊢
  obtain ⟨r, B'⟩ := o
  cases x <;> rcases r with _ | r <;> try (simp [testing] at e; done)
  obtain ⟨u, z, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  simp only [effect] at h
  split at h
  swap
  · cases h
  simp only [acted] at h
  split at h
  swap
  · cases h
  rename_i w
  have o : B'.opens = B.opens := by split_ifs at h <;> cases h <;> rfl
  rcases hB _ _ (by rw [← o]; exact fun y => nomatch z.symm.trans y) _ _ w with y | y <;> cases y
  exact ⟨_, w⟩
theorem made_effect : (effect C B c x).2.made = B.made := by
  have := congrArg (·.2.made) (effect_graft C x B B c)
  exact this

end MoulinCores.Run.Sends
