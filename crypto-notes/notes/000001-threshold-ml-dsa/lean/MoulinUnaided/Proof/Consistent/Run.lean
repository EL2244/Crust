import MoulinUnaided.Statement.Consistent
import MoulinUnaided.Proof.Second.Top
import MoulinUnaided.Proof.Consistent.Core
import MoulinUnaided.Proof.Many.Cells
/-! # Two more facts along a run of the middle game -/
noncomputable section
namespace MoulinUnaided.Middle
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets leaves_seq leaves_map leaves_true fix_leaves leaves_pure)
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {α β : Type}

section
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α}
theorem leaves_via (h : Leaves P p) (k : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via k) := by
  induction p with
  | ret => exact h
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_seq _ fun r => ih r (h r)
theorem leaves_fst (h : Leaves P p) (k : (z : Z) → σ → Prog Z' V' (V z × σ)) (s : σ) : Leaves (P ·.1) (p.serve k s) := by
  induction p generalizing s with
  | ret => exact h
  | draw d f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_seq _ fun r => ih r.1 (h r.1) r.2
end
/-- A step that notes a key stores a share under it. -/
def Backed (notes : List (Note τ)) (m : Machine) : Prop := ∀ k, .key k ∈ notes → ∃ o x, m.stored o = some x ∧ x.hold.key = k
theorem backed_store {n sid x} {m : Machine} : Backed [.key x.hold.key] (m.store n sid x) := fun _ h => by
  cases List.mem_singleton.1 h; exact ⟨sid, x, update_self .., rfl⟩
theorem backed_born {n sid k c a b d} {m : Machine} : Backed [.key k] (m.store n sid ⟨⟨k, c⟩, a, b, d⟩) := backed_store (x := ⟨⟨k, c⟩, a, b, d⟩)
theorem backed_nil {m : Machine} : Backed [] m := nofun
theorem backed_release {y} {m : Machine} : Backed [.release y] m := fun _ h => by simp at h
theorem backed_sig {l : List Sig} {m : Machine} : Backed (l.map .signature) m := fun _ h => by simp at h
attribute [local irreducible] pick digest accepts in
theorem step_backed (i n : ℕ) (m : Machine) (x) : Leaves (fun r => Backed r.1.2 r.2) (m.step i n x) := by
  have keying (m : Machine) (sid t L) : Leaves (fun r => Backed r.1.2 r.2) (m.keying i n sid t L) := by
    unfold Machine.keying Machine.given
    split
    all_goals repeat' first | exact backed_nil | exact leaves_pure backed_born | refine leaves_seq _ fun _ => ?_ | dsimp only | split
  have batch (m : Machine) (sid t o h L) : Leaves (fun r => Backed r.1.2 r.2) (m.batch i n sid t o h L) := by
    unfold Machine.batch Machine.given
    split
    all_goals repeat' first | exact backed_nil | refine leaves_seq _ fun _ => ?_ | dsimp only | split
  have online (m : Machine) (sid a msg c L) : Leaves (fun r => Backed r.1.2 r.2) (m.online i n sid a msg c L) := by
    unfold Machine.online
    cases m.loaded sid; · exact backed_nil
    repeat' first | exact backed_nil | exact leaves_pure backed_release | refine leaves_seq _ fun _ => ?_ | dsimp only | split
  cases x with
  | inl c =>
    simp only [Machine.step]; unfold Machine.start
    split
    case h_4 old _ _ => cases m.stored old; exacts [backed_nil, leaves_seq _ fun _ => by split; exacts [batch .., backed_nil]]
    all_goals repeat' first | exact backed_nil | exact keying .. | exact online .. | refine leaves_seq _ fun _ => ?_ | split
  | inr y =>
    simp only [Machine.step]
    split
    · exact keying ..
    · unfold Machine.join Machine.given
      split
      all_goals repeat' first | exact backed_nil | exact leaves_pure backed_born | refine leaves_seq _ fun _ => ?_ | dsimp only | split
    · exact batch ..
    · exact online ..
    · unfold Machine.gather
      repeat' first | exact backed_nil | exact leaves_pure backed_sig | refine leaves_seq _ fun _ => ?_ | dsimp only | split
    · exact backed_nil
/-- On zero values, the shares of a batch sum to zero. -/
def Zeroed (bad : ℕ → Prop) (b : Prep) : Prop := ∀ sid f, b.drawn sid = some f → ∃ t N, b.named sid = some (t, N) ∧
  (f (t.lead bad)).batch + ∑ j ∈ t.S.erase (t.lead bad), N.batch j + N.batch none = 0
theorem zeroed_answer (c y) (z : Prep × Secrets) (h : Zeroed bad z.1) : Leaves (fun r => Zeroed bad r.2.1) (Prep.answer Q bad (draw bad) c y z) := by
  obtain ⟨b, u⟩ := z
  cases y with
  | name sid t N =>
    have : Zeroed bad (b.name Q bad sid t N) := fun o f e => by
      obtain ⟨t', N', a, z⟩ := h o f ((name_same b sid t N).1 ▸ e)
      exact ⟨t', N', (name_grows b u sid t N).1 _ _ a, z⟩
    cases c <;> exact this
  | fetch sid t new =>
    cases c with
    | none => exact h
    | some i =>
      have give {f} (e : ∃ t N, b.named sid = some (t, N) ∧ (f (t.lead bad)).batch + ∑ j ∈ t.S.erase (t.lead bad), N.batch j + N.batch none = 0) :
          Zeroed bad (b.give i sid new f) := fun o f' d => by
        by_cases c : o = sid
        · subst c; simp only [Prep.give, update_self] at d; cases d; exact e
        · exact h o f' ((update_of_ne c ..).symm.trans d)
      simp only [Prep.answer]
      cases e : b.may bad i sid t new with
      | none => exact h
      | some N =>
        cases d : b.drawn sid with
        | some f => exact give (h _ _ d)
        | none =>
          have z (x) : Zeroed bad (b.give i sid new (deliver bad t N ⟨0, 0, 0, 0⟩ x)) :=
            give ⟨t, N, (Many.may_some e).1, by simp only [deliver, if_true]; abel⟩
          cases t <;> exact fun _ _ => z _
theorem zeroed_ideal (c y) (z : Mid) (h : Zeroed bad z.1.1) : Leaves (fun r => Zeroed bad r.2.1.1) ((middle g Q).ideal bad c y z) := by
  obtain ⟨⟨b, u⟩, B⟩ := z
  rcases y with (y | y | y) | y
  · exact Leaves.map _ (zeroed_answer c y _ h)
  · cases y <;> (show Zeroed bad (ite _ _ _ : _ × Mid).2.1.1; split_ifs <;> exact h)
  · cases y <;> exact h
  · exact h
/-- What a move does to the log. -/
def Logs (c c' : Config (middle g Q)) : Prop := c'.log = c.log ∨ ∃ i n x o notes, ¬ c.log.Corrupt i ∧
  c'.log = c.log.add (.step i n x o notes) ∧ Backed notes (c'.state i)
theorem move_leaves {c : Config (middle g Q)} (e : c.log.Corrupt = bad) (h : Zeroed bad c.shared.1.1) (x) :
    Leaves (fun r => Zeroed bad r.2.shared.1.1 ∧ Logs c r.2) ((toMiddle g Q x).serve (model g Q).answer c) := by
  cases x <;> simp only [toMiddle] <;> erw [serve_call]
  · exact leaves_map _ fun _ => ⟨h, .inl rfl⟩
  all_goals rw [Model.answer, e]
  · rename_i i n x
    split_ifs with a
    swap; · exact ⟨h, .inl rfl⟩
    have one : Leaves (fun r => Backed r.1.2 r.2) ((middle g Q).step i n x () (c.state i)) :=
      Leaves.bind (leaves_via (leaves_via (step_backed i n _ x) _) _) fun ⟨⟨o, _⟩, _⟩ b => by cases o; exacts [b, fun _ => b]
    intro ()
    show Leaves _ (Prog.bind (Prog.serve ((middle g Q).link bad i) ((middle g Q).step i n x () (c.state i)) c.shared) _)
    refine Leaves.bind ((leaves_fst one _ _).and (Leaves.serve (B := fun z : Mid => Zeroed bad z.1.1) _ (fun y z h => ?_) _ _ h))
      fun r b => ⟨b.2, .inr ⟨i, n, x, _, _, e ▸ a.1, rfl, by simpa only [update_self] using b.1⟩⟩
    cases y; exacts [leaves_map _ fun _ => h, zeroed_ideal _ _ _ h]
  · rw [if_neg fun a => a.1]; exact ⟨h, .inl rfl⟩
  · split_ifs; exacts [Leaves.map _ ((zeroed_ideal (g := g) (Q := Q) _ _ _ h).mono fun _ a => ⟨a, .inl rfl⟩), ⟨h, .inl rfl⟩]
end MoulinUnaided.Middle
