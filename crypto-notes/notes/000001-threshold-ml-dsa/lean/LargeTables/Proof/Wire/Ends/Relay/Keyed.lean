import LargeTables.Proof.Wire.Ends.Relay.Book

/-! # A book with a key has asked for it -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Shares)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}

def Keyed (B : Book p) : Prop := B.key ≠ none → B.keyed
theorem leaves_seq {X α β : Type} {Y : X → Type} {P : β → Prop} (c : Prog X Y α) {k : α → Prog X Y β} (h : ∀ a, Leaves P (k a)) : Leaves P (c >>= k) := by
  induction c with
  | ret a => exact h a
  | draw l f ih => exact ih
  | ask x f ih => exact ih
theorem act_keyed (B : Book p) (k) (x : Call p) : Leaves (fun o => o.2.keyed = B.keyed) (B.act C Q k x) := by
  cases x <;> simp only [act]
  case number j n toss =>
    cases B.lists j n with
    | none => exact rfl
    | some o =>
      simp only [Option.elim]
      split_ifs
      · refine leaves_seq _ fun picks => ?_
        split_ifs
        · exact rfl
        · generalize Book.records _ n = ρ
          cases ρ with
          | none => exact rfl
          | some r => exact leaves_seq _ fun _ => rfl
        · generalize Book.records _ n = ρ
          cases ρ <;> exact rfl
      · exact rfl
  case release j n numbers count =>
    show _ = _
    cases B.next j n numbers count with
    | none => rfl
    | some o =>
      simp only [Option.elim]
      generalize Book.records _ n = ρ
      cases ρ <;> dsimp only <;> split_ifs <;> rfl
  case ask n =>
    cases B.records n with
    | none => exact rfl
    | some r =>
      simp only [Option.elim]
      split
      · split_ifs
        · exact fun _ => rfl
        · exact rfl
      · exact rfl
  case spend j y => show _ = _; dsimp only; split <;> rfl
  all_goals first | exact rfl | exact fun _ => rfl | (split_ifs <;> first | exact rfl | exact fun _ => rfl)
theorem step_keyed {B : Book p} (h : Keyed B) (x : Call p) : Leaves (fun o => Keyed o.2) (Book.step C Q x B) := by
  cases e : B.key with
  | some k =>
    simp only [Book.step, e]
    have := act_keyed (C := C) (Q := Q) B k x
    generalize B.act C Q k x = c at this
    induction c with
    | ret a => exact fun _ => (this : _ = _) ▸ h (by simp [e])
    | draw l f ih => exact fun b => ih b (this b)
    | ask z f ih => exact fun b => ih b (this b)
  | none =>
    cases x <;> simp only [Book.step, e] <;> try exact h
    split_ifs
    · exact h
    · exact fun _ _ => trivial
theorem still_keyed {B : Book p} (h : Keyed B) (x : Call p) : Keyed (still C Q B x) := by
  have := step_keyed (C := C) (Q := Q) h x
  unfold still
  split
  · next r e => rw [e] at this; exact this
  · exact h
theorem keyed_host {s : State R} (h : Keyed s.desk.book) (x) (B : Rec R) :
    Wp C (fun _ _ => True) (fun _ _ _ => True) (outerHost g C C' Q ν key x s) B fun r _ => Keyed r.2.desk.book := by
  have bk {x r} (e : r ∈ (booked g C Q s.desk x).support) : Keyed r.2.book := by
    obtain ⟨u, hu, rfl⟩ := Always.of_booked e; exact lawWith_leaves (step_keyed h x) _ u hu
  have ak {x r} (e : r ∈ (asks g C Q key s x).support) : Keyed r.2.desk.book := by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e; exact lawWith_leaves (step_keyed h x) _ u hu
  rcases x with z | x
  · exact h
  cases x with
  | key => exact fun _ e => ak e
  | share y => show Keyed _; dsimp only; split_ifs <;> exact h
  | make y => exact fun _ e => ak e
  | hold j y =>
    show Keyed _; dsimp only; split_ifs
    · exact still_keyed h _
    · exact h
  | move x =>
    cases x with
    | hash z => exact ⟨trivial, fun _ _ => h⟩
    | commit j a =>
      refine Wp.ite_iff.2 ⟨fun _ => ?_, fun _ => h⟩
      have c : Keyed (s.desk.commits j a).book := by simp only [Desk.commits]; split_ifs <;> exact h
      exact Wp.ite_iff.2 ⟨fun _ => ⟨trivial, fun _ _ => c⟩, fun _ _ _ => ⟨trivial, fun _ _ => c⟩⟩
    | release j n numbers count π =>
      refine Wp.elim_iff.2 ⟨fun _ => h, fun o _ => ?_⟩
      have c (ok : Prop) (B' : Rec R) := Wp.ite_iff (C := C) (P := fun _ _ => True) (ok := fun _ _ _ => True) (B := B') (c := ok)
        (D := (fun u => ((some ⟨.release o.view, u⟩ : Option (Message R)), s.onBook (still C Q s.desk.book (.release j n numbers count)))) <$>
          post (.send j (.release o.view) (s.listJob key o.view.list) o.chals)) (D' := pure (none, s)) (Φ := fun r _ => Keyed r.2.desk.book) |>.2
        ⟨fun _ => ⟨trivial, fun _ _ => still_keyed h _⟩, fun _ => h⟩
      exact Wp.ite_iff.2 ⟨fun _ => ⟨trivial, fun r _ => c r _⟩, fun _ => c True _⟩
    | «show» j n i k =>
      refine Wp.elim_iff.2 ⟨fun _ => h, fun v _ => ⟨trivial, fun r _ => ?_⟩⟩
      show Keyed _; dsimp only; split_ifs <;> exact h
    | late x =>
      cases x with
      | plus κ l i => exact fun _ e => bk e
      | list j l => exact fun r e => Wp.ite_iff.2 ⟨fun _ => ⟨trivial, fun _ _ => bk e⟩, fun _ => bk e⟩
      | number j n t => exact fun r e => Wp.elim_iff.2 ⟨fun _ => bk e, fun _ _ => ⟨trivial, fun _ _ => bk e⟩⟩
      | take j a w =>
        show Keyed _; dsimp only; split_ifs
        · exact still_keyed h _
        · exact h
      | close | spend | restart => exact still_keyed h _
      | _ => exact h

end LargeTables.Wire.Ends.Relay
