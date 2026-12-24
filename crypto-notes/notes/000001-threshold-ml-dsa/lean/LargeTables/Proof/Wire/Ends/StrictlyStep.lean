import LargeTables.Proof.Wire.Ends.Loc
import LargeTables.Proof.Signer.Use.Keeps

/-! # Each step of the book but Reclaim keeps Loc, on any replies -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open LargeTables.Signer.Using (baseOf tossed Valid Lists Abides noRule)
variable {p : Profile} {C : Finset p.Party} {Q : ℕ} {D : Listing p → ℕ → Prop} {B : Book p}

theorem Loc.act (h : Loc C D B) (k : Public) {x : Call p} (hx : ∀ j n i, x ≠ .reclaim j n i) :
    Abides (noRule p) (fun o _ => Loc C D o.2) (B.act C Q k x) () := by
  have any {α : Type} (c : Code p α) {P : α → Unit → Prop} (e : ∀ a, P a ()) : Abides (noRule p) P c () := (Abides.any c ()).mono fun a _ _ => e a
  have note {B : Book p} (h : Loc C D B) (n r) : Loc C D (B.note n r) := h.grow rfl rfl rfl (fun _ e => e) fun _ e => e
  cases x with
  | key => exact h
  | nonce a | kit a | coin a =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => h, fun _ => any _ fun _ => h.grow rfl rfl rfl (Set.subset_insert ..) fun _ e => e⟩
  | commit a split =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => any _ fun _ => h.grow rfl rfl rfl (fun _ e => e) (Set.subset_insert ..), fun _ => h⟩
  | plus κ l i => simp only [Book.act, Abides.map_iff]; exact any _ fun _ => h
  | hold j y =>
    simp only [Book.act, Abides.pure_iff]
    by_cases e : j ∉ C ∧ y ∈ B.made ∧ B.mark j y = none
    · rw [if_pos e]
      exact h.fades (Fades.one h B.took ⟨e.1, e.2.1⟩ (by simp [e.2.2]) (by simp [e.2.2]) (by rintro a rfl; simp))
    · rw [if_neg e]; exact h
  | take j a w =>
    simp only [Book.act, Abides.pure_iff]
    split_ifs with e
    · exact h.fades (Fades.one h _ (h.honest j _ (by simp [e.1])) (by simp [e.1]) (by simp [e.1]) (by rintro a ⟨⟩ _; exact e.2))
    · exact h
  | list j l =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    refine ⟨fun e => ?_, fun _ => h⟩
    have t : Lists B j l := ⟨⟨e.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1⟩, e.2.1, e.2.2.2.2.2.1⟩
    exact ⟨fun _ => any _ fun _ => (h.list t).grow rfl rfl rfl (fun _ e => e) fun _ e => e, fun _ => h.list t⟩
  | number j n toss =>
    simp only [Book.act, Abides.elim_iff, Abides.ite_iff, Abides.seq_iff, Abides.pure_iff]
    refine ⟨fun _ => h, fun o ho => ⟨fun e => any _ fun picks => ⟨fun _ => h.fades (.close h ..), fun _ => ?_⟩, fun _ => h⟩⟩
    have h' := h.later ho (h.number_later ho e toss (picks.filterMap id))
    exact ⟨fun _ => h', fun r _ => ⟨fun _ => any _ fun _ => note h' .., fun _ => h'⟩⟩
  | release j n numbers count =>
    simp only [Book.act, Abides.pure_iff]
    cases e : B.next j n numbers count with
    | none => exact h
    | some o' =>
      obtain ⟨o, t, ho, -, a, -⟩ := h.next_later e
      have h₂ (B₁ : Book p) (h₁ : Loc C D B₁) : Loc C D ((B₁.records n).elim B₁ fun r => if B₁.Agreed C o'.view ∧ r.true ∧ o'.view.numbers = r.numbers.map (·.2) then
          B₁.note n { r with ready := o'.view.sent } else B₁) := by
        cases B₁.records n with
        | none => exact h₁
        | some r => dsimp only [Option.elim]; split_ifs; exacts [note h₁ .., h₁]
      replace h₂ := h₂ _ (h.later ho a)
      dsimp only [Option.elim] at h₂ ⊢
      split_ifs
      exacts [h₂, h₂.fades (.close h₂ ..)]
  | ask n =>
    simp only [Book.act, Abides.elim_iff, Abides.pure_iff]
    refine ⟨fun _ => h, fun r _ => ?_⟩
    split
    · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]; exact ⟨fun _ => any _ fun _ => note h .., fun _ => h⟩
    · exact h
  | reclaim j n i => exact (hx j n i rfl).elim
  | close j n => exact h.fades (.close h ..)
  | spend j y =>
    simp only [Book.act, Abides.pure_iff]
    split
    · exact h.fades (.close h ..)
    · rename_i m hn e
      exact h.fades (Fades.one h B.took (h.honest j y (by simp [e])) (fun n a => hn n (Option.some.inj (e.symm.trans a))) (fun _ => rfl) (by simp))
    · exact h
  | restart j => exact h.fades (.restart h j)
theorem Loc.step (h : Loc C D B) {x : Call p} (hx : ∀ j n i, x ≠ .reclaim j n i) : Leaves (fun o => Loc C D o.2) (Book.step C Q x B) := by
  unfold Book.step
  split
  · exact Abides.leaves (h.act _ hx)
  · split
    · refine Abides.leaves ?_
      simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
      exact ⟨fun _ => h, fun _ => ⟨trivial, fun _ _ _ => h.grow rfl rfl rfl (fun _ e => e) fun _ e => e⟩⟩
    · exact h
theorem Loc.still (h : Loc C D B) {x : Call p} (hx : ∀ j n i, x ≠ .reclaim j n i) : Loc C D (still C Q B x) := by
  have := h.step (Q := Q) hx
  unfold Wire.still
  split
  · rename_i r e; rw [e] at this; exact this
  · exact h
variable {R : Rings p} {g : Bytes → Out} {key : Key}
theorem Loc.booked {W : Desk R} (h : Loc C D W.book) {x : Call p} (hx : ∀ j n i, x ≠ .reclaim j n i) {r} (e : r ∈ (booked g C Q W x).support) :
    Loc C D r.2.book := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  exact lawWith_leaves (h.step hx) _ u hu
theorem Loc.asks {s : State R} (h : Loc C D s.desk.book) {x : Call p} (hx : ∀ j n i, x ≠ .reclaim j n i) {r} (e : r ∈ (asks g C Q key s x).support) :
    Loc C D r.2.desk.book := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  exact lawWith_leaves (h.step hx) _ u hu

end LargeTables.Wire.Ends
