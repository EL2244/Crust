import LargeTables.Proof.Join.Keeps.Facts

/-! # Under a dealer, holders that have stored hold the shown key -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable (M k₀) in
def Keyed (s : F.Home) : Prop := M.dealt.isSome → ∀ j kid, s.stage j = .stored kid → s.desk.book.key = k₀
theorem keyed_first : Keyed M k₀ ({} : F.Home) := fun _ _ _ e => by cases e
theorem Reach.keyed_step {s s'} (h : Reach C C' X M k₀ s) (k : Keyed M k₀ s.1) (m : Moves C C' N X M k₀ s s') : Keyed M k₀ s'.1 := fun hd => by
  obtain ⟨key, e⟩ := Option.isSome_iff_exists.1 hd
  obtain ⟨-, -, c, -, u⟩ := h.2.dealt key e
  have two (j) : s.1.stage j = .idle ∨ s.1.stage j = .stored none := u.elim (fun u => .inl (u.1 j)) fun u => .inr (u.1 j)
  cases m with
  | same | draw | spend | ready | again | pass => exact k hd
  | key => exact fun _ _ _ => rfl
  | share s f _ _ _ _ _ a => exact fun _ _ _ => c.resolve_left a
  | start s f j x next y rid priv B hn hx =>
    rcases two j with a | a
    · refine absurd ⟨hd, ?_⟩ hx
      revert hn; rw [show s.stage j = _ from a]; cases x.1 <;> simp [Stage.next]
    · exact fun _ _ _ => k hd j _ a
  | collect s f j n o g kid out _ a => exact fun _ _ _ => (holds_key ..).trans (k hd j _ a)
  | desk s f W _ b => exact fun j kid a => b.trans (k hd j kid a)
  | first s f j _ _ _ a | second s f j _ _ _ _ _ _ _ _ a | stop s f j _ _ _ _ a | opens s f j _ _ _ _ _ a | seeds s f j _ _ _ _ _ a | images s f j _ _ _ _ _ a
  | stores s f j _ _ _ _ _ a => rcases two j with b | b <;> cases a.symm.trans b
/-- A holder that has stored has a key in the book, if the dealer's key shows. -/
theorem Reach.stored_key {s} (h : Reach C C' X M k₀ s) (k : Keyed M k₀ s.1) {j kid} (a : s.1.stage j = .stored kid) (hk : M.dealt.isSome → k₀ ≠ none) :
    s.1.desk.book.key ≠ none := by
  have := h.2.stage j
  rw [a] at this
  exact this.elim id fun d => (k d j kid a).symm ▸ hk d

end LargeTables.Run.Over
