import RobustTables.Witness.Rows

/-! # Controls on progress: a link that is not timely, and one silent holder too many

The network of `Progress` carries each request to each holder outside the set `D` that it hands to the cheaters. A holder whose link drops all messages looks like a silent member of `D`. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- **Timely links are needed.** If the silent holders `D` hold one outside the corrupt set `C`, no end of the run is sound for `C`: an honest holder is late. -/
theorem untimely_unsound (h : Met p d X) {C D : Finset p.Party} (hD : ¬ D ⊆ C) (C' : Finset p.Party) {Q : ℕ} (hQ : 36 ≤ Q) (k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : 1 ≤ n)
    (H : Bytes → Out) (ν : Shares → PMF Pair) {key : Key} (hk : KeyTest key.2) :
    ∀ r ∈ (ends D (mute X) C' Q H ν key (rule X k msg) n).support, ¬ Sound C (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2 := fun r hr s =>
  hD ((((silent_on_rows h D C' hQ k msg hn H ν hk).2 r hr).1.trans subset_union_right).trans s.blame)
/-- **The bound `f` is needed.** Beside more than `f` silent holders the books admit no further batch and no list, at each end of the run. -/
theorem too_many_stall (h : Met p d X) {D : Finset p.Party} (hD : p.f < #D) (C' : Finset p.Party) {Q : ℕ} (hQ : 36 ≤ Q) (k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : 1 ≤ n)
    (H : Bytes → Out) (ν : Shares → PMF Pair) {key : Key} (hk : KeyTest key.2) :
    ∀ r ∈ (ends D (mute X) C' Q H ν key (rule X k msg) n).support, ∀ x, ¬ r.1.1.Admits X Q x := by
  intro r hr x a
  have late := ((silent_on_rows h D C' hQ k msg hn H ν hk).2 r hr).1
  have few : #r.1.1.active < p.T := by
    have s : r.1.1.active ⊆ univ \ D := sdiff_subset_sdiff subset_rfl (late.trans subset_union_right)
    have := card_le_card s
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin] at this
    have := h.ok.holders; omega
  rcases x with ⟨b, size⟩ | ⟨l, plan⟩ | _
  · exact absurd ((h.ok.crews b).trans (card_le_card a.2.1)) few.not_ge
  · exact absurd (a.2.1.ge.trans (card_le_card a.1)) few.not_ge
  · exact a

end RobustTables.Witness
