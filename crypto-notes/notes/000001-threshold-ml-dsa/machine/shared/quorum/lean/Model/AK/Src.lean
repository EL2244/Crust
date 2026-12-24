import Model.AK.Open
/-! What Tied gives: a place of a pair holds a base in all names, or a val in all. -/
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {h : BH K} {s : NSt K} {t : Tab (Slot K)} {κ : Nat → Made K} {ro : RT K} {o : OSt K}

/-- The half u carries ct toward place j: a base made for that party, or bytes while none is made (a later one would clash). -/
def At (h : BH K) (s : NSt K) (u : KN K) (j : Id) (cx : Nat ⊕ Y) (ct : K.CT) : Prop :=
  ∃ tk, CxOf h tk cx ∧ (tk.1.kind = .keygen → j.val < 128) ∧ ((∃ m, u = .base m ∧ (partyAt tk.1 j, ct, m) ∈ s.made) ∨
    ((∃ v, u = .val v) ∧ ct ∈ s.decd ∧ ∀ m, (partyAt tk.1 j, ct, m) ∉ s.made))
structure Src (h : BH K) (s : NSt K) (t : Tab (Slot K)) : Prop where
  pub : ∀ c z, (.ro (.pub c), .big z) ∈ h → t (.plain (.pub c)) = some z
  rows : ∀ a i j cx lo hi, (a, .pair i j cx lo hi) ∈ s.rows → At h s a j cx (if i < j then lo else hi)
  uniq : ∀ e ∈ s.made, ∀ e' ∈ s.made, e.2.1 = e'.2.1 → e = e'
theorem partySlot_eq (H : Core0 s t κ ro o) (S : Src h s t) {tk tk' : Tk} {cx j} (a : CxOf h tk cx) (b : CxOf h tk' cx)
    (x : tk.1.kind = .keygen → j.val < 128) : partyAt tk.1 j = partyAt tk'.1 j := by
  unfold CxOf at a b
  split at a <;> split at b
  · rename_i y _; rw [a] at b; simp only [partyAt, dif_pos (x y), Sum.inl.inj b]
  · obtain ⟨_, _, e⟩ := b; rw [a] at e; cases e
  · obtain ⟨_, _, e⟩ := a; rw [b] at e; cases e
  · obtain ⟨z, p, e⟩ := a; obtain ⟨z', p', e'⟩ := b
    have := H.apart.2 (.pub (.task tk.1 tk.2)) (.pub (.task tk'.1 tk'.2)) trivial trivial (by rw [S.pub _ _ p]; nofun) (by rw [S.pub _ _ p']; nofun)
      (by rw [S.pub _ _ p, S.pub _ _ p']; show z.take 64 = z'.take 64; rw [← bytesOf_y, ← bytesOf_y, Sum.inr.inj (e.symm.trans e')])
    rw [(PCall.task.inj (Call.pub.inj this)).1]
theorem val_plain (H : Core0 s t κ ro o) (S : Src h s t) {v i j cx lo hi} (a : At h s (.val v) j cx (if i < j then lo else hi)) :
    s.hslot (.val v) (.pair i j cx lo hi) = .plain (.key v (.pair i j cx lo hi)) := by
  unfold NSt.hslot NSt.pslot
  rw [if_neg fun y => (by obtain ⟨_, e, _⟩ := H.rows _ y; cases e), List.find?_eq_none.2 fun e _ z => ?_]; rfl
  obtain ⟨tk, p, q, r⟩ := a
  obtain ⟨tk', p', _, r'⟩ := S.rows _ _ _ _ _ _ (of_decide_eq_true z).2
  rcases r with ⟨_, w, _⟩ | r
  · cases w
  · rcases r' with ⟨m, _, w⟩ | ⟨⟨_, w⟩, _⟩
    · exact r.2.2 m (partySlot_eq H S p p' q ▸ w)
    · cases w
theorem two_of (H : Core0 s t κ ro o) (S : Src h s t) {b b' i j cx lo hi} (ne : b ≠ b') (a : At h s b j cx (if i < j then lo else hi))
    (a' : At h s b' j cx (if i < j then lo else hi)) : Two s b b' (.pair i j cx lo hi) := by
  have ⟨tk, p, q, r⟩ := a
  have ⟨tk', p', _, r'⟩ := a'
  have e := partySlot_eq H S p p' q
  rcases r with ⟨m, rfl, w⟩ | ⟨⟨v, rfl⟩, _, w⟩ <;> rcases r' with ⟨m', rfl, w'⟩ | ⟨⟨v', rfl⟩, _, w'⟩
  · exact absurd (congrArg (KN.base ·.2.2) (S.uniq _ w _ w' rfl)) ne
  · exact absurd (e ▸ w) (w' m)
  · exact absurd (e ▸ w') (w m')
  · exact ⟨v, v', fun z => ne (z ▸ rfl), val_plain H S a, val_plain H S a'⟩

end E2E.AK
