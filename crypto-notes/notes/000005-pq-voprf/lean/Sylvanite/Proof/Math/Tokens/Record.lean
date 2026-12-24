import Sylvanite.Spec.Math.Tokens.Record
import Sylvanite.Proof.Math.Tokens.Message
import Sylvanite.Proof.Math.Tokens.DirModel
/-! The stored records: encodings, limits, parsers and round trips. -/
namespace Sylvanite.Tok.Rec
open Dir

open Classical in
noncomputable def getEntry : Parser Entry := fun b =>
  (getBe 2 b).bind fun k => (getVec 2 k.2).bind fun x => (getBe 8 x.2).bind fun s => (getBe 8 s.2).bind fun t =>
    if Entry.WF ⟨k.1, x.1, s.1, t.1⟩ then some (⟨k.1, x.1, s.1, t.1⟩, t.2) else none
noncomputable def getDir : Parser Directory := fun b =>
  (getVec 2 b).bind fun u => (getList 1024 getEntry u.2).map fun k => (⟨u.1, k.1⟩, k.2)
noncomputable def getMirror : Parser Mirror := fun b =>
  (getDir b).bind fun d => (getBe 8 d.2).bind fun t => (getList 4096 getEntry t.2).bind fun s =>
    (getList 4096 getEntry s.2).map fun y => (⟨d.1, t.1, s.1, y.1⟩, y.2)
noncomputable def readMirror : Bytes → Option Mirror := whole getMirror
theorem entry_bounds {e : Entry} (h : e.WF) : e.kind < 2 ^ 16 ∧ num(digestBytes + 1) ≤ e.key.length ∧ e.key.length ≤ 128 := by
  obtain ⟨⟨k, h1, h2⟩, -⟩ := h
  obtain ⟨h3, h4⟩ := (kind_iff ..).1 h1
  have := kinds_bounds k h3
  omega

theorem reads_getEntry : Reads getEntry Entry.WF encEntry := by
  intro b v r
  simp only [getEntry, Option.bind_eq_some_iff, Prod.exists, reads_getVec _ _ _ _, reads_getBe _ _ _ _]
  constructor
  · rintro ⟨k, _, ⟨-, rfl⟩, i, _, ⟨-, rfl⟩, c, _, ⟨-, rfl⟩, o, _, ⟨-, rfl⟩, h⟩
    split_ifs at h with w
    cases h; exact ⟨w, by simp [encEntry]⟩
  · rintro ⟨w, rfl⟩
    have h := entry_bounds w
    have ⟨_, _, h3, h4⟩ := w
    exact ⟨v.kind, _, ⟨h.1, by simp only [encEntry, List.append_assoc]⟩, v.key, _, ⟨by omega, rfl⟩, v.nb, _,
      ⟨by omega, rfl⟩, v.na, r, ⟨by omega, rfl⟩, if_pos w⟩

theorem reads_entries {n : ℕ} (h : n < 2 ^ 16) : Reads (getList n getEntry) (Entries n) (encList encEntry) :=
  reads_getEntry.list h

theorem reads_getDir : Reads getDir DirOk encDir := by
  intro b v r
  simp only [getDir, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, reads_getVec _ _ _ _,
    reads_entries (n := 1024) (by decide) _ _ _, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, rfl, rfl⟩; exact ⟨⟨h1, h2⟩, by simp [encDir]⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨_, _, ⟨h1, List.append_assoc ..⟩, _, _, ⟨h2, rfl⟩, rfl, rfl⟩

theorem reads_getMirror : Reads getMirror MirrorOk encMirror := by
  intro b v r
  simp only [getMirror, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, reads_getBe _ _ _ _,
    reads_entries (n := 4096) (by decide) _ _ _, reads_getDir _ _ _, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, _, _, ⟨h3, rfl⟩, _, _, ⟨h4, rfl⟩, rfl, rfl⟩
    exact ⟨⟨h1, h2, h3, h4⟩, by simp [encMirror]⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨_, _, ⟨h1, by simp only [encMirror, List.append_assoc]⟩, _, _, ⟨h2, rfl⟩, _, _, ⟨h3, rfl⟩, _, _,
      ⟨h4, rfl⟩, rfl, rfl⟩

theorem reads_getHeld : Reads getHeld HeldOk encHeld := by
  intro b v r
  simp only [getHeld, Option.bind_eq_some_iff, Prod.exists, reads_getVec _ _ _ _, reads_getToken _ _ _,
    reads_getBe _ _ _ _]
  constructor
  · rintro ⟨_, _, ⟨h1, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨h3, rfl⟩, h⟩
    split_ifs at h with c
    cases h; exact ⟨⟨h1, c, h3⟩, by simp [encHeld]⟩
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    exact ⟨_, _, ⟨h1, by simp only [encHeld, List.append_assoc]⟩, v.2.1, _, ⟨by omega, rfl⟩, v.2.2, r, ⟨h3, rfl⟩,
      if_pos h2⟩

theorem reads_getWallet : Reads getWallet WalletOk encWallet := by
  intro b v r
  simp only [getWallet, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, reads_getBe _ _ _ _,
    reads_getHeld.list (limit := 1024) (by decide) _ _ _, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, rfl, rfl⟩; exact ⟨⟨h1, h2⟩, by simp [encWallet]⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨_, _, ⟨h1, List.append_assoc ..⟩, _, _, ⟨h2, rfl⟩, rfl, rfl⟩

theorem reads_times : Reads (getList 1024 (getBe 8)) TimesOk encTimes := (reads_getBe 8).list (by decide)

theorem readMirror_iff (b m) : readMirror b = some m ↔ MirrorOk m ∧ b = encMirror m := reads_getMirror.whole b m

theorem encWallet_ne_nil (w) : encWallet w ≠ [] := by simp [encWallet, be_cons]
theorem encTimes_ne_nil (t) : encTimes t ≠ [] := by simp [encTimes, encList, be_cons]

theorem readWallet_iff (b w) :
    readWallet b = some w ↔ (b = [] ∧ w = (0, [])) ∨ (WalletOk w ∧ b = encWallet w) := by
  unfold readWallet
  split_ifs with c
  · subst c; simp [@eq_comm _ w, (encWallet_ne_nil _).symm]
  · simp [c, reads_getWallet.whole]

theorem readTimes_iff (b t) : readTimes b = some t ↔ (b = [] ∧ t = []) ∨ (TimesOk t ∧ b = encTimes t) := by
  unfold readTimes
  split_ifs with c
  · subst c; simp only [Option.some.injEq, true_and, (encTimes_ne_nil _).symm, and_false, or_false]; exact eq_comm
  · simp [c, reads_times.whole]

theorem readMirror_enc {m} (h : MirrorOk m) : readMirror (encMirror m) = some m := (readMirror_iff ..).2 ⟨h, rfl⟩
theorem readWallet_enc {w} (h : WalletOk w) : readWallet (encWallet w) = some w :=
  (readWallet_iff ..).2 (.inr ⟨h, rfl⟩)
theorem readTimes_enc {t} (h : TimesOk t) : readTimes (encTimes t) = some t := (readTimes_iff ..).2 (.inr ⟨h, rfl⟩)

theorem readWallet_ok {b w} (h : readWallet b = some w) : WalletOk w := by
  obtain ⟨-, rfl⟩ | h := (readWallet_iff ..).1 h
  · simp [WalletOk]
  · exact h.1

theorem readTimes_ok {b t} (h : readTimes b = some t) : TimesOk t := by
  obtain ⟨-, rfl⟩ | h := (readTimes_iff ..).1 h
  · simp [TimesOk]
  · exact h.1

/-- Equal records have equal 64-bit versions, whatever they hold. -/
theorem encWallet_version {w w'} (h : w.1 < 2 ^ 64) (h' : w'.1 < 2 ^ 64) (e : encWallet w = encWallet w') :
    w.1 = w'.1 := ((reads_getBe 8).inj h h' e).1

/-! ### Lengths -/

theorem length_encEntry {e} (h : Entry.WF e) : (encEntry e).length ≤ 148 := by
  have := entry_bounds h; simp [encEntry]; omega

theorem length_entries {n l} (h : Entries n l) : (encList encEntry l).length ≤ 2 + n * 148 :=
  length_encList_le _ _ _ _ h.1 fun e he => length_encEntry (h.2 e he)

theorem length_encDir {d} (h : DirOk d) : (encDir d).length ≤ 217091 := by
  have := length_entries h.2; have := h.1; rw [encDir, List.length_append, length_vecN]; omega

theorem length_encMirror {m} (h : MirrorOk m) : (encMirror m).length ≤ 2 ^ 21 := by
  have := length_encDir h.1; have := length_entries h.2.2.1; have := length_entries h.2.2.2
  simp only [encMirror, List.length_append, length_be]; omega

theorem length_encHeld {x} (h : HeldOk x) : (encHeld x).length ≤ num(digestBytes + 364) := by
  have := h.2.1; rw [encHeld, List.length_append, length_be, List.length_append, h.1.length_enc, length_vecN]; omega

theorem length_encWallet {w} (h : WalletOk w) : (encWallet w).length ≤ 2 ^ 19 := by
  have := length_encList_le encHeld w.2 _ _ h.2.1 fun x hx => length_encHeld (h.2.2 x hx)
  rw [encWallet, List.length_append, length_be]; omega

theorem length_encTimes {t} (h : TimesOk t) : (encTimes t).length ≤ 2 + 1024 * 8 :=
  length_encList_le _ _ _ _ h.1 fun x _ => (length_be 8 x).le

end Sylvanite.Tok.Rec
