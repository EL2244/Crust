import LargeRobust.Proof.Wire.Ends.Record

/-! # The book of the holders on messages and the book of the steps -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinTables (Name Item)
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s : State W} {j : p.Party} {v : View W} {N N' : Names W} {A B A' B' : Book W}
  {l : Listing p} {n : Name}

def downMark (C' : Finset p.Party) (N : Names W) : Mark W → Mark W | .burnt v => .burnt (N.down C' v) | m => m
theorem downMark_burnt : downMark C' N (.burnt v) = .burnt (N.down C' v) := rfl
theorem downMark_other {m : Mark W} (h : ∀ v, m ≠ .burnt v) : downMark C' N m = m := by cases m <;> first | rfl | exact (h _ rfl).elim
theorem downMark_inj {m m' : Mark W} (h : downMark C' N m = downMark C' N m') : m = m' := by
  cases m <;> cases m' <;> first | exact h | cases h | skip
  exact congrArg _ (down_inj (Mark.burnt.inj h))
theorem downVote_inj {w w' : Vote W} (h : N.downVote C' w = N.downVote C' w') : w = w' := by
  cases w <;> cases w' <;> first | exact congrArg _ (down_inj (by simpa [Names.downVote] using h)) | cases h | skip
  obtain ⟨a, b⟩ := Vote.pass.inj h; obtain rfl := down_inj a; rw [sub_left_injective b]
variable (C' N) in
/-- All that the tests of holders read, but for votes. -/
structure Alike (A B : Book W) : Prop where
  (key : A.key = B.key) (keyed : A.keyed = B.keyed) (made : A.made = B.made) (committed : A.committed = B.committed) (tries : A.tries = B.tries) (took : A.took = B.took)
  (signed : A.signed = B.signed) (mark : ∀ j y, B.mark j y = (A.mark j y).map (downMark C' N)) (lists : ∀ j n, B.lists j n = (A.lists j n).map (N.down C'))
  (called : ∀ j l, base W l ∈ A.called j ↔ base W l ∈ B.called j) (told : ∀ j v, v ∈ A.told j ↔ N.down C' v ∈ B.told j)
variable (C' N) in
def Votes (A B : Book W) (j : p.Party) : Prop := ∀ w, w ∈ A.votes j ↔ N.downVote C' w ∈ B.votes j
namespace Alike
variable (h : Alike C' N A B)
include h
theorem marked {y m} : B.mark j y = some (downMark C' N m) ↔ A.mark j y = some m := by
  rw [h.mark]; exact ⟨fun e => let ⟨_, a, b⟩ := Option.map_eq_some_iff.1 e; downMark_inj b ▸ a, fun e => e ▸ rfl⟩
theorem all {m} : B.All j l (downMark C' N m) ↔ A.All j l m := forall₂_congr fun _ _ => h.marked
theorem held : B.lists j n = some (N.down C' v) ↔ A.lists j n = some v := by
  rw [h.lists]; exact ⟨fun e => let ⟨_, a, b⟩ := Option.map_eq_some_iff.1 e; down_inj b ▸ a, fun e => e ▸ rfl⟩
theorem holds : B.Holds j (N.down C' v) ↔ A.Holds j v := and_congr h.held (h.all (m := .listed _))
theorem valid : B.Valid j l ↔ A.Valid j l := by simp only [Valid, h.took]
theorem witness : B.Witness j (N.down C' v) ↔ A.Witness j v := and_congr h.valid (and_congr_right' (by
  exact ⟨fun a u e => a (N.down C' u) (h.held.2 e), fun a u e => by
    obtain ⟨u', e', rfl⟩ := Option.map_eq_some_iff.1 ((h.lists ..).symm.trans e); exact a u' e'⟩))
theorem joins : B.Joins j l ↔ A.Joins j l := and_congr_right' (and_congr h.valid (h.all (m := .free)))
theorem agreed : B.Agreed C (base W l) ↔ A.Agreed C (base W l) := forall₂_congr fun i _ => (h.called i l).symm
theorem setMarks {f f'} (e : ∀ y, f' y = (f y).map (downMark C' N)) : Alike C' N (A.setMarks j f) (B.setMarks j f') :=
  { h with mark := fun i y => by rw [setMarks_mark, setMarks_mark]; split_ifs; exacts [e y, h.mark i y] }
theorem one {y m} : Alike C' N (A.setMarks j (update (A.mark j) y (some m))) (B.setMarks j (update (B.mark j) y (some (downMark C' N m)))) :=
  h.setMarks fun z => by simp only [update_apply]; split_ifs; exacts [rfl, h.mark j z]
theorem markAll {m} : Alike C' N (A.markAll j l m) (B.markAll j l (downMark C' N m)) := h.setMarks fun z => by split_ifs; exacts [rfl, h.mark j z]
theorem send : Alike C' N (A.send j v) (B.send j (N.down C' v)) := { h with
  lists := fun i m => by 
    rw [send_lists, send_lists]; by_cases e : i = j ∧ m = v.list.coin
    exacts [(if_pos e).trans (by rw [if_pos e]; rfl), (if_neg e).trans (by rw [if_neg e]; exact h.lists i m)]
  called := fun i l => by
    rw [send_called, send_called, h.called]
    exact or_congr_left (and_congr_right' ⟨fun e => e ▸ rfl, fun e => down_inj (N := N) (C' := C') e⟩) }
theorem drop : Alike C' N (A.drop j n) (B.drop j n) := { h with
  mark := fun i y => by
    by_cases e : i = j
    · subst e
      simp only [Book.drop, Book.setMarks, update_self, h.mark]
      rcases A.mark i y with _ | _ | _ | m | u | _ <;> try rfl
      · by_cases w : m = n <;> simp [w, downMark]
      · by_cases w : u.list.coin = n <;> simp [w, downMark, show (N.down C' u).list = u.list from rfl]
    · simpa [Book.drop, Book.setMarks, e] using h.mark i y
  lists := fun i m => by
    by_cases e : i = j
    · subst e; simp only [Book.drop, update_self, update_apply]; split_ifs; exacts [rfl, h.lists i m]
    · simpa [Book.drop, e] using h.lists i m }
theorem tell : Alike C' N { A with told := update A.told j (insert v (A.told j)) } { B with told := update B.told j (insert (N.down C' v) (B.told j)) } := { h with
  told := fun i u => by
    by_cases e : i = j
    · subst e; simp only [update_self, Set.mem_insert_iff, h.told]; exact or_congr_left ⟨congrArg _, down_inj⟩
    · simpa [e] using h.told i u }
end Alike
theorem Votes.vote (h : Votes C' N A B j) {w} : Votes C' N (A.vote j w) (B.vote j (N.downVote C' w)) j := fun x => by
  rw [vote_votes, vote_votes, h]; exact or_congr_left (and_congr_right' ⟨congrArg _, downVote_inj⟩)
theorem Good.vote_told (h : Good C C' g key s) (ok : Bounded W C C') {w} (e : N.downVote C' w ∈ s.book.votes j) : Told s.names w := by
  cases w with
  | burn v => exact h.later j (N.down C' v) (.inr e)
  | pass v P =>
    obtain ⟨i, z⟩ := h.sound.voter ok (h.sound.told j _ (h.sound.passes j _ _ e).1).1
    have t : s.book.Touched i v.list := .inr ⟨_, z, rfl⟩
    exact ⟨h.later i (N.down C' v) (.inr z), h.touched_named t _ (kit_mem (h.sound.sized i _ t).one)⟩
  | unlock v => have := h.sound.unlocks j _ e; exact h.called_known this.1 (mt down_poly.2 this.2.1)
theorem Alike.more (h : Alike C' s.names A s.book) (hs : Good C C' g key s) (ok : Bounded W C C') (m : More s.names N) : Alike C' N A s.book := by
  refine ⟨h.key, h.keyed, h.made, h.committed, h.tries, h.took, h.signed, fun j y => (h.mark j y).trans ?_, fun j n => (h.lists j n).trans ?_, h.called, fun j u => (h.told j u).trans ?_⟩
  · rcases e : A.mark j y with _ | x
    · rw [Option.map_none, Option.map_none]
    rw [Option.map_some, Option.map_some]
    cases x with
    | burnt u =>
      have kn : Known s.names u := hs.later j (s.names.down C' u) (.inr (hs.full.burnt j y _ ((h.marked (m := .burnt u)).2 e)).1)
      rw [downMark_burnt, downMark_burnt, down_more m fun _ => kn]
    | _ => rw [downMark_other (by nofun), downMark_other (by nofun)]
  · rcases e : A.lists j n with _ | u
    · rw [Option.map_none, Option.map_none]
    · have c : s.names.down C' u ∈ s.book.called j := (hs.sound.held j n _ (h.held.2 e)).2.1
      rw [Option.map_some, Option.map_some, down_more m (hs.called_known c)]
  · have kn (N' : Names W) (e : N'.down C' u ∈ s.book.told j) : Known s.names u := by
      obtain ⟨i, z⟩ := hs.sound.voter ok (hs.sound.told j _ e).1; exact hs.later i (N'.down C' u) (.inr z)
    exact ⟨fun e => by rw [down_more m fun _ => kn _ e]; exact e, fun e => by rw [← down_more (C' := C') m fun _ => kn _ e]; exact e⟩
theorem Votes.more (h : Votes C' s.names A s.book j) (hs : Good C C' g key s) (ok : Bounded W C C') (m : More s.names N) : Votes C' N A s.book j := fun w =>
  (h w).trans ⟨fun e => by rw [downVote_more m (hs.vote_told ok e)]; exact e, fun e => by rw [← downVote_more m (hs.vote_told ok e)]; exact e⟩
theorem counts_heard (h : Votes C' N A B j) {G k w} (st : ∀ i ∈ G, i ∈ C ∨ i = j ∨ N.downVote C' w ∈ B.votes i) :
    (heard j G w A).Counts C G k w ↔ B.Counts C G k (N.downVote C' w) := and_congr_right' (forall₂_congr fun i m => by
  by_cases e : i = j
  · subst e; simp only [heard, if_true, h w]
  · simpa [heard, e, (mem_sdiff.1 m).1] using ((st i (mem_sdiff.1 m).1).resolve_left (mem_sdiff.1 m).2).resolve_left e)
/-- Calls with no message run alike on both books. -/
theorem plain_alike {h : Host W} {x : Call W} (hx : Plain x) (a : Alike C' N A B) (V : Vault W) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Alike C' N r.1.2 r'.1.2)
    1 0 (lawWith h (A.step C C' Q x) V) (lawWith h (B.step C C' Q x) V) := by
  have same {r : x.Reply} {A' B'} (z : Alike C' N A' B') : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Alike C' N r.1.2 r'.1.2) 1 0
      (lawWith h (pure (r, A')) V) (lawWith h (pure (r, B')) V) := Coupled.pure ⟨rfl, rfl, z⟩
  have one {z : Ask W} {f f' : z.Reply → x.Reply × Book W} (e : ∀ y, (f y).1 = (f' y).1 ∧ Alike C' N (f y).2 (f' y).2) :
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Alike C' N r.1.2 r'.1.2) 1 0 (lawWith h (f <$> vault z) V) (lawWith h (f' <$> vault z) V) := by
    rw [lawWith_map, lawWith_map]; exact Coupled.map ((Coupled.refl _).mono (by rintro y _ rfl; exact ⟨(e y.1).1, rfl, (e y.1).2⟩) le_rfl le_rfl)
  unfold Book.step
  rw [a.key]
  split
  swap
  · split
    · rw [a.keyed]; split_ifs; exacts [same a, one fun _ => ⟨rfl, { a with key := rfl, keyed := rfl }⟩]
    · exact same a
  cases x with
  | key => exact same a
  | nonce | kit | coin => simp only [act, a.made]; split_ifs; exacts [same a, one fun _ => ⟨rfl, { a with made := rfl }⟩]
  | commit => simp only [act, a.made, a.committed, a.tries]; split_ifs; exacts [one fun _ => ⟨rfl, { a with made := rfl, committed := rfl, tries := rfl }⟩, same a]
  | plus => exact one fun _ => ⟨rfl, a⟩
  | take k y w =>
    have e : B.mark k (.attempt y) = some .waits ↔ A.mark k (.attempt y) = some .waits := a.marked (m := .waits)
    have b := a.one (j := k) (y := .attempt y) (m := .free)
    simp only [act, e, ← a.committed]
    split_ifs; exacts [same { b with took := by rw [a.took] }, same a]
  | close => exact same a.drop
  | spend k y =>
    refine same ?_
    rw [a.mark]
    rcases A.mark k y with _ | _ | _ | _ | _ | _
    exacts [a, a.one (m := .spent), a.one (m := .spent), a.drop, a.drop, a.one (m := .spent)]
  | restart k =>
    refine same { a.setMarks (j := k) (f := fun y => (A.mark k y).map fun _ => .spent) (f' := fun y => (B.mark k y).map fun _ => .spent) fun y => ?_ with lists := fun i m => ?_ }
    · rw [a.mark]; cases A.mark k y <;> rfl
    · by_cases e : i = k; exacts [by simp [e], by simpa [e] using a.lists i m]
  | _ => exact hx.elim

end LargeRobust.Wire.Ends
