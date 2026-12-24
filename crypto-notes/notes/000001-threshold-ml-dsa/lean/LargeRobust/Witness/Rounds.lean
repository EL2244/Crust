import LargeRobust.Witness.Lists

/-! # Rounds of all honest holders -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Plus)
open LargeTables (Profile Listing Long index)
variable {p : Profile} {W : Wires p} (C C' S : Finset p.Party) (msg : Bytes) (h : p.Party)

/-- The true polynomial for the value that has shown, and the view that h holds. -/
def truth (B : Book W) : W.F[X] := through W.pts W.slot C' (valueOf B)
def held (B : Book W) : View W := (B.lists h 0).getD { list := listOf S msg }
/-- Stock, List, and Number on the coin f(κ₀). -/
def upToNumber (f : p.Toss → p.Toss) : Steps W := stock C ++ (listing C S msg h ++ numbering C S msg h fun B => f (coinOf B))
/-- The same on the true coin, and Release with the true polynomial. -/
def upToRelease : Steps W := upToNumber C S msg h id ++ (S \ C).toList.map fun j B => .release j 0 (truth C' B)
/-- All burn on v, with the votes G for the holders outside S. -/
def burns (v : Book W → View W) (G : Finset p.Party) : Steps W := (S \ C).toList.map (fun j B => .burn j (v B) G) ++ (Cᶜ \ S).toList.map fun j B => .burn j (v B) G
/-- (E2) and (E3) with R by all honest holders, and (E4) by h. -/
def finishing (v : Book W → View W) (R : W.E[X]) : Steps W :=
  Cᶜ.toList.map (fun j B => .dispute j (v B) univ) ++ (Cᶜ.toList.map (fun j B => .pass j (v B) R) ++ [fun B => .finish h (v B) R univ])
variable (W) in
/-- The slots are apart from the points, C' has at most f members, S has T, and h is an honest signer. -/
structure Setting : Prop where
  (slot : W.pts.Slot W.slot ∧ W.ptsE.Slot W.slotE) (one : W.tr W.one = 1) (card : #C' ≤ p.f) (size : #S = p.T) (last : h ∈ S \ C)

variable {C C' S msg h} {c : Chal} {H : Bytes → Out} {key : Key} {r : Option Rule} {G : Finset p.Party} {Q : ℕ} {B : Book W} {V : Vault W}
  {P : Book W → Vault W → Prop} {R : Name → Option (Record W)} {O L : Set (View W)} {o : p.Party → Own W} {l : Steps W} {j : p.Party} {v : View W} {t : p.Toss}
/-- The record after Number on the coin t. -/
abbrev numberedAt (key : Key) (V : Vault W) (S : Finset p.Party) (msg : Bytes) (c : Chal) (t : p.Toss) : Name → Option (Record W) :=
  only ⟨listOf S msg, V.base.coins 0, some (viewOf S msg c t none, V.value key 0 0 c), t = V.base.coins 0, none⟩
theorem toNumber (s : Setting W C C' S h) (e : Easy H key msg c Q) (pass : Prop) (f : p.Toss → p.Toss)
    (next : ∀ B V, At key B (numberedAt key V S msg c (f (V.base.coins 0))) ∅ ∅ (second C S msg c (f (V.base.coins 0))) →
      (V.Bit 0 (W.tr (V.value key 0 0 c)) ↔ pass) → Leads H key r C C' Q l B V P) : Leads H key r C C' Q (upToNumber C S msg h f ++ l) {} {} P := by
  simp only [upToNumber, List.append_assoc]
  refine stocked e s.one pass fun B V a b => listed a s.size s.last fun B a => numbered a e s.last (t := f (V.base.coins 0)) (fun B' z => by simp [coinOf, z, only])
    fun B V' same a => next B V' ?_ (by rw [same.value, same.bit]; exact b)
  simpa only [numberedAt, same.value, same.2.2.2, Set.mem_empty_iff_false, not_false_eq_true, and_true] using a
theorem truth_eq (a : B.records = numberedAt key V S msg c t) : truth C' B = through W.pts W.slot C' (V.value key 0 0 c) := by simp [truth, valueOf, a, only]
theorem joined_marks {x : Own W} (e : x.mark = (joined S msg : Own W).mark) : ∀ y ∈ LargeTables.Listing.all (listOf S msg), x.mark y = some (.listed 0) :=
  fun y hy => by simp [e, joined, Own.send, Own.markAll, hy]
theorem sent_lists (x : Own W) (P) : (x.send (viewOf S msg c t P)).lists 0 = some (viewOf S msg c t P) := by simp [Own.send, viewOf, listOf]
theorem toRelease (s : Setting W C C' S h) (e : Easy H key msg c Q) (pass : Prop)
    (next : ∀ B V, At key B (numberedAt key V S msg c (V.base.coins 0)) ∅ ∅ (third C S msg c (V.base.coins 0) (through W.pts W.slot C' (V.value key 0 0 c))) →
      (V.Bit 0 (W.tr (V.value key 0 0 c)) ↔ pass) → Leads H key r C C' Q l B V P) : Leads H key r C C' Q (upToRelease C C' S msg h ++ l) {} {} P := by
  rw [upToRelease, List.append_assoc]
  refine toNumber s e pass id fun B V a b => Leads.loop a _ (third C S msg c (V.base.coins 0) (through W.pts W.slot C' (V.value key 0 0 c))) _
    (fun j hj B' o' a' z _ _ => ?_) fun B' a' => next B' V (a'.congr fun j => by simp only [third, second]; split_ifs <;> rfl) b
  have z := z.trans (if_pos hj)
  have g := through_spec s.slot.1 C' (V.value key 0 0 c)
  rw [truth_eq a'.records, third, if_pos hj]
  exact ⟨_, _, gives_release (S := S) (msg := msg) (t := V.base.coins 0) (by rw [a'.lists, z]; exact sent_lists ..) (.inl (a'.all.2 (joined_marks (by rw [z]; rfl))))
    (.inr ⟨_, by rw [a'.records]; exact update_self .., _, rfl, rfl, rfl⟩) (g.1.trans s.card) (g.2.2 j), changes_send ((a'.own j).trans z)⟩
/-- All honest holders have burnt on v. -/
def Burnt (C : Finset p.Party) (o : p.Party → Own W) (v : View W) : Prop :=
  ∀ j ∉ C, (∀ y ∈ LargeTables.Listing.all v.list, (o j).mark y = some (.burnt v)) ∧ .burn v ∈ (o j).votes
theorem burn_burnt (x : Own W) : (∀ y ∈ LargeTables.Listing.all v.list, (x.burn v).mark y = some (.burnt v)) ∧ .burn v ∈ (x.burn v).votes :=
  ⟨fun y hy => if_pos hy, .inl rfl⟩
theorem At.counts {w} (a : At key B R O L o) (k : ∀ j ∉ C, w ∈ (o j).votes) : B.Counts C univ (p.N - p.f) w :=
  ⟨by simp, fun j hj => a.votes j ▸ k j (mem_sdiff.1 hj).2⟩
/-- First the signers burn, and then the other honest holders. -/
theorem burnt (a : At key B R O L o) (hh : h ∈ S \ C) {vf : Book W → View W} (read : ∀ B', B'.records = R → B'.lists h = (o h).lists → vf B' = v)
    (one : ∀ j ∈ S \ C, ∀ B' o', At key B' R O L o' → o' j = o j → (∀ i ∉ S \ C, o' i = o i) → (∀ i, o' i = o i ∨ o' i = (o i).burn v) →
      Gives H key (actBy r C C' Q B' key.pub (.burn j v G)) V (some {}, (B'.burning j v).2))
    (two : ∀ j ∈ Cᶜ \ S, ∀ B' o', At key B' R O L o' → o' j = o j → (∀ i ∈ S \ C, o' i = (o i).burn v) →
      Gives H key (actBy r C C' Q B' key.pub (.burn j v G)) V (some {}, (B'.burning j v).2))
    (next : ∀ B', At key B' R O L (fun j => if j ∈ C then o j else (o j).burn v) → Leads H key r C C' Q l B' V P) :
    Leads H key r C C' Q (burns C S vf G ++ l) B V P := by
  rw [burns, List.append_assoc]
  refine Leads.loop a _ (fun j => (o j).burn v) _ (fun j hj B' o' a' z out any => ?_) fun B₁ a₁ =>
    Leads.loop a₁ _ (fun j => (o j).burn v) _ (fun j hj B' o' a' z out _ => ?_) fun B₂ a₂ => next B₂ (a₂.congr fun j => ?_)
  · rw [read B' a'.records (by rw [a'.lists]; rcases any h with e | e <;> rw [e]; rfl)]
    exact ⟨_, _, one j hj B' o' a' z out any, changes_burn ((a'.own j).trans z)⟩
  · have z := z.trans (if_neg fun m => (mem_sdiff.1 hj).2 (mem_sdiff.1 m).1)
    have inS (i) (hi : i ∈ S \ C) : o' i = (o i).burn v := (out i fun m => (mem_sdiff.1 m).2 (mem_sdiff.1 hi).1).trans (if_pos hi)
    rw [read B' a'.records (by rw [a'.lists, inS h hh]; rfl)]
    exact ⟨_, _, two j hj B' o' a' z inS, changes_burn ((a'.own j).trans z)⟩
  · by_cases x : j ∈ C <;> by_cases y : j ∈ S <;> simp [x, y]
theorem burnt_after : Burnt C (fun j => if j ∈ C then o j else (o j).burn v) v := fun j hj => by simp only [if_neg hj]; exact burn_burnt _
theorem At.witness (a : At key B R O L o) (hS : #S = p.T) (e : o j = .fresh) (P) : B.Witness j (viewOf S msg c t P) ∧ B.All j (listOf S msg) .free :=
  ⟨⟨a.valid hS (e ▸ rfl), nofun, fun u hu => by rw [a.lists, e] at hu; cases hu⟩, a.all.2 (e ▸ fresh_free)⟩
theorem outside (hj : j ∈ Cᶜ \ S) {x : Own W} : (if j ∈ S \ C then x else stocks C j) = .fresh :=
  (if_neg fun m => (mem_sdiff.1 hj).2 (mem_sdiff.1 m).1).trans (if_neg (mem_compl.1 (mem_sdiff.1 hj).1))
theorem finished (a : At key B R O L o) (hh : h ∉ C) {vf : Book W → View W} (read : ∀ B', B'.records = R → B'.lists h = (o h).lists → vf B' = v) (hp : v.poly ≠ none)
    (b : Burnt C o v) (new : ∀ j ∉ C, ∀ R', .pass v R' ∉ (o j).votes) {R' : W.E[X]} (deg : R'.natDegree ≤ p.f) (val : R'.eval W.slotE = 1 ∨ Off r .value)
    (on' : (∀ j, R'.eval (W.ptsE.x j) = W.ptsE.fill W.slotE C' (if V.Bit v.kit v.number then 1 else 0) 0 j) ∨ Off r .bit)
    (next : ∀ B', B'.records = R → v ∈ B'.released → (∀ j ∉ C, v ∈ B'.told j) → P B' V) : Leads H key r C C' Q (finishing C h vf R') B V P := by
  refine Leads.loop a _ (fun j => (o j).tell v) _ (fun j hj B' o' a' z _ any => ?_) fun B₁ a₁ =>
    Leads.loop a₁ _ (fun j => ((o j).tell v).vote (.pass v R')) _ (fun j hj B' o' a' z _ any => ?_) fun B₂ a₂ => ?_
  · rw [read B' a'.records (by rw [a'.lists]; rcases any h with e | e <;> rw [e]; rfl)]
    exact ⟨_, _, gives_tell hp (a'.all.2 (z ▸ (b j (mem_compl.1 hj)).1)) (a'.counts fun i hi => by rcases any i with e | e <;> rw [e] <;> exact (b i hi).2),
      changes_tell ((a'.own j).trans z)⟩
  · have z := z.trans (if_pos hj)
    rw [read B' a'.records (by rw [a'.lists]; rcases any h with e | e <;> rw [e]; exacts [by rw [if_pos (mem_compl.2 hh)]; rfl, rfl])]
    exact ⟨_, _, gives_pass (by rw [a'.told, z]; exact .inl rfl) (a'.all.2 (z ▸ (b j (mem_compl.1 hj)).1)) (by rw [a'.votes, z]; exact new j (mem_compl.1 hj)) deg val
      (on'.imp_left (· j)), changes_vote ((a'.own j).trans z)⟩
  · have z (j) (hj : j ∉ C) := (a₂.own j).trans (if_pos (mem_compl.2 hj))
    have a₃ : At key B₂ R O L (own B₂) := ⟨a₂.key, a₂.records, a₂.opened, a₂.released, fun _ => rfl⟩
    obtain ⟨y, g⟩ := gives_finish (H := H) (key := key) (r := r) (C' := C') (Q := Q) (V := V) (j := h) (v := v) (R := R') (by rw [a₃.votes, z h hh]; exact .inl rfl)
      (a₃.all.2 (z h hh ▸ (b h hh).1)) (a₃.counts fun i hi => z i hi ▸ .inl rfl)
    refine .gives (B' := { B₂ with released := insert v B₂.released }) a₂.key (by rw [read B₂ a₂.records (by rw [a₃.lists, z h hh]; rfl)]; exact g) (.nil (next _ a₂.records (.inl rfl) fun j hj => ?_))
    exact a₃.told j ▸ z j hj ▸ .inl rfl
theorem held_eq {x : Own W} (e : x.lists 0 = some v) (B' : Book W) (z : B'.lists h = x.lists) : held S msg h B' = v := by rw [held, z, e]; rfl
/-- After Release by all, all honest holders burn on d₃. -/
theorem burntThird (s : Setting W C C' S h) (big : p.f + 1 ≤ p.T) {y} (hy : y = V.value key 0 0 c) (a : At key B R O L (third C S msg c t (through W.pts W.slot C' y)))
    (next : ∀ B', let v := viewOf S msg c t (some (through W.pts W.slot C' y))
      At key B' R O L (fun j => if j ∈ C then third C S msg c t (through W.pts W.slot C' y) j else (third C S msg c t (through W.pts W.slot C' y) j).burn v) →
      Leads H key r C C' Q l B' V P) : Leads H key r C C' Q (burns C S (held S msg h) S ++ l) B V P := by
  have g := through_spec s.slot.1 C' y
  refine burnt a s.last (fun B' _ => held_eq (by rw [third, if_pos s.last]; exact sent_lists ..) B') (fun j hj B' o' a' z _ _ => ?_) (fun j hj B' o' a' z inS => ?_) next
  · have z := z.trans (if_pos hj)
    exact gives_burn (.inl ⟨nofun, by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩)
  · exact gives_burn' (.inr (a'.witness s.size (z.trans (outside hj)) _)) (.inr ⟨Subset.rfl, s.size ▸ big, fun i hi => a'.votes i ▸ inS i hi ▸ .inl rfl⟩)
      (g.1.trans s.card) (.inl (hy ▸ g.2.2 j))
theorem no_pass {P' : W.F[X]} {u u' : View W} (hj : j ∉ C) (R') :
    .pass u' R' ∉ (if j ∈ C then third C S msg c t P' j else (third C S msg c t P' j).burn u).votes := by
  rw [if_neg hj, third]; split_ifs <;> simp [stocks, hj, Own.burn, Own.vote, Own.markAll, Own.send, joined, Own.fresh, Own.blank]
theorem number_through (s : Setting W C C' S h) (y) : (viewOf S msg c t (some (through W.pts W.slot C' y))).number = W.tr y :=
  congrArg W.tr (through_spec s.slot.1 C' y).2.1

end LargeRobust.Witness
