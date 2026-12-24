import RobustTables.Witness.Controls.Chain

/-! # Control: a held list that frees items again -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady few)
open MoulinTables.Wire.Witness.Controls (release firstList Pass fixed_booked oracles)

section General
variable {p : Profile} {X : Firm p} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party} {C C' : Finset p.Party} {Q : ℕ} {r : Rules X}
  {β : Type} {P : β → X.State → Prop} {n : Name}
/-- **The true rule, on one move from any state.** On a list that has ended at the party, a showing changes nothing, whatever its value. (Z2) leaves
the desk too. -/
theorem held_shut (ho : W.desk.book.lists j n = none) (k : X.R.K) :
    (∀ i, fixed G.rear (step C C' Q key (.show j n i k) (W, V)) = .pure (False, W, V)) ∧
    ∀ i, ∀ y ∈ (fixed G.rear (step C C' Q key (.places j n i k) (W, V))).support, y.2 = (W, V) := by
  refine ⟨fun i => by simp only [step, fixed_map, rear_lift, show_ended ho, PMF.pure_map], fun i y hy => ?_⟩
  rw [← stepBy_all] at hy
  cases hs : W.seen j n with
  | none => simp only [stepBy, onShowingBy, hs, Option.elim_none] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]
  | some o =>
    by_cases a : (j, n) ∈ W.holds
    · by_cases b : o.sent ≤ i.val ∨ k ≠ acceptOf G C' W.desk (position o.view i).kit j
      · rw [places_refused hs (b.imp (⟨trivial, ·⟩) (⟨trivial, ·⟩))] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]
      · rw [not_or, not_le, not_not] at b
        rw [places_gives hs ⟨a, fun _ => b.1⟩ (fun _ => b.2) (show_ended ho)] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]
    · simp only [stepBy, onShowingBy, hs, Option.elim_some, a, false_and, if_false] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]
/-- The book after a showing on a held list that frees the attempts behind position `i`. -/
def freed (B : Book p) (j : p.Party) (i : ℕ) (o : Open p) : Book p :=
  B.setMarks j fun y => if ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt then some .free else B.mark j y
theorem on_again {o : Open p} {i k} {f : Prop → X.Player β} (drop : ¬ r.shut) (ho : W.desk.book.lists j n = none) (hs : W.seen j n = some o) (can : (j, n) ∈ W.holds ∧ i < o.sent)
    (e : k = acceptOf G C' W.desk (position o.view i).kit j)
    (nx : Ends r C C' Q G key P (f True) (F, { W with desk := { W.desk with book := freed W.desk.book j i o } }, V)) :
    Ends r C C' Q G key P (late (.show j n i k) >>= f) (F, W, V) := by
  refine late_gives trivial ?_ nx
  simp only [stepBy, drop, ho, ne_eq, not_true, or_self, if_false, freeAgain, hs, Option.elim_some, if_pos can]
  change fixed _ (ite (k = acceptOf G C' W.desk _ j) _ _) = _
  rw [if_pos e]; rfl
/-- List is refused if an item of the list is not free. -/
theorem list_refused {l : Listing p} {y : Item} (hk : W.desk.book.key = some key.pub) (hy : y ∈ l.items) (hm : W.desk.book.mark j y ≠ some .free) :
    Ends r C C' Q G key (fun a _ => a = (none, none)) (plain (.list j l)) (F, W, V) := by
  rw [← bind_pure (plain _)]
  refine ends_late trivial fun z hz => ends_pure ?_
  have e : fixed (oracles G.table G.H) (booked C Q key C' (.list j l) (W.desk, V)) = .pure ((none, W.desk.book), V) := by
    rw [fixed_booked, step_act hk]; simp only [Book.act]
    rw [if_neg fun e => hm (e.2.2.2.2.2.2.2.1 y hy)]; rfl
  simp only [stepBy, step] at hz
  split_ifs at hz
  · simp only [fixed_bind, rear_lift, e, PMF.pure_bind, Core.note, Desk.note] at hz
    rw [(PMF.mem_support_pure_iff _ _).1 hz]
  · rw [(PMF.mem_support_pure_iff _ _).1 hz]; rfl
end General

variable {X : Firm (few 0)} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault (few 0)} {c c' : Chal} {ε : ℝ} {msg msg' : Bytes} {r : Rules X}
/-- The list under the coin `n` with attempt 1 and the kit `n`. -/
def onOne (msg : Bytes) (n : Name) : Listing (few 0) := ⟨{0}, msg, n, [⟨1, 0, n⟩]⟩
/-- A list of two positions that is released at position 0, Reclaim, a second list on attempt 1, and the same showing on the first list again. It gives what
opens on the second list. -/
def shownTwice (msg : Bytes) : X.Player (Vec 5 Fq) := do
  let y ← serveOn 0 (firstList msg) 1; let a ← openFirst 0 y
  let _ ← late (.show 0 0 0 a.1)
  let y' ← serveOn 0 (onOne msg 1) 1; let b ← openFirst 0 y'
  let _ ← late (.show 0 0 0 a.1)
  pure b.2
/-- Then a third list on attempt 1. It gives the difference of what opens for this attempt. -/
def listedTwice (msg msg' : Bytes) : X.Player (Vec 5 Fq) := do
  let z ← shownTwice msg
  let y ← serveOn 0 (onOne msg' 2) 1; let b ← openFirst 0 y
  pure (z - b.2)

theorem shownTwice_ends (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hc : Steady G.H key msg c) (pass : Pass key V c c') (h : Stocked key 0 (fun _ => ∅) 3 3 F W) :
    Ends r ∅ ∅ 3 G key (fun z s => z = answer key V 1 c ∧ Same V s.2.2 ∧ let B := s.2.1.desk.book
      B.key = some key.pub ∧ B.mark 0 (.coin 2) = some .free ∧ B.mark 0 (.kit 2) = some .free ∧ B.took 0 1 = 0 ∧
        B.mark 0 (.attempt 1) = some (if r.shut then .listed 1 else .free)) (shownTwice msg) (F, W, V) := by
  have hp := ok.ok.profile; have hR := ok.ok.rings
  unfold shownTwice
  refine ends_then (on_serve (l := firstList msg) hp hR rfl hc h.keyed rfl (by simp [firstList]) (lists_allows three _)
    (by simp [firstList, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
  obtain ⟨D, hv⟩ := s.view
  have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  refine on_open hp hR rfl rfl rfl (by simp [firstList, Listing.items]) s (by simp [firstList]) (by rw [p0]; exact pass.1) ?_
  have nm : W₁.desk.named = W.desk.named := s.desk.1
  have hk₁ : W₁.desk.book.key = some key.pub := s.desk.2.1.trans h.keyed
  have kept : W₁.desk.book.lists 0 0 = some ⟨y.1, List.replicate 1 c, 1⟩ := (congrFun s.list 0).trans (update_self ..)
  have seen : W₁.seen 0 0 = some ⟨y.1, List.replicate 1 c, 1⟩ := (congrFun s.seen 0).trans (update_self ..)
  have held : (0, 0) ∈ W₁.holds := by rw [show W₁.holds = _ from s.holds]; exact Set.mem_insert _ _
  have same : Same V V₁ := s.same
  dsimp only
  refine on_showing hk₁ kept one_pos (by simp only [acceptOf, Desk.at', nm]) ?_
  have m : W₁.desk.book.mark 0 = _ := s.marks
  have t : W₁.desk.book.took = _ := s.desk.2.2
  refine ends_then (on_serve (l := onOne msg 1) (n := 1) hp hR rfl hc hk₁ rfl (by simp [onOne]) (lists_allows three _) (by
    simp [onOne, firstList, Listing.items, reclaimed, Book.leave, Book.setMarks, Book.In, m, t, h.marks, h.took, number, hv, release]))
    fun y' F₂ W₂ V₂ s' => ?_
  obtain ⟨D', hv'⟩ := s'.view
  have q0 : position y'.1 0 = ⟨1, 0, 1⟩ := by rw [hv']; rfl
  refine on_open hp hR rfl rfl rfl (by simp [onOne, Listing.items]) s' (by simp [onOne])
    (by rw [q0]; simpa only [Vault.Passes, same.1, same.2.1] using pass.2.1) ?_
  have nm' : W₂.desk.named = W₁.desk.named := s'.desk.1
  have hk₂ : W₂.desk.book.key = some key.pub := s'.desk.2.1.trans hk₁
  have gone : W₂.desk.book.lists 0 0 = none := (congrFun s'.list 0).trans (by simp [onOne, reclaimed, Book.leave])
  have m' : W₂.desk.book.mark 0 = _ := s'.marks
  have t' : W₂.desk.book.took = _ := s'.desk.2.2
  have val : answer key V₁ (position y'.1 0).attempt c = answer key V 1 c := by simp only [q0, answer, same.1]
  dsimp only
  by_cases k : r.shut
  · refine late_gives (a := False) (W' := W₂) (V' := V₂) trivial (by simp only [stepBy, k, true_or, if_true, (held_shut gone _).1]) (ends_pure ⟨val, same.trans s'.same, hk₂, ?_⟩)
    simp [onOne, firstList, Listing.items, reclaimed, Book.leave, Book.setMarks, Book.In, m, t, m', t', h.marks, h.took, number, hv, release, k]
  · refine on_again (o := ⟨y.1, List.replicate 1 c, 1⟩) k gone ((congrFun s'.seen 0).trans (by simpa [onOne] using seen))
      ⟨by rw [show W₂.holds = _ from s'.holds]; exact .inr held, one_pos⟩ (by simp only [acceptOf, Desk.at', nm, nm']) (ends_pure ⟨val, same.trans s'.same, hk₂, ?_⟩)
    simp [onOne, firstList, Listing.items, reclaimed, Book.leave, Book.setMarks, Book.In, m, t, m', t', h.marks, h.took, number, hv, release, k, freed]

/-- **Played with a held list that frees items again.** One holder signs alone, and two messages have the challenges `c` and `c'`. After each run of
`stockUp` whose three tests pass, each run of `listedTwice` gives `c s₁ - c' s₁`. Under the true rules the List request of the third list is refused after
each run of `shownTwice`. Under both rules some run of `stockUp` has all three tests pass. -/
theorem held_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) (hc' : Steady G.H key msg' c') :
    let stock (r : Rules X) := fixed G.all (runBy r ∅ ∅ 3 key (stockUp 0 (fun _ => ∅) 3) ({}, {}, {}))
    (∀ s ∈ (stock { shut := False }).support, Pass key s.2.2.2 c c' →
      ∀ y ∈ (fixed G.all (runBy { shut := False } ∅ ∅ 3 key (listedTwice msg msg') s.2)).support, y.1 = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    (∀ s ∈ (stock {}).support, Pass key s.2.2.2 c c' →
      ∀ y ∈ (fixed G.all (runBy {} ∅ ∅ 3 key (shownTwice msg >>= fun _ => plain (.list 0 (onOne msg' 2))) s.2)).support, y.1 = (none, none)) ∧
    ∀ r, ∃ s ∈ (stock r).support, Pass key s.2.2.2 c c' := by
  have hp := ok.ok.profile; have hR := ok.ok.rings
  refine ⟨fun s hs pass => ?_, fun s hs pass => ?_, fun _ => lists_pass ok three hk⟩
  · refine ends_then (P := fun z _ => z = _) (shownTwice_ends ok three hc pass (stockUp_ends ok three (by simp) hk (by simp) le_rfl s hs))
      fun z F W V ⟨e, same, k, h⟩ => ?_
    dsimp only at h
    refine ends_then (on_serve (l := onOne msg' 2) (n := 1) hp hR rfl hc' k rfl (by simp [onOne]) (lists_allows three _)
      (by simp [onOne, Listing.items, h.1, h.2.1, h.2.2.1, h.2.2.2])) fun y F' W' V' s' => ?_
    obtain ⟨D, hv⟩ := s'.view
    have q0 : position y.1 0 = ⟨1, 0, 2⟩ := by rw [hv]; rfl
    have same : Same s.2.2.2 V := same
    refine on_open hp hR rfl rfl rfl (by simp [onOne, Listing.items]) s' (by simp [onOne])
      (by rw [q0]; simpa only [Vault.Passes, same.1, same.2.1] using pass.2.2) (ends_pure ?_)
    simp only [e, q0, answer, same.1, add_sub_add_left_eq_sub]
  · exact ends_then (P := fun z _ => z = (none, none)) (shownTwice_ends ok three hc pass (stockUp_ends ok three (by simp) hk (by simp) le_rfl s hs))
      fun z F W V ⟨_, _, k, h⟩ => list_refused (y := .attempt 1) k (by simp [onOne, Listing.items]) (by rw [h.2.2.2]; simp)

end RobustTables.Witness.Controls
