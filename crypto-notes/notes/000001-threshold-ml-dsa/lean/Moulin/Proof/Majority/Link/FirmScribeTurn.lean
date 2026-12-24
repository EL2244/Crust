import Moulin.Proof.Majority.Link.FirmScribeBase
import Moulin.Proof.Majority.Link.FirmScribeStep
import MoulinUnaided.Proof.Whole.Channels.AfterLift
open MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry taken)
open MoulinUnaided.Whole.CheckLayer (up upTag Reading Low)
open Moulin.Proof.Box (X)
open MoulinUnaided.Box.KeepWave (led_iff)
variable {G : Setup} {s : State G} {n : Notes G} {F : ℕ → Run G → Prop} {l : Book} {c : ℕ}

def viewOf (β : Reading G) (s : State G) : View G := (fun r j => (s.look.1 r j).map (up (-β)),
  s.look.2.1.map fun a => (a.1, a.2.1, a.2.2.map (up (-β))), s.look.2.2.map (upTag (-β)))
variable (β : Reading G)
theorem view_wave : (viewOf β s).2.1[c]? = s.requests[c]?.map fun a => (a.party, a.run, a.seen.map (up (-β))) := by
  simp only [viewOf, State.look, List.getElem?_map, Option.map_map]; rfl
theorem atWave_up (L : Seen G) : AtWave (L.map (up β)) ↔ AtWave L := by
  rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem atThree_up (L : Seen G) : AtThree (L.map (up β)) ↔ AtThree L := by
  rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem senders_up (tags : List (Tag G)) (r L) : senders (tags.map (upTag β)) r (L.map (up β)) = senders tags r L := by
  have (i : Party G) (L : Seen G) : (i, r, L.map (up β), none) ∈ tags.map (upTag β) ↔ (i, r, L, none) ∈ tags :=
    List.mem_map_of_injective (a := (i, r, L, none)) (upTag_inj β)
  simp only [senders, ← List.map_tail, this]
theorem turned_two (y) : n.turned c (viewOf β s) (.two y) =
    if ∃ a ∈ s.requests[c]?, AtWave a.seen then { n with order := n.order ++ [c] } else n := by
  have : (∃ b ∈ (viewOf β s).2.1[c]?, AtWave b.2.2) ↔ ∃ a ∈ s.requests[c]?, AtWave a.seen := by
    rw [view_wave]; cases s.requests[c]? <;> simp [atWave_up]
  simp only [Notes.turned, this]
theorem turned_four (K : Kept s n F l) (y) : ∃ m, n.turned c (viewOf β s) (.four y) = { n with marks := m } ∧ ∀ k u,
    Notes.counts { n with marks := m } k u ↔ n.counts k u ∨ k = c ∧ ∃ a ∈ s.requests[c]?, AtThree a.seen ∧ Sent s u a := by
  simp only [Notes.turned, view_wave]
  cases e : s.requests[c]? with
  | none => exact ⟨_, rfl, fun k u => by simp⟩
  | some a =>
    simp only [Option.map_some, Option.elim, atThree_up]
    split_ifs with h
    · refine ⟨_, rfl, fun k u => ?_⟩
      obtain ⟨ts, ht⟩ := (K.atThree e).1 h
      have sh := (K.waves a (List.mem_of_getElem? e)).2
      simp only [Shaped, ht] at sh
      obtain ⟨⟨y, y', e'⟩, -⟩ := sh
      have : (∀ i ∈ u.parties \ G.C, i ∈ senders s.tags a.run a.seen) ↔ Sent s u a := by
        simp only [Sent, State.Tagged, senders, Set.mem_ofPred, ← forall_and, e', List.tail_cons]
      simp only [Notes.counts, viewOf, State.look, senders_up, List.mem_cons, Prod.mk.injEq, or_and_right, exists_or, and_assoc,
        exists_and_left, exists_eq_left, this, Option.mem_def, Option.some.injEq, exists_eq_left', h, true_and]
      exact or_comm
    · exact ⟨_, rfl, fun k u => by simp [h]⟩
theorem Kept.marks (K : Kept s n F l) (m) : Kept s { n with marks := m } F l := ⟨K.runs, K.pools, K.waves, K.turned, K.book⟩
theorem turn_real (K : Kept s n n.counts l) (y : Item G) : Yields (fun r => Kept r.2 (n.turned c (viewOf β s) y)
    (n.turned c (viewOf β s) y).counts (adds (.up ⟨.turn c y, trivial⟩) s l)) (MoulinUnaided.Box.answer (.turn c y) s) := by
  cases y with
  | two y =>
    rw [turned_two]
    refine (K.two y).mono fun r h => ?_
    split_ifs at h ⊢ <;> exact h.1
  | four y =>
    obtain ⟨m, e, h⟩ := turned_four β (c := c) K y
    rw [e, funext₂ fun k u => propext (h k u)]
    refine (K.four y (Sent s) (fun u a ts hl ht => ?_) fun h => ?_).mono fun r h => h.1.marks m
    · simp only [adds, hl, ht]
    · simp only [adds]
      split
      · next u a hl => split; exacts [(h _ _ _ hl ‹_›).elim, rfl]
      · rfl
  | _ => exact K.quiet (x := .turn c _) trivial
def Covers (s : State G) (n : Notes G) (l : Book) : Prop := (∃ F, Kept s n F l ∧ ∀ c u, F c u → n.counts c u) ∧ Shown s
theorem adds_quiet {x : Call G} (hx : Quiet x) (v s s' l) : FirmUp.adds x v s s' l = l := by
  unfold FirmUp.adds
  split <;> first | exact hx.elim | rfl
theorem turn_ideal (h : Covers s n l) (y : Item G) : Yields (fun r => ∃ F, Kept r.2 (n.turned c (viewOf β s) y) F
    (FirmUp.adds (.turn c y) r.1 s r.2 l) ∧ ∀ k u, F k u → (n.turned c (viewOf β s) y).counts k u) (MoulinUnaided.Box.answer (.turn c y) s) := by
  obtain ⟨⟨F, K, hF⟩, sh⟩ := h
  cases y with
  | two y =>
    rw [turned_two]
    refine (K.two y).mono fun ⟨m, s'⟩ h => ⟨F, ?_, by split_ifs <;> exact hF⟩
    cases m with
    | none => exact h.2 rfl ▸ h.1
    | some m => exact h.1
  | four y =>
    obtain ⟨m, e, h⟩ := turned_four β (c := c) K y
    rw [e]
    refine (K.four y (fun u a => (a.out2 = none ∧ a.out3 = none ∧ a.out4 = none) ∧ Sent s u a)
      (l' := FirmUp.adds (.turn c (.four y)) (some .quiet) s s l) (fun u a ts hl ht => ?_) fun h => ?_).mono
      fun ⟨v, s'⟩ h' => ?_
    · obtain ⟨ha, hu, -⟩ := led_iff.1 hl
      obtain ⟨u', hu', w⟩ := sh a (List.mem_of_getElem? ha)
      obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
      simp only [ht] at w
      have : (a.out2 = none ∧ a.out3 = none ∧ a.out4 = none) ∧ Sent s u a ↔ a.out2 = none ∧ a.out3 = none ∧ a.out4 = none :=
        and_iff_left_of_imp fun o => ⟨w.1 o.1, w.2.1.1 o.2.1, w.2.2.1 o.2.2⟩
      simp only [FirmUp.adds, hl, ht, this]
    · simp only [FirmUp.adds]
      split
      · next u a hl => split; exacts [(h _ _ _ hl ‹_›).elim, rfl]
      · rfl
    · have k := h'.1.marks m
      cases v with
      | none => exact ⟨_, h'.2 rfl ▸ k, fun k u f => (h k u).2 (f.imp (hF k u) fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e.2⟩)⟩
      | some v => exact ⟨_, k, fun k u f => (h k u).2 (f.imp (hF k u) fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e.2⟩)⟩
  | _ => exact Yields.mono (K.quiet (by trivial)) fun r h => ⟨F, h, hF⟩

def Calm : Ask G → Prop | .up x => Quiet x.1 | .coin .. => True | .gate .. => False
def CalmLow : Low G → Prop | .pass x => Calm x | _ => True
theorem layer_calm (K) {x : Ask G} (hx : Calm x) (log) : Only CalmLow (layer β K x log) := by
  unfold layer
  split
  · next r j y _ =>
    split_ifs
    · trivial
    refine .bind (.call trivial) fun v => .bind (.call trivial) fun P => ?_
    have go : Only CalmLow (call (Low.pass (net r j (up β y))) : Prog (Low G) Low.Reply _) := .call trivial
    unfold takes
    dsimp only
    split
    · exact go.bind fun _ => by split_ifs; exacts [.map (.call trivial), trivial]
    · exact go.bind fun _ => by split_ifs; exacts [.map (.call trivial), trivial]
    · split_ifs
      · exact go.bind fun _ => by split; exacts [.map (.call trivial), trivial]
      · trivial
    · split_ifs
      · exact .bind (.call trivial) fun _ => go.map
      · trivial
    · exact go.map
  · exact .map (.call trivial)
  · exact .map (.call trivial)
  · exact .map (.call hx)
theorem ask_cases (x : Ask G) : (Calm x ∧ (∀ v r n, note x v r n = n) ∧ ∀ s l, adds x s l = l) ∨
    (∃ c y, x = .up ⟨.turn c y, trivial⟩) ∨ ∃ rid a u out, x = .gate rid a u out := by
  rcases x with ⟨x, hx⟩ | _ | _
  · cases x <;> first | exact hx.elim | exact .inl ⟨trivial, fun _ _ _ => rfl, fun _ _ => rfl⟩ | exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inl ⟨trivial, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · exact .inr (.inr ⟨_, _, _, _, rfl⟩)
end Moulin.Proof.Real.Firm.Scribe
