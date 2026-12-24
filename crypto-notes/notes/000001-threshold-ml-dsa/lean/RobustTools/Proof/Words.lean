import RobustTools.Proof.WordsLaw
/-! Places under words: each message is uniform on the tables that fit the log, or the log fixes it. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Wording
open SeedEngine (Points Sets Slots)
open SeedEngine.Proof.Hidden (Shows)

namespace Place
variable {H : Type} [Fintype H] {f : ℕ} {G : Wording H f}

/-- The factor of the word in a message. -/
def factor (a : Shape H G.S) (p : G.Pos) (j : H) : G.R p := a.how.elim (fun _ => 1) fun s => (G.pts p).weight ((G.slots p).a s) a.P j

omit [Fintype H] in
theorem factor_unit (a : Shape H G.S) (p : G.Pos) (j : H) : IsUnit (factor a p j) := by
  unfold factor
  rcases a.how with σ | s
  · exact isUnit_one
  · exact Points.isUnit_weight ((G.slots p).slot s) _ _

/-- The hidden part of the word. -/
abbrev hid (w : G.Table) (g : G.Label) (a : Shape H G.S) (p : G.Pos) : H → G.R p := word (G.slots p) a.P a.σ (only G.hidden (w g p))

theorem real_eq (w : G.Table) (c : G.Send) (p : G.Pos) :
    real w c p = if c.j ∈ (c.frame p).P then c.t p + factor (c.frame p) p c.j * hid w c.g (c.frame p) p c.j else 0 := rfl

theorem real_add (w e : G.Table) (c : G.Send) (p : G.Pos) : real (w + e) c p =
    real w c p + if c.j ∈ (c.frame p).P then factor (c.frame p) p c.j * hid e c.g (c.frame p) p c.j else 0 := by
  simp only [real_eq, hid, Pi.add_apply, Word.only_add, Word.word_add]
  split_ifs
  · ring
  · rw [add_zero]

/-- The table gives each message of the log. -/
def Fits (s : G.Log) (w : G.Table) : Prop := ∀ g j y, s.sent g j = some y → y.2.2 = real w ⟨g, j, y.1, y.2.1⟩

def note (s : G.Log) (c : G.Send) (m : G.Msg) : G.Log :=
  ⟨update s.sent c.g (update (s.sent c.g) c.j (some (c.frame, c.t, m))), s.foul ∨ s.Fouls c⟩

theorem fits_note {s : G.Log} {c : G.Send} (h : s.sent c.g c.j = none) (m : G.Msg) (w : G.Table) :
    Fits (note s c m) w ↔ Fits s w ∧ real w c = m := by
  have other {g j} (n : ¬ (g = c.g ∧ j = c.j)) : (note s c m).sent g j = s.sent g j := by
    by_cases a : g = c.g
    · subst a; simp [note, not_and.1 n rfl]
    · simp [note, a]
  constructor
  · refine fun k => ⟨fun g j y e => k g j y ?_, (k c.g c.j (c.frame, c.t, m) (by simp [note])).symm⟩
    rw [other, e]
    rintro ⟨rfl, rfl⟩
    simp [h] at e
  · rintro ⟨k, rfl⟩ g j y e
    by_cases a : g = c.g ∧ j = c.j
    · obtain ⟨rfl, rfl⟩ := a
      simp only [note, update_self, Option.some.injEq] at e
      subst e; rfl
    · exact k _ _ _ ((other a).symm.trans e)

variable {s : G.Log} {c : G.Send} (ok : Hides G.corrupt G.hidden) (fair : ¬ s.Fouls c)
include fair

omit [Fintype H] in
theorem unsent : s.sent c.g c.j = none := by_contra fun h => fair (.inr (.inl h))
omit [Fintype H] in
theorem same {l y} (e : s.sent c.g l = some y) : y.1 = c.frame := by_contra fun h => fair (.inr (.inr (.inl ⟨l, y, e, h⟩)))
omit [Fintype H] in
theorem wide {p} (hj : c.j ∈ (c.frame p).P) : 2 * f + #(c.frame p).σ ≤ #(c.frame p).P :=
  not_lt.1 fun h => fair (.inr (.inr (.inr ⟨p, hj, h⟩)))
omit [Fintype H] in
theorem new {p} (hj : c.j ∈ (c.frame p).P) : c.j ∈ ((c.frame p).P \ G.corrupt) \ s.earlier c p :=
  mem_sdiff.2 ⟨mem_sdiff.2 ⟨hj, fun h => fair (.inl h)⟩, fun h => (mem_filter.1 h).2 (unsent fair)⟩

include ok in
/-- On a table that fits, message less term is the weighted hidden word. -/
theorem gap_eq {w : G.Table} (k : Fits s w) {p l} (hl : l ∈ G.corrupt ∩ (c.frame p).P ∪ s.earlier c p) :
    s.gap c p l = factor (c.frame p) p l * hid w c.g (c.frame p) p l := by
  unfold Log.gap
  rcases e : s.sent c.g l with _ | y
  · rcases mem_union.1 hl with h | h
    · rw [hid, (Word.isWord_only _ ok.2.1 _).2 l h, mul_zero]; rfl
    · exact absurd e (mem_filter.1 h).2
  · have := congrFun (k _ _ _ e) p
    rw [real_eq, same fair e] at this
    simp only [Option.map_some, Option.getD_some, this]
    rw [if_pos (Word.mem_of_node (filter_subset _ _) hl), add_sub_cancel_left]

include ok in
/-- The simulated message from the true one is the true one. -/
theorem message_real {w : G.Table} (k : Fits s w) : s.message c (real w c) = real w c := funext fun p => by
  unfold Log.message
  dsimp only
  split_ifs with hj hE
  · rfl
  · have gap (l) := gap_eq ok fair k (p := p) (l := l)
    have word := Word.isWord_only (G.slots p) (P := (c.frame p).P) (σ := (c.frame p).σ) ok.2.1 (w c.g p)
    have sub : s.earlier c p ⊆ (c.frame p).P \ G.corrupt := filter_subset _ _
    have new := new fair hj
    rw [real_eq, if_pos hj]
    congr 1
    unfold factor hid Shape.σ at *
    generalize s.earlier c p = E at *
    rcases e : (c.frame p).how with σ | a <;> simp only [e, Sum.elim_inl, Sum.elim_inr, id, one_mul] at *
    · rw [Word.fixed _ sub (not_lt.1 hE) word hj]
      exact Word.extend_congr _ gap _
    · have all : E = ((c.frame p).P \ G.corrupt).erase c.j := by
        refine eq_of_subset_of_card_le (subset_erase.2 ⟨sub, (mem_sdiff.1 new).2⟩) ?_
        rw [card_erase_of_mem (mem_sdiff.1 new).1, ← Word.room_single a]
        exact not_lt.1 hE
      have := Word.sum_honest _ word
      rw [← add_sum_erase _ _ (mem_sdiff.1 new).1, ← all] at this
      rw [sum_congr rfl fun l hl => gap l (mem_union_right _ hl)]
      exact (eq_neg_of_add_eq_zero_left this).symm
  · rw [real_eq, if_neg hj]

include ok in
/-- A translation of the table keeps the log and moves the free places of the message by `δ`. -/
theorem shift (δ : G.Msg) : ∃ e, (∀ w, Fits s (w + e) ↔ Fits s w) ∧ ∀ w, s.message c (real (w + e) c) = s.message c (real w c + δ) := by
  have one (p : G.Pos) : ∃ r : Sets H f → Coeffs H (G.R p),
      (c.j ∈ (c.frame p).P → #(s.earlier c p) < room (c.frame p).P (c.frame p).σ G.corrupt →
        factor (c.frame p) p c.j * word (G.slots p) (c.frame p).P (c.frame p).σ (only G.hidden r) c.j = δ p) ∧
      ∀ l ∈ s.earlier c p, word (G.slots p) (c.frame p).P (c.frame p).σ (only G.hidden r) l = 0 := by
    by_cases h : c.j ∈ (c.frame p).P ∧ #(s.earlier c p) < room (c.frame p).P (c.frame p).σ G.corrupt
    · obtain ⟨r, h1, h2⟩ := Word.move (G.slots p) ok (wide fair h.1) (filter_subset _ _) (new fair h.1) h.2
        (Ring.inverse (factor (c.frame p) p c.j) * δ p)
      exact ⟨r, fun _ _ => by rw [h1, ← mul_assoc, Ring.mul_inverse_cancel _ (factor_unit ..), one_mul], h2⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h, fun l _ => by rw [Word.only_zero, Word.word_zero]⟩
  choose r moves keeps using one
  refine ⟨Pi.single c.g r, fun w => forall₃_congr fun g l y => imp_congr_right fun e => iff_of_eq (congrArg _ (funext fun p => ?_)),
    fun w => funext fun p => ?_⟩
  · rw [real_add, add_eq_left]
    split_ifs with hl
    swap; · rfl
    refine mul_eq_zero_of_right _ ?_
    by_cases a : g = c.g
    · subst a
      dsimp only at hl ⊢
      rw [same fair e] at hl ⊢
      rw [hid, Pi.single_eq_same]
      by_cases b : l ∈ G.corrupt
      · exact (Word.isWord_only _ ok.2.1 _).2 l (mem_inter.2 ⟨b, hl⟩)
      · exact keeps p l (mem_filter.2 ⟨mem_sdiff.2 ⟨hl, b⟩, by simp [e]⟩)
    · dsimp only
      rw [hid, Pi.single_eq_of_ne a, Pi.zero_apply, Word.only_zero, Word.word_zero]
  · unfold Log.message
    dsimp only
    split_ifs with hj hE
    · rw [real_add, if_pos hj, hid, Pi.single_eq_same, moves p hj hE, Pi.add_apply]
    · rfl
    · rfl
omit fair

theorem step (ok : Hides G.corrupt G.hidden) (c : G.Send) (s : G.Log) :
    Table.Step (unif G.Table) real ideal Fits (·.foul) (fun _ => True) c s := by
  by_cases fair : s.Fouls c
  · exact .inl fun r hr => by
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inr fair
  refine .inr ⟨note s c, Table.shows_congr (Table.shows_read (φ := (real · c)) (fun u => (s.message c u, note s c (s.message c u))) fun δ => ?_)
    fun w k => by rw [message_real ok fair k], fun w _ => ⟨trivial, fits_note (unsent fair) _⟩⟩
  obtain ⟨e, h1, h2⟩ := shift ok fair δ
  exact ⟨e, h1, fun w => by rw [h2]⟩
end Place

theorem words : Words := fun _ _ _ _ ok _ A => Table.within (fun c s h r hr => by
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .inl h) (fun c s _ => Place.step ok c s) trivial (fun _ _ _ _ e => by cases e) A

end RobustTools.Proof
