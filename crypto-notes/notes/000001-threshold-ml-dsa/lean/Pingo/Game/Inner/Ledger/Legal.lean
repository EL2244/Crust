import Pingo.Game.Inner.Ledger.Lookup

/-! # Pingo: ledgers of allowed calls

An allowed call keeps each value that the ledger has registered. `Legal` names the ledgers that allowed calls build. -/
noncomputable section
namespace Pingo.Ledger
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {l l' : Ledger Γ}
  {x y : Inner Γ} {a : x.Ans}

/-! ## One call -/
theorem Allows.layout (h : l.Allows C T pick x) {pid L} (e : l.layout pid = some L) : Ledger.layout (⟨x, a⟩ :: l) pid = some L := by
  cases x <;> try exact e
  simp only [layout_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.listed (h : l.Allows C T pick x) {lst p} (e : l.listed lst = some p) : Ledger.listed (⟨x, a⟩ :: l) lst = some p := by
  cases x <;> try exact e
  simp only [listed_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.scene (h : l.Allows C T pick x) {vw s} (e : l.scene vw = some s) : Ledger.scene (⟨x, a⟩ :: l) vw = some s := by
  cases x <;> try exact e
  simp only [scene_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.twist (h : l.Allows C T pick x) {pid b k j w} (e : l.twist pid b k j = some w) : Ledger.twist (⟨x, a⟩ :: l) pid b k j = some w := by
  cases x <;> try exact e
  simp only [twist_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.scored (h : l.Allows C T pick x) {pid b k j v} (e : l.scored pid b k j = some v) : Ledger.scored (⟨x, a⟩ :: l) pid b k j = some v := by
  cases x <;> try exact e
  simp only [scored_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.tossed (h : l.Allows C T pick x) {pid b k v} (e : l.tossed pid b k = some v) : Ledger.tossed (⟨x, a⟩ :: l) pid b k = some v := by
  cases x <;> try exact e
  simp only [tossed_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.weighed (h : l.Allows C T pick x) {ct j v} (e : l.weighed ct j = some v) : Ledger.weighed (⟨x, a⟩ :: l) ct j = some v := by
  cases x <;> try exact e
  simp only [weighed_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e
theorem Allows.place (h : l.Allows C T pick x) {ct v} (e : l.place ct = some v) : Ledger.place (⟨x, a⟩ :: l) ct = some v := by
  obtain ⟨p, b, L⟩ := v
  have e' := place_some.1 e
  refine place_some.2 ⟨?_, h.layout e'.2⟩
  cases x <;> try exact e'.1
  simp only [content_hit, Allows] at h ⊢; split_ifs with q
  · cases q; simp_all
  · exact e'.1
theorem Allows.proved (h : l.Allows C T pick x) {ct j v} (e : l.proved ct j = some v) : Ledger.proved (⟨x, a⟩ :: l) ct j = some v := by
  cases x <;> try exact e
  rw [proved_other, e]; intro q; cases q; exact h.1 _ ⟨_, proved_mem (k := v.1) (v := v.2) e⟩
theorem Allows.replied (h : l.Allows C T pick x) {ct j v} (e : l.replied ct j = some v) :
    Ledger.replied (⟨x, a⟩ :: l) ct j = some v := by
  cases x <;> try exact e
  rw [replied_hit, if_neg, e]; intro q; cases q; obtain ⟨u, _, m, -⟩ := replied_mem e; exact h.1 u ⟨_, m⟩
theorem folded_prefix {ct j} : l.folded ct j <+: folded (⟨x, a⟩ :: l) ct j := by
  cases x <;> try exact List.prefix_rfl
  rw [folded_hit]; split_ifs; exacts [List.prefix_append .., List.prefix_rfl]
/-- A folding with nine coins takes no further coin. -/
theorem Allows.folded (h : l.Allows C T pick x) {ct j} (e : 9 ≤ (l.folded ct j).length) :
    Ledger.folded (⟨x, a⟩ :: l) ct j = l.folded ct j := by
  cases x <;> try rfl
  rw [folded_hit, if_neg]; intro q; cases q; exact absurd h.2.1 (not_lt.2 e)

/-! ## Legal ledgers -/
/-- The ledgers that allowed calls build. -/
inductive Legal (C : Finset (Party Γ)) : Ledger Γ → Prop
  | nil : Legal C []
  | cons {l : Ledger Γ} {x : Inner Γ} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} (a : x.Ans) :
      Legal C l → l.Allows C T pick x → Legal C (⟨x, a⟩ :: l)
theorem Legal.tail {e} (h : Legal C (e :: l)) : Legal C l := by cases h; assumption
theorem Legal.head (h : Legal C (⟨x, a⟩ :: l)) : ∃ T pick, l.Allows C T pick x := by
  generalize e : (⟨x, a⟩ : Σ x : Inner Γ, x.Ans) = z at h
  cases h with | cons _ _ h => cases e; exact ⟨_, _, h⟩
theorem Legal.of_suffix (h : Legal C l') (s : l <:+ l') : Legal C l := by
  obtain ⟨t, rfl⟩ := s
  induction t with
  | nil => exact h
  | cons e t ih => exact ih h.tail
/-- What each allowed call keeps holds on all later legal ledgers. -/
theorem Legal.later {P : Ledger Γ → Prop} (h : Legal C l') (s : l <:+ l') (p : P l)
    (k : ∀ {l : Ledger Γ} {T pick} {x : Inner Γ} (a : x.Ans), Legal C l → l.Allows C T pick x → P l → P (⟨x, a⟩ :: l)) : P l' := by
  obtain ⟨t, rfl⟩ := s
  induction t with
  | nil => exact p
  | cons e t ih => obtain ⟨T, pick, u⟩ := h.head; exact k _ h.tail u (ih h.tail)
/-- The ledger at the time of a call. -/
theorem Legal.of_mem (h : Legal C l) (m : ⟨x, a⟩ ∈ l) : ∃ (l₀ : Ledger Γ) (T : Tapes Γ) (pick : Dig → Serial → Serial → Option Challenge), (⟨x, a⟩ :: l₀) <:+ l ∧ Legal C l₀ ∧ l₀.Allows C T pick x := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem m
  have u := h.of_suffix (List.suffix_append s _)
  obtain ⟨T, pick, v⟩ := u.head
  exact ⟨t, T, pick, List.suffix_append .., u.tail, v⟩
/-- Of two entries, one came later. -/
theorem Legal.two (h : Legal C l) {b : y.Ans} (m : ⟨x, a⟩ ∈ l) (m' : ⟨y, b⟩ ∈ l) : (⟨x, a⟩ : Σ x : Inner Γ, x.Ans) = ⟨y, b⟩ ∨
    (∃ (l₀ : Ledger Γ) (T : Tapes Γ) (pick : Dig → Serial → Serial → Option Challenge), l₀ <:+ l ∧ Legal C l₀ ∧ l₀.Allows C T pick x ∧ ⟨y, b⟩ ∈ l₀) ∨
    ∃ (l₀ : Ledger Γ) (T : Tapes Γ) (pick : Dig → Serial → Serial → Option Challenge), l₀ <:+ l ∧ Legal C l₀ ∧ l₀.Allows C T pick y ∧ ⟨x, a⟩ ∈ l₀ := by
  induction h with
  | nil => cases m
  | cons c hl u ih =>
    rcases List.mem_cons.1 m with e | m₁ <;> rcases List.mem_cons.1 m' with e' | m₂
    · exact .inl (e.trans e'.symm)
    · cases e; exact .inr (.inl ⟨_, _, _, List.suffix_cons .., hl, u, m₂⟩)
    · cases e'; exact .inr (.inr ⟨_, _, _, List.suffix_cons .., hl, u, m₁⟩)
    · refine (ih m₁ m₂).imp_right (Or.imp ?_ ?_) <;>
        exact fun ⟨l₀, T, p, s, r⟩ => ⟨l₀, T, p, s.trans (List.suffix_cons ..), r⟩

section Later
variable (h : Legal C l') (s : l <:+ l')
include h s
theorem Legal.layout_later {pid v} (e : l.layout pid = some v) : l'.layout pid = some v :=
  h.later (P := fun l => l.layout pid = some v) s e fun _ _ u => u.layout
theorem Legal.listed_later {lst v} (e : l.listed lst = some v) : l'.listed lst = some v :=
  h.later (P := fun l => l.listed lst = some v) s e fun _ _ u => u.listed
theorem Legal.place_later {ct v} (e : l.place ct = some v) : l'.place ct = some v :=
  h.later (P := fun l => l.place ct = some v) s e fun _ _ u => u.place
theorem Legal.scene_later {vw v} (e : l.scene vw = some v) : l'.scene vw = some v :=
  h.later (P := fun l => l.scene vw = some v) s e fun _ _ u => u.scene
theorem Legal.twist_later {pid b k j v} (e : l.twist pid b k j = some v) : l'.twist pid b k j = some v :=
  h.later (P := fun l => l.twist pid b k j = some v) s e fun _ _ u => u.twist
theorem Legal.scored_later {pid b k j v} (e : l.scored pid b k j = some v) : l'.scored pid b k j = some v :=
  h.later (P := fun l => l.scored pid b k j = some v) s e fun _ _ u => u.scored
theorem Legal.tossed_later {pid b k v} (e : l.tossed pid b k = some v) : l'.tossed pid b k = some v :=
  h.later (P := fun l => l.tossed pid b k = some v) s e fun _ _ u => u.tossed
theorem Legal.weighed_later {ct j v} (e : l.weighed ct j = some v) : l'.weighed ct j = some v :=
  h.later (P := fun l => l.weighed ct j = some v) s e fun _ _ u => u.weighed
theorem Legal.proved_later {ct j v} (e : l.proved ct j = some v) : l'.proved ct j = some v :=
  h.later (P := fun l => l.proved ct j = some v) s e fun _ _ u => u.proved
theorem Legal.replied_later {ct j v} (e : l.replied ct j = some v) : l'.replied ct j = some v :=
  h.later (P := fun l => l.replied ct j = some v) s e fun _ _ u => u.replied
end Later

/-- In a legal ledger, the pool of a content has a layout. -/
theorem Legal.content_place (h : Legal C l) {ct p b} (e : l.content ct = some (p, b)) : ∃ L, l.place ct = some (p, b, L) := by
  obtain ⟨_, m⟩ := content_mem e
  obtain ⟨l₀, T, pick, s, -, -, L, u, -⟩ := h.of_mem m
  exact ⟨L, place_some.2 ⟨e, h.layout_later ((List.suffix_cons ..).trans s) u⟩⟩
theorem Legal.place_eq_none (h : Legal C l) {ct} : l.place ct = none ↔ ∀ p b, ¬ l.Has (.content ct p b) := by
  rw [← content_eq_none]
  refine ⟨fun e => ?_, fun e => by rw [place_eq, e]; rfl⟩
  rcases u : l.content ct with _ | ⟨p, b⟩
  · rfl
  · obtain ⟨L, v⟩ := h.content_place u; simp [e] at v
/-- A new pool changes the place of no content. -/
theorem Legal.place_pool (h : Legal C l) {p L} (u : l.layout p = none) (ct : Dig) (a : Unit) :
    place (⟨.pool p L, a⟩ :: l) ct = l.place ct := by
  rcases e : l.place ct with _ | v
  · rw [place_eq, content_skip _ (by simp), content_eq_none.2 (h.place_eq_none.1 e)]; rfl
  · exact Allows.place (C := C) (T := fun _ _ => default) (pick := fun _ _ _ => none) (x := .pool p L) u e

/-! ## Calls that are made once -/
/-- The calls that the rules allow once. -/
def _root_.Pingo.Inner.Once : Inner Γ → Prop
  | .read .. | .coins _ | .coin .. | .tryLeaf .. | .tryTurn .. | .trySd .. | .tryGate .. | .tryKey .. => False
  | _ => True
theorem Allows.fresh (u : l.Allows C T pick x) (h : Legal C l) (o : x.Once) : ¬ l.Has x := by
  cases x <;> simp only [Inner.Once, Allows] at o u
  case pool => exact layout_eq_none.1 u _
  case list => exact listed_eq_none.1 u.1 _
  case point => obtain ⟨p, e, -, v⟩ := u; exact v _ e
  case toss => exact tossed_eq_none.1 u.1 _
  case cells => exact twist_eq_none.1 u.1 _
  case content => exact h.place_eq_none.1 u.1 _ _
  case bind => obtain ⟨p, e, -, v⟩ := u; exact v _ e
  case reply => exact u.1 _
  case opens => obtain ⟨-, p, e, v, -⟩ := u; exact fun m => v ⟨_, _, _, e, m⟩
  case score => exact scored_eq_none.1 u.1 _
  case prove => exact u.1 _
  case weights => exact weighed_eq_none.1 u.2 _
  case view => exact scene_eq_none.1 u.1 _
  case respond => obtain ⟨s, e, v, -⟩ := u; exact v _ _ e rfl
  all_goals exact u.1
theorem Allows.got (u : l.Allows C T pick x) (h : Legal C l) (o : y.Once) {v} (e : l.got y = some v) :
    Ledger.got (⟨x, a⟩ :: l) y = some v := by
  rw [got_skip, e]; rintro rfl; exact u.fresh h o ⟨_, got_mem e⟩
theorem Legal.got_later (h : Legal C l') (s : l <:+ l') (o : y.Once) {v} (e : l.got y = some v) : l'.got y = some v :=
  h.later (P := fun l => l.got y = some v) s e fun _ k u => u.got k o
theorem Legal.got_iff (h : Legal C l) (o : x.Once) : l.got x = some a ↔ ⟨x, a⟩ ∈ l := by
  refine ⟨got_mem, fun m => ?_⟩
  obtain ⟨l₀, -, -, s, -⟩ := h.of_mem m
  exact h.got_later s o got_hit
theorem Legal.answer_unique (h : Legal C l) (o : x.Once) {a' : x.Ans} (m : ⟨x, a⟩ ∈ l) (m' : ⟨x, a'⟩ ∈ l) : a = a' :=
  Option.some.inj (((h.got_iff o).2 m).symm.trans ((h.got_iff o).2 m'))
end Pingo.Ledger
