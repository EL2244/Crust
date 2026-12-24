import KeyMoves.Bytes.Proof.ParseBase

/-! # In a book with no accident each reading is injective -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {b : Book F} {σ : Term T} {s d n : ℕ}

namespace Case
namespace Fine
variable (f : X.Fine b)
include f
theorem invite_inj : Injective (b.invite X.G) := fun x y h => by
  cases x <;> cases y <;> simp_all [Book.invite, X.G.com_inj.eq_iff, f.name_inj.eq_iff]
theorem heard_inj : Injective (b.heard X.G) := List.map_injective_iff.2 fun _ _ h => Prod.ext (Prod.mk.inj h).1 (f.nonce_inj (Prod.mk.inj h).2)
theorem pairs_inj : Injective (b.pairs X.G) := List.map_injective_iff.2 fun _ _ h => Prod.ext (Prod.mk.inj h).1 (f.name_inj (Prod.mk.inj h).2)
theorem sealRow_inj : Injective (b.sealRow X.G) := List.map_injective_iff.2 fun _ _ h => Prod.ext (Prod.mk.inj h).1 (f.seal_inj (Prod.mk.inj h).2)
theorem seals_inj : Injective (b.seals X.G) := List.map_injective_iff.2 fun _ _ h => Prod.ext (Prod.mk.inj h).1 (f.sealRow_inj (Prod.mk.inj h).2)
theorem sheet_inj : Injective (b.sheet X.G) := fun x y h => by
  cases x; cases y; simp_all [Book.sheet, X.G.com_inj.eq_iff, f.name_inj.eq_iff, f.seals_inj.eq_iff]
theorem genesis_inj : Injective (b.genesis X.G) := fun x y h => by
  cases x; cases y; simp_all [Book.genesis, X.G.com_inj.eq_iff, f.name_inj.eq_iff]
theorem request_inj : Injective (b.request X.G) := fun x y h => by
  cases x; cases y
  simp_all [Book.request, X.G.com_inj.eq_iff, f.nonce_inj.eq_iff, f.ct_inj.eq_iff, (List.map_injective_iff.2 f.name_inj).eq_iff]
theorem order_inj : Injective (b.order X.G) := fun x y h => by
  cases x; cases y; simp_all [Book.order, X.G.com_inj.eq_iff, f.name_inj.eq_iff, (List.map_injective_iff.2 f.nonce_inj).eq_iff]
theorem use_inj : Injective (b.use X.G) := fun x y h => by cases x <;> cases y <;> simp_all [Book.use, f.name_inj.eq_iff]
theorem pairUse_inj : Injective (b.pairUse X.G) := fun x y h => by cases x <;> cases y <;> simp_all [Book.pairUse, f.name_inj.eq_iff]
theorem birth_inj : Injective (b.birth X.G) := fun x y h => by
  cases x; cases y; simp_all [Book.birth, X.G.com_inj.eq_iff, f.name_inj.eq_iff, f.pairs_inj.eq_iff]
theorem leaf_inj (K nc) : Injective (b.leaf X.G K nc) := fun x y h => by
  cases x; cases y
  simp only [Book.leaf, Leaf.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl, a, c, e, g⟩ := h
  exact ⟨rfl, rfl, X.G.ekIn_inj a, f.ct_inj c, f.half_inj _ _ _ _ e, f.half_inj _ _ _ _ g⟩
theorem wrapTo_inj (p) : Injective (b.wrapTo X.G p) := fun x y h => by
  unfold Book.wrapTo at h
  split at h
  · exact f.wrap_inj h
  · cases x; cases y; simp_all [junk]
theorem entry_inj (p) : Injective (b.entry X.G p) := fun x y h => by
  cases x <;> cases y <;> simp_all [Book.entry, (f.wrapTo_inj p).eq_iff, f.sealRow_inj.eq_iff]
theorem answer_inj (p) : Injective (b.answer X.G p) := fun x y h => by
  cases x; cases y
  simp only [Book.answer, Answer.mk.injEq] at h ⊢
  refine ⟨List.map_injective_iff.2 (fun x y h => ?_) h.1, Option.map_injective f.ct_inj h.2.1, List.map_injective_iff.2 (fun x y h => ?_) h.2.2⟩
  · simp only [Prod.mk.injEq, X.G.com_inj.eq_iff, f.name_inj.eq_iff] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · simp only [Prod.mk.injEq, (f.wrapTo_inj p).eq_iff, f.name_inj.eq_iff] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
theorem marks_inj (rid) : Injective fun m : List (Finset ℕ × Key (On T)) => m.map fun y => (y.1, b.mark X.G rid y.1 y.2) :=
  List.map_injective_iff.2 fun ⟨_, _⟩ ⟨_, _⟩ h => by obtain ⟨rfl, h⟩ := Prod.mk.inj h; exact Prod.ext rfl (f.mark_inj _ _ h)
theorem seedHashes_inj : Injective fun m : List (ℕ × Key (On T)) => m.map fun y => (y.1, b.seedHash X.G y.1 y.2) :=
  List.map_injective_iff.2 fun ⟨_, _⟩ ⟨_, _⟩ h => by obtain ⟨rfl, h⟩ := Prod.mk.inj h; exact Prod.ext rfl (f.seedHash_inj _ h)
theorem sent_inj {K : Role → Com (On T)} {nc x y} (h : b.leaf X.G (K x.dst) nc x = b.leaf X.G (K y.dst) nc y) : x = y := by
  have : x.dst = y.dst := (congrArg Leaf.dst h :)
  rw [this] at h; exact f.leaf_inj _ _ h
set_option maxHeartbeats 1000000 in
theorem word_inj : Injective (b.word X.G) := fun x y h => by
  cases x <;> cases y <;> simp only [Book.word, reduceCtorEq] at h <;> try rfl
  case leaf.leaf v _ _ _ _ _ | dispute.dispute v _ _ _ _ _ =>
    simp only [Word.leaf.injEq, Word.dispute.injEq, f.invite_inj.eq_iff, f.nonce_inj.eq_iff] at h
    obtain ⟨rfl, rfl, h⟩ := h; rw [f.sent_inj (K := fun l => v.side l.new) h]
  case tag.tag =>
    simp only [Word.tag.injEq, f.name_inj.eq_iff, f.ct_inj.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, h⟩ := h; rw [f.entry_inj _ h]
  case entry.entry =>
    simp only [Word.entry.injEq, f.name_inj.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, h, h'⟩ := h; rw [f.marks_inj _ h, f.print_inj _ _ _ h']
  case seeds.seeds =>
    simp only [Word.seeds.injEq, f.name_inj.eq_iff] at h
    obtain ⟨rfl, h⟩ := h; rw [f.seedHashes_inj h]
  case cellPad.cellPad | saltPad.saltPad =>
    simp only [Word.cellPad.injEq, Word.saltPad.injEq, f.name_inj.eq_iff, f.request_inj.eq_iff, f.ct_inj.eq_iff] at h
    obtain ⟨rfl, h, rfl, rfl⟩ := h; rw [X.G.ekIn_inj h]
  case answer.answer =>
    simp only [Word.answer.injEq, f.request_inj.eq_iff] at h
    obtain ⟨rfl, h, h'⟩ := h; rw [Option.map_injective X.G.ekOf_inj h, f.answer_inj _ h']
  all_goals simp_all [X.G.com_inj.eq_iff, X.G.task_inj.eq_iff, f.name_inj.eq_iff, f.invite_inj.eq_iff, f.nonce_inj.eq_iff, f.ct_inj.eq_iff, f.heard_inj.eq_iff,
    f.pairs_inj.eq_iff, f.seals_inj.eq_iff, f.sheet_inj.eq_iff, f.genesis_inj.eq_iff, f.order_inj.eq_iff, f.use_inj.eq_iff, f.pairUse_inj.eq_iff]
theorem under_inj (n) : Injective (b.under X.G · n) := fun s s' h => by
  simp only [Book.under] at h
  split at h
  · split at h <;> split at h
    · next a a' => exact Option.some.inj (a.symm.trans a')
    · next a _ => rw [h] at a; cases a
    · next _ a => rw [← h] at a; cases a
    · exact Key.own.inj h
  · split at h
    · rcases e : b.sum X.G s with _ | k <;> rcases e' : b.sum X.G s' with _ | k' <;> simp only [e, e', Option.getD_some, Option.getD_none] at h
      · exact Key.own.inj h
      · obtain ⟨x, y, rfl, -⟩ := f.sum_iff.1 e'; cases h
      · obtain ⟨x, y, rfl, -⟩ := f.sum_iff.1 e; cases h
      · obtain ⟨x, y, rfl, -, -, -, a⟩ := f.sum_iff.1 e; obtain ⟨x', y', rfl, -, -, -, a'⟩ := f.sum_iff.1 e'
        cases h; exact a.symm.trans a'
    · exact f.key_inj h
theorem labelled_inj {s s' d d'} (h : b.under X.G s (b.name X.G d) = b.under X.G s' (b.name X.G d')) (e : b.name X.G d = b.name X.G d') : s = s' ∧ d = d' := by
  cases f.name_inj e; exact ⟨f.under_inj _ h, rfl⟩
set_option maxHeartbeats 1000000 in
theorem term_inj : Injective (b.term X.G) := fun x y h => by
  cases x <;> cases y <;> simp only [Book.term] at h
  case prf.prf => simp only [Term.key.injEq, Key.prf.injEq] at h; obtain ⟨rfl, rfl⟩ := f.labelled_inj h.1 h.2; rfl
  case mac.mac => simp only [Term.mac.injEq] at h; obtain ⟨rfl, rfl⟩ := f.labelled_inj h.1 h.2; rfl
  case cell.cell =>
    split at h <;> split at h <;> simp only [reduceCtorEq, Term.seal.injEq, Term.cell.injEq, f.key_inj.eq_iff] at h
    · next a a' => subst h; cases (f.sealed _ a).2 _ a' rfl; rfl
    · rw [h.1, h.2]
  case seed.seed k nc i k' nc' i' =>
    (repeat' split at h) <;> simp only [reduceCtorEq, Term.seed.injEq, Term.other.injEq] at h <;> try exact h
    next e a _ _ _ e' a' =>
      obtain ⟨rfl, rfl, c⟩ := h
      rw [f.key_inj (e.trans e'.symm), f.nonce_inj (a.1.trans a'.1.symm), show i = i' by cases i; cases i'; simp_all]
  all_goals (repeat' split at h) <;> simp_all [f.name_inj.eq_iff, f.word_inj.eq_iff, f.key_inj.eq_iff, f.nonce_inj.eq_iff]
theorem spot_inj : Injective (b.spot X.G) := fun x y h => by
  have form (z : Pos (On T)) : b.spot X.G z = .inr (.priv z) ∨ (∃ s, z.1 = some (.own s) ∧ (∀ g, b.name X.G z.2 ≠ X.G.H (.weights g)) ∧
      b.spot X.G z = .inl (some (b.under X.G s (b.name X.G z.2)), b.name X.G z.2)) ∨
      (z.1 = some .common ∧ (∃ g, b.name X.G z.2 = X.G.H (.weights g)) ∧ b.spot X.G z = .inl (some .common, b.name X.G z.2)) ∨
      (z.1 = none ∧ b.spot X.G z = .inl (none, b.name X.G z.2)) := by
    unfold Book.spot
    split
    · split
      · exact .inl rfl
      · exact .inl rfl
      · next a c => exact .inr (.inl ⟨_, rfl, fun g e => a g (by rw [e, X.G.word_H] at c; exact (Option.some.inj c).symm), rfl⟩)
    · split
      · next a => exact .inr (.inr (.inl ⟨rfl, let ⟨_, _, a⟩ := a; ⟨_, a⟩, rfl⟩))
      · exact .inl rfl
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    · exact .inl rfl
  rcases form x with e | ⟨s, a, c, e⟩ | ⟨a, ⟨g, c⟩, e⟩ | ⟨a, e⟩ <;> rcases form y with e' | ⟨s', a', c', e'⟩ | ⟨a', ⟨g', c'⟩, e'⟩ | ⟨a', e'⟩ <;> rw [e, e'] at h <;>
    simp only [reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Term.priv.injEq, Prod.mk.injEq, Option.some.injEq, false_and, true_and] at h
  · exact h
  · obtain ⟨rfl, e⟩ := f.labelled_inj h.1 h.2; exact Prod.ext (a.trans a'.symm) e
  · exact (c g' (h.2.trans c')).elim
  · exact (c' g (h.2.symm.trans c)).elim
  · exact Prod.ext (a.trans a'.symm) (f.name_inj h)
  · exact Prod.ext (a.trans a'.symm) (f.name_inj h)
end Fine
/-- Two readings that stay are equal just if what was read is equal. -/
theorem Stays.iff {α β : Type} {φ : Book F → α → β} {x x' a a'} (h : X.Stays b (φ · x) a) (h' : X.Stays b (φ · x') a') (f : X.Fine b) (i : Injective (φ b)) :
    x = x' ↔ a = a' := by rw [← h b le_rfl f, ← h' b le_rfl f, i.eq_iff]
theorem Stays.unique {α : Type} {φ : Book F → α} {a a'} (h : X.Stays b φ a) (h' : X.Stays b φ a') (f : X.Fine b) : a = a' := (h b le_rfl f).symm.trans (h' b le_rfl f)
end Case

end KeyMoves.Bytes
