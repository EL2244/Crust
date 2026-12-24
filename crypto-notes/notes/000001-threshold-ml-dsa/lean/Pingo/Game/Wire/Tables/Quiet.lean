import Pingo.Game.Wire.Tables.Base

/-! # Pingo: what a quiet change keeps -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' s'' : Mir Γ} {L L' L'' : Rec Γ}

namespace Quiet
theorem refl : Quiet C s L s L := ⟨List.suffix_rfl, fun _ _ => id, rfl, ⟨[], rfl, by simp⟩, fun _ _ => .inl, rfl, rfl⟩
theorem grow (r : L <:+ L') : Quiet C s L s L' := { (refl : Quiet C s L s L) with record := r }
theorem trans (q : Quiet C s L s' L') (q' : Quiet C s' L' s'' L'') : Quiet C s L s'' L'' := by
  obtain ⟨l, e, u⟩ := q.ledger; obtain ⟨l', e', u'⟩ := q'.ledger
  refine ⟨q.record.trans q'.record, fun z a h => q'.table z a (q.table z a h), ?_, ⟨l' ++ l, by simp [e, e'], fun x m =>
    (List.mem_append.1 m).elim (u' x) (u x)⟩, fun G c h => (q'.reads G c h).elim (q.reads G c) .inr, q'.foul.trans q.foul, ?_⟩
  · rw [q'.book, q.book]
  · rw [q'.truth, q.truth]
/-- A guess or an allowed read. -/
theorem tried {x : Inner Γ} (a : x.Ans) (t : tries x) (r : ∀ G c, x = .read G c → ¬ Disjoint G C) (P : Prop) :
    Quiet C s L { s with ledger := ⟨x, a⟩ :: s.ledger, truth := { s.truth with bad := P } } L :=
  ⟨List.suffix_rfl, fun _ _ => id, rfl, ⟨[_], rfl, by simpa⟩, fun G c h => (has_cons.1 h).symm.imp_right fun e => r G c e.symm, rfl, rfl⟩
variable (q : Quiet C s L s' L')
include q
theorem suffix : s.ledger <:+ s'.ledger := let ⟨l, e, _⟩ := q.ledger; e ▸ List.suffix_append _ _
/-- What no guess or read changes. -/
theorem fixes {β : Type} (f : Ledger Γ → β) (h : ∀ l x a, tries x → f (⟨x, a⟩ :: l) = f l) : f s'.ledger = f s.ledger := by
  obtain ⟨l, e, u⟩ := q.ledger
  rw [e]; clear e
  induction l with
  | nil => rfl
  | cons x l ih => exact (h _ x.1 x.2 (u x List.mem_cons_self)).trans (ih fun e m => u e (List.mem_cons_of_mem _ m))
theorem layout : s'.ledger.layout = s.ledger.layout := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem listed : s'.ledger.listed = s.ledger.listed := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem place : s'.ledger.place = s.ledger.place := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem scene : s'.ledger.scene = s.ledger.scene := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem twist : s'.ledger.twist = s.ledger.twist := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem scored : s'.ledger.scored = s.ledger.scored := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem tossed : s'.ledger.tossed = s.ledger.tossed := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem proved : s'.ledger.proved = s.ledger.proved := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem weighed : s'.ledger.weighed = s.ledger.weighed := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem folded : s'.ledger.folded = s.ledger.folded := q.fixes _ fun _ x _ t => by cases x <;> first | rfl | exact t.elim
theorem mem {x a} (n : ¬ tries x) : ⟨x, a⟩ ∈ s'.ledger ↔ ⟨x, a⟩ ∈ s.ledger :=
  (q.fixes (⟨x, a⟩ ∈ ·) fun _ _ _ t => propext (List.mem_cons.trans (or_iff_right fun e => n (by cases e; exact t)))).to_iff
theorem has {x} (n : ¬ tries x) : s'.ledger.Has x ↔ s.ledger.Has x := exists_congr fun _ => q.mem n
theorem got {x} (n : ¬ tries x) : s'.ledger.got x = s.ledger.got x := q.fixes (·.got x) fun _ _ _ t => got_skip fun e => n (e ▸ t)
theorem has' (x) (n : ¬ tries x) : s'.ledger.Has x ↔ s.ledger.Has x := q.has n
theorem got' (x) (n : ¬ tries x) : s'.ledger.got x = s.ledger.got x := q.got n
theorem tapes : s'.truth.tapes = s.truth.tapes := by rw [q.truth]
theorem fair : s'.truth.fair = s.truth.fair := by rw [q.truth]
theorem att : s'.truth.att = s.truth.att := by rw [q.truth]
theorem sd : s'.truth.sd = s.truth.sd := by rw [q.truth]
theorem pad : s'.truth.pad = s.truth.pad := by rw [q.truth]
theorem cover : s'.truth.cover = s.truth.cover := by rw [q.truth]
theorem lock : s'.truth.lock = s.truth.lock := by rw [q.truth]
theorem vals : s'.truth.vals = s.truth.vals := by rw [q.truth]
theorem vecs : s'.truth.vecs = s.truth.vecs := by rw [q.truth]
theorem pick : s'.truth.pick = s.truth.pick := by rw [q.truth]
theorem msgs : s'.truth.msgs = s.truth.msgs := by rw [q.truth]
theorem opened : s'.ledger.Opened = s.ledger.Opened := by
  funext pid b j; simp only [Opened, q.place, q.has' (.opens ..) id]
theorem openable : s'.ledger.Openable C = s.ledger.Openable C := by
  funext pid b j; simp only [Openable, q.place, q.has' (.reply ..) id, q.has' (.gate ..) id]
theorem tossedList : s'.ledger.Tossed C = s.ledger.Tossed C := by
  funext lst; simp only [Tossed, q.listed, q.layout, q.has' (.point ..) id]
theorem own : s'.ledger.Own = s.ledger.Own := by
  funext pid b ct k j x; simp only [Ledger.Own, q.twist, q.scored, q.proved, q.weighed, q.folded, q.got' (.kappa ..) id]
theorem about : Ledger.about s'.ledger = Ledger.about s.ledger := by
  funext x; cases x <;> simp only [Ledger.about, q.listed, q.place, q.scene]
theorem released : s'.Released C = s.Released C := by
  funext vw p; simp only [Mir.Released, q.scene, q.place, q.tapes, q.has' (.part ..) id]
theorem hit : s'.Hit C = s.Hit C := by
  funext y
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Hit, q.layout, q.att, q.place, q.proved, q.sd,
    q.opened, q.tossedList, q.listed, q.tapes, q.scene, q.released, q.has' (.commit ..) id, q.has' (.gate ..) id]
theorem waits : s'.Waits C = s.Waits C := by
  funext y; cases y <;> simp only [Mir.Waits, q.place, q.tapes, q.scene, q.released, q.lock]
theorem made : s'.Made = s.Made := by
  funext y
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Made, q.layout, q.place, q.listed, q.scene,
    q.has' (.commit ..) id, q.has' (.leaf ..) id]
theorem kept : s'.Kept = s.Kept := by
  funext y
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Kept, q.layout, q.att, q.place, q.twist, q.cover,
    q.tapes, q.scene, q.lock]
theorem flags : s'.Flags C = s.Flags C := by
  funext y
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Flags, q.hit, q.layout, q.sd, q.openable,
    q.has' (.commit ..) id]
theorem legal (w : Legal C s.ledger) : Legal C s'.ledger := by
  obtain ⟨l, e, u⟩ := q.ledger
  have r := q.reads
  rw [e] at r ⊢; clear e
  induction l with
  | nil => exact w
  | cons x l ih =>
    have w' := ih (fun e m => u e (List.mem_cons_of_mem _ m)) fun G c h => r G c h.cons
    obtain ⟨x, a⟩ := x
    refine w'.cons (T := s.truth.tapes) (pick := s.truth.pick) a ?_
    have t := u _ List.mem_cons_self
    cases x <;> first | exact t.elim | trivial | exact (r _ _ (has_cons.2 (.inl rfl))).elim w.backed id
theorem form : ∃ t c l b, s' = ⟨{ s.book with table := t, calls := c }, l, s.foul, { s.truth with bad := b }⟩ :=
  ⟨_, _, s'.ledger, _, by rw [← q.book, ← q.truth, ← q.foul]⟩
theorem stored (H : Stored key s L) : Stored key s' L' := by
  have H := H.mono q.record
  obtain ⟨t, c, l, b, rfl⟩ := q.form
  constructor <;> simp only [q.layout, q.place, q.twist, q.scene, q.has' (.commit ..) id, q.has' (.leaf ..) id, q.has' (.gate ..) id,
    q.has' (.respond ..) id]
  exacts [H.att, H.leaf, H.cm, H.pad, H.cover, H.gate, H.lock]
end Quiet
/-- A quiet change with the same table and record, which drops no call. -/
theorem Tabs.quiet (T : Tabs g C key s L) (q : Quiet C s L s' L) (tb : s'.book.table = s.book.table)
    (calls : ∀ y ∈ s.book.calls, y ∈ s'.book.calls ∨ s.Made y) : Tabs g C key s' L :=
  T.move T.agrees (q.stored T.stored) q.table (fun _ _ e => .inl (tb ▸ e)) (fun _ _ => .inl) (fun _ h => .inl (q.hit ▸ h))
    (fun _ _ h _ _ => .inl (q.hit ▸ h)) (fun _ h => q.waits ▸ h) (fun y h => q.made ▸ h.elim (calls y) .inr) fun _ _ _ h => q.kept ▸ h
end Pingo.Game
