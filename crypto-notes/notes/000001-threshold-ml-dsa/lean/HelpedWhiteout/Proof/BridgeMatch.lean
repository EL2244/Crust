import HelpedWhiteout.Proof.BridgePair
import HelpedWhiteout.Proof.BookInvStep
/-! # The record of the sessions matches the public state -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {m m' : Mem G} {J J' : Core G} {p : ℕ}

abbrev Process (G : Setting) := Book.Proc G.N Dig (Fin 128) (Bytes × Pad G.b)
abbrev Holding (G : Setting) := Book.Held G.N Dig (Fin 128) (Bytes × Pad G.b)
abbrev Entry (G : Setting) := Book.Event G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes
/-- The process holds this token. -/
def Holds (m : Mem G) (p : ℕ) (x : Label G) (t : Book.Token G.N Dig (Bytes × Pad G.b)) : Prop :=
  ∃ a h, m.procs p = some a ∧ a.i = x.2.2 ∧ a.held x.1 = some h ∧ h.token x.2.1 = some t
/-- The record has the token, with the same secret. -/
def Has (J : Core G) (p : ℕ) (x : Label G) (t : Book.Token G.N Dig (Bytes × Pad G.b)) : Prop :=
  ∃ u, J.L.token x = some u ∧ u.sent.1 = t.cm ∧ u.bound = t.bound ∧ ¬ u.spent ∧ J.mine (p, x) = J.tok x
structure Match (m : Mem G) (J : Core G) : Prop where
  shapes : ∀ β ∈ J.L.shapes, ∃ i b, m.Did i b ∧ β = shape b
  lent : ∀ x ∈ J.L.lent, ∃ b, m.Did x.2.2 b ∧ b.rid = x.1
  lends : ∀ j b, m.Did j b → j ∉ b.S → ∀ k < b.K, (b.rid, k, j) ∈ J.L.lent
  token : ∀ x t, J.L.token x = some t → ∃ b, m.Did x.2.2 b ∧ b.rid = x.1
  live : ∀ p x t, Holds m p x t → Has J p x t
  bound : ∀ i β rq, (i, β, rq) ∈ J.L.bound → ∃ b msg, .bound i b msg rq ∈ m.log ∧ β = shape b
  charged : ∀ i rq e, .answered i rq e ∈ m.log → ∃ c, (rq, c) ∈ J.L.charged ∧ e = G.load c
theorem Match.start : Match (.start : Mem G) ⟨0, .empty, 0⟩ := by
  constructor <;> simp [Sessions.Log.empty, Book.State.start, Book.State.Did, Holds]
theorem did_mono (h : m.log ⊆ m'.log) {i b} : m.Did i b → m'.Did i b := fun ⟨sv, o, e⟩ => ⟨sv, o, h e⟩
theorem holds_put {a : Process G} {d l p' x t} (h : Holds ⟨update m.procs p (some a), d, l⟩ p' x t) :
    p' = p ∧ a.i = x.2.2 ∧ (∃ h, a.held x.1 = some h ∧ h.token x.2.1 = some t) ∨ p' ≠ p ∧ Holds m p' x t := by
  obtain ⟨a', h, e, r⟩ := h
  by_cases c : p' = p
  · subst c; simp only [update_self, Option.some.injEq] at e; subst e; exact .inl ⟨rfl, r.1, h, r.2⟩
  · exact .inr ⟨c, a', h, (update_of_ne c ..).symm.trans e, r⟩
/-- One process alone holds a token of a party at a place. -/
theorem holds_one (bi : Book.Inv G.board m) {a : Process G} (ha : m.procs p = some a) {rid h} (hh : a.held rid = some h) {p' k t}
    (h' : Holds m p' (rid, k, a.i) t) : p' = p :=
  let ⟨a', _, e, i, r, _⟩ := h'; (bi.held p a rid h ha hh).2.2.1 p' a' e i (by rw [r]; simp)
theorem Match.fits (h : Match m J) {b : Batch G} (s : G.board.Shape b.toOrder) (one : ∀ i b', m.Did i b' → b'.rid = b.rid → b' = b) :
    J.L.Fits (shape b) := ⟨s.1, s.2.1, s.2.2.1, fun β e r => by
  obtain ⟨i, b', d, rfl⟩ := h.shapes β e; rw [one i b' d r]⟩
theorem Match.fits_held (h : Match m J) (bi : Book.Inv G.board m) {a : Process G} (ha : m.procs p = some a) {rid k}
    (hh : a.held rid = some k) : J.L.Fits (shape k.b) :=
  let ⟨sv, o, d⟩ := (bi.held p a rid k ha hh).2.1
  h.fits (bi.dealt _ _ sv o d).2.2.1 fun i b' d' => bi.apart _ _ i b' ⟨sv, o, d⟩ d'

/-! ## Steps that the record does not see -/
def Mild : Entry G → Prop | .dealt .. | .answered .. => False | _ => True
structure Calm (m m' : Mem G) : Prop where
  old : m.log ⊆ m'.log
  new : ∀ e ∈ m'.log, e ∈ m.log ∨ Mild e
  holds : ∀ p x t, Holds m' p x t → Holds m p x t
theorem Match.calm (h : Match m J) (c : Calm m m') : Match m' J where
  shapes β e := let ⟨i, b, d, r⟩ := h.shapes β e; ⟨i, b, did_mono c.old d, r⟩
  lent x e := let ⟨b, d, r⟩ := h.lent x e; ⟨b, did_mono c.old d, r⟩
  lends j b := fun ⟨sv, o, d⟩ => h.lends j b ⟨sv, o, (c.new _ d).resolve_right id⟩
  token x t e := let ⟨b, d, r⟩ := h.token x t e; ⟨b, did_mono c.old d, r⟩
  live p x t e := h.live p x t (c.holds p x t e)
  bound i β rq e := let ⟨b, msg, d, r⟩ := h.bound i β rq e; ⟨b, msg, c.old d, r⟩
  charged i rq e d := h.charged i rq e ((c.new _ d).resolve_right id)
theorem calm_put {a a' : Process G} (ha : m.procs p = some a) (i : a'.i = a.i)
    (hh : ∀ rid h' k t, a'.held rid = some h' → h'.token k = some t → ∃ h, a.held rid = some h ∧ h.token k = some t) (d)
    (es : List (Entry G)) (mild : ∀ e ∈ es, Mild e) : Calm m ⟨update m.procs p (some a'), d, es ++ m.log⟩ :=
  ⟨List.subset_append_right .., fun e r => (List.mem_append.1 r).symm.imp_right (mild e), fun p' x t r => by
    rcases holds_put r with ⟨rfl, e, h', r, r'⟩ | ⟨-, r⟩
    exacts [let ⟨h, s⟩ := hh _ h' _ t r r'; ⟨a, h, ha, i.symm.trans e, s⟩, r]⟩
theorem calm_keep {a a' : Process G} (ha : m.procs p = some a) (i : a'.i = a.i) (hh : a'.held = a.held) (d)
    (es : List (Entry G)) (mild : ∀ e ∈ es, Mild e) : Calm m ⟨update m.procs p (some a'), d, es ++ m.log⟩ :=
  calm_put ha i (fun _ h' _ _ r r' => ⟨h', hh ▸ r, r'⟩) d es mild
theorem calm_ends : Calm m ⟨update m.procs p none, m.disk, m.log⟩ :=
  ⟨fun _ => id, fun _ => .inl, fun p' x t ⟨a, h, e, r⟩ => by
    by_cases c : p' = p
    · subst c; simp at e
    · exact ⟨a, h, (update_of_ne c ..).symm.trans e, r⟩⟩
theorem calm_start (i) : Calm m (next m (.start p i)) :=
  ⟨fun _ => id, fun _ => .inl, fun p' x t r => by
    rcases holds_put r with ⟨-, -, h', r, -⟩ | ⟨-, r⟩
    exacts [(nomatch r), r]⟩
theorem calm_restore (i sv) : Calm m (next m (.restore i sv)) :=
  ⟨List.subset_cons_self .., fun e r => (List.mem_cons.1 r).symm.imp_right fun (r : e = .restore i) => r ▸ trivial, fun p x t ⟨a, h, e, r⟩ => by
    obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨a', h, e', r⟩⟩
variable {a : Process G} (ha : m.procs p = some a)
include ha
theorem calm_hello (x) : Calm m (next m (.hello p x)) := by
  rw [next, Book.next_hello ha]; exact calm_keep ha (by rfl) (by rfl) _ [_] (by simp [Mild])
theorem calm_full {b : Batch G} (h : ¬ Book.Deals G.board Book.all m p b) (keep cm) : Calm m (next m (.deal p b keep cm)) := by
  rw [next]
  by_cases same : m.disk a.i = a.last
  · have full : ¬ G.board.Room b.toOrder := fun r => h ⟨fun _ => r, fun a' e _ => by cases ha.symm.trans e; exact same⟩
    cases keep
    · rw [Book.next_deal_pass ha full]; exact calm_keep ha (by rfl) (by rfl) _ [] (by simp)
    · rw [Book.next_deal_keep ha full same]; exact calm_keep ha (by rfl) (by rfl) _ [_] (by simp [Mild])
  · by_cases w : G.board.Room b.toOrder ∨ keep = true
    · rw [Book.next_deal_ends ha w same]; exact calm_ends
    · obtain rfl : keep = false := by simpa using (not_or.1 w).2
      rw [Book.next_deal_pass ha (not_or.1 w).1]; exact calm_keep ha (by rfl) (by rfl) _ [] (by simp)
theorem calm_admit {rid h} (hh : a.held rid = some h) (all) : Calm m (next m (.admit p rid all)) := by
  rw [next, Book.next_admit ha hh]
  refine calm_put ha (by rfl) (fun r h' k t e e' => ?_) _ _ (by cases all <;> simp [Mild])
  by_cases c : r = rid
  · subst c; simp only [update_self, Option.some.injEq] at e; subst e; exact ⟨h, hh, e'⟩
  · exact ⟨h', by simpa [c] using e, e'⟩
theorem calm_close {rid h} (hh : a.held rid = some h) : Calm m (next m (.close p rid)) := by
  rw [next, Book.next_close ha hh]
  refine calm_put ha (by rfl) (fun r h' k t e e' => ?_) _ [_] (by simp [Mild])
  by_cases c : r = rid
  · subst c; simp at e
  · exact ⟨h', by simpa [c] using e, e'⟩
theorem calm_settle (t R) : Calm m (next m (.settle p t R)) := by
  rw [next]
  by_cases same : m.disk a.i = a.last
  · rw [Book.next_settle ha same]; exact calm_keep ha (by rfl) (by rfl) _ [_] (by simp [Mild])
  · rw [Book.next_settle_ends ha same]; exact calm_ends
end HelpedWhiteout.Bridge
