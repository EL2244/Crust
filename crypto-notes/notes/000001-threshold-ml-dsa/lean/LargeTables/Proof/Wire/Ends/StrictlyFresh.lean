import LargeTables.Proof.Wire.Ends.StrictlyRec
import LargeTables.Proof.Wire.Ends.Loc

/-! # A sum that completes shows no blind and no cover that has shown -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares Plus)
open MoulinTables.Listing (at_attempt at_kit)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed Valid Bound exists_common)
variable {p : Profile} {C : Finset p.Party} {D : Listing p → ℕ → Prop} {K : Book p}

variable (C K) in
/-- All honest signers of a valid list have sent on the view. -/
def All (v : View p) : Prop := K.Agreed C v ∧ Valid v.list
theorem All.common (ok : p.Ok) (hf : #C ≤ p.f) {u v : View p} (a : All C K u) (b : All C K v) : ∃ q, u ∈ K.called q ∧ v ∈ K.called q := by
  obtain ⟨q, x, y, z⟩ := exists_common ok hf a.2 b.2
  exact ⟨q, a.1 q (mem_sdiff.2 ⟨x, z⟩), b.1 q (mem_sdiff.2 ⟨y, z⟩)⟩
theorem view_ext {u v : View p} (a : u.list = v.list) (b : u.toss = v.toss) (c : u.numbers = v.numbers) (d : u.counts = v.counts) : u = v := by
  cases u; cases v; simp_all
theorem at_position {v : View p} {i} (h : i < v.list.positions.length) : v.list.At i (.attempt (position v i).attempt) :=
  at_attempt (by rw [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl)
theorem position_list {u v : View p} (e : u.list = v.list) (i) : position u i = position v i := by simp only [position, e]

section One
variable (h : Loc C D K) {q : p.Party} {u v : View p} (hu : u ∈ K.called q) (hv : v ∈ K.called q) (e : u.list = v.list)
include h hu hv e
theorem Loc.toss_eq (a : u.toss ≠ none) (b : v.toss ≠ none) : u.toss = v.toss := by
  obtain ⟨t, x⟩ := Option.ne_none_iff_exists'.1 a; obtain ⟨t', y⟩ := Option.ne_none_iff_exists'.1 b
  rw [x, y, h.toss q u hu v hv (by rw [e]) t t' x y]
theorem Loc.number_eq (a : u.toss ≠ none ∧ u.counts = []) (b : v.toss ≠ none ∧ v.counts = []) : u = v :=
  view_ext e (h.toss_eq hu hv e a.1 b.1) (((h.form q u hu).2.1 a.2).trans ((h.form q v hv).2.1 b.2).symm) (a.2.trans b.2.symm)
theorem Loc.numbers_eq (a : u.counts ≠ []) (b : v.counts ≠ []) : u.numbers = v.numbers := by
  rcases le_total u.counts.length v.counts.length with c | c
  exacts [(h.chain q u hu v hv (by rw [e]) a c).2, (h.chain q v hv u hu (by rw [e]) b c).2.symm]
omit h hu hv e in
theorem prefix_eq {a b : List ℕ} {i : ℕ} (c : a <+: b) (x : i < a.sum) (y : b.dropLast.sum ≤ i) : a = b := by
  obtain ⟨t, rfl⟩ := c
  rcases t.eq_nil_or_concat with rfl | ⟨t, z, rfl⟩
  · simp
  · rw [List.concat_eq_append, ← List.append_assoc, List.dropLast_concat, List.sum_append] at y; omega
theorem Loc.release_eq {i} (a : Released u i) (b : Released v i) : u = v := by
  have ne {w : View p} (c : Released w i) : w.counts ≠ [] := fun z => by have := c.2; simp [View.sent, z] at this
  refine view_ext e (h.toss_eq hu hv e ((h.form q u hu).2.2 (ne a)).1 ((h.form q v hv).2.2 (ne b)).1) (h.numbers_eq hu hv e (ne a) (ne b)) ?_
  rcases le_total u.counts.length v.counts.length with c | c
  exacts [prefix_eq (h.chain q u hu v hv (by rw [e]) (ne a) c).1 a.2 b.1, (prefix_eq (h.chain q v hv u hu (by rw [e]) (ne b) c).1 b.2 a.1).symm]
end One

variable {R : Rings p} {B : Rec R} {J : Listing p → Job R}
variable (C K B J) in
/-- The record before a message, beside the book K after it. -/
structure Before : Prop where
  ok : p.Ok
  few : #C ≤ p.f
  firm : Firm C B
  loc : Loc C (Dead B) K
  numbers : ∀ q u, q ∈ B.who (.number u) → u ∈ K.called q ∧ u.toss ≠ none ∧ u.counts = []
  releases : ∀ q u, q ∈ B.who (.release u) → u ∈ K.called q ∧ u.counts ≠ []
  jobs : ∀ u, ∀ y ∈ B.jobs (.release u), y.1 = J u.list
namespace Before
variable (b : Before C K B J)
include b
theorem number {u} (d : Done C B (.number u)) : All C K u ∧ u.toss ≠ none ∧ u.counts = [] := by
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 d.2
  exact ⟨⟨fun l e => (b.numbers l u (d.1 e)).1, (b.loc.called q u (b.numbers q u hq).1).2.2.1⟩, (b.numbers q u hq).2⟩
theorem release {u} (d : Done C B (.release u)) : All C K u ∧ u.counts ≠ [] := by
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 d.2
  exact ⟨⟨fun l e => (b.releases l u (d.1 e)).1, (b.loc.called q u (b.releases q u hq).1).2.2.1⟩, (b.releases q u hq).2⟩
/-- A position with refusals at all earlier ones is not dead. -/
theorem alive {v i} (a : All C K v) (c : v.counts ≠ []) (r : ∀ k < i, ¬ (J v.list).Passes v k) : ¬ Dead B v.list i := fun ⟨k, lt, e⟩ => by
  obtain ⟨u, l, d, -, y, hy, -, ps⟩ := (b.firm.passed _ _).1 e
  obtain ⟨q, x, z⟩ := (b.release d).1.common b.ok b.few a
  have n := b.loc.numbers_eq x z l (b.release d).2 c
  rw [b.jobs u y hy, l] at ps
  exact r k lt (by simpa only [Job.Passes, cellOf, n] using ps)
theorem shown {u i} (s : Shown C B u i) : All C K u ∧ i < u.list.positions.length ∧ ¬ Dead B u.list i := by
  obtain ⟨d, r, y, hy, lv⟩ := s
  obtain ⟨a, c⟩ := b.release d
  obtain ⟨q, x, -⟩ := a.common b.ok b.few a
  exact ⟨a, r.2.trans_le ((b.loc.form q u x).2.2 c).2.2.1, b.alive a c (b.jobs u y hy ▸ lv.2.2)⟩
/-- Two complete lists that share an attempt at positions that are not dead are one list. -/
theorem meet {u v : View p} {i i'} (a : All C K u) (c : All C K v) (x : i < u.list.positions.length) (y : i' < v.list.positions.length)
    (e : (position u i).attempt = (position v i').attempt) (n : ¬ Dead B u.list i) (n' : ¬ Dead B v.list i') : u.list = v.list ∧ i = i' := by
  obtain ⟨q, hu, hv⟩ := a.common b.ok b.few c
  have l : u.list = v.list := by
    by_contra ne
    exact (b.loc.pair q _ _ i i' _ (b.loc.called q u hu).2.2.2.1 (b.loc.called q v hv).2.2.2.1 ne (at_position x) (e ▸ at_position y)).elim n n'
  exact ⟨l, (at_position x).unique a.2.2.2.2 (l ▸ e ▸ at_position y)⟩
omit b in
theorem first {l : Listing p} : ¬ Dead B l 0 := fun ⟨_, e, _⟩ => Nat.not_lt_zero _ e
omit b in
theorem pos {u : View p} (a : All C K u) : 0 < u.list.positions.length := List.length_pos_iff.2 a.2.2.1

variable {v : View p} (a : All C K v)
include a
theorem same {u} (d : Done C B (.number u)) (e : u.list = v.list) (f : v.toss ≠ none ∧ v.counts = []) : u = v := by
  obtain ⟨q, x, y⟩ := (b.number d).1.common b.ok b.few a
  exact b.loc.number_eq x y e (b.number d).2 f
theorem covers (f : v.toss ≠ none ∧ v.counts = []) (n : ¬ Done C B (.number v)) : ∀ x ∈ v.list.positions, x.kit ∉ B.covers := fun x hx e => by
  obtain ⟨u, o, y, hy, k⟩ := b.firm.covers _ e
  have d := ((b.firm.opened u).1 o).1
  obtain ⟨q, s, t⟩ := (b.number d).1.common b.ok b.few a
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy; obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hx
  have l := b.loc.single q _ _ i i' _ (b.loc.called q u s).2.2.2.1 (b.loc.called q v t).2.2.2.1 (at_kit hi) (k ▸ at_kit hi')
  exact n (b.same a d l f ▸ d)
theorem blind_first (f : v.toss ≠ none ∧ v.counts = []) (n : ¬ Done C B (.number v)) : (position v 0).attempt ∉ B.blinds := fun e => by
  rcases b.firm.blinds _ e with ⟨u, d, -, k⟩ | ⟨u, i, s, k⟩
  · exact n (b.same a d (b.meet (b.number d).1 a (pos (b.number d).1) (pos a) k.symm first first).1 f ▸ d)
  · obtain ⟨x, y, z⟩ := b.shown s
    obtain ⟨-, -, _, -, lv⟩ := s
    have d := ((b.firm.opened _).1 lv.1).1
    exact n (b.same a d (b.meet x a y (pos a) k.symm z first).1 f ▸ d)
theorem blind_live {i ch} (r : Released v i) (lv : B.Live (J v.list) ch v i) (n : ¬ Done C B (.release v)) : (position v i).attempt ∉ B.blinds := fun e => by
  have c : v.counts ≠ [] := fun z => by have := r.2; simp [View.sent, z] at this
  obtain ⟨q, x, -⟩ := a.common b.ok b.few a
  have lt : i < v.list.positions.length := r.2.trans_le ((b.loc.form q v x).2.2 c).2.2.1
  have al := b.alive a c lv.2.2
  rcases b.firm.blinds _ e with ⟨u, d, o, k⟩ | ⟨u, i', s, k⟩
  · have l := (b.meet (b.number d).1 a (pos (b.number d).1) lt k.symm first al).1
    have d' := ((b.firm.opened _).1 lv.1).1
    exact o (b.same (b.number d').1 d l (b.number d').2 ▸ lv.1)
  · obtain ⟨x, y, z⟩ := b.shown s
    obtain ⟨l, rfl⟩ := b.meet x a y lt k.symm z al
    obtain ⟨q, w, w'⟩ := x.common b.ok b.few a
    exact n (b.loc.release_eq w w' l s.2.1 r ▸ s.1)
end Before

end LargeTables.Wire.Ends
