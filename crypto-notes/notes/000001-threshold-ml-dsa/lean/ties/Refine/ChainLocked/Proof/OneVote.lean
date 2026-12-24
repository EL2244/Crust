import Refine.ChainLocked.Proof.Shares
/-! # One vote of each kind for each view, over all calls on one holding -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting Holding Table Opened mark)
open Refine.RangeKeys.Spec (zeros)
open Shares

namespace Once
/-- The marks of one kind of vote. -/
def marks (k : Bool) (h : Holding) : List Bytes := if k then h.second else h.first
/-- The marks keep their number, and each set mark stays. -/
def Stays (l m : List Bytes) : Prop := m.length = l.length ∧ ∀ p : ℕ, l[p]! ≠ zeros 64 → m[p]! = l[p]!
theorem Stays.rfl {l : List Bytes} : Stays l l := ⟨_root_.rfl, fun _ _ => _root_.rfl⟩
theorem Stays.trans {l m n : List Bytes} (a : Stays l m) (b : Stays m n) : Stays l n :=
  ⟨b.1.trans a.1, fun p hp => (b.2 p (a.2 p hp ▸ hp)).trans (a.2 p hp)⟩
theorem mark_stays {l m : List Bytes} {p v} (e : mark l p v = .ok m) : Stays l m := by
  have same := (mark_ok e).1
  unfold mark at e
  split at e <;> cases e
  refine ⟨List.length_set, fun q hq => ?_⟩
  by_cases c : p = q
  · subst c
    by_cases lt : p < l.length
    · rw [getElem!_pos _ p (by simpa using lt), List.getElem_set_self, same.resolve_left hq]
    · rw [List.set_eq_of_length_le (not_lt.1 lt)]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c]
/-- A later state of the holding. -/
structure Later (h y : Holding) : Prop where
  (me : y.me = h.me) (tab : y.tab = h.tab) (bytes : y.bytes = h.bytes) (stays : ∀ k, Stays (marks k h) (marks k y))
theorem Later.rfl {h : Holding} : Later h h := ⟨_root_.rfl, _root_.rfl, _root_.rfl, fun _ => .rfl⟩
theorem Later.trans {h y z : Holding} (a : Later h y) (b : Later y z) : Later h z :=
  ⟨b.me.trans a.me, b.tab.trans a.tab, b.bytes.trans a.bytes, fun k => (a.stays k).trans (b.stays k)⟩
theorem later_first {h : Holding} {l p v} (e : mark h.first p v = .ok l) : Later h { h with first := l } :=
  ⟨rfl, rfl, rfl, fun k => by cases k; exacts [mark_stays e, .rfl]⟩
theorem later_second {h : Holding} {l p v} (e : mark h.second p v = .ok l) : Later h { h with second := l } :=
  ⟨rfl, rfl, rfl, fun k => by cases k; exacts [.rfl, mark_stays e]⟩

variable [Lock] {O : Oracles} {s : Setting} {T : Table} {h g : Holding} {p : ℕ}
def run (O : Oracles) (s : Setting) (T : Table) (h : Holding) : Cast → Made
  | .row i locked view M => row O h T i locked view M
  | .share i view M known => share O s h T i view M known
theorem castAll_cons (c : Cast) (l) : castAll O s T h (c :: l) = (c, (run O s T h c).1) :: castAll O s T (run O s T h c).2 l := by
  cases c <;> rfl
theorem finalize_later {M o} : Later h (tried h (h.finalize O T M o)).2 := by
  rcases e : h.finalize O T M o with _ | ⟨v, y⟩
  · exact .rfl
  · obtain ⟨-, -, _, _, -, ml, rfl⟩ := finalize_parts e
    exact later_second ml
omit [Lock] in
theorem final_later {view} (hp : T.terms.place view = .ok p) : Later h (plainly h (h.passFinal T view)).2 := by
  rcases e : h.passFinal T view with _ | y
  · exact .rfl
  · obtain ⟨_, ml, rfl⟩ := passFinal_mark hp e
    exact later_second ml
theorem run_later {c : Cast} (hp : T.terms.place c.on.2.1 = .ok p) (hM : T.terms.viewOf c.on.2.2 = .ok c.on.2.1) :
    Later h (run O s T h c).2 := by
  cases c with
  | row i k view M =>
    show Later h (row O h T i k view M).2
    unfold row
    split
    · rcases e : h.notarize O T M with _ | ⟨v, y⟩
      · exact .rfl
      · obtain ⟨_, ml, rfl⟩ := notarize_mark hp hM e
        exact later_first ml
    · rcases e : h.pass T view with _ | y
      · exact .rfl
      · obtain ⟨_, ml, rfl⟩ := pass_mark hp e
        exact later_first ml
  | share i view M known =>
    show Later h (share O s h T i view M known).2
    unfold share
    split
    · exact final_later hp
    split
    · exact .rfl
    have two := (finalize_later (O := O) (T := T) (h := h) (M := M) (o := ‹Opened›)).trans
      (finalize_later (O := O) (T := T) (M := M) (o := Refine.Freshet.Spec.Claim.accept ‹_›))
    dsimp only
    split_ifs
    exacts [two, two.trans (final_later hp), two]

theorem notarize_same {M v w y z} (l : Later h g) (a : h.notarize O T M = .ok (v, y)) (b : g.notarize O T M = .ok (w, z)) : v = w := by
  obtain ⟨_, _, _, _, _⟩ := g
  obtain ⟨e1, e2, e3, -⟩ := l
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  unfold Refine.Freshet.Spec.Holding.notarize at a b
  obtain ⟨_, -, a⟩ := bind_ok a
  obtain ⟨_, -, b⟩ := bind_ok b
  obtain ⟨q, a1, a⟩ := bind_ok a
  obtain ⟨_, b1, b⟩ := bind_ok b
  cases a1.symm.trans b1
  obtain ⟨r, a2, a⟩ := bind_ok a
  obtain ⟨_, b2, b⟩ := bind_ok b
  cases a2.symm.trans b2
  obtain ⟨_, -, a⟩ := bind_ok a
  obtain ⟨_, -, b⟩ := bind_ok b
  cases a; cases b; rfl
theorem finalize_same {M o v w y z} (l : Later h g) (a : h.finalize O T M o = .ok (v, y)) (b : g.finalize O T M o = .ok (w, z)) :
    v = w := by
  obtain ⟨_, _, _, _, _⟩ := g
  obtain ⟨e1, e2, e3, -⟩ := l
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  unfold Refine.Freshet.Spec.Holding.finalize at a b
  obtain ⟨_, -, a⟩ := bind_ok a
  obtain ⟨_, -, b⟩ := bind_ok b
  split at a
  · cases a
  rw [if_neg ‹_›] at b
  obtain ⟨q, a1, a⟩ := bind_ok a
  obtain ⟨_, b1, b⟩ := bind_ok b
  cases a1.symm.trans b1
  obtain ⟨r, a2, a⟩ := bind_ok a
  obtain ⟨_, b2, b⟩ := bind_ok b
  cases a2.symm.trans b2
  obtain ⟨_, -, a⟩ := bind_ok a
  obtain ⟨_, -, b⟩ := bind_ok b
  cases a; cases b; rfl
/-- The same call on a later state gives the same row or share, if it gives one. -/
theorem run_same {c : Cast} {v w} (l : Later h g) (a : (run O s T h c).1 = some (some v)) (b : (run O s T g c).1 = some (some w)) :
    v = w := by
  cases c with
  | row i k view M =>
    have made {y : Holding} {u} (e : (row O y T i k view M).1 = some (some u)) : ∃ z, y.notarize O T M = .ok (u, z) := by
      rcases row_cases (O := O) (h := y) (T := T) (view := view) (M := M) (i := i) (k := k) with ⟨_, z, f, r⟩ | ⟨_, -, r⟩ | r <;>
        rw [r] at e <;> cases e
      exact ⟨z, f⟩
    obtain ⟨_, a⟩ := made a
    obtain ⟨_, b⟩ := made b
    exact notarize_same l a b
  | share i view M known =>
    obtain ⟨-, k, hk, _, _, _, -, a, -⟩ := shareRead O s h T i view M known v a
    obtain ⟨-, k', hk', _, _, _, -, b, -⟩ := shareRead O s g T i view M known w b
    cases (Option.mem_def.1 hk).symm.trans hk'
    exact finalize_same l a b

/-- A vote finds its mark unset or at its value, and leaves it at this value. -/
theorem run_marks {c : Cast} {x} (hp : T.terms.place c.on.2.1 = .ok p) (hM : T.terms.viewOf c.on.2.2 = .ok c.on.2.1)
    (hl : p < (marks c.on.1 h).length) (apart : ∀ v ∈ c.mark O T h.tab (some []), v ≠ zeros 64) (e : (run O s T h c).1 = some x) :
    ∃ m, c.mark O T h.tab x = some m ∧ m ≠ zeros 64 ∧ ((marks c.on.1 h)[p]! = zeros 64 ∨ (marks c.on.1 h)[p]! = m) ∧
      (marks c.on.1 (run O s T h c).2)[p]! = m := by
  have z0 : Refine.Freshet.Spec.plain ≠ zeros 64 := by decide
  cases c with
  | row i k view M =>
    rcases row_cases (O := O) (h := h) (T := T) (view := view) (M := M) (i := i) (k := k) with ⟨v, y, f, r⟩ | ⟨y, f, r⟩ | r <;>
      simp only [run, r] at e ⊢ <;> cases e
    · obtain ⟨l, ml, rfl⟩ := notarize_mark hp hM f
      exact ⟨_, rfl, apart _ rfl, (mark_ok ml).1, ((mark_ok ml).2 hl).1⟩
    · obtain ⟨l, ml, rfl⟩ := pass_mark hp f
      exact ⟨_, rfl, z0, (mark_ok ml).1, ((mark_ok ml).2 hl).1⟩
  | share i view M known =>
    rcases share_cases (O := O) (h := h) (T := T) (view := view) (M := M) (s := s) (i := i) (known := known) with
      ⟨k, hk, c, v, y, z, e1, e2, r⟩ | ⟨y, f, r⟩ | r <;> simp only [run, r] at e ⊢ <;> cases e
    · obtain ⟨ch, l, hc, ml, rfl⟩ := finalize_mark hp hM e1
      obtain ⟨_, l', -, ml', rfl⟩ := finalize_mark hp hM e2
      have mu (u : Bytes) : (Cast.share i view M known).mark O T h.tab (some u) = some ch.mu := by
        simp only [Cast.mark, Option.mem_def.1 hk, Option.bind_some, hc]; rfl
      have a := ((mark_ok ml).2 hl).1
      have n0 := apart _ (mu [])
      exact ⟨_, mu v, n0, (mark_ok ml).1, ((mark_stays ml').2 p (a ▸ n0)).trans a⟩
    · obtain ⟨l, ml, rfl⟩ := passFinal_mark hp f
      exact ⟨_, rfl, z0, (mark_ok ml).1, ((mark_ok ml).2 hl).1⟩

/-- The view of the call is covered, and its message names it. -/
def Placed (T : Table) (c : Cast) : Prop := T.terms.viewOf c.on.2.2 = .ok c.on.2.1 ∧ (T.terms.place c.on.2.1).toBool
omit [Lock] in
theorem Placed.at {c : Cast} (h : Placed T c) : ∃ p, T.terms.place c.on.2.1 = .ok p ∧ p < T.terms.views := by
  have := h.2
  unfold Refine.Freshet.Spec.Terms.place at this ⊢
  split at this
  · cases this
  · exact ⟨_, if_neg ‹_›, by omega⟩
theorem mem_castAll {l : List Cast} (hl : ∀ c ∈ l, Placed T c) {b} (hb : b ∈ castAll O s T h l) :
    b.1 ∈ l ∧ ∃ g, Later h g ∧ b.2 = (run O s T g b.1).1 := by
  induction l generalizing h with
  | nil => cases hb
  | cons c l ih =>
    rw [castAll_cons] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨List.mem_cons_self, h, .rfl, rfl⟩
    · obtain ⟨m, g, a, e⟩ := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hb
      obtain ⟨_, hp, -⟩ := (hl c List.mem_cons_self).at
      exact ⟨List.mem_cons_of_mem _ m, g, (run_later hp (hl c List.mem_cons_self).1).trans a, e⟩
end Once
open Once

theorem oneVote [Lock] (O) : OneVote O := by
  intro s h T calls h1 h2 good
  replace h1 : ∀ k, (marks k h).length = T.terms.views := fun k => by cases k; exacts [h1, h2]
  clear h2
  induction calls generalizing h with
  | nil => exact .nil
  | cons c l ih =>
    have placed : ∀ d ∈ c :: l, Placed T d := fun d hd => ⟨(good d hd).1, (good d hd).2.1⟩
    obtain ⟨p, hp, lt⟩ := (placed c List.mem_cons_self).at
    have next : Later h (run O s T h c).2 := run_later hp (good c List.mem_cons_self).1
    rw [castAll_cons, List.pairwise_cons]
    refine ⟨fun b hb kind view x hx y hy => ?_, ?_⟩
    · obtain ⟨m, g, later, e⟩ := mem_castAll (fun d hd => placed d (List.mem_cons_of_mem _ hd)) hb
      have all := next.trans later
      have gb := good b.1 (List.mem_cons_of_mem _ m)
      dsimp only at kind view hx ⊢
      obtain ⟨u, mu, nu, -, set⟩ := run_marks hp (good c List.mem_cons_self).1 (h1 _ ▸ lt)
        (fun v hv => ((good c List.mem_cons_self).2.2 v hv).1) hx
      obtain ⟨w, mw, -, found, -⟩ := run_marks (h := g) (view ▸ hp) gb.1 (by rw [(all.stays _).1, h1]; exact lt)
        (fun v hv => (gb.2.2 v (all.tab ▸ hv)).1) (e.symm.trans hy)
      have held : (marks b.1.on.1 g)[p]! = u := by rw [← kind, (later.stays _).2 p (set ▸ nu), set]
      have same : c.mark O T h.tab x = b.1.mark O T h.tab y := by
        rw [mu, ← all.tab, mw, ← found.resolve_left (held ▸ nu), held]
      refine ⟨same, fun eq => ?_⟩
      have apart (v : Bytes) : c.mark O T h.tab (some v) ≠ c.mark O T h.tab none := fun z =>
        ((good c List.mem_cons_self).2.2 _ (show c.mark O T h.tab (some []) = some _ by cases c <;> exact z)).2 rfl
      rw [← eq] at same e
      rcases x with _ | v <;> rcases y with _ | v'
      · rfl
      · exact (apart _ same.symm).elim
      · exact (apart _ same).elim
      · rw [run_same all hx (e.symm.trans hy)]
    · rw [← next.tab]
      exact ih _ (fun d hd => next.tab ▸ good d (List.mem_cons_of_mem _ hd)) fun k => (next.stays k).1.trans (h1 k)

end Refine.ChainLocked
