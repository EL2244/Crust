import DevicePrivacy.LedgerRules.PlainStepReadBack
import LedgerRules.GameWinReductions
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The trace of a play: worlds around an event, first times, what stays. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {u v w : World c}
theorem run_ev : ∀ {ms : List (Move c)} {u}, run E u ms = some w → ∃ es ds, w.ev = es ++ u.ev ∧ w.view = ds ++ u.view ∧
    es.length = ms.length ∧ ds.length = ms.length ∧ w.t = u.t + ms.length
  | [], _, h => by cases h; exact ⟨[], [], rfl, rfl, rfl, rfl, rfl⟩
  | m :: ms, u, h => by
    obtain ⟨v, a, b⟩ := run_cons h
    obtain ⟨e, d, x, y, z, _⟩ := step_did a
    obtain ⟨es, ds, p, q, r, s, t⟩ := run_ev b
    exact ⟨es ++ [e], ds ++ [d], by simp [p, x], by simp [q, y], by simp [r], by simp [s], by simp [t, z]; omega⟩
theorem run_ind (I : World c → Prop) (st : ∀ u m v e d, I u → pe e = true → Did E u m e d (sk v) → v.ev = e :: u.ev → I v) :
    ∀ {ms : List (Move c)} {u}, run E u ms = some w → (∀ e ∈ w.ev, pe e = true) → I u → I w
  | [], _, h, _, i => by cases h; exact i
  | m :: ms, u, h, g, i => by
    obtain ⟨v, a, b⟩ := run_cons h
    obtain ⟨e, d, x, _, _, k⟩ := step_did a
    obtain ⟨es, _, p, _⟩ := run_ev b
    have : pe e = true := g e (by simp [p, x])
    exact run_ind I st b g (st u m v e d i this (k this) x)
theorem run_snoc {ms m} (a : run E u ms = some v) (b : step E v m = some w) : run E u (ms ++ [m]) = some w := by
  rw [run, foldlM_append, show foldlM _ u ms = some v from a]; simp [b]
theorem dedup_self {α} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: l, h => by
    have h := nodup_cons.1 h
    rw [eraseDups_cons, filter_eq_self.2 fun b m => by simpa using fun e : b = a => h.1 (e ▸ m), dedup_self h.2]
/-- keys of the coalition; nobody is corrupted -/
def Hk (E : Env W) (u : World c) : Prop := u.hkeys.Nodup ∧ (∀ x ∈ u.hkeys, acctOf c E x = none) ∧ u.bad = []
theorem hk_run {ms} (h : run E u ms = some w) (g : ∀ e ∈ w.ev, pe e = true) (i : Hk E u) : Hk E w ∧ u.hkeys <+: w.hkeys := by
  refine run_ind (fun w => Hk E w ∧ u.hkeys <+: w.hkeys) (fun a m b e d i _ k _ => ?_) h g ⟨i, prefix_refl _⟩
  show ((sk b).hkeys.Nodup ∧ (∀ x ∈ (sk b).hkeys, _) ∧ (sk b).bad = []) ∧ _ <+: (sk b).hkeys
  generalize sk b = s at k
  cases k with
  | plan _ _ _ _ _ _ _ q =>
    subst q
    refine ⟨⟨nodup_eraseDups _, fun x m => (mem_append.1 (mem_eraseDups.1 m)).elim (i.1.2.1 x) fun m => by simpa using (mem_filter.1 m).2, i.1.2.2⟩, ?_⟩
    show _ <+: eraseDups _
    rw [eraseDups_append, dedup_self i.1.1]; exact i.2.trans (prefix_append ..)
  | _ => exact i
/-- record y of plan r grew from the open record x -/
def Grew (w : World c) (r : Nat) (x y : PlanRec c) : Prop := y = x ∨ y.closed = true ∧ y.p = x.p ∧ y.req = x.req ∧
  y.outs = x.outs.map (·.map (c.closeOut y.plan)) ∧ ∃ od, .join r [] 0 od true ∈ w.ev ∧ c.join x.plan [] od = some y.plan
theorem sk_set {l : List (Option (PlanRec c))} {r r' x z} (a : (l[r]?).join = some x) (b : r' ≠ r) : ((l.set r' z)[r]?).join = some x := by
  rwa [getElem?_set_ne b]
theorem sk_self {l : List (Option (PlanRec c))} {r x z} (a : (l[r]?).join = some x) : ((l.set r z)[r]?).join = z := by
  rw [getElem?_set_self (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 a)).1]; rfl
theorem grew_run {ms r x} (h : run E u ms = some w) (g : ∀ e ∈ w.ev, pe e = true) (a : u.plan? r = some x) (o : x.closed = false) :
    ∃ y, w.plan? r = some y ∧ Grew w r x y := by
  refine run_ind (fun w => ∃ y, w.plan? r = some y ∧ Grew w r x y) (fun a m b e d ⟨y, p, q⟩ _ k ev => ?_) h g ⟨x, a, .inl rfl⟩
  have up : ∀ {y}, Grew a r x y → Grew b r x y := Or.imp_right fun ⟨s, t, t', t2, od, j, l⟩ => ⟨s, t, t', t2, od, ev ▸ .tail _ j, l⟩
  show ∃ y, ((sk b).plans[r]?).join = some y ∧ _
  generalize sk b = s at k
  cases k with
  | plan => exact ⟨y, Option.join_eq_some_iff.2 (pre_get (prefix_append ..) (plan?_iff.1 p)), up q⟩
  | @join r' _ od x' z j1 j2 n1 j3 j4 j5 j6 =>
    by_cases e : r' = r
    · subst e; cases p.symm.trans j1
      rcases q with rfl | ⟨_, _, _, _, od, j, _⟩
      · exact ⟨z, sk_self p, .inr ⟨j6, j3, j4, j5, od, ev ▸ .head _, j2⟩⟩
      · exact absurd rfl (n1 _ j)
    · exact ⟨y, sk_set p e, up q⟩
  | @press r' x' id ss j1 j2 =>
    by_cases e : r' = r
    · subst e; cases p.symm.trans j1
      exact ⟨_, sk_self p, .inr ((up q).resolve_left fun e => by rw [e, o] at j2; cases j2)⟩
    · exact ⟨y, sk_set p e, up q⟩
  | _ => exact ⟨y, p, up q⟩
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles}
abbrev KW (p : KP P two R accts roles) := World (designQ P two R Term (symOps p.lt))
def Upto (p : KP P two R accts roles) (k : Nat) (u : KW p) : Prop := run (env p) (World.start _) (p.ms.take k) = some u
theorem pre_all : Upto p p.ms.length p.w := by rw [Upto, take_length]; exact p.ok
theorem lens : p.x.length = p.ms.length ∧ p.w.view.length = p.ms.length := by
  obtain ⟨es, ds, a, b, c, d, _⟩ := run_ev p.ok
  exact ⟨by simp [Play.x, a, c, World.start], by simp [b, d, World.start]⟩
theorem at_of {k} (l : k < p.ms.length) : ∃ u m v e, At p k u m v e := by
  have ok := p.ok
  rw [← take_append_drop k p.ms, drop_eq_getElem_cons l] at ok
  obtain ⟨u, a, b⟩ := run_split ok
  obtain ⟨v, b, c⟩ := run_cons b
  obtain ⟨e, d, x, y, _⟩ := step_did b
  obtain ⟨es, ds, p1, p2, p3, p4, p5⟩ := run_ev a
  obtain ⟨fs, gs, q1, q2, _⟩ := run_ev c
  have s := step_ok (run_inv a) b
  simp only [World.start, append_nil, length_take, Nat.min_eq_left (Nat.le_of_lt l)] at p1 p2 p3 p4 p5
  have e1 : p.x = u.ev.reverse ++ e :: fs.reverse := by simp [Play.x, q1, x]
  have e2 : p.w.view.reverse = u.view.reverse ++ d :: gs.reverse := by simp [q2, y]
  have l1 : u.ev.reverse.length = k := by simp [p1, p3]
  have l2 : u.view.reverse.length = k := by simp [p2, p4]
  refine ⟨u, _, v, e, a, getElem?_eq_getElem l, b, c, ⟨?_, x, ?_⟩, ⟨?_, ?_⟩, by omega, s.le, (run_ok s.inv c).1.le⟩
  · rw [e1, getElem?_append_right (by omega)]; simp [l1]
  · rw [e1, take_left' l1]
  · rw [y, ent, e2, getD_eq_getElem?_getD, getElem?_append_right (by omega)]; simp [l2]
  · rw [e2, take_left' l2]
theorem at_ex {k e} (h : p.x[k]? = some e) : ∃ u m v, At p k u m v e := by
  obtain ⟨u, m, v, e', a⟩ := at_of (p := p) (lens.1 ▸ (List.getElem?_eq_some_iff.1 h).1)
  cases h.symm.trans a.ev.1; exact ⟨u, m, v, a⟩
variable {k : Nat} {u v : KW p} {m e}
theorem At.lt (a : At p k u m v e) : k < p.ms.length := (List.getElem?_eq_some_iff.1 a.mv).1
theorem At.post (a : At p k u m v e) : Upto p (k + 1) v := by
  rw [Upto, take_add_one, a.mv]; exact run_snoc a.pre a.step
theorem Upto.eq (a : Upto p k u) (b : Upto p k v) : u = v := Option.some.inj (a.symm.trans b)
theorem Upto.inv (a : Upto p k u) : ∃ G, Inv (env p) u G := ⟨_, run_inv a⟩
theorem Upto.run {j} (a : Upto p j u) (b : Upto p k v) (l : j ≤ k) : ∃ ms, LedgerRules.run (env p) u ms = some v := by
  rw [Upto, ← take_append_drop j (p.ms.take k), take_take, Nat.min_eq_left l] at b
  obtain ⟨_, x, y⟩ := run_split b
  cases a.symm.trans x; exact ⟨_, y⟩
theorem Upto.le {j} (a : Upto p j u) (b : Upto p k v) (l : j ≤ k) : Le u v :=
  let ⟨_, r⟩ := a.run b l; (run_ok (run_inv a) r).1.le
theorem Upto.top (a : Upto p k u) : ∃ ms, LedgerRules.run (env p) u ms = some p.w :=
  a.run (k := k + p.ms.length) (by rw [Upto, take_of_length_le (by omega)]; exact p.ok) (by omega)
theorem At.last (a : At p k u m v e) (l : k + 1 = p.x.length) : v = p.w := a.post.eq (l.trans lens.1 ▸ pre_all)
theorem At.mem (a : At p k u m v e) {x} : x ∈ u.ev ↔ ∃ j < k, p.x[j]? = some x := by
  rw [← mem_reverse, a.ev.2.2, mem_iff_getElem?]
  exact exists_congr fun j => by rw [getElem?_take]; split <;> simp [*]
/-- the step at which Q first holds -/
theorem first (Q : KW p → Prop) (z : ¬ Q (World.start _)) : ∀ {k u}, Upto p k u → Q u → ∃ j < k, ∃ u m v e, At p j u m v e ∧ ¬ Q u ∧ Q v
  | 0, _, a, q => by cases a; exact absurd q z
  | k + 1, u, a, q => by
    by_cases l : k < p.ms.length
    · obtain ⟨x, m, v, e, b⟩ := at_of l
      cases b.post.eq a
      by_cases n : Q x
      · obtain ⟨j, l, r⟩ := first Q z b.pre n; exact ⟨j, by omega, r⟩
      · exact ⟨k, by omega, x, m, _, e, b, n, q⟩
    · obtain ⟨j, l, r⟩ := first Q z (k := k) (by rwa [Upto, take_of_length_le (by omega), ← take_of_length_le (i := k + 1) (l := p.ms) (by omega)]) q
      exact ⟨j, by omega, r⟩
/-- all events are plain -/
def Pl (p : KP P two R accts roles) : Prop := ∀ e ∈ p.w.ev, pe e = true
theorem pl_of (g : inPlain p.x = true) : Pl p := fun _ m => pe_of g (mem_reverse.2 m)
variable (g : Pl p)
include g
theorem At.pe (a : At p k u m v e) : pe e = true := g e (mem_reverse.1 (mem_of_getElem? a.ev.1))
theorem At.did (a : At p k u m v e) : Did (env p) u m e (ent p k) (sk v) := by
  obtain ⟨e', d, x, y, _, z⟩ := step_did a.step
  cases x.symm.trans a.ev.2.1; cases y.symm.trans a.view.1; exact z (a.pe g)
theorem Upto.pl (a : Upto p k u) : ∀ e ∈ u.ev, pe e = true := fun e m => by
  obtain ⟨_, r⟩ := a.top; obtain ⟨es, _, x, _⟩ := run_ev r; exact g e (x ▸ mem_append_right _ m)
theorem Upto.hk (a : Upto p k u) : Hk (env p) u ∧ u.hkeys <+: p.w.hkeys :=
  have := (hk_run a (a.pl g) ⟨.nil, nofun, rfl⟩).1
  let ⟨_, r⟩ := a.top; ⟨this, (hk_run r g this).2⟩
end DevicePrivacy.LedgerRules.Criterion
