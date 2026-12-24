import LedgerRules.LabelExperiment
import LedgerRules.RefusalLaw
/-! The experiment with refusals under real and under fresh labels. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Law.RefusalLaw
open LedgerRules.Criterion Classical Finset
/-- one world of the game: design, class, strategy, reading of requests; Sm: constants fixed before the run -/
structure Exp (W A : Type) where
  D : Design
  accts : List Acct
  roles : List Role
  mde : Mode
  P : List Ev → Bool
  Rd : Doc Term → Term → Prop
  lw : W → W → Bool
  s : Strat W A
  w : A → Ev × Nat
  Sm : Term → Prop
  Lq : List A → Prop
  Q : List Ev → Prop
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat} (X : Exp W A)
namespace Exp
abbrev Pl := Play X.D X.accts X.roles
abbrev run (l : Term → W) (n : Nat) (t : Tape A) (p : X.Pl) : Prop := Run X.Rd X.Lq X.lw X.s X.w l n t p
abbrev grun (l : Term → W) (n : Nat) (t : Tape A) (p : X.Pl) : Prop := X.run l n t p ∧ p.good X.mde X.P = true
structure Ok : Prop where
  wire : ∀ lt, Wire (X.D Term (symOps lt))
  loc : Loc X.D X.accts X.roles X.mde X.P X.Rd
  rd : RdOk X.Rd
  ord : StrictTotal X.lw
  sm : ∀ x, X.Sm x → cst x = true
  la : LocAll X.D X.accts X.roles X.Q X.Rd
  hq : ∀ r, X.Lq r → X.Q (acts X.w r).1
/-- touched: seen, below a word seen, or in Sm -/
def tch (t : Tape A) : Term → Prop := Sub fun x => x ∈ t.vis ∨ X.Sm x
/-- x and y are touched at a step before which x was not read -/
def fresh (n : Nat) (x y : Term) (l : Term → W) : Prop := ∃ k < n, ∃ t0 p0 t p, X.run l k t0 p0 ∧ X.grun l (k + 1) t p ∧
  X.tch t x ∧ X.tch t y ∧ x ∉ t0.vis ∧ cst x = false ∧ x ≠ y
def Coll (n : Nat) (l : Term → W) : Prop := ∃ x y, X.fresh n x y l ∧ l x = l y
/-- good runs of at most n steps touch at most N terms, at most M of them no constants, all in U -/
def Fit (c : Term → W) (U : Finset Term) (n M N : Nat) : Prop := ∀ l, Coded c l → ∀ k ≤ n, ∀ t p, X.grun l k t p →
  (∀ x, X.tch t x → x ∈ U) ∧ #{x ∈ U | X.tch t x} ≤ N ∧ #{x ∈ U | X.tch t x ∧ cst x = false} ≤ M
variable (a) in
/-- words seen have distinct labels, hashes touched sit at distinct points -/
def Sep (tg : Nat → Nat → G) (l : Term → W) (t : Tape A) : Prop := Inj l t.vis ∧ ∀ g x g' x', X.tch t (.h g x) → X.tch t (.h g' x') →
  mkPt (a := a) tg g (x.args.map l) = mkPt tg g' (x'.args.map l) → Term.h g x = .h g' x'
variable (a) in
/-- the run reaches n steps in the class, and only a collision with a word not yet read can spoil Sep -/
def Valid (tg : Nat → Nat → G) (n : Nat) (l : Term → W) : Prop := ∃ t p, X.grun l n t p ∧ (¬ X.Coll n l → X.Sep a tg l t)
variable {X} (ok : X.Ok) {c l l' : Term → W}
theorem tch_mono {t t' : Tape A} (m : t.vis ⊆ t'.vis) {x} (h : X.tch t x) : X.tch t' x := h.mono fun _ u => u.imp_left (m ·)
include ok
theorem vis_mono {k t p} (r : X.run l k t p) : ∀ {n t' p'}, k ≤ n → X.run l n t' p' → t.vis ⊆ t'.vis
  | 0, _, _, h, r' => by cases Nat.le_zero.1 h; rw [(run_uniq ok.wire r r').1]
  | n + 1, _, _, h, r' => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · obtain ⟨_, _, u, v⟩ := run_pre r'; exact fun _ m => v (vis_mono r (Nat.le_of_lt_succ h) u m)
    · rw [(run_uniq ok.wire r r').1]
/-- STOPPING: the labels seen fix the run -/
theorem stop {n t p} (r : X.grun l n t p) (e : ∀ x ∈ t.vis, l' x = l x) : ∃ q, X.grun l' n t q ∧ q.x = p.x := by
  obtain ⟨⟨e0, f, o⟩, g⟩ := r
  obtain ⟨q, a1, a2, a3, a4, a5⟩ := ok.loc.whole p g (ord_total ok.ord l') (V := (· ∈ t.vis))
    (fun x m => m.elim (fun m => by rw [o.seen] at m; exact List.mem_append_left _ m) fun m => fol_rd ok.rd f x (o.seen 1 ▸ m))
    fun a b u v => by rw [e0, ord, ord, e a u, e b v]
  exact ⟨q, ⟨⟨a1, fol_congr (ref_congr ok.la ok.hq ok.ord) f e, on_of (a2.trans o.1) (a5.trans (o.seen 0))⟩, a4⟩, a3⟩
/-- ADAPTED: the labels seen before a step fix the words seen after it -/
theorem adapt (k1 : Coded c l) (k2 : Coded c l') {k t0 p0 t p} (r0 : X.run l k t0 p0) (r : X.grun l (k + 1) t p) (e : ∀ x ∈ t0.vis, l' x = l x) :
    ∃ q0 t' q, X.run l' k t0 q0 ∧ X.grun l' (k + 1) t' q ∧ t.vis ⊆ t'.vis := by
  obtain ⟨⟨e0, f, o⟩, g⟩ := r
  have ob : t0.obs l' = t0.obs l := congrArg _ (dmap_congr e)
  cases f with
  | ask f s wf =>
    cases (run_uniq ok.wire r0 ⟨e0, f, o⟩).1
    obtain ⟨q, ⟨u, v⟩, _⟩ := stop ok ⟨⟨e0, f, o⟩, g⟩ e
    exact ⟨q, _, q, u, ⟨⟨u.1, .ask u.2.1 ((congrArg X.s ob).trans s) wf, u.2.2⟩, v⟩, fun _ => id⟩
  | @no _ t1 rq i f s wr z =>
    cases (run_uniq ok.wire r0 ⟨e0, f, o⟩).1
    obtain ⟨q, ⟨u, v⟩, _⟩ := stop ok ⟨⟨e0, f, o⟩, g⟩ e
    exact ⟨q, _, q, u, ⟨⟨u.1, .no u.2.1 ((congrArg X.s ob).trans s) wr (ref_congr ok.la ok.hq ok.ord _ _ _
      (fun x m => m.elim (e x) fun m => (wr.mem m).elim (fun z => by rw [k1 x z, k2 x z]) (e x)) wr.2 z), u.2.2⟩, v⟩, fun _ => id⟩
  | @mv _ t1 rq i v f s wr0 =>
    obtain ⟨wr, rd⟩ := wr0
    obtain ⟨p1, b1, b2, _⟩ := on_pre o
    cases (run_uniq ok.wire r0 ⟨b1.trans e0, f, b2⟩).1
    have s1 := seen_push o
    have ag : ∀ x, x ∈ (p.seen 1).words ∨ X.Rd (p.seen 1) x → l' x = l x := fun x m => by
      rw [s1] at m; rcases m with m | m
      · simp only [frame, Doc.words, List.mem_append, wl, List.mem_singleton] at m
        rcases m with ⟨d, m | rfl, u⟩ | m
        · exact e x (mem_vis.2 (.inl ⟨d, m, u⟩))
        · rw [dmap_words] at u; obtain ⟨r, u', rfl⟩ := List.mem_map.1 u
          rcases wr r u' with z | ⟨j, z, rfl⟩
          · have : r.run t0.vis = r := by cases r <;> first | rfl | cases z
            rw [this, k1 r z, k2 r z]
          · exact e _ (by simp [Term.run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z])
        · exact e x (mem_vis.2 (.inr (.inl m)))
      · exact e x (rd x m)
    obtain ⟨q, a1, a2, _, a4, a5, a6⟩ := ok.loc p _ g (ord_total ok.ord l') fun a b u v => by rw [e0, ord, ord, ag a u, ag b v]
    have w1 := (a6 _ p.ord).trans o.2.2
    obtain ⟨d, V, hv⟩ : ∃ d V, q.w.view = d :: V := by cases z : q.w.view; rw [z] at w1; cases w1; exact ⟨_, _, rfl⟩
    have a7 := Doc.cons.inj (a5.trans s1)
    have o' : On X.w ⟨t0.rq ++ [rq], t0.inp ++ [dmap (·.run t0.vis) i], d.wire q.lt :: t0.out, t0.asks⟩ q :=
      ⟨a2.trans o.1, by simpa using dlist_inj a7.1, by have := dlist_inj a7.2; rw [hv] at this ⊢; exact congrArg _ this⟩
    obtain ⟨q1, c1, c2, _⟩ := on_pre o'
    refine ⟨q1, _, q, ⟨c1.trans a1, fol_congr (ref_congr ok.la ok.hq ok.ord) f e, c2⟩, ⟨⟨a1, .mv _ (fol_congr (ref_congr ok.la ok.hq ok.ord) f e) ((congrArg X.s ob).trans s) ⟨wr, rd⟩, o'⟩, a4⟩, fun x m => ?_⟩
    rw [hv] at w1; injection w1 with w1 _
    rw [mem_push] at m ⊢
    exact m.imp_right (·.imp_right fun m => mem_wire.2 (mem_wire.1 (w1 ▸ m)))
variable [Fintype W] [Fintype G] {U : Finset Term} {n M N : Nat} {tg : Nat → Nat → G} (fit : X.Fit c U n M N)
include fit
theorem coll_le : #{o : Om W G a U | X.Coll n (labI U c o)} * Fintype.card W ≤ M * N * Fintype.card (Om W G a U) := by
  refine le_of_eq_of_le (by congr) (pairs (c := c) (X.fresh n) (M * N) ?_ ?_ fun l k => ?_)
  · rintro x y l l' k k' ⟨j, lt, t0, p0, t, p, r0, r, a1, a2, a3, a4⟩ e
    obtain ⟨q0, t', q, u, v, s⟩ := adapt ok k k' r0 r fun z m => e z fun q => a3 (q ▸ m)
    exact ⟨j, lt, t0, q0, t', q, u, v, tch_mono s a1, tch_mono s a2, a3, a4⟩
  · rintro x y l k ⟨j, lt, t0, p0, t, p, r0, r, a1, a2, a3, a4⟩
    exact ⟨(fit l k _ lt _ _ r).1 _ a1, (fit l k _ lt _ _ r).1 _ a2, a4⟩
  · by_cases ex : ∃ j ≤ n, ∃ t p, X.grun l j t p
    · obtain ⟨j, lj, z⟩ := ex
      obtain ⟨t, p, r⟩ := Nat.findGreatest_spec (P := fun j => ∃ t p, X.grun l j t p) lj z
      have f := fit l k _ (Nat.findGreatest_le n) _ _ r
      refine le_trans (card_le_card (t := {x ∈ U | X.tch t x ∧ cst x = false} ×ˢ {x ∈ U | X.tch t x}) ?_) (by rw [card_product]; exact Nat.mul_le_mul f.2.2 f.2.1)
      rintro ⟨x, y⟩ m; simp only [mem_filter, mem_product] at m ⊢
      obtain ⟨m, i, lt, _, _, t', p', _, r', a1, a2, _, a4, _⟩ := m
      have s := vis_mono ok r'.1 (Nat.le_findGreatest (P := fun j => ∃ t p, X.grun l j t p) lt ⟨_, _, r'⟩) r.1
      exact ⟨⟨m.1, tch_mono s a1, a4⟩, m.2, tch_mono s a2⟩
    · rw [filter_eq_empty_iff.2 fun _ _ ⟨i, lt, _, _, t, p, _, r, _⟩ => ex ⟨_, lt, t, p, r⟩]; exact Nat.zero_le _
variable (e : List A × Doc W → List Ev → Prop)
theorem real_ge : #{o : Om W G a U | ∃ t p, X.grun (labI U c o) n t p ∧ X.Sep a tg (labI U c o) t ∧ e (t.obs (labI U c o)) p.x} ≤
    #{o : Om W G a U | ∃ t p, X.grun (labR U c tg o) n t p ∧ e (t.obs (labR U c tg o)) p.x} := by
  have S : ∀ {l t p}, X.run l n t p → (fun x => ∃ t p, X.run l n t p ∧ X.tch t x) = X.tch t := fun r =>
    funext fun x => propext ⟨fun ⟨_, _, r', h⟩ => (run_uniq ok.wire r r').1 ▸ h, fun h => ⟨_, _, r, h⟩⟩
  have := ideal_real (a := a) (U := U) (c := c) (tg := tg) (fun l x => ∃ t p, X.run l n t p ∧ X.tch t x) (fun l => ∃ t p, X.grun l n t p ∧ X.Sep a tg l t ∧ e (t.obs l) p.x)
    (fun l => ∃ t p, X.grun l n t p ∧ e (t.obs l) p.x) (fun l k ⟨t, p, r, s, _⟩ => by rw [S r.1]; exact ⟨(fit l k n le_rfl t p r).1, fun _ _ h _ => h.arg, s.2⟩)
    fun l l' _ _ ⟨t, p, r, _, z⟩ h => by
      have h : ∀ x ∈ t.vis, l' x = l x := fun x m => h x ⟨t, p, r.1, .base (.inl m)⟩
      obtain ⟨q, u, v⟩ := stop ok r h
      exact ⟨(S u.1).trans (S r.1).symm, t, q, u, by rw [v, show t.obs l' = t.obs l from congrArg _ (dmap_congr h)]; exact z⟩
  convert this
/-- fresh labels to bytes -/
theorem ideal_le : #{o : Om W G a U | ∃ t p, X.run (labI U c o) n t p ∧ e (t.obs (labI U c o)) p.x} * Fintype.card W ≤
    (#{o : Om W G a U | ∃ t p, X.grun (labR U c tg o) n t p ∧ e (t.obs (labR U c tg o)) p.x} + #{o : Om W G a U | ¬ X.Valid a tg n (labI U c o)}) * Fintype.card W +
      M * N * Fintype.card (Om W G a U) := by
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right (real_ge ok fit e) _)) (coll_le ok fit))
  rw [← Nat.add_mul]; refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  intro o m; simp only [mem_filter, mem_univ, true_and, mem_union] at m ⊢
  obtain ⟨t, p, r, z⟩ := m
  refine or_iff_not_imp_right.2 fun nc => or_iff_not_imp_right.2 fun v => ?_
  obtain ⟨t', q, r', s⟩ := not_not.1 v
  obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r r'.1
  exact ⟨t, q, r', s nc, x ▸ z⟩
/-- bytes to fresh labels; Y is any further demand on the ideal run (such as Matched) -/
theorem real_le (Y : (Term → W) → Tape A → X.Pl → Prop) : #{o : Om W G a U | ∃ t p, X.run (labR U c tg o) n t p ∧ e (t.obs (labR U c tg o)) p.x} * Fintype.card W ≤
    (#{o : Om W G a U | ∃ t p, X.grun (labI U c o) n t p ∧ Inj (labI U c o) t.vis ∧ Y (labI U c o) t p ∧ e (t.obs (labI U c o)) p.x} +
      #{o : Om W G a U | ¬ (X.Valid a tg n (labI U c o) ∧ ∀ t p, X.grun (labI U c o) n t p → Y (labI U c o) t p)}) * Fintype.card W + M * N * Fintype.card (Om W G a U) := by
  refine le_trans ?_ (Nat.add_le_add_left (coll_le ok fit) _)
  rw [← Nat.add_mul]; refine Nat.mul_le_mul_right _ (le_trans ?_ ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  have g := real_ge (a := a) (tg := tg) ok fit fun v x => ¬ e v x
  replace g := Nat.sub_le_sub_left g (Fintype.card (Om W G a U)); rw [← card_compl, ← card_compl] at g
  refine le_trans (card_le_card ?_) (le_trans g (card_le_card ?_)) <;>
    intro o m <;> simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl] at m ⊢
  · rintro ⟨t', q, r', z'⟩; obtain ⟨t, p, r, z⟩ := m
    obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r r'.1; exact z' (x ▸ z)
  · refine or_iff_not_imp_right.2 fun nc => or_iff_not_imp_right.2 fun v => ?_
    obtain ⟨⟨t, p, r, s⟩, y⟩ := not_not.1 v
    exact ⟨t, p, r, (s nc).1, y t p r, not_not.1 fun z => m ⟨t, p, r, s nc, z⟩⟩
end Exp
end LedgerRules.Law.RefusalLaw
