import LedgerRules.OrderEndsLaw
import LedgerRules.PlaysOnBytes
import LedgerRules.QuadHistorySlot
/-! Labels to bytes for orders with ends. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Law.EndedOrderLaw
open LedgerRules.Criterion LedgerRules.PassiveSlot Classical
section
open Finset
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
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat} (X : Exp W A)
namespace Exp
abbrev Pl := Play X.D X.accts X.roles
abbrev run (l : Term → W) (n : Nat) (t : Tape A) (p : X.Pl) : Prop := Run X.Rd X.lw X.s X.w l n t p
abbrev grun (l : Term → W) (n : Nat) (t : Tape A) (p : X.Pl) : Prop := X.run l n t p ∧ p.gdE X.mde X.P = true
structure Ok : Prop where
  wire : ∀ lt, Wire (X.D Term (symOps lt))
  loc : Loc X.D X.accts X.roles X.mde X.P X.Rd
  rd : RdOk X.Rd
  ord : StrictTotal X.lw
  sm : ∀ x, X.Sm x → cst x = true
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
  obtain ⟨q, a1, a2, a3, a4, a5⟩ := ok.loc.whole p g (ord_total ok.ord l') (ord_ends l') (V := (· ∈ t.vis))
    (fun x m => m.elim (fun m => by rw [o.seen] at m; exact List.mem_append_left _ m) fun m => fol_rd ok.rd f x (o.seen 1 ▸ m))
    fun a b u v => by rw [e0, ord, ord, e a u, e b v]
  exact ⟨q, ⟨⟨a1, fol_congr f e, on_of (a2.trans o.1) (a5.trans (o.seen 0))⟩, a4⟩, a3⟩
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
  | @mv _ t1 rq i v f s wr rd =>
    obtain ⟨p1, b1, b2, _⟩ := on_pre o
    cases (run_uniq ok.wire r0 ⟨b1.trans e0, f, b2⟩).1
    have s1 := o.seen 1; simp only [List.drop_succ_cons, List.drop_zero] at s1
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
    obtain ⟨q, a1, a2, _, a4, a5, a6⟩ := ok.loc p _ g (ord_total ok.ord l') (ord_ends l') fun a b u v => by rw [e0, ord, ord, ag a u, ag b v]
    have w1 := (a6 _ p.ord).trans o.2.2
    obtain ⟨d, V, hv⟩ : ∃ d V, q.w.view = d :: V := by cases z : q.w.view; rw [z] at w1; cases w1; exact ⟨_, _, rfl⟩
    have a7 := Doc.cons.inj (a5.trans s1)
    have o' : On X.w ⟨t0.rq ++ [rq], t0.inp ++ [dmap (·.run t0.vis) i], d.wire q.lt :: t0.out, t0.asks⟩ q :=
      ⟨a2.trans o.1, by simpa using dlist_inj a7.1, by have := dlist_inj a7.2; rw [hv] at this ⊢; exact congrArg _ this⟩
    obtain ⟨q1, c1, c2, _⟩ := on_pre o'
    refine ⟨q1, _, q, ⟨c1.trans a1, fol_congr f e, c2⟩, ⟨⟨a1, .mv _ (fol_congr f e) ((congrArg X.s ob).trans s) wr rd, o'⟩, a4⟩, fun x m => ?_⟩
    rw [hv] at w1; injection w1 with w1 _
    simp only [mem_vis, List.mem_cons, exists_eq_or_imp] at m ⊢
    exact m.imp_right (·.imp_left (·.imp_left fun m => mem_wire.2 (mem_wire.1 (w1 ▸ m))))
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
end
section
open Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat} (X : Exp W A)
namespace Exp
/-- the class is closed under prefixes along the strategy -/
def Pre : Prop := ∀ l k t p t0 p0, X.grun l (k + 1) t p → X.run l k t0 p0 → p0.gdE X.mde X.P = true
def Size (c : Term → W) (n M N : Nat) : Prop := ∀ l, Coded c l → ∀ k ≤ n, ∀ t p, X.grun l k t p → ∀ F : Finset Term, (∀ x ∈ F, X.tch t x) →
  F.card ≤ N ∧ ((∀ x ∈ F, cst x = false) → F.card ≤ M)
variable {X} (ok : X.Ok) (pre : X.Pre) {c l : Term → W}
include ok pre
theorem vis_fin [Fintype W] : ∀ k, {x | ∃ l t p, Coded c l ∧ X.grun l k t p ∧ x ∈ t.vis}.Finite
  | 0 => Set.finite_empty.subset fun x ⟨_, _, _, _, r, m⟩ => by cases r.1.2.1; cases m
  | k + 1 => by
    have ih := vis_fin k; generalize hV : {x | ∃ l t p, Coded c l ∧ X.grun l k t p ∧ x ∈ t.vis} = V at ih
    have := ih.to_subtype
    refine (Set.finite_iUnion (f := fun v : V → W => {x | ∃ l t p, Coded c l ∧ X.grun l (k + 1) t p ∧ (fun y : V => l y) = v ∧ x ∈ t.vis}) fun v => ?_).subset
      fun x ⟨l, t, p, a, b, m⟩ => Set.mem_iUnion.2 ⟨_, l, t, p, a, b, rfl, m⟩
    rcases Set.eq_empty_or_nonempty {x | ∃ l t p, Coded c l ∧ X.grun l (k + 1) t p ∧ (fun y : V => l y) = v ∧ x ∈ t.vis} with e | ⟨_, l', t', p', a', b', e', _⟩
    · rw [e]; exact Set.finite_empty
    refine (List.finite_toSet t'.vis).subset fun x ⟨l, t, p, a, b, e, m⟩ => ?_
    obtain ⟨t0, p0, r0, _⟩ := run_pre b.1
    obtain ⟨_, _, _, _, u, s⟩ := adapt ok a a' r0 b fun y my => congrFun (e'.trans e.symm) ⟨y, hV ▸ ⟨l, t0, p0, a, ⟨r0, pre _ _ _ _ _ _ b r0⟩, my⟩⟩
    exact (run_uniq ok.wire u.1 b'.1).1 ▸ s m
/-- every large enough finite universe fits -/
theorem fit_ex [Fintype W] {n M N} (sm : {x | X.Sm x}.Finite) (sz : X.Size c n M N) : ∃ U0 : Finset Term, ∀ U, U0 ⊆ U → X.Fit c U n M N := by
  have f := (((Set.finite_le_nat n).biUnion fun k _ => vis_fin (c := c) ok pre k).union sm).biUnion fun y _ => List.finite_toSet (subl y)
  refine ⟨f.toFinset, fun U s l k j lj t p r => ⟨fun x h => s (f.mem_toFinset.2 ?_), (sz l k j lj t p r _ fun x m => (Finset.mem_filter.1 m).2).1,
    (sz l k j lj t p r _ fun x m => (Finset.mem_filter.1 m).2.1).2 fun x m => (Finset.mem_filter.1 m).2.2⟩⟩
  obtain ⟨y, u, v⟩ := h.subl
  exact Set.mem_biUnion (u.imp (fun m => Set.mem_biUnion (show j ∈ {i | i ≤ n} from lj) ⟨l, t, p, k, r, m⟩) id) v
omit pre in
theorem tch_or {t x} (h : X.tch t x) : Sub (· ∈ t.vis) x ∨ X.Sm x := by
  induction h with
  | base p => exact p.imp_left .base
  | arg _ q i => exact .inl (i.elim (·.arg q) fun s => by cases ok.sm _ s)
theorem first {x} (k : cst x = false) : ∀ {n t p}, X.grun l n t p → X.tch t x → ∃ j < n, ∃ t0 p0 t1 p1, X.run l j t0 p0 ∧ X.grun l (j + 1) t1 p1 ∧ ¬ X.tch t0 x ∧ X.tch t1 x
  | 0, _, _, r, h => by
    cases r.1.2.1; rcases tch_or ok h with h | h
    · obtain ⟨_, m, _⟩ := h.subl; cases m
    · rw [ok.sm _ h] at k; cases k
  | n + 1, t, p, r, h => by
    obtain ⟨t0, p0, r0, _⟩ := run_pre r.1
    by_cases q : X.tch t0 x
    · obtain ⟨j, lt, z⟩ := first k ⟨r0, pre _ _ _ _ _ _ r r0⟩ q; exact ⟨j, by omega, z⟩
    · exact ⟨n, by omega, t0, p0, t, p, r0, r, q, h⟩
omit ok pre in
variable (X) in
/-- fixed before the run, or touched at a step before which no word seen had its label -/
def Early (l : Term → W) (n : Nat) (y : Term) : Prop := X.Sm y ∨ ∃ j < n, ∃ t0 p0 t1 p1, X.run l j t0 p0 ∧ X.grun l (j + 1) t1 p1 ∧ X.tch t1 y ∧ l y ∉ t0.vis.map l
/-- Without Coll, a word that is no constant shares its label only with a constant chosen after it was read. -/
theorem apart {n t p x y} (r : X.grun l n t p) (nc : ¬ X.Coll n l) (hx : X.tch t x) (hy : X.tch t y) (k : cst x = false) (e : l x = l y)
    (ey : cst y = true → X.Early l n y) : x = y := by
  refine byContradiction fun ne => nc ?_
  obtain ⟨i, li, t0, p0, t1, p1, r0, r1, a1, a2⟩ := first ok pre k r hx
  have at_i : X.tch t1 y → X.Coll n l := fun h => ⟨x, y, ⟨i, li, t0, p0, t1, p1, r0, r1, a2, h, fun m => a1 (.base (.inl m)), k, ne⟩, e⟩
  cases ky : cst y
  · obtain ⟨j, lj, s0, q0, s1, q1, u0, u1, b1, b2⟩ := first ok pre ky r hy
    rcases Nat.le_total j i with h | h
    · exact at_i (tch_mono (vis_mono ok u1.1 (by omega) r1.1) b2)
    · exact ⟨y, x, ⟨j, lj, s0, q0, s1, q1, u0, u1, b2, tch_mono (vis_mono ok r1.1 (by omega) u1.1) a2, fun m => b1 (.base (.inl m)), ky, Ne.symm ne⟩, e.symm⟩
  · obtain s | ⟨j, lj, s0, q0, s1, q1, u0, u1, b1, b2⟩ := ey ky
    · exact at_i (.base (.inr s))
    rcases Nat.le_total j i with h | h
    · exact at_i (tch_mono (vis_mono ok u1.1 (by omega) r1.1) b1)
    · exact ⟨x, y, ⟨j, lj, s0, q0, s1, q1, u0, u1, tch_mono (vis_mono ok r1.1 (by omega) u1.1) a2, b1, fun m => b2 (e ▸ List.mem_map_of_mem m), k, ne⟩, e⟩
end Exp
end
section
open Function
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat} (e : Code W G a)
namespace Exp
open Code
variable (X : Exp W A)
def ins (p : X.Pl) (x : Term) : Prop := ∃ d ∈ p.ms.map Move.input, x ∈ d.words
def outs (p : X.Pl) (x : Term) : Prop := ∃ d ∈ p.w.view, x ∈ d.words
/-- What the design owes: below the words it shows, records are typed, and a constant at a place for words is in Sm, unless the coalition wrote it. -/
def Hon : Prop := (∀ x, X.Sm x → e.Wt x) ∧ ∀ l n t p, X.grun l n t p → (∀ y, Sub (X.outs p) y → e.Wt y ∨ Sub (X.ins p) y) ∧
  ∀ y, e.Wp (X.outs p) y → cst y = true → X.Sm y ∨ e.Wp (X.ins p) y
variable {X e} (ok : X.Ok) (pre : X.Pre) (hon : X.Hon e) {B : BAdv W A} (hs : X.s = e.strat B) (hB : ∀ o g ws, B o = .inl (g, ws) → e.Tg g ws.length) {l : Term → W} (k : Coded e.c l)
include ok pre hon hs hB k
theorem typed : ∀ {n t p}, X.grun l n t p → (∀ x, Sub (· ∈ t.vis) x → e.Wt x) ∧ ∀ y, e.Wp (· ∈ t.vis) y → cst y = true → X.Early l n y
  | 0, _, _, r => by
    cases r.1.2.1
    exact ⟨fun x h => (by obtain ⟨_, m, _⟩ := h.subl; cases m), fun y h => h.elim nofun fun ⟨_, _, _, h, _⟩ => by obtain ⟨_, m, _⟩ := h.subl; cases m⟩
  | n + 1, t, p, r => by
    have up : ∀ {y}, X.Early l n y → X.Early l (n + 1) y := fun h => h.imp_right fun ⟨j, lt, z⟩ => ⟨j, by omega, z⟩
    have new : ∀ {t0 p0 w}, X.run l n t0 p0 → w ∉ t0.vis.map l → X.tch t (e.un w) → X.Early l (n + 1) (e.un w) := fun r0 m h =>
      .inr ⟨n, by omega, _, _, _, _, r0, r, h, by rw [k _ (e.un_cst _), e.c_un]; exact m⟩
    have r' := r; obtain ⟨⟨e0, f, o⟩, g⟩ := r'
    have mv : ∀ x, x ∈ t.vis → X.outs p x ∨ X.ins p x ∨ x ∈ t.asks := fun x m => (mem_vis.1 m).elim (fun h => .inr (.inl (by rw [← o.2.1] at h; exact h)))
      (·.elim (fun h => by rw [← o.2.2] at h; obtain ⟨_, m, u⟩ := h; obtain ⟨d, m', rfl⟩ := List.mem_map.1 m; exact .inl ⟨d, m', mem_wire.1 u⟩) fun h => .inr (.inr h))
    cases f with
    | @ask _ t0 rc f s wf =>
      have r0 : X.run l n t0 p := ⟨e0, f, o⟩; obtain ⟨i1, i2⟩ := typed ⟨r0, g⟩
      rw [hs, strat] at s; split at s <;> cases s; rename_i q hq
      rw [obs_words] at *; simp only [Term.run, run_list] at *
      generalize hL : (e.call (t0.vis.map l) q.1 q.2).map (·.run t0.vis) = L at *
      have ln : L.length = q.2.length := by simp [← hL, call]
      have el : ∀ j z, L[j]? = some z → ∃ w, (z = e.un w ∧ (e.ty q.1 L.length j = false → w ∉ t0.vis.map l)) ∨ z ∈ t0.vis ∧ e.ty q.1 L.length j = false := fun j z h => by
        rw [ln]; simp only [← hL, call, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp, Nat.zero_add] at h
        obtain ⟨w, _, rfl⟩ := h; refine ⟨w, ?_⟩; cases ty : e.ty q.1 q.2.length j
        · exact (prs_cases (e := e) w).elim (fun h => .inr ⟨h.1, rfl⟩) fun h => .inl ⟨by simp only [Bool.false_eq_true, if_false, h.2, cst_run (e.un_cst w)], fun _ => h.1⟩
        · exact .inl ⟨cst_run (e.un_cst w), nofun⟩
      have mv : ∀ x, x ∈ ({ t0 with asks := .h q.1 (.ofList L) :: t0.asks } : Tape A).vis → x = .h q.1 (.ofList L) ∨ x ∈ t0.vis := fun x m => by
        simp only [mem_vis, List.mem_cons] at m ⊢; rcases m with m | m | m | m <;> simp only [m, true_or, or_true]
      have sb : ∀ x, Sub (· ∈ ({ t0 with asks := .h q.1 (.ofList L) :: t0.asks } : Tape A).vis) x → x = .h q.1 (.ofList L) ∨ Sub (· ∈ t0.vis) x ∨ ∃ w, x = e.un w := fun x h => by
        induction h with
        | base m => exact (mv _ m).imp_right fun m => .inl (.base m)
        | arg _ m i =>
          rcases i with i | i | ⟨w, i⟩
          · cases i; rw [args_list] at m; obtain ⟨j, m⟩ := List.getElem?_of_mem m
            obtain ⟨w, z | z⟩ := el j _ m; exact .inr (.inr ⟨w, z.1⟩); exact .inr (.inl (.base z.1))
          · exact .inr (.inl (i.arg m))
          · have := e.un_cst w; rw [← i] at this; cases this
      refine ⟨fun x h => ?_, fun y h c => ?_⟩
      · rcases sb x h with rfl | h | ⟨w, rfl⟩
        · refine ⟨nofun, fun _ _ q => ?_⟩; cases q; rw [args_list]
          refine ⟨rfl, ln ▸ hB _ _ _ hq, fun j z m ty => ?_⟩
          obtain ⟨w, z | z⟩ := el j _ m; exact z.1 ▸ e.un_cst w; rw [z.2] at ty; cases ty
        · exact i1 x h
        · exact wt_un w
      · rcases h with h | ⟨g, x, j, h, m, ty⟩
        · rcases mv _ h with rfl | h; cases c; exact up (i2 y (.inl h) c)
        · rcases sb _ h with q | q | ⟨w, q⟩
          · have tc : X.tch _ y := (h.arg (List.mem_of_getElem? m)).mono fun _ => .inl
            cases q; rw [args_list] at m ty
            obtain ⟨w, ⟨rfl, z⟩ | z⟩ := el j _ m; exact new r0 (z ty) tc; exact up (i2 y (.inl z.1) c)
          · exact up (i2 y (.inr ⟨g, x, j, q, m, ty⟩) c)
          · have := e.un_cst w; rw [← q] at this; cases this
    | @mv _ t0 rq i v f s wr rd =>
      obtain ⟨p0, b1, b2, _⟩ := on_pre o
      have r0 : X.run l n t0 p0 := ⟨b1.trans e0, f, b2⟩; obtain ⟨i1, i2⟩ := typed ⟨r0, pre _ _ _ _ _ _ r r0⟩
      rw [hs, strat] at s; split at s <;> cases s; rename_i q hq
      rw [obs_words] at *
      have inp : ∀ x, X.ins p x ∨ x ∈ t0.asks → x ∈ t0.vis ∨ ∃ w, x = e.un w ∧ X.Early l (n + 1) x := fun x h => by
        rcases h with ⟨d, m, u⟩ | h
        · rw [o.2.1] at m; have tc : X.tch _ x := .base (.inl (mem_vis.2 (.inl ⟨d, m, u⟩)))
          rcases List.mem_append.1 m with m' | m'; exact .inl (mem_vis.2 (.inl ⟨d, m', u⟩))
          cases List.mem_singleton.1 m'; rw [dmap_dmap, dmap_words] at u; obtain ⟨w, _, rfl⟩ := List.mem_map.1 u
          refine (prs_cases (e := e) w).imp (·.1) fun h => ⟨w, ?_⟩
          simp only [h.2, cst_run (e.un_cst w)] at tc ⊢; exact ⟨trivial, new r0 h.1 tc⟩
        · exact .inl (mem_vis.2 (.inr (.inr h)))
      have sc := fun x => sub_cases (T' := (· ∈ t0.vis)) (x := x) fun x h => (inp x h).imp .base fun ⟨w, z, _⟩ => z ▸ e.un_cst w
      have j1 : ∀ x, Sub (fun x => X.ins p x ∨ x ∈ t0.asks) x → e.Wt x := fun x h =>
        (sc x h).elim (i1 x) fun h => (inp x h.1).elim (fun m => i1 x (.base m)) fun ⟨w, z, _⟩ => z ▸ wt_un w
      have j2 : ∀ y, e.Wp (fun x => X.ins p x ∨ x ∈ t0.asks) y → cst y = true → X.Early l (n + 1) y := fun y h c => h.elim
        (fun h => (inp y h).elim (fun m => up (i2 y (.inl m) c)) fun ⟨_, _, z⟩ => z)
        fun ⟨g, x, j, h, z⟩ => up (i2 y (.inr ⟨g, x, j, (sc _ h).resolve_right (fun h => nomatch h.2), z⟩) c)
      have H := hon.2 _ _ _ _ r
      have o2 : ∀ y, e.Wp (X.outs p) y → cst y = true → X.Early l (n + 1) y := fun y h c => (H.2 y h c).elim .inl fun h =>
        j2 y (h.imp .inl fun ⟨g, x, j, h, z⟩ => ⟨g, x, j, h.mono fun _ => .inl, z⟩) c
      refine ⟨fun x h => (sub_or (h.mono mv)).elim (fun h => (H.1 x h).elim id fun h => j1 x (h.mono fun _ => .inl)) (j1 x), fun y h c => ?_⟩
      rcases h with h | ⟨g, x, j, h, z⟩
      · exact (mv y h).elim (o2 y <| .inl ·) (j2 y <| .inl ·) c
      · exact (sub_or (h.mono mv)).elim (o2 y <| .inr ⟨g, x, j, ·, z⟩) (j2 y <| .inr ⟨g, x, j, ·, z⟩) c
/-- DISCIPLINE: for a parsed byte adversary every good run is valid -/
theorem valid_byte {n t p} (r : X.grun l n t p) : X.Valid a e.tg n l := by
  refine ⟨t, p, r, fun nc => ?_⟩
  obtain ⟨i1, i2⟩ := typed ok pre hon hs hB k r
  have cc : ∀ x y, Sub (· ∈ t.vis) x → Sub (· ∈ t.vis) y → cst x = true → cst y = true → l x = l y → x = y := fun x y u v a b q => by
    rw [← (i1 x u).1 a, ← (i1 y v).1 b, ← k x a, ← k y b, q]
  have ws : ∀ {x}, e.Wp (· ∈ t.vis) x → Sub (· ∈ t.vis) x := fun h => h.elim .base fun ⟨_, _, _, h, m, _⟩ => h.arg (List.mem_of_getElem? m)
  have tc : ∀ {x}, e.Wp (· ∈ t.vis) x → X.tch t x := fun h => (ws h).mono fun _ => .inl
  have wp : ∀ x y, e.Wp (· ∈ t.vis) x → e.Wp (· ∈ t.vis) y → l x = l y → x = y := fun x y u v q => by
    cases a : cst x; exact apart ok pre r nc (tc u) (tc v) a q (i2 y v)
    cases b : cst y; exact (apart ok pre r nc (tc v) (tc u) b q.symm (i2 x u)).symm
    exact cc x y (ws u) (ws v) a b q
  refine ⟨fun x u y v => wp x y (.inl u) (.inl v), fun g x g' x' u v q => ?_⟩
  replace u := (tch_or ok u).resolve_right fun s => nomatch ok.sm _ s
  replace v := (tch_or ok v).resolve_right fun s => nomatch ok.sm _ s
  obtain ⟨a1, a2, a3⟩ := (i1 _ u).2 _ _ rfl; obtain ⟨b1, b2, b3⟩ := (i1 _ v).2 _ _ rfl
  injection q with q1 q2; simp only [List.length_map] at q1; obtain ⟨rfl, ln⟩ := e.ti _ _ _ _ a2 b2 q1
  rw [a1, b1]; congr 2; refine List.ext_getElem ln fun j h h' => ?_
  have m := List.getElem?_eq_getElem h; have m' := List.getElem?_eq_getElem h'
  have q : l x.args[j] = l x'.args[j] := by simpa [List.getD_eq_getElem?_getD, m, m'] using congrFun q2 ⟨j, Nat.lt_of_lt_of_le h (e.le _ _ a2)⟩
  cases ty : e.ty g x.args.length j
  · exact wp _ _ (.inr ⟨_, _, j, u, m, ty⟩) (.inr ⟨_, _, j, v, m', ln ▸ ty⟩) q
  · exact cc _ _ (u.arg (List.getElem_mem h)) (v.arg (List.getElem_mem h')) (a3 _ _ m ty) (b3 _ _ m' (ln ▸ ty)) q
end Exp
end
namespace Exp
section
open Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} (X : Exp W A)
/-- the same adversary against the other reading of its requests -/
abbrev other (w' : A → Ev × Nat) : Exp W A := { X with w := w' }
variable (a) in
/-- a good run without a collision on a word not yet read, in which two words or points still clash -/
def Clash (tg : Nat → Nat → G) (n : Nat) (l : Term → W) : Prop := ∃ t p, X.grun l n t p ∧ ¬ X.Coll n l ∧ ¬ X.Sep a tg l t
/-- the run is cut short, leaves the class, or has no match in the other world -/
def Off (L : Leak) (w' : A → Ev × Nat) (n : Nat) (l : Term → W) : Prop := ¬ ∃ t p, X.grun l n t p ∧ Matched X.mde X.P L w' t p
variable {X} {w' : A → Ev × Nat} {L : Leak} {c : Term → W} {U : Finset Term} {n M N : Nat} {tg : Nat → Nat → G}
/-- SOUNDNESS. Words are bytes of a random function, ordered as bytes; moves, calls and reveals are adaptive. -/
theorem sound (ok : X.Ok) (cnt : CountAt X.D X.mde X.P L X.accts X.roles) (f : X.Fit c U n M N) (f' : (X.other w').Fit c U n M N)
    (E : List A × Doc W → Doc Nat → Prop) (hE : ∀ o a b, LeakEq a b → E o a → E o b) :
    #{o : Om W G a U | ∃ t p, X.run (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} * Fintype.card W ≤
    (#{o : Om W G a U | ∃ t p, (X.other w').grun (labR U c tg o) n t p ∧ E (t.obs (labR U c tg o)) (L X.roles p.x)} +
      #{o : Om W G a U | X.Off L w' n (labI U c o)} + #{o : Om W G a U | X.Clash a tg n (labI U c o)} + #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o)}) * Fintype.card W +
      2 * (M * N * Fintype.card (Om W G a U)) := by
  have ok' : (X.other w').Ok := ⟨ok.wire, ok.loc, ok.rd, ok.ord, ok.sm⟩
  have h1 := real_le (a := a) (tg := tg) ok f (fun o x => E o (L X.roles x)) fun _ => Matched X.mde X.P L w'
  have h2 := law (s := X.s) (w := X.w) (w' := w') (n := n) ok.rd ok.loc ok.ord ok.wire cnt (cyl_I (G := G) (a := a) U c) (coded_I U c)
    (fun v e l t p k r g x m => e.elim (fun e => (f l k n le_rfl t p ⟨by subst e; exact r, g⟩).1 x (.base (.inl m))) fun e => (f' l k n le_rfl t p ⟨by subst e; exact r, g⟩).1 x (.base (.inl m))) E hE
  have h3 := real_ge (a := a) (tg := tg) ok' f' fun o x => E o (L X.roles x)
  have h4 := coll_le (a := a) (G := G) ok' f'
  have un : ∀ {p q r : Om W G a U → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {_ : DecidablePred r}, (∀ o, p o → q o ∨ r o) → #{o | p o} ≤ #{o | q o} + #{o | r o} := fun h =>
    le_trans (card_le_card fun o m => by simpa using h o (by simpa using m)) (card_union_le _ _)
  have k1 : #{o : Om W G a U | ¬ (X.Valid a tg n (labI U c o) ∧ ∀ t p, X.grun (labI U c o) n t p → Matched X.mde X.P L w' t p)} ≤
      #{o : Om W G a U | X.Off L w' n (labI U c o)} + #{o : Om W G a U | X.Clash a tg n (labI U c o)} := un fun o h => or_iff_not_imp_left.2 fun z => by
    obtain ⟨t, p, r, m⟩ := not_not.1 z
    refine not_not.1 fun y => h ⟨⟨t, p, r, fun nc => not_not.1 fun s => y ⟨t, p, r, nc, s⟩⟩, fun t' q r' => ?_⟩
    obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r.1 r'.1; obtain ⟨z, z1, z2, z3, z4⟩ := m
    exact ⟨z, z1, z2, x ▸ z3, by rw [r'.1.1, r'.1.2.2.seen, ← r.1.1, ← r.1.2.2.seen]; exact z4⟩
  have k2 : #{o : Om W G a U | Win X.lw X.Rd X.s X.D X.accts X.roles X.mde X.P L w' n E (fun _ _ => True) (labI U c o)} ≤
      #{o : Om W G a U | ∃ t p, (X.other w').grun (labI U c o) n t p ∧ (X.other w').Sep a tg (labI U c o) t ∧ E (t.obs (labI U c o)) (L X.roles p.x)} +
      #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o) ∨ (X.other w').Coll n (labI U c o)} := un fun o ⟨t, p, r, g, _, _, e⟩ =>
    or_iff_not_imp_right.2 fun z => ⟨t, p, ⟨r, g⟩, not_not.1 fun s => z (.inl ⟨t, p, ⟨r, g⟩, fun y => z (.inr y), s⟩), e⟩
  have k4 : #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o) ∨ (X.other w').Coll n (labI U c o)} ≤
      #{o : Om W G a U | (X.other w').Clash a tg n (labI U c o)} + #{o : Om W G a U | (X.other w').Coll n (labI U c o)} := un fun _ => id
  replace k2 := k2.trans (Nat.add_le_add h3 k4)
  have k3 : #{o : Om W G a U | ∃ t p, X.grun (labI U c o) n t p ∧ Inj (labI U c o) t.vis ∧ Matched X.mde X.P L w' t p ∧ E (t.obs (labI U c o)) (L X.roles p.x)} ≤ _ :=
    le_trans (card_le_card fun o m => by
      simp only [mem_filter, mem_univ, true_and] at m ⊢; obtain ⟨t, p, r, z⟩ := m; exact ⟨t, p, r.1, r.2, z⟩) (le_trans h2 k2)
  have := Nat.mul_le_mul_right (Fintype.card W) (Nat.add_le_add k3 k1)
  simp only [Nat.add_mul] at this h1 ⊢; omega
#print axioms sound
end
section
open Finset
variable {W A : Type} [DecidableEq W] {X : Exp W A}
theorem Ok.other (ok : X.Ok) (w') : (X.other w').Ok := ⟨ok.wire, ok.loc, ok.rd, ok.ord, ok.sm⟩
theorem un {O} [Fintype O] {p q r : O → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {_ : DecidablePred r} (h : ∀ o, p o → q o ∨ r o) : #{o | p o} ≤ #{o | q o} + #{o | r o} :=
  le_trans (card_le_card fun o m => by simpa using h o (by simpa using m)) (card_union_le _ _)
end
end Exp
def WholeAt (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := WholeAtO D ends mde B L accts roles
section
open List
namespace Exp
variable {W A : Type} [DecidableEq W] (X : Exp W A) (L : Leak) (w' : List A → A → Ev × Nat)
/-- in the class, events do not depend on the order of words -/
structure Flat : Prop where
  ex : ∀ p : X.Pl, p.gdE X.mde X.P = true → (∀ m ∈ p.ms, m.input = .nil) → ∀ lt, StrictTotal lt → ends lt → ∃ q : X.Pl, q.lt = lt ∧ q.act = p.act ∧ ∀ m ∈ q.ms, m.input = .nil
  eq : ∀ p r : X.Pl, p.gdE X.mde X.P = true → r.act = p.act → ends r.lt → r.x = p.x ∧ (r.named = true → r.gdE X.mde X.P = true)
def Side (v : A → Ev × Nat) (rq : List A) (p : X.Pl) : Prop :=
  p.act = (rq.map (v · |>.1), rq.map (v · |>.2)) ∧ p.gdE X.mde X.P = true ∧ ∀ m ∈ p.ms, m.input = .nil
/-- the challenger's check: both readings of the requests run in the class and leak the same -/
def Check (rq : List A) : Prop := ∃ p q : X.Pl, X.Side X.w rq p ∧ X.Side (w' rq) rq q ∧ LeakEq (L X.roles p.x) (L X.roles q.x)
/-- the adversary writes nothing and keeps the check -/
def Quiet : Prop := X.Check L w' [] ∧ ∀ o, X.Check L w' o.1 → match X.s o with
  | .inl r => r.wf = true | .inr (a, i) => i = .nil ∧ X.Check L w' (o.1 ++ [a])
variable {X L w'}
theorem nils {v rq} {p : X.Pl} (h : X.Side v rq p) : p.ms.map Move.input = replicate rq.length .nil :=
  eq_replicate_iff.2 ⟨by simpa [Play.act] using congrArg (·.2.length) h.1, fun _ m => let ⟨y, u, e⟩ := mem_map.1 m; e ▸ h.2.2 y u⟩
theorem nw_named {p r : X.Pl} (g : p.gdE X.mde X.P = true) (h : ∀ m ∈ r.ms, ∀ x, x ∉ m.input.words) : r.named = true :=
  Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 (good_fair (gdE_iff.1 g).1).2.2.1).1, all_eq_true.2 fun m u => by
    have := h m u; cases m <;> first | rfl | exact all_eq_true.2 fun x y => absurd y (this x)⟩
theorem quiet_run [Inhabited W] (ok : X.Ok) (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat) (q : X.Quiet L w') (l) : ∀ n, ∃ t p, X.run l n t p ∧ X.Side X.w t.rq p ∧ X.Check L w' t.rq := by
  have mk : ∀ rq, X.Check L w' rq → ∃ p : X.Pl, p.lt = ord X.lw l ∧ X.Side X.w rq p := fun rq ⟨p, _, s, _⟩ => by
    obtain ⟨r, a, b, c⟩ := fl.ex p s.2.1 s.2.2 _ (ord_total ok.ord l) (ord_ends l)
    exact ⟨r, a, b.trans s.1, (fl.eq p r s.2.1 b (a ▸ ord_ends l)).2 (nw_named s.2.1 fun m u => c m u ▸ nofun), c⟩
  intro n; induction n with
  | zero =>
    obtain ⟨⟨lt, o, ms, u, r⟩, e, s⟩ := mk _ q.1
    have := nils s; obtain rfl : ms = [] := map_eq_nil_iff.1 this; cases r
    exact ⟨_, _, ⟨e, .nil, s.1, rfl, rfl⟩, s, q.1⟩
  | succ n ih =>
    obtain ⟨t, p, r, s, c⟩ := ih; have k := q.2 (t.obs l) c
    cases e : X.s (t.obs l) with
    | inl y => rw [e] at k; exact ⟨_, p, ⟨r.1, .ask r.2.1 e k, r.2.2⟩, s, c⟩
    | inr y =>
      obtain ⟨a, i⟩ := y; rw [e] at k; obtain ⟨rfl, k⟩ := k
      obtain ⟨p', e', s'⟩ := mk _ k
      have ni : p'.ms.map Move.input = t.inp ++ [.nil] := by rw [nils s', ← r.2.2.2.1, nils s]; simp [Tape.obs, replicate_succ']
      obtain ⟨v, V, hv⟩ : ∃ v V, p'.w.view.map (·.wire p'.lt) = v :: V := by
        obtain ⟨lt, o, ms, u, z⟩ := p'
        obtain rfl | ⟨ms, m, rfl⟩ := eq_nil_or_concat ms
        · simp at ni
        have z' := z; rw [concat_eq_append, ← reverse_reverse ms, ← reverse_cons, TwoOrders.run_snoc] at z'
        obtain ⟨_, _, z'⟩ := bind_some z'; obtain ⟨_, _, _, ⟨p2, _⟩, _⟩ := TwoOrders.step_said z'
        exact ⟨_, _, congrArg _ p2⟩
      obtain ⟨p0, b1, b2, _⟩ := on_pre (w := X.w) (t := ⟨t.rq, t.inp, V, t.asks⟩) ⟨s'.1, ni, hv⟩
      have le := (b1.trans e').trans r.1.symm
      have : V = t.out := by
        rw [← r.2.2.2.2, ← (det ok.wire p0 p le (b2.1.trans r.2.2.1.symm) (b2.2.1.trans r.2.2.2.1.symm)).2.1, ← le]; exact b2.2.2.symm
      exact ⟨_, p', ⟨e', .mv v r.2.1 e nofun fun x m => (rd _ x m).elim, s'.1, ni, this ▸ hv⟩, s', k⟩
theorem quiet_on [Inhabited W] (ok : X.Ok) (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat) (wh : WholeAt X.D X.mde X.P L X.accts X.roles) (q : X.Quiet L w') (n l) :
    ∃ t p, X.grun l n t p ∧ Matched X.mde X.P L (w' t.rq) t p := by
  obtain ⟨t, p, r, s, p0, q0, s0, s1, e⟩ := quiet_run ok rd fl q l n
  rw [← (fl.eq p0 p s0.2.1 (s.1.trans s0.1.symm) (gdE_iff.1 s.2.1).2).1] at e
  obtain ⟨z, z0, z1, z2, z3⟩ := wh p q0 (gdE_iff.1 s.2.1).2 (gdE_iff.1 s1.2.1).2 (gdE_iff.1 s.2.1).1 (gdE_iff.1 s1.2.1).1 e (by simpa using congrArg length ((nils s).trans (nils s1).symm)) s.2.2 s1.2.2
  have .cons pr _ := oeq_pr (oeq_symm z3)
  have nm := nw_named (r := z) s.2.1 fun m u x y => by
    obtain ⟨_, k, _⟩ := pr.left x (wl.2 ⟨_, mem_append_left _ (mem_map_of_mem u), y⟩); obtain ⟨_, a, k⟩ := wl.1 k
    rw [append_nil, nils s] at a; rw [eq_of_mem_replicate a] at k; cases k
  exact ⟨t, p, ⟨r, s.2.1⟩, z, z1.trans s1.1, (fl.eq q0 z s1.2.1 z1 z0).2 nm, z2 ▸ e, seen_drop z3⟩
#print axioms quiet_on
end Exp
end
namespace Exp
section
open Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} {X : Exp W A} {w' : A → Ev × Nat} {L : Leak} {n M N : Nat}
variable (X) in
/-- the adversary works on bytes, the design shows typed records, runs touch at most N terms (M no constants) -/
structure Byte (e : Code W G a) (n M N : Nat) : Prop where
  adv : ∃ B : BAdv W A, X.s = e.strat B ∧ ∀ o g ws, B o = .inl (g, ws) → e.Tg g ws.length
  hon : X.Hon e
  sm : {x | X.Sm x}.Finite
  size : X.Size e.c n M N
variable (X w' L) in
/-- Adv ≤ d / |Ω| + 2MN / |W| for every test on bytes seen and leak, in every large universe of terms -/
def Adv (e : Code W G a) (n M N : Nat) (d : Finset Term → Nat) : Prop := ∃ U0 : Finset Term, ∀ U, U0 ⊆ U →
  ∀ E : List A × Doc W → Doc Nat → Prop, (∀ o a b, LeakEq a b → E o a → E o b) →
    #{o : Om W G a U | ∃ t p, X.run (labR U e.c e.tg o) n t p ∧ E (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} * Fintype.card W ≤
    (#{o : Om W G a U | ∃ t p, (X.other w').grun (labR U e.c e.tg o) n t p ∧ E (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} + d U) * Fintype.card W +
      2 * (M * N * Fintype.card (Om W G a U))
variable {e : Code W G a}
theorem no_clash (ok : X.Ok) (pre : X.Pre) (b : X.Byte e n M N) (U) : #{o : Om W G a U | X.Clash a e.tg n (labI U e.c o)} = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ ⟨t, p, r, nc, s⟩ => by
    obtain ⟨B, h1, h2⟩ := b.adv; obtain ⟨_, _, r', k⟩ := valid_byte ok pre b.hon h1 h2 (coded_I U e.c o) r
    exact s ((run_uniq ok.wire r.1 r'.1).1 ▸ k nc))
variable (ok : X.Ok) (cnt : CountAt X.D X.mde X.P L X.accts X.roles) (b : X.Byte e n M N) (b' : (X.other w').Byte e n M N)
include ok cnt b b'
theorem bytes (pre : X.Pre) (pre' : (X.other w').Pre) : X.Adv w' L e n M N fun U => #{o : Om W G a U | X.Off L w' n (labI U e.c o)} := by
  obtain ⟨U0, f⟩ := fit_ex ok pre b.sm b.size; obtain ⟨U1, f'⟩ := fit_ex (ok.other w') pre' b'.sm b'.size
  refine ⟨U0 ∪ U1, fun U s E hE => ?_⟩
  have := sound (a := a) (tg := e.tg) ok cnt (f U (union_subset_left s)) (f' U (union_subset_right s)) E hE
  rwa [no_clash ok pre b, no_clash (ok.other w') pre' b'] at this
theorem bytes_quiet (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat) (wh : WholeAt X.D X.mde X.P L X.accts X.roles) (q : X.Quiet L fun _ => w') :
    X.Adv w' L e n M N fun _ => 0 := by
  have sy : ∀ r, X.Check L (fun _ => w') r ↔ (X.other w').Check L (fun _ => X.w) r := fun r =>
    ⟨fun ⟨p, q, x, y, z⟩ => ⟨q, p, y, x, Obs.Iso.symm z⟩, fun ⟨p, q, x, y, z⟩ => ⟨q, p, y, x, Obs.Iso.symm z⟩⟩
  have q' : (X.other w').Quiet L fun _ => X.w := ⟨(sy _).1 q.1, fun o h => by have := q.2 o ((sy _).2 h); simp only [sy] at this; exact this⟩
  have pre : ∀ {Y : Exp W A} {v}, Y.Ok → (∀ d x, ¬ Y.Rd d x) → Y.Flat → Y.Quiet L v → Y.Pre := fun ok rd fl q l k _ _ _ _ _ r =>
    let ⟨_, _, u, s, _⟩ := quiet_run ok rd fl q l k; ((run_uniq ok.wire r u).2.2 _ _).trans s.2.1
  have := bytes ok cnt b b' (pre ok rd fl q) (pre (ok.other w') rd ⟨fl.ex, fl.eq⟩ q')
  rwa [show (fun U => #{o : Om W G a U | X.Off L w' n (labI U e.c o)}) = fun _ => 0 from
    funext fun U => card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ h => h (quiet_on ok rd fl wh q n _))] at this
#print axioms bytes
#print axioms bytes_quiet
end
end Exp
section
open List
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat}
namespace Exp
open Finset
variable [Fintype W] [Fintype G] (X : Exp W A) (e : Code W G a) (B : BAdv W A) (n : Nat)
/-- The experiment on bytes: function z.1, secrets z.2, the design's own code at W -/
def winB (L : Leak) (U : Finset Term) (T : List A × Doc W → Doc Nat → Prop) (z : Om W G a U) : Prop := let o := opsR e X.lw z.1
  ∃ t, ∃ u : World (X.D W o), FolB B o n t ∧ OnB (envB X.accts X.roles o (labI U e.c z)) X.w t u ∧ T t.obs (L X.roles u.ev.reverse)
end Exp
end
namespace Exp
section
open Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} (X : Exp W A) (e : Code W G a) (Ex : (Term → W) → Nat → Term → Prop) (J n M N : Nat)
abbrev Up (l : Term → W) (t : Tape A) (j : Nat) : Term → Prop := Sub fun x => x ∈ t.vis ∨ Ex l j x
/-- Ex l j: the words that the code has compared after j of its J comparisons in the run under l. M, N count one run. -/
structure Trace (U : Finset Term) : Prop where
  zero : ∀ l x, ¬ Ex l 0 x
  mono : ∀ l i j x, i ≤ j → Ex l i x → Ex l j x
  next : ∀ l l' t p j, Coded e.c l → Coded e.c l' → X.grun l n t p → (∀ x, Up Ex l t j x → l' x = l x) → Ex l' (j + 1) = Ex l (j + 1)
  typed : ∀ l t p, Coded e.c l → X.grun l n t p → (∀ y, Sub (Ex l J) y → e.Wt y) ∧ ∀ y, e.Wp (Ex l J) y → cst y = true → X.Sm y ∨ e.Wp (· ∈ t.vis) y
  size : ∀ l t p, Coded e.c l → X.grun l n t p → (∀ x, Up Ex l t J x ∨ X.Sm x → x ∈ U) ∧ #{x ∈ U | Up Ex l t J x ∨ X.Sm x} ≤ N ∧ #{x ∈ U | Up Ex l t J x ∧ cst x = false} ≤ M
  hom : ∀ (o : Ops W) l t p, X.grun l n t p → o.lt = X.lw ∧ ChainCircuits.Ends o → (∀ g xs, l (.h g (.ofList xs)) = o.H g (xs.map l)) → (∀ k, l (.num k) = o.num k) →
    (∀ x y, Ex l J x → Ex l J y → l x = l y → x = y) → ∃ u : World (X.D W o), OnB (envB X.accts X.roles o l) X.w (t.bytes l) u ∧ u.ev = p.w.ev
variable {X e Ex J n M N}
theorem hidden2 {M' N' U} (ok : X.Ok) (pre : X.Pre) (b : X.Byte e n M N) (f : X.Fit e.c U n M N) (h : X.Trace e Ex J n M' N' U) :
    #{o : Om W G a U | ¬ ∃ t p, X.grun (labR U e.c e.tg o) n t p ∧ ∀ x y, Ex (labR U e.c e.tg o) J x → Ex (labR U e.c e.tg o) J y → labR U e.c e.tg o x = labR U e.c e.tg o y → x = y} * Fintype.card W ≤
    #{o : Om W G a U | ¬ ∃ t p, X.grun (labI U e.c o) n t p} * Fintype.card W + (M * N + M' * N') * Fintype.card (Om W G a U) := by
  have um : ∀ {l} {t : Tape A} {i j x}, i ≤ j → Up Ex l t i x → Up Ex l t j x := fun c u => u.mono fun _ => .imp_right (h.mono _ _ _ _ c)
  have same : ∀ {l l' t p j}, Coded e.c l → Coded e.c l' → X.grun l n t p → (∀ x, Up Ex l t j x → l' x = l x) → ∀ i ≤ j + 1, Ex l' i = Ex l i := fun k k' r z i c => by
    cases i with
    | zero => exact funext fun x => propext (iff_of_false (h.zero _ x) (h.zero _ x))
    | succ i => exact h.next _ _ _ _ i k k' r fun x u => z x (um (Nat.le_of_succ_le_succ c) u)
  let Q (x y : Term) (l : Term → W) := ∃ t p, X.grun l n t p ∧ ∃ j < J, Up Ex l t (j + 1) x ∧ (Up Ex l t (j + 1) y ∨ X.Sm y) ∧ ¬ Up Ex l t j x ∧ cst x = false ∧ x ≠ y
  have c2 := pairs (G := G) (a := a) (U := U) (c := e.c) Q (M' * N')
    (fun x y l l' k k' ⟨t, p, r, j, c, z⟩ q => by
      have g : ∀ w, Up Ex l t j w → l' w = l w := fun w m => q w fun s => z.2.2.1 (s ▸ m)
      obtain ⟨p', u, _⟩ := stop ok r fun w m => g w (.base (.inl m))
      refine ⟨t, p', u, j, c, ?_⟩; unfold Up; rw [same k k' r g _ le_rfl, same k k' r g _ (Nat.le_succ _)]; exact z)
    (fun x y l k ⟨t, p, r, j, c, z⟩ => ⟨(h.size l t p k r).1 _ (.inl (um c z.1)), (h.size l t p k r).1 _ (z.2.1.imp_left (um c)), z.2.2.2⟩) fun l k => by
      by_cases ex : ∃ t p, X.grun l n t p
      · obtain ⟨t, p, r⟩ := ex; have g := (h.size l t p k r).2
        refine le_trans (card_le_card (t := {x ∈ U | Up Ex l t J x ∧ cst x = false} ×ˢ {x ∈ U | Up Ex l t J x ∨ X.Sm x}) ?_) (by rw [card_product]; exact Nat.mul_le_mul g.2 g.1)
        rintro ⟨x, y⟩ m; simp only [mem_filter, mem_product] at m ⊢
        obtain ⟨m, t', _, r', j, c, z⟩ := m; cases (run_uniq ok.wire r.1 r'.1).1; exact ⟨⟨m.1, um c z.1, z.2.2.2.1⟩, m.2, z.2.1.imp_left (um c)⟩
      · rw [filter_eq_empty_iff.2 fun _ _ ⟨t, p, r, _⟩ => ex ⟨t, p, r⟩]; exact Nat.zero_le _
  have S : ∀ {l t p}, X.run l n t p → (fun x => ∃ t p, X.run l n t p ∧ Up Ex l t J x) = Up Ex l t J := fun r =>
    funext fun x => propext ⟨fun ⟨_, _, r', h⟩ => (run_uniq ok.wire r r').1 ▸ h, fun h => ⟨_, _, r, h⟩⟩
  obtain ⟨B, hs, hB⟩ := b.adv
  have key : ∀ l t p, Coded e.c l → X.grun l n t p → ¬ X.Coll n l → (¬ ∃ x y, Q x y l ∧ l x = l y) → let T := fun x => x ∈ t.vis ∨ Ex l J x
      (∀ x, Sub T x → e.Wt x) ∧ (∀ x y, Sub T x → Sub T y → cst x = true → cst y = true → l x = l y → x = y) ∧ ∀ x y, e.Wp T x → e.Wp T y → l x = l y → x = y := fun l t p k r nc n2 => by
    intro T
    obtain ⟨i1, i2⟩ := typed ok pre b.hon hs hB k r; obtain ⟨j1, j2⟩ := h.typed l t p k r
    have wt : ∀ x, Sub T x → e.Wt x := fun x u => (Code.sub_or u).elim (i1 x) (j1 x)
    have cc : ∀ x y, Sub T x → Sub T y → cst x = true → cst y = true → l x = l y → x = y := fun x y u v a b q => by
      rw [← (wt x u).1 a, ← (wt y v).1 b, ← k x a, ← k y b, q]
    have ws : ∀ {T x}, e.Wp T x → Sub T x := fun h => h.elim .base fun ⟨_, _, _, h, m, _⟩ => h.arg (List.mem_of_getElem? m)
    have sp : ∀ {y}, e.Wp T y → e.Wp (· ∈ t.vis) y ∨ e.Wp (Ex l J) y := fun v => v.elim (·.imp .inl .inl) fun ⟨g, x, j, u, z⟩ =>
      (Code.sub_or u).imp (.inr ⟨g, x, j, ·, z⟩) (.inr ⟨g, x, j, ·, z⟩)
    have u0 : ∀ {x}, Up Ex l t 0 x → X.tch t x := fun u => u.mono fun x m => .inl (m.resolve_right (h.zero _ x))
    have dn : ∀ j ≤ J, ∀ x y, Up Ex l t j x → cst x = false → l x = l y → x ≠ y → (cst y = false ∧ Up Ex l t j y ∨ Up Ex l t 0 y ∨ X.Sm y) → X.tch t x ∧ X.tch t y := by
      intro j; induction j with
      | zero => exact fun _ x y u _ _ _ v => ⟨u0 u, v.elim (u0 ·.2) (·.elim u0 (.base <| .inr ·))⟩
      | succ j ih =>
        intro c x y u a q ne v
        have ux : Up Ex l t j x := byContradiction fun m => n2 ⟨x, y, ⟨t, p, r, j, c, u, v.elim (.inl ·.2) (·.imp_left (um (Nat.zero_le _))), m, a, ne⟩, q⟩
        exact ih (Nat.le_of_succ_le c) x y ux a q ne (v.imp_left fun z => ⟨z.1, byContradiction fun m => n2 ⟨y, x, ⟨t, p, r, j, c, z.2, .inl u, m, z.1, ne.symm⟩, q.symm⟩⟩)
    have one : ∀ x y, e.Wp T x → e.Wp T y → cst x = false → l x = l y → x = y := fun x y u v a q => byContradiction fun ne => by
      cases b : cst y
      · have := dn J le_rfl x y (ws u) a q ne (.inl ⟨b, ws v⟩)
        exact ne (apart ok pre r nc this.1 this.2 a q fun z => by rw [b] at z; cases z)
      · rcases (sp v).elim .inr (j2 y · b) with s | s
        · have := dn J le_rfl x y (ws u) a q ne (.inr (.inr s)); exact ne (apart ok pre r nc this.1 this.2 a q fun _ => .inl s)
        · have := dn J le_rfl x y (ws u) a q ne (.inr (.inl ((ws s).mono fun _ => .inl))); exact ne (apart ok pre r nc this.1 this.2 a q (i2 y s))
    refine ⟨wt, cc, fun x y u v q => ?_⟩
    cases a : cst x; exact one x y u v a q
    cases b : cst y; exact (one y x v u b q.symm).symm
    exact cc x y (ws u) (ws v) a b q
  have g := ideal_real (a := a) (U := U) (c := e.c) (tg := e.tg) (fun l x => ∃ t p, X.run l n t p ∧ Up Ex l t J x)
    (fun l => (∃ t p, X.grun l n t p) ∧ ¬ X.Coll n l ∧ ¬ ∃ x y, Q x y l ∧ l x = l y) (fun l => ∃ t p, X.grun l n t p ∧ ∀ x y, Ex l J x → Ex l J y → l x = l y → x = y)
    (fun l k ⟨⟨t, p, r⟩, nc, n2⟩ => by
      obtain ⟨i1, cc, wp⟩ := key l t p k r nc n2
      rw [S r.1]; refine ⟨fun x u => (h.size l t p k r).1 x (.inl u), fun _ _ h _ => h.arg, fun g x g' x' u v q => ?_⟩
      obtain ⟨a1, a2, a3⟩ := (i1 _ u).2 _ _ rfl; obtain ⟨b1, b2, b3⟩ := (i1 _ v).2 _ _ rfl
      injection q with q1 q2; simp only [List.length_map] at q1; obtain ⟨rfl, ln⟩ := e.ti _ _ _ _ a2 b2 q1
      rw [a1, b1]; congr 2; refine List.ext_getElem ln fun j h h' => ?_
      have m := List.getElem?_eq_getElem h; have m' := List.getElem?_eq_getElem h'
      have q : l x.args[j] = l x'.args[j] := by simpa [List.getD_eq_getElem?_getD, m, m'] using congrFun q2 ⟨j, Nat.lt_of_lt_of_le h (e.le _ _ a2)⟩
      cases ty : e.ty g x.args.length j
      · exact wp _ _ (.inr ⟨_, _, j, u, m, ty⟩) (.inr ⟨_, _, j, v, m', ln ▸ ty⟩) q
      · exact cc _ _ (u.arg (List.getElem_mem h)) (v.arg (List.getElem_mem h')) (a3 _ _ m ty) (b3 _ _ m' (ln ▸ ty)) q)
    fun l l' k k' ⟨⟨t, p, r⟩, nc, n2⟩ z => by
      have z : ∀ x, Up Ex l t J x → l' x = l x := fun x m => z x ⟨t, p, r.1, m⟩
      obtain ⟨q, u, _⟩ := stop ok r fun x m => z x (.base (.inl m))
      have s := same k k' r z J (Nat.le_succ _)
      refine ⟨by rw [S u.1, S r.1]; unfold Up; rw [s], t, q, u, fun x y a b c => ?_⟩
      rw [s] at a b; exact (key l t p k r nc n2).2.2 x y (.inl (.inr a)) (.inl (.inr b)) (by rw [← z x (.base (.inr a)), ← z y (.base (.inr b)), c])
  replace g := Nat.sub_le_sub_left g (Fintype.card (Om W G a U)); rw [← card_compl, ← card_compl] at g
  rw [Nat.add_mul]; refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add (coll_le ok f) c2) _)
  rw [← Nat.add_mul, ← Nat.add_mul]
  refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (le_trans g (le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))))) <;>
    intro o m <;> simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl] at m ⊢
  · exact m
  · exact byContradiction fun z => m ⟨byContradiction fun y => z (.inl y), fun y => z (.inr (.inl y)), fun y => z (.inr (.inr y))⟩
variable {B : BAdv W A} {L U Ex' w' M' N'}
theorem lift2 (he : ∀ F, ChainCircuits.Ends (opsR e X.lw F)) (hs : X.s = e.strat B) (hm : X.Trace e Ex J n M' N' U) {z : Om W G a U} {t p} (r : X.grun (labR U e.c e.tg z) n t p)
    (k : ∀ x y, Ex (labR U e.c e.tg z) J x → Ex (labR U e.c e.tg z) J y → labR U e.c e.tg z x = labR U e.c e.tg z y → x = y) : let o := opsR e X.lw z.1
    ∃ u : World (X.D W o), FolB B o n (t.bytes (labR U e.c e.tg z)) ∧ OnB (envB X.accts X.roles o (labI U e.c z)) X.w (t.bytes (labR U e.c e.tg z)) u ∧ u.ev.reverse = p.x :=
  let ⟨u, x, y⟩ := hm.hom (opsR e X.lw z.1) _ t p r ⟨rfl, he _⟩ (fun g xs => by rw [labR_h, args_list]; rfl) (fun k => coded_R U e.c e.tg z _ rfl) k
  ⟨u, fol_bytes (hs ▸ r.1.2.1), x, congrArg _ y⟩
/-- End. From the bound on the term machine under byte order to the machine on bytes. -/
theorem machineBytes {d} (he : ∀ F, ChainCircuits.Ends (opsR e X.lw F)) (ok : X.Ok) (wi : ∀ o, Wire (X.D W o)) (hs : X.s = e.strat B) (b : X.Byte e n M N) (b' : (X.other w').Byte e n M N) (pre : X.Pre) (pre' : (X.other w').Pre)
    (h : X.Adv w' L e n M N d) : ∃ U0 : Finset Term, ∀ U, U0 ⊆ U → X.Trace e Ex J n M' N' U → (X.other w').Trace e Ex' J n M' N' U →
    ∀ T : List A × Doc W → Doc Nat → Prop, (∀ o a b, LeakEq a b → T o a → T o b) → #{z | X.winB e B n L U T z} * Fintype.card W ≤
      (#{z | (X.other w').winB e B n L U T z} + d U + #{z : Om W G a U | ¬ ∃ t p, X.grun (labI U e.c z) n t p} + #{z : Om W G a U | ¬ ∃ t p, (X.other w').grun (labI U e.c z) n t p}) *
        Fintype.card W + (4 * (M * N) + 2 * (M' * N')) * Fintype.card (Om W G a U) := by
  obtain ⟨U0, f⟩ := fit_ex ok pre b.sm b.size; obtain ⟨U1, f'⟩ := fit_ex (ok.other w') pre' b'.sm b'.size; obtain ⟨U2, h⟩ := h
  refine ⟨U0 ∪ U1 ∪ U2, fun U s i i' T hT => ?_⟩
  have h0 := h U (union_subset_right s) T hT
  have h1 := hidden2 ok pre b (f U (union_subset_left (union_subset_left s))) i
  have h2 := hidden2 (ok.other w') pre' b' (f' U (union_subset_right (union_subset_left s))) i'
  have k1 : #{z | X.winB e B n L U T z} ≤ #{o : Om W G a U | ∃ t p, X.run (labR U e.c e.tg o) n t p ∧ T (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} +
      #{o : Om W G a U | ¬ ∃ t p, X.grun (labR U e.c e.tg o) n t p ∧ ∀ x y, Ex (labR U e.c e.tg o) J x → Ex (labR U e.c e.tg o) J y → labR U e.c e.tg o x = labR U e.c e.tg o y → x = y} :=
    un fun z ⟨t, u, x, y, v⟩ => or_iff_not_imp_right.2 fun q => by
      obtain ⟨t', p, r, k⟩ := not_not.1 q; obtain ⟨u', x', y', v'⟩ := lift2 he hs i r k
      obtain ⟨rfl, rfl⟩ := runB_uniq (wi _) x y x' y'
      exact ⟨t', p, r.1, by rwa [bytes_obs, v'] at v⟩
  have k2 : #{o : Om W G a U | ∃ t p, (X.other w').grun (labR U e.c e.tg o) n t p ∧ T (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} ≤ #{z | (X.other w').winB e B n L U T z} +
      #{o : Om W G a U | ¬ ∃ t p, (X.other w').grun (labR U e.c e.tg o) n t p ∧ ∀ x y, Ex' (labR U e.c e.tg o) J x → Ex' (labR U e.c e.tg o) J y → labR U e.c e.tg o x = labR U e.c e.tg o y → x = y} :=
    un fun z ⟨t, p, r0, v⟩ => or_iff_not_imp_right.2 fun q => by
      obtain ⟨t', p', r, k⟩ := not_not.1 q; obtain ⟨u', x', y', v'⟩ := lift2 (X := X.other w') he hs i' r k
      obtain ⟨rfl, x, _⟩ := run_uniq ok.wire r0.1 r.1
      exact ⟨_, u', x', y', by rwa [bytes_obs, v', ← x]⟩
  replace k1 := Nat.mul_le_mul_right (Fintype.card W) k1; replace k2 := Nat.mul_le_mul_right (Fintype.card W) k2
  simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
#print axioms machineBytes
end
end Exp
section
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat}
/-- Pr left ≤ Pr right + k / |W| on the byte machine, for every test on bytes seen and leak -/
def Exp.AdvB (X : Exp W A) (w' : A → Ev × Nat) (L : Leak) (e : Code W G a) (b : BAdv W A) (n : Nat) (U : Finset Term) (k : Nat) : Prop :=
  ∀ T : List A × Doc W → Doc Nat → Prop, (∀ o a b, LeakEq a b → T o a → T o b) → (Finset.univ.filter fun z => X.winB e b n L U T z).card * Fintype.card W ≤
    (Finset.univ.filter fun z => (X.other w').winB e b n L U T z).card * Fintype.card W + k * Fintype.card (Om W G a U)
theorem Exp.code0 {X : Exp W A} {w' L} {e : Code W G a} {B n M N M' N' Ex Ex' J} (he : ∀ F, ChainCircuits.Ends (opsR e X.lw F)) (ok : X.Ok) (wi : ∀ o, Wire (X.D W o)) (hs : X.s = e.strat B) (b : X.Byte e n M N) (b' : (X.other w').Byte e n M N)
    (r0 : ∀ l k, ∃ t p, X.grun l k t p) (r1 : ∀ l k, ∃ t p, (X.other w').grun l k t p) (h : X.Adv w' L e n M N fun _ => 0) :
    ∃ U0 : Finset Term, ∀ U, U0 ⊆ U → X.Trace e Ex J n M' N' U → (X.other w').Trace e Ex' J n M' N' U → X.AdvB w' L e B n U (4 * (M * N) + 2 * (M' * N')) := by
  obtain ⟨U0, k⟩ := Exp.machineBytes (Ex := Ex) (Ex' := Ex') (J := J) (M' := M') (N' := N') he ok wi hs b b' (fun l k _ _ _ _ _ r => let ⟨_, _, u⟩ := r0 l k; ((run_uniq ok.wire r u.1).2.2 _ _).trans u.2)
    (fun l k _ _ _ _ _ r => let ⟨_, _, u⟩ := r1 l k; ((run_uniq ok.wire r u.1).2.2 _ _).trans u.2) h
  refine ⟨U0, fun U s i i' T hT => ?_⟩
  simpa only [r0, r1, not_true, Finset.filter_false, Finset.card_empty, Nat.add_zero] using k U s i i' T hT
end
/-- off ties, ord is the order of bytes when 0 and all-ones are its ends -/
theorem ord_bytes {W} [DecidableEq W] {lw : W → W → Bool} {l : Term → W} {a b} (t : StrictTotal lw) (e : ∀ x, (x ≠ l (.num 0) → lw (l (.num 0)) x = true) ∧ (x ≠ l topT → lw x (l topT) = true))
    (i : l a = l b → a = b) : lw (l a) (l b) = ord lw l a b := by
  have as : ∀ {x y}, lw x y = true → lw y x = false := fun h => Bool.eq_false_iff.2 fun k => by have := t.2.1 _ _ _ h k; rw [t.1] at this; cases this
  by_cases c : l a = l b
  · rw [i c, t.1, (ord_total t l).1]
  have up : ∀ {a b}, l a ≠ l b → key a < key b → lw (l a) (l b) = true := fun {a b} c h => by
    by_cases x : a = .num 0; · subst x; exact (e _).1 c.symm
    by_cases y : b = topT; · subst y; exact (e _).2 c
    simp only [key, x, y, ite_false] at h; split at h <;> split at h <;> omega
  unfold ord; rw [beq_false_of_ne c, Bool.false_and, Bool.or_false]
  rcases Nat.lt_trichotomy (key a) (key b) with x | x | x
  · simp [x, up c x]
  · simp [x]
  · simp [as (up (Ne.symm c) x), Nat.le_of_lt x]
end LedgerRules.Law.EndedOrderLaw
