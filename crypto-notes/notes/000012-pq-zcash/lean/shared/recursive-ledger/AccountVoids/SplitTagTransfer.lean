import AccountVoids.SplitTagMachine
import AccountVoids.SplitTagCore
import AccountVoids.Bisimulation
import LedgerRules.LinkMatched
/-! The split tag: the clauses pass from X (tag nf(mk, 0, j)) to Y (tag fin(ka(mk), j)) on runs in which the coalition writes nothing. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.SharedClauses.SplitTag
open LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.VoidMachine LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SplitTagCore List
open Term (ofList)
local notation "f" => F (cy 6 1000)
local notation "g" => F (cy 1000 6)
theorem ab : AB 6 1000 := .inl ⟨rfl, rfl⟩
theorem fg (x) : f (g x) = x := inv ab.symm x
theorem gf (x) : g (f x) = x := inv ab x
/-- the free hash, with a rule ρ on argument lists (the identity, or the rule of voids) -/
def om (ρ : Nat → List Term → List Term) (l : Term → Term → Bool) : Ops Term := { symOps l with H := fun t xs => .h t (ofList (ρ t xs)) }
variable {ρ : Nat → List Term → List Term} {X0 : Design}
theorem pat_H (i : ∀ t ∈ [0, 6, 7, 67, 68], ∀ xs, ρ t xs = xs) (l) (s : Nat → Nat) (hs : ∀ t < 1000, s t = t) (t xs) :
    (pat (om ρ l) true fun t xs => cy 6 1000 (s t) (ofList (ρ t xs))).H t xs = cy 6 1000 (s t) (ofList (ρ t xs)) := by
  show cond _ _ _ = _
  cases e : free t; rotate_left; rfl
  simp only [free, Bool.or_eq_false_iff, beq_eq_false_iff_ne, DomainTagNumber.ka, DomainTagNumber.fin, ← Bool.not_eq_true, Nat.ble_eq, beq_iff_eq, not_or, Bool.or_eq_true] at e
  rw [hs t (by omega)]
  by_cases a : t = 6; subst a; simp only [om, i 67 (by decide)]; rfl
  by_cases b : t = 7
  · subst b; simp only [om, i 68 (by decide), i 7 (by decide)]; rcases xs with _ | ⟨m, _ | ⟨z, _ | ⟨j, _ | _⟩⟩⟩ <;> rfl
  · rw [beq_false_of_ne a, beq_false_of_ne b, cy.eq_def, if_neg a, if_neg (by omega)]; show Term.h t (ofList (ρ t xs)) = _; split <;> first | omega | rfl
theorem pat_up (l t xs) : (pat (om ρ l) false fun t xs => up t (ofList (ρ t xs))).H t xs = up t (ofList (ρ t xs)) := by
  show cond _ _ _ = _
  cases e : free t; rotate_left; rfl
  simp only [free, Bool.or_eq_false_iff, ← Bool.not_eq_true, Nat.ble_eq, not_or, Bool.or_eq_true] at e
  rw [up, if_neg e.2]; rfl
structure Fit (X0 : Design) (ρ : Nat → List Term → List Term) (X Y : Design) : Prop where
  prog : TermBytes.Prog X0
  cs : Consts X0
  id : ∀ t ∈ [0, 6, 7, 67, 68], ∀ xs, ρ t xs = xs
  comm : ∀ H ∈ [cy 6 1000, cy 1000 6, up], ∀ t xs, ρ t (xs.map (F H)) = (ρ t xs).map (F H)
  ex : ∀ l, X0 Term (om ρ l) = X Term (symOps l)
  e0 : ∀ l φ, X0 Term (pat (om ρ l) false φ) = X Term (symOps l)
  e1 : ∀ l φ, X0 Term (pat (om ρ l) true φ) = Y Term (symOps l)
  jo : ∀ o, (Y Term o).joint = false
variable {X Y D : Design} {a : List Acct} {C : List Role} {mde : Mode} {B : List Ev → Bool} {L : Leak}
def Nil (p : Play D a C) : Prop := ∀ m ∈ p.ms, m.input = .nil
structure Pr (p : Play Y a C) (u : Play X a C) : Prop where
  lt : ∀ x y, u.lt x y = p.lt (f x) (f y)
  x : u.x = p.x
  act : u.act = p.act
  nil : Nil p ∧ Nil u
  view : u.w.view.map (·.wire u.lt) = (p.w.view.map (·.wire p.lt)).map (dmap g)
  good : ∀ mde B, u.good mde B = p.good mde B
  cl : ∀ x ∈ p.w.K, hd 6 x = false
  nxt : ∀ m : Move _, ∃ n : Move _, n.input = dmap g m.input ∧ n.formed (symEnv a C u.lt) u.w = m.formed (symEnv a C p.lt) p.w ∧
    (step (symEnv a C u.lt) u.w n).isSome = (step (symEnv a C p.lt) p.w m).isSome
theorem Nil.named {p : Play D a C} (n : Nil p) : p.named = a.all fun x => a.all fun b => a.contains (x.1, b.2) := by
  rw [named_eq, show p.ms.all _ = true from all_eq_true.2 fun m u => by rw [n m u]; exact Bool.or_true _, Bool.and_true]
theorem cvs {c c' c2 : Core Term} {ms : List (Move c)} (n : ∀ m ∈ ms, m.input = .nil) : (∀ m ∈ ms.map (cv (c' := c')), m.input = .nil) ∧ ms.map cv = ms ∧
    (ms.map (cv (c' := c'))).map (cv (c' := c2)) = ms.map cv ∧ (ms.map (cv (c' := c'))).map Move.disk = ms.map Move.disk :=
  ⟨forall_mem_map.2 fun m u => (cv_nil (c2 := c) (n m u)).1, (map_congr_left fun m u => (cv_nil (c' := c) (c2 := c) (n m u)).2.1).trans (map_id' _),
   map_map.trans (map_congr_left fun m u => (cv_nil (n m u)).2.2), map_map.trans (map_congr_left fun m u => by have := n m u; cases m <;> first | rfl | cases this)⟩
variable (ft : Fit X0 ρ X Y)
include ft
theorem link {l l'} (t : StrictTotal l) (t' : StrictTotal l') (hl : ∀ x y, l' x y = l (f x) (f y)) {mp : List (Move (Y Term (symOps l)))} (n : ∀ m ∈ mp, m.input = .nil) :
    (run (symEnv a C l) (World.start _) mp).isSome = (run (symEnv a C l') (World.start (X Term (symOps l'))) (mp.map cv)).isSome ∧
    ∀ w r v s, Pr (⟨l, t, mp, w, r⟩ : Play Y a C) (⟨l', t', mp.map cv, v, s⟩ : Play X a C) := by
  let l1 x y := l' (F up x) (F up y)
  have kF : ∀ K x, Term.known (map (fun x => f (F up x)) K) (f (F up x)) = Term.known K x := fun K x => by
    rw [← known_up K x, ← known_ab ab (K := map (F up) K) (forall_mem_map.2 fun y _ => hd_up y), map_map]; rfl
  have h0 : ∀ x, Term.h 0 (ofList (ρ 0 [x])) = .h 0 (ofList [x]) := fun x => by rw [ft.id 0 (by decide)]
  have c := ft.comm; simp only [forall_mem_cons] at c
  obtain ⟨_, w1, I1⟩ := img ft.prog ft.cs a C _ _ (ft.ex l1) (ft.e1 l fun t xs => cy 6 1000 (if 1000 ≤ t then t + 1 else t) (ofList (ρ t xs))) (fun x => f (F up x)) (fun x => F dn (g x))
    (fun t xs => by rw [pat_H ft.id _ _ fun t _ => if_neg (by omega)]; show cy _ _ _ (f (F up _)) = _; rw [F_list, F_list, ← c.2.2.1, ← c.1, map_map]; rfl) (fun _ => rfl) (fun x => by rw [gf, dn_up])
    (fun _ _ => (hl ..).symm) h0 h0 (fun _ => rfl) fun _ _ => rfl
  obtain ⟨_, w2, I2⟩ := img ft.prog ft.cs a C _ _ (ft.ex l1) (ft.e0 l' fun t xs => up t (ofList (ρ t xs))) (F up) (F dn)
    (fun t xs => by rw [pat_up, c.2.2.1, ← F_list]; rfl) (fun _ => rfl) dn_up (fun _ _ => rfl) h0 h0 (fun _ => rfl) fun _ _ => rfl
  obtain ⟨m3, w3, I3⟩ := img ft.prog ft.cs a C _ _ (ft.e1 l fun t xs => cy 6 1000 (id t) (ofList (ρ t xs))) (ft.ex l') g f
    (fun t xs => by rw [pat_H ft.id _ id fun _ _ => rfl, cy_inv ab, F_list, ← c.2.1]; rfl) (fun _ => rfl) fg (fun _ _ => (hl ..).trans (by rw [fg, fg]; rfl)) h0 h0 (fun _ => rfl) fun _ _ => rfl
  let κ K y := Term.known (map f K) (f y)
  replace I1 := I1 _ kF; have I2' := I2 κ fun K x => by rw [← kF]; simp only [κ, map_map]; rfl
  replace I2 := I2 _ known_up; replace I3 := I3 κ fun K x => by simp only [κ, mapi fg, fg]
  have n1 := (cvs (c' := X Term (symOps l1)) (c2 := X Term (symOps l1)) n).1
  have r1 := I1.run n1; have r2 := I2.run n1; have r2' := I2'.run n1; have r3 := I3.run n
  rw [(cvs n).2.2.1] at r1 r2 r2'; rw [(cvs (c' := Y Term (symOps l)) (c2 := Y Term (symOps l)) n).2.1] at r1
  refine ⟨((congrArg _ r1).trans Option.isSome_map).trans ((congrArg _ r2).trans Option.isSome_map).symm, fun w r v s => ?_⟩
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 (r1.symm.trans r)
  have v2 : v = w2 z := Option.some.inj (s.symm.trans (r2.trans (congrArg _ e)))
  have v3 : v = w3 (w1 z) := Option.some.inj (s.symm.trans (r2.trans (r2'.symm.trans (r3.trans (congrArg _ r)))))
  have ag := step_agree (E := symEnv a C l') (κ := κ) (w := v) (funext fun y => known_ab ab (by rw [v2, I2.K]; exact forall_mem_map.2 fun y _ => hd_up y) y)
  have nl : Nil (⟨l, t, mp, w1 z, r⟩ : Play Y a C) ∧ Nil (⟨l', t', mp.map cv, v, s⟩ : Play X a C) := ⟨n, (cvs (c2 := Y Term (symOps l)) n).1⟩
  clear v2; subst v3
  have x := congrArg reverse (I3.ev (w1 z))
  refine ⟨hl, x, Prod.ext (congrArg (map Ev.req) x) (cvs (c2 := Y Term (symOps l)) n).2.2.2, nl, I3.view _, fun mde B => ?_, ?_,
    fun m => ⟨m3 m, I3.inp m, (ag _).2.symm.trans (I3.formed ..), (ag _).1.symm.trans ((congrArg _ (I3.step ..)).trans Option.isSome_map)⟩⟩
  · rw [Play.good, Play.good, nl.1.named, nl.2.named]; simp only [Play.x, taped, I3.fair, I3.ev]
  · show ∀ x ∈ (w1 z).K, _; rw [I1.K]; exact forall_mem_map.2 fun y _ => (hd_F ab _).trans (hd_up y)
theorem down (p : Play Y a C) (n : Nil p) : ∃ u : Play X a C, Pr p u := by
  have t : StrictTotal fun x y => p.lt (f x) (f y) := ⟨fun _ => p.ord.1 _, fun _ _ _ => p.ord.2.1 _ _ _, fun x y => (p.ord.2.2 _ _).imp_left fun e => by rw [← gf x, e, gf]⟩
  have := link (a := a) (C := C) ft p.ord t (fun _ _ => rfl) n
  obtain ⟨v, s⟩ := Option.isSome_iff_exists.1 (this.1.symm.trans (congrArg _ p.ok)); exact ⟨_, this.2 _ p.ok v s⟩
theorem upp (u : Play X a C) (n : Nil u) : ∃ p : Play Y a C, Pr p u := by
  obtain ⟨l, o, ms, v, s⟩ := u
  have t : StrictTotal fun x y => l (g x) (g y) := ⟨fun _ => o.1 _, fun _ _ _ => o.2.1 _ _ _, fun x y => (o.2.2 _ _).imp_left fun e => by rw [← fg x, e, fg]⟩
  have k := cvs (c' := Y Term (symOps fun x y => l (g x) (g y))) (c2 := X Term (symOps l)) (ms := ms) n
  have := link (a := a) (C := C) ft t o (fun _ _ => by rw [gf, gf]) k.1
  rw [k.2.2.1.trans k.2.1] at this
  obtain ⟨w, r⟩ := Option.isSome_iff_exists.1 (this.1.trans (congrArg _ s)); exact ⟨_, this.2 w r v s⟩
omit ft
variable {p q : Play Y a C} {u v : Play X a C}
theorem Nil.inp {p : Play D a C} (n : Nil p) : p.ms.map Move.input = replicate p.act.2.length .nil := by
  simp only [Play.act, length_map]; exact eq_replicate_iff.2 ⟨length_map _, forall_mem_map.2 n⟩
theorem Pr.seen (h : Pr p u) (k m) : u.seen k (m.map (dmap g)) = dmap g (p.seen k m) := by
  simp only [Play.seen, dmap, dmap_list, map_drop, map_append, h.nil.1.inp, h.nil.2.inp, h.act, h.view, map_replicate]
theorem wl {x : Term} : ∀ {l : List (Doc Term)}, x ∈ (Doc.list l).words ↔ ∃ d ∈ l, x ∈ d.words
  | [] => by simp [Doc.list, Doc.words] | _ :: _ => by simp [Doc.list, Doc.words, wl]
theorem Pr.cv (h : Pr p u) (k) : ∀ x ∈ (Doc.list ((p.w.view.drop k).map (·.wire p.lt))).words, hd 6 x = false := fun x m => by
  obtain ⟨_, m, y⟩ := wl.1 m; obtain ⟨d, m', rfl⟩ := mem_map.1 m
  exact h.cl x (TwoOrders.view_K p.ms.reverse (by rw [reverse_reverse]; exact p.ok) d (mem_of_mem_drop m') (mem_wire.1 y))
theorem Nil.w {p : Play D a C} (n : Nil p) {m x} (h : x ∈ (Doc.list (p.ms.map Move.input ++ m)).words) : ∃ d ∈ m, x ∈ d.words := by
  obtain ⟨d, z, y⟩ := wl.1 h; rcases mem_append.1 z with z | z
  · rw [(forall_mem_map (l := p.ms) (P := (· = (Doc.nil : Doc Term)))).2 n d z] at y; cases y
  · exact ⟨d, z, y⟩
theorem fwd (x : Pr p u) (y : Pr q v) {k m m'} (d : ∀ e ∈ m, ∀ z ∈ Doc.words e, Der (· ∈ (Doc.list ((p.w.view.drop k).map (·.wire p.lt))).words) z)
    (h : OEq p.lt q.lt (p.seen k m) (q.seen k m')) : OEq u.lt v.lt (u.seen k (m.map (dmap g))) (v.seen k (m'.map (dmap g))) := by
  rw [x.seen, y.seen]; exact oeq_fr ab h (x.cv k) (y.cv k) (fun z w => let ⟨e, s, t⟩ := x.nil.1.w w; d e s z t) x.lt y.lt
theorem bwd (x : Pr p u) (y : Pr q v) (h : OEq u.lt v.lt (u.seen 0) (v.seen 0)) : OEq p.lt q.lt (p.seen 0) (q.seen 0) := by
  have c : ∀ {p : Play Y a C} {u : Play X a C}, Pr p u → ∀ z ∈ (Doc.list ((u.w.view.drop 0).map (·.wire u.lt))).words, hd 1000 z = false := fun x z m => by
    rw [drop_zero, x.view, ← dmap_list, dmap_w] at m; obtain ⟨w, m', rfl⟩ := mem_map.1 m; exact (hd_F ab.symm _).trans (x.cv 0 w m')
  have := oeq_fr (m0 := p.lt) (m1 := q.lt) ab.symm h (c x) (c y) (fun z w => nomatch x.nil.2.w w) (fun _ _ => by rw [x.lt, fg, fg]) fun _ _ => by rw [y.lt, fg, fg]
  change OEq _ _ (dmap f (u.seen 0 (map (dmap g) []))) (dmap f (v.seen 0 (map (dmap g) []))) at this
  rwa [x.seen, y.seen, dmap2 fg, dmap2 fg] at this
theorem Nil.of {p r : Play D a C} (n : Nil p) {k} (h : OEq p.lt r.lt (p.seen k) (r.seen k)) : Nil r := fun m z => by
  have .cons i _ := oeq_pr h
  obtain ⟨y, s, e, e'⟩ := i.unlist; rw [append_nil] at e e'
  obtain ⟨d, w, e2⟩ := mem_map.1 (dlist_inj e' ▸ mem_map_of_mem (l := r.ms) z)
  have := s d w; rw [(forall_mem_map (l := p.ms) (P := (· = (Doc.nil : Doc Term)))).2 n d.1 (e ▸ mem_map_of_mem w), e2] at this; generalize m.input = j at this; cases this; rfl
theorem Pr.ok (x : Pr p u) : ends p.lt ↔ ends u.lt := by
  have k : ∀ {lt lt' : Term → Term → Bool} {H}, (∀ t y, ∃ u z, H t y = .h u z) → (∀ x y, lt' x y = lt (F H x) (F H y)) → ends lt → ends lt' := fun hh l e x =>
    ⟨fun h => (l ..).trans ((e _).1 fun q => h ((shape hh x).2.2 _ q)), fun h => (l ..).trans ((e _).2 fun q => h ((shape hh x).2.2 _ q))⟩
  exact ⟨k cyh x.lt, k (cyh (a := 1000) (b := 6)) fun _ _ => by rw [x.lt, fg, fg]⟩
theorem wf_g {x : Term} (h : x.wf = true) : (g x).wf = true :=
  Law.RefusalLaw.der_wf (S := fun x y => atomOk x = true ∧ x = y) (fun a _ s => by cases a <;> first | rfl | cases s.1)
    (cl_F (cy_cl (fun x _ ⟨s, e⟩ => by subst e; cases x <;> first | exact ⟨rfl, rfl⟩ | cases s) fun _ _ h => diag (cyh (a := 0) (b := 0)) h ▸ .rfl)
      (fun x _ ⟨s, e⟩ => by subst e; cases x <;> first | exact .base ⟨rfl, rfl⟩ | cases s) (built_cl _ _ h))
variable (cl : ∀ x, B x = true → PaymentKeys.calm x = true ∧ PaymentKeys.noHk x = true)
include ft cl
theorem nil_of (h : p.good mde B = true) : Nil p := by
  obtain ⟨_, _, nm, b⟩ := good_fair h; rw [named_eq] at nm
  have : ∀ (ms : List (Move (Y Term (symOps p.lt)))) {w}, run (symEnv a C p.lt) (World.start _) ms.reverse = some w → ms ⊆ p.ms → w.ev ⊆ p.x → ∀ m ∈ ms, m.input = .nil := fun ms => by
    induction ms with | nil => exact fun _ _ _ => nofun | cons m ms i => ?_
    intro w r s1 s2; rw [TwoOrders.run_snoc] at r; obtain ⟨z, r, s⟩ := bind_some r; obtain ⟨e, _, ev, _, t⟩ := TwoOrders.step_said s
    have me : e ∈ p.x := s2 (ev ▸ .head _)
    refine forall_mem_cons.2 ⟨?_, i r (fun _ y => s1 (.tail _ y)) fun _ y => s2 (ev ▸ .tail _ y)⟩
    cases m with
    | plan _ _ _ q =>
      have k := TwoOrders.plan_keys s ev; have z := all_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 nm).2 _ (s1 (.head _)))
      refine congrArg Doc.list (filterMap_eq_nil_iff.2 fun y m => ?_); cases y with | acct => rfl | word y => ?_
      have := (k _ m).2 (all_eq_true.1 (cl _ b).2 e me); rw [TwoOrders.pkey, Option.isNone_iff_eq_none.1 (z y (wl.2 ⟨.w y, mem_filterMap.2 ⟨_, m, rfl⟩, .head _⟩))] at this; cases this
    | _ => exact TwoOrders.input_nil (ft.jo _) s t ((TwoOrders.req_calm e).1.trans (all_eq_true.1 (cl _ b).1 e me)) nofun
  exact fun m z => this p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (by simp) (by simp [Play.x]) m (mem_reverse.2 z)
theorem der_in (h : p.good mde B = true) {m} (s : (step (symEnv a C p.lt) p.w m).isSome = true) :
    ∀ e ∈ [m.input], ∀ z ∈ Doc.words e, Der (· ∈ (Doc.list ((p.w.view.drop 0).map (·.wire p.lt))).words) z := forall_mem_singleton.2 fun z y => by
  obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 s
  have := run_tr (ft.jo _) (I := fun w => ∀ x ∈ w.K, ∃ d ∈ w.view, x ∈ d.words) (fun w _ _ _ i ⟨u, e, d, _, _, _, q, k, _⟩ x m => by
    subst q; exact (mem_emit.1 m).elim (fun m => ⟨d, .head _, m⟩) fun m => let ⟨d, a, b⟩ := i x (k.K ▸ m); ⟨d, .tail _ (k.view ▸ a), b⟩)
    (calm_disk (cl _ (good_fair h).2.2.2).1) (run_inv (ms := []) rfl) nofun p.ok
  exact (der_of_known (all_eq_true.1 (input_can s) z y)).mono fun x m => let ⟨d, a, b⟩ := this x m; .base (wl.2 ⟨_, mem_map_of_mem a, mem_wire.2 b⟩)
theorem split (h : QuadSorting.All X mde B L a C) : QuadSorting.All Y mde B L a C := by
  refine ⟨⟨fun p q k k' g0 g1 l => ?_, fun p q k k' g0 g1 l e => ?_⟩, fun p q k k' g0 g1 l n i i' => ?_⟩ <;>
    obtain ⟨u, x⟩ := down ft p (nil_of ft cl g0) <;> obtain ⟨v, y⟩ := down ft q (nil_of ft cl g1) <;> rw [← x.x, ← y.x] at l <;> rw [Pr.ok ‹_›] at k k'
  · obtain ⟨A, Bc⟩ := h.1.1 u v k k' (x.good .. ▸ g0) (y.good .. ▸ g1) l
    refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
    · obtain ⟨t, t0, t1, t2, t3, t4⟩ := A (fwd x y (m := []) (m' := []) nofun e); obtain ⟨t', d⟩ := upp ft t (x.nil.2.of t4)
      exact ⟨t', d.ok.2 t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ t2, by rw [← x.x, ← d.x]; exact t3, bwd x d t4⟩
    · obtain ⟨n0, a0, b0, c0⟩ := x.nxt m0; obtain ⟨n1, a1, b1, c1⟩ := y.nxt m1
      have := Bc n0 n1 (by rw [a0, a1, dmap_w, dmap_w, ← map_append, all_map]; exact all_eq_true.2 fun z m => wf_g (all_eq_true.1 wf z m)) (b0.trans f0) (b1.trans f1)
      rw [a0, a1, c0, c1] at this
      exact Bool.eq_iff_iff.2 ⟨fun s => this (fwd x y (der_in ft cl g0 s) e) ▸ s, fun s => (this (oeq_symm (fwd y x (der_in ft cl g1 s) (oeq_symm e)))).trans s⟩
  · obtain ⟨φ, f1, f2⟩ := h.1.2 u v k k' (x.good .. ▸ g0) (y.good .. ▸ g1) l (fwd x y (m := []) (m' := []) nofun e)
    have fr : ∀ d, FrO ends mde B L p p d → FrO ends mde B L u u (dmap g d) := fun _ ⟨t, t0, t1, t2, t3, t4, t5⟩ => by
      obtain ⟨t', d⟩ := down ft t (nil_of ft cl t2)
      exact ⟨t', d.ok.1 t0, d.act.trans (t1.trans x.act.symm), d.good .. ▸ t2, by rw [x.x, d.x]; exact t3, fwd x d (m := []) (m' := []) nofun t4, t5 ▸ d.seen 0 []⟩
    refine ⟨fun d => dmap f (φ (dmap g d)), fun d m => ?_, fun d d' m m' z => ?_⟩
    · obtain ⟨t, t0, t1, t2, t3, t4, t5⟩ := f1 _ (fr d m); obtain ⟨t', d⟩ := upp ft t (x.nil.2.of t4)
      exact ⟨t', d.ok.2 t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ t2, by rw [← y.x, ← d.x]; exact t3, bwd x d t4,
        (dmap2 fg _).symm.trans (congrArg _ ((d.seen 0 []).symm.trans t5))⟩
    · have := congrArg (dmap g) z; rw [dmap2 gf, dmap2 gf] at this
      rw [← dmap2 fg d, f2 _ _ (fr d m) (fr d' m') this, dmap2 fg]
  · obtain ⟨t, t0, t1, t2, t3⟩ := h.2 u v k k' (x.good .. ▸ g0) (y.good .. ▸ g1) l
      (by have := congrArg (·.2.length) x.act; have := congrArg (·.2.length) y.act; simp only [Play.act, length_map] at *; omega) x.nil.2 y.nil.2
    obtain ⟨t', d⟩ := upp ft t (x.nil.2.of t3)
    exact ⟨t', d.ok.2 t0, d.act.symm.trans (t1.trans y.act), d.x.symm.trans (t2.trans y.x), bwd x d t3⟩
end LedgerRules.SharedClauses.SplitTag
#print axioms LedgerRules.SharedClauses.SplitTag.split
