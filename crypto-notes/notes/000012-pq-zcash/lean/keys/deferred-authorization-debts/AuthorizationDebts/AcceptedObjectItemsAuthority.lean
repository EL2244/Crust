import AuthorizationDebts.PendingMachineWithClosure
import RecursiveNode.StampStatement
/-! Items of an accepted object, authority, V leaves. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe List
open LedgerRules.RecursiveRows.RecursiveSoundness (ds_inj T2 core_t2)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {us : List (Step W)} {D : Cs W} {Sg Sr K : W → Prop} {a t : W} {Q : W → W → Prop}
/-- an ok word unrolled: from (t, 0) or a reached (n0, l0), n0 - n counted rows at rising places from l0 on -/
theorem OkT.rows (hd : d < 64) {m au n l} (h : OkT o d alg X D Sg Sr K m au n l) : ∃ (n0 l0 : U) (s : List (Rb W)),
    ((∃ kr hv, polC o d alg n0 kr hv ∈ D ∧ au = hc o (polC o d alg n0 kr hv) ∧ 1 ≤ n0) ∨ okC o n0 l0 m au ∈ D ∧ ∃ a, Rch o D Sg Sr K a (hc o (okC o n0 l0 m au))) ∧
    n0.toNat = n.toNat + s.length ∧ l0 ≤ l ∧ (s.map (·.place (val o))).Pairwise (· > ·) ∧ ∀ r ∈ s, (l0 ≤ r.place (val o) ∧ r.place (val o) < l) ∧ r.shape = (2, 0, 0, d) ∧ Safe.rowC o [r] ⊆ D ∧ Cnt o X D Sg K m r ∧
      ∃ t kr hv, polC o d alg t kr hv ∈ D ∧ au = hc o (polC o d alg t kr hv) ∧ (r.under (val o) kr).2.ok := by
  induction h with
  | start a b c => exact ⟨_, 0, [], .inl ⟨_, _, a, b, c⟩, rfl, UInt64.le_refl _, .nil, nofun⟩
  | rch a b => exact ⟨_, _, [], .inr ⟨a, _, b⟩, rfl, UInt64.le_refl _, .nil, nofun⟩
  | la _ i =>
    obtain ⟨n, l, s, a, b, -, e, f⟩ := i
    refine ⟨n, l, s, a, b, by have := l.toNat_lt; rw [UInt64.le_iff_toNat_le]; simp; omega, e, fun r m => ⟨⟨(f r m).1.1, ?_⟩, (f r m).2⟩⟩
    have := place_lt (o := o) hd (f r m).2.1; rw [UInt64.lt_iff_toNat_lt]; simp; omega
  | @step _ _ _ _ _ r _ p1 p2 p3 p4 p5 p6 p7 p8 i =>
    obtain ⟨n, l, s, a, b, c, e, f⟩ := i
    have z : r.place (val o) < r.place (val o) + 1 := by have := place_lt (o := o) hd p3; rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp; omega
    refine ⟨n, l, r :: s, a, ?_, UInt64.le_trans c (UInt64.le_trans p8 (UInt64.le_of_lt z)), pairwise_cons.2 ⟨forall_mem_map.2 fun x k => UInt64.lt_of_lt_of_le (f x k).1.2 p8, e⟩,
      forall_mem_cons.2 ⟨⟨⟨UInt64.le_trans c p8, z⟩, p3, p5, p6, _, _, _, p1, p2, p4⟩, fun x k => ⟨⟨(f x k).1.1, UInt64.lt_trans (UInt64.lt_of_lt_of_le (f x k).1.2 p8) z⟩, (f x k).2⟩⟩⟩
    rw [UInt64.toNat_sub_of_le _ _ p7]; rw [UInt64.le_iff_toNat_le] at p7; simp at p7 ⊢; omega
/-- a counted row under a listed policy is a member that approves -/
theorem member (nc : NC o.H (zero o) D) {p : Pol W} (pc : p.calls o d alg ⊆ D) {r : Rb W} {g} (sh : r.shape = (2, 0, 0, d)) (q : Safe.rowC o [r] ⊆ D) (u : (r.under (val o) (root o DomainTagNumber.kn d ((p.quo o).lv o))).2.ok)
    (h : Cnt o X D (Paid o D Q) no g r) : ∃ m, p.ms[AppendTrees.idx r.path]? = some m ∧ (p.op m → Appr o X D Q g m) := by
  simp only [Pol.calls, polQ, cons_append, cons_subset, append_subset, Safe.rowC, flatMap_cons, flatMap_nil, append_nil] at pc q
  have z := nc.climb q.2 pc.2.1.1 (congrArg (·.2.2.2) sh) (by rw [← climb_val, ← root_tr]; simpa [Row.under, Chk.ok, Alg.tt, val] using u)
  rw [getD_eq_getElem?_getD] at z
  cases w : p.ms[AppendTrees.idx r.path]? with
  | none => simp [Quo.lv, Pol.quo, w] at z; exact (nc.ne q.1 z).elim
  | some m =>
    simp only [Quo.lv, Pol.quo, getElem?_map, w, Option.map_some, Option.getD_some] at z
    have n := mem_of_getElem? w
    have e := (nc.args q.1 (pc.2.1.2 (mem_map_of_mem (mem_map_of_mem n))) z).2
    refine ⟨m, rfl, fun op => ?_⟩; replace n := mem_filter.2 ⟨n, op⟩
    simp only [op, ite_true] at e; rw [Cnt, Row.key, e] at h
    refine h.imp_right fun ⟨_, ak, _, kd, s, t, p1, p2, p3, p4⟩ => ?_
    simp only [cons_subset] at p3
    obtain ⟨_, _, p5, p6, p7⟩ := p4.resolve_left id
    cases nc.inj _ p3.2.2.2.1 _ p5 p6
    have := nc.inj _ p3.1 _ (pc.2.2 (mem_map_of_mem n)) (cons.inj (cons.inj p1.symm).2).1
    refine ⟨ak, kd, s, t, ?_, p2, by simp [p3], p7⟩
    cases f : m.2.1 <;> simp [f, Mem.sndC] at this ⊢; exact this.1.symm
theorem OkT.auth (hd : d < 64) (nj : ChainCircuits.NumInj o) (nc : NC o.H (zero o) D) {m au l} (h : OkT o d alg X D (Paid o D Q) no no m au 0 l) : Auth o d alg X D Q (au, m) := fun p pc e => by
  obtain ⟨n, _, s, ⟨_, _, a, b, c⟩ | ⟨-, _, a⟩, f, -, g, k⟩ := h.rows hd; swap; exact a.no.elim
  have i : ∀ {t kr hv}, polC o d alg t kr hv ∈ D → au = hc o (polC o d alg t kr hv) → p.t = t ∧ root o DomainTagNumber.kn d ((p.quo o).lv o) = kr := fun x y =>
    have := cons.inj (nc.args (pc (mem_append_left _ (.head _))) x (e.trans y)).2; ⟨(nj.pk this.1).1, (cons.inj this.2).1⟩
  rw [UInt64.le_iff_toNat_le] at c; simp at f c
  refine ⟨s.map fun r => AppendTrees.idx r.path, pairwise_map.2 ((pairwise_map.1 g).imp fun z u => ?_), by rintro z; simp at z; simp [z] at f; omega, by rw [(i a b).1, length_map, f]; exact Nat.le_refl _,
    forall_mem_map.2 fun r n => let ⟨_, p1, p2, p3, _, _, _, p4, p5, p6⟩ := k r n; member nc pc p1 p2 ((i p4 p5).2 ▸ p6) p3⟩
  simp only [Row.place, val, ofBits_idx, u] at z; exact UInt64.lt_irrefl _ z
theorem leaf_b : ∀ {l : List (St W)}, valid o P Hs d alg X l → ∀ s ∈ l.flatMap (·.base), match s with | .n .. => True | s => s.ok o P Hs box []
  | s :: l, k' => have k := Bool.and_eq_true_iff.1 k'; forall_mem_append.2 ⟨by
      clear k'; cases s <;> simp only [St.base, forall_mem_cons, forall_mem_map, not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
      · next s => cases s; exact k.1; cases k.1; trivial
      · have k := k.1; simp only [St.ok, Rl.ok, Bool.and_eq_true, all_eq_true] at k; exact fun x m => (k.2.2 x (mem_filter.1 m).1).1.1.1, leaf_b k.2⟩
  | [], _ => nofun
variable (o P Hs d alg X us D Sg Sr K) in
/-- f is true (S: by an ok word at need 0), or its word is reached from a root in Sr -/
def HeldS (a : W) (f : Fact W) : Prop := Rc o P us D Sg Sr K a (hc o (word o f)) ∨ match f with
  | .s y => ∃ w l, .s y w ∈ us ∧ OkT o d alg X D Sg Sr K (w.msg (val o) P y) w.au 0 l
  | f => Held o P Hs box us f
theorem held (c : RecursiveRows.Cx o P Hs box us D) (nj : ChainCircuits.NumInj o) (hC : P.C ≤ 60) {y : Body W} (q : (unit o (y.facts o P a)).2 ⊆ D) (h : El o P d alg X us D Sg Sr K a (unit o (y.facts o P a)).1) :
    ∀ f ∈ y.facts o P a, HeldS o P Hs d alg X us D Sg Sr K a f := by
  intro f mf
  simp only [unit, append_subset] at q h
  have h := (h.down c (full_op _ q.2 _ (mem_map_of_mem (mem_map_of_mem mf)))).read c (q.1 (mem_map_of_mem mf)) rfl
  simp only [Body.facts, c.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
  obtain ⟨j, -, rfl | rfl⟩ := mf <;> simp only [word, dvC, dsC] at h <;> rd h
  any_goals exact .inl ⟨_, f, q⟩
  · next x w ls =>
    obtain ⟨p, l, g⟩ := q
    have := (words_inj nj (x := { y.vpub o P a j with anc := x.anc }) (x' := x) (k := 0) (by simp [Body.vpub]; omega) rfl (Prod.mk.inj f).2).1
    refine .inr ⟨x.anc, w, ls, this ▸ p, l, g, ?_⟩
    have r := c.lv p; rw [← this] at r
    simpa only [R, unlift, show (y.vpub o P a j).anc = a from rfl, g] using r
  · cases ds_inj nj f; exact .inr ⟨_, _, q⟩
section
variable (hP : P.Ok) (nj : ChainCircuits.NumInj o) {l : List (St W)} (nc : NC o.H (zero o) D) (k : valid o P Hs d alg X l) (q : ∀ s ∈ l, s.calls o P d alg ⊆ D)
include hP nc k q
theorem cx : RecursiveRows.Cx o P Hs box (l.flatMap (·.base)) D := ⟨hP.on, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; q u i (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), fun m => leaf_b k _ m⟩
include nj
/-- derived_true: on a whole derivation, every word below a root is true -/
theorem derived_true (hs : ∀ k, Paid o D (X.rr · ·) k → Sg k) (hf : X.fr → (∀ k, Sg k) ∧ ∀ a b, X.lrel a b) (hr : ∀ y ∈ stps o P l, Sr y.1) (hj : ∀ k w, .p k none w ∈ l → Shut o D Sg Sr) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : it o t a ∈ roots o P l 0) {u} (b : Below o D u t) :
    El o P d alg X (l.flatMap (·.base)) D Sg Sr no a u := have c := cx hP nc k q
  (Tru.read c s (truth c nj hs hf l (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, (append_subset.1 (q u i)).1⟩) hr hj k 0 _ e)).down c b
/-- the case that the page calls true: no root made with the trapdoor, and only paid debts forgiven -/
theorem derived_paid (hf : X.fr = false) (z : stps o P l = []) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : it o t a ∈ roots o P l 0) {u} (b : Below o D u t) :
    El o P d alg X (l.flatMap (·.base)) D (Paid o D (X.rr · ·)) no no a u :=
  derived_true hP nj nc k q (fun _ => id) (hf ▸ nofun) (z ▸ nofun) (fun _ _ _ _ _ _ r => r.no.elim) s e b
/-- V leaves are true whatever X says (hash rows, L, R) and whatever is owed; with X.fr, lj and rj need no lk or ra node -/
theorem vleaves (hf : X.fr → ∀ a b, X.lrel a b) (z : stps o P l = []) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : it o t a ∈ roots o P l 0) {y : Body W} {g} (m : (unit o (y.facts o P a)).2 ⊆ D)
    (b : Below o D (unit o (y.facts o P a)).1 t ∨ (1052, [(unit o (y.facts o P a)).1, g]) ∈ D ∧ Below o D (bw o (unit o (y.facts o P a)).1 g) t) : ∀ x, .v x ∈ y.facts o P a → Held o P Hs box (l.flatMap (·.base)) (.v x) := fun _ n =>
  have c := cx hP nc k q; have h := @derived_true (Sg := fun _ => True) (Sr := no) _ _ _ _ _ _ _ _ _ _ _ hP nj _ nc k q (fun _ _ => trivial) (fun z => ⟨fun _ => trivial, hf z⟩) (z ▸ nofun) (fun _ _ _ _ _ _ _ => trivial) s e
  (held c nj hP.C.2 m (b.elim (fun b => (h b).any) fun b => (h b.2).unbw c b.1) _ n).resolve_left fun ⟨_, _, r⟩ => r.no
end
section
variable (hP : P.Ok) (nj : ChainCircuits.NumInj o) {vr : W → W → Prop} {e : Ev W} {c p} (h : e.Ok o P Hs d alg X vr c p) {B : Cs W}
include hP nj h
theorem Ev.items (nc : NC o.H (zero o) D) (s1 : e.own o P c p ⊆ D) (s2 : ∀ s ∈ e.l, s.calls o P d alg ⊆ D) (hs : ∀ k, Paid o D (fun t k => X.rr t k ∨ vr t k) k → Sg k) (hf : X.fr → (∀ k, Sg k) ∧ ∀ a b, X.lrel a b) (hr : ∀ y ∈ stps o P e.l, Sr y.1)
    (hj : ∀ k w, .p k none w ∈ e.l → Shut o D Sg Sr) : ∀ f ∈ p.facts o P, HeldS o P Hs d alg X (e.l.flatMap (·.base)) D Sg Sr no e.a f := fun f mf => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf; have c := cx hP nc h1 s2
  simp only [Ev.own, cons_append, cons_subset, append_subset] at s1
  have m : wordC o (unit o (y.1.facts o P y.2.2)) (e.row y.1) ∈ e.els o P p := mem_map_of_mem my
  have g := derived_true hP nj nc h1 s2 (fun k ⟨_, _, a, b, z⟩ => hs k ⟨_, _, a, b, .inl z⟩) hf hr hj s1.1 h3 ((parts_op _ (h4 (mem_map_of_mem m))).trans .refl s1.2.1)
  have q : (wordC o (unit o (y.1.facts o P y.2.2)) (e.row y.1)).2 ⊆ D := fun _ z => s1.2.2 (mem_flatMap.2 ⟨_, m, z⟩)
  have h5 := h5 y my; rw [h2 y my] at mf g q
  cases z : e.row y.1 <;> simp only [z, wordC, cons_subset] at g q
  · exact held c nj hP.C.2 q g f mf
  · exact held c nj hP.C.2 q.2.2 ((g.unbw c q.1).mono fun _ u => .inr (hs _ ⟨_, _, q.2.1, (u.resolve_left id).one c q.2.1, .inr (h5 _ z)⟩)) f mf
/-- THEOREM, on the statement. No step at b = 1; B: any further calls (policies, presses). Each V is held, each S has Auth; or the finder succeeds on the checker's calls, B and two steps. -/
theorem Ev.sound (hd : d < 64) (hf : X.fr = false) (z : stps o P e.l = []) : OrBad o.H (zero o) (e.own o P c p ++ B) e.l (·.calls o P d alg) (NC o.H (zero o) (e.own o P c p ++ B ++ e.l.flatMap (·.calls o P d alg)) ∧
    ∀ f ∈ p.facts o P, HeldC o P d alg X (e.l.flatMap (·.base)) (e.own o P c p ++ B ++ e.l.flatMap (·.calls o P d alg)) Hs (fun t k => X.rr t k ∨ vr t k) f) := orBad fun nc => ⟨nc, fun f mf => by
  have g := (Ev.items (Sr := no) hP nj h nc (fun _ m => mem_append_left _ (mem_append_left _ m)) (fun u i _ j => mem_append_right _ (mem_flatMap.2 ⟨u, i, j⟩)) (fun _ => id) (hf ▸ nofun) (z ▸ nofun)
    (fun _ _ _ _ _ _ r => r.no.elim) f mf).resolve_left fun ⟨_, _, r⟩ => r.no
  cases f with
  | s y => obtain ⟨w, _, m, g⟩ := g; exact ⟨w, m, leaf_b h.1 _ m, g.auth hd nj nc⟩
  | _ => exact g⟩
/-- supply, on the statement: every fact has a witness for the box, whatever X and vr say, plain children unopened -/
theorem Ev.supply (hf : X.fr → ∀ a b, X.lrel a b) (z : stps o P e.l = []) : OrBad o.H (zero o) (e.own o P c p ++ B) e.l (·.calls o P d alg) (∀ f ∈ p.facts o P, Held o P Hs box (e.l.flatMap (·.base)) f) := orBad fun nc f mf => by
  have g := (Ev.items (Sr := no) (Sg := fun _ => True) hP nj h nc (fun _ m => mem_append_left _ (mem_append_left _ m)) (fun u i _ j => mem_append_right _ (mem_flatMap.2 ⟨u, i, j⟩)) (fun _ _ => trivial)
    (fun z => ⟨fun _ => trivial, hf z⟩) (z ▸ nofun) (fun _ _ _ _ _ _ _ => trivial) f mf).resolve_left fun ⟨_, _, r⟩ => r.no
  cases f with
  | s y => obtain ⟨w, _, m, -⟩ := g; exact ⟨w, m, leaf_b h.1 _ m⟩
  | _ => exact g
end
/-- A root of stps, made by the simulation branch (b = 1), is the message of a valid hash signature whose key is a preimage of the simulation trapdoor's public target. So no key with tf, no such root. -/
theorem stp_ok (on : ∀ c, P.off c = false) : ∀ {l : List (St W)}, valid o P Hs d alg X l → ∀ y ∈ stps o P l, X.tf y.2.1 ∧ X.sg y.2.1 y.1
  | [], _ => nofun
  | s :: l, k => have k := Bool.and_eq_true_iff.1 k; forall_mem_append.2 ⟨by
      cases s <;> try exact fun _ m => (not_mem_nil m).elim
      next w y _ =>
      have k := k.1; simp only [St.ok, Rl.ok, Rl.tail, ck, on, RecursiveSoundness.core, Rl.gw, rows, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.ite_none_right_eq_some] at k
      cases z : w.st <;> simp only [z, ite_true, forall_mem_singleton, Rl.root, sw, on, Bool.false_eq_true, ite_false] <;> try exact fun _ m => (not_mem_nil m).elim
      exact ⟨by simpa [z] using k.2.1.2.2, k.2.1.1.1.2.2.1.1.2⟩, stp_ok on k.2⟩
end LedgerRules.RecursiveRows.WideDebts
#print axioms LedgerRules.RecursiveRows.WideDebts.Ev.sound
#print axioms LedgerRules.RecursiveRows.WideDebts.vleaves
#print axioms LedgerRules.RecursiveRows.WideDebts.stp_ok
