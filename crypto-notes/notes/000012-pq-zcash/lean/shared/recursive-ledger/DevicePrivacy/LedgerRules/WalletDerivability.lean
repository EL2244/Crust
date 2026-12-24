import DevicePrivacy.LedgerRules.Derivability
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Derivability for the wallet: plans, requests, witnesses, statements, jobs, aggregates, the store. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop}

def DQ (Q : W → Prop) (d : Doc W) : Prop := ∀ x ∈ d.words, Q x
@[simp] theorem dq_w {x} : DQ Q (.w x) ↔ Q x := by simp [DQ, Doc.words]
@[simp] theorem dq_n {k} : DQ Q (.n k) := by simp [DQ, Doc.words]
@[simp] theorem dq_nil : DQ Q .nil := by simp [DQ, Doc.words]
@[simp] theorem dq_dn {k} : DQ Q (dn k) := dq_n
@[simp] theorem dq_db {k} : DQ Q (db k) := dq_n
@[simp] theorem dq_cons {a b} : DQ Q (.cons a b) ↔ DQ Q a ∧ DQ Q b := by simp [DQ, Doc.words, or_imp, forall_and]
@[simp] theorem dq_list {l} : DQ Q (.list l) ↔ ∀ d ∈ l, DQ Q d := by induction l <;> simp [Doc.list, *]
@[simp] theorem dq_ws {l} : DQ Q (.ws l) ↔ ∀ x ∈ l, Q x := by rw [DQ, words_ws]
@[simp] theorem dq_dl {α} {f : α → Doc W} {l} : DQ Q (dl f l) ↔ ∀ a ∈ l, DQ Q (f a) := by rw [dl, dq_list, forall_mem_map]
@[simp] theorem dq_tup {t l} : DQ Q (.tup t l) ↔ ∀ d ∈ l, DQ Q d := by simp [Doc.tup]
theorem dq_pack {k : Pack W} : DQ Q (dPack k) ↔ ∀ y ∈ k, DQ Q (dBody y.1) ∧ Q y.2.2 := by
  show DQ Q (dl dEnt k) ↔ _; simp only [dq_dl, dEnt, dq_list, forall_mem_cons, dq_n, dq_w]; simp
theorem dq_path {p} : DQ Q (dPath p) ↔ PathQ Q p := by simp only [dPath, dq_dl, dq_cons, dq_db, dq_w, true_and]
theorem dq_row {r} : DQ Q (dRow r) ↔ AllQ Q r.ws ∧ PathQ Q r.path := by simp [dRow, dq_path]
theorem dq_note {n} : DQ Q (dNote n) ↔ Q n.pk ∧ Q n.psi ∧ Q n.rcm := by simp [dNote]
theorem dq_link {l} : DQ Q (dLink l) ↔ Q l.rk ∧ Q l.b ∧ Q l.rho := by simp [dLink]
theorem dq_hd {h} : DQ Q (dHd h) ↔ Q h.lane ∧ AllQ Q h.As ∧ AllQ Q h.memo := by simp [dHd]
theorem dq_body {b} : DQ Q (dBody b) ↔ DQ Q (dHd b.toHd) ∧ Q b.cmF ∧ ∀ g ∈ b.pairs, Q g.1 ∧ Q g.2 := by simp [dBody]
theorem dq_lw {l} : DQ Q (dLW l) ↔ LiftQ Q l := by simp [dLW, dq_path, LiftQ]
theorem dq_act {a} : DQ Q (dAct a) ↔ DQ Q (dNote a.nt) ∧ Q a.th ∧ ∀ r, a.vr = some r → DQ Q (dRow r) := by simp [dAct]
theorem dq_cell {c} : DQ Q (dCell c) ↔ (∀ a ∈ c.acts, DQ Q (dAct a)) ∧ AllQ Q c.blinds ∧ (Q c.z ∧ Q c.rho) ∧
    ∀ f, c.fee = some f → Q f.1 ∧ Q f.2.1 := by simp [dCell, -Prod.forall]
abbrev ItemQ (Q : W → Prop) (y : Act W × W × HX W) : Prop := DQ Q (dAct y.1) ∧ Q y.2.1 ∧ Q y.2.2.1
theorem dq_draft {d} : DQ Q (dDraft d) ↔ DQ Q (dHd d.hd) ∧ AllQ Q [d.ck, d.au, d.tr, d.gr, d.rho, d.chg] ∧
    (∀ x, d.rc = some x → Q x) ∧ ∀ y, some y ∈ d.acts → ItemQ Q y := by
  simp only [dDraft, dHX, dq_list, forall_mem_cons, dq_ws, dq_dl, dq_dn, dq_w, dq_n, dq_db, not_mem_nil, Option.mem_toList, AllQ]
  simp only [false_imp_iff, implies_true, and_true, true_and]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h y m => h _ m y rfl, fun h _ m y e => h y (e ▸ m)⟩
theorem dq_plan {p} : DQ Q (dPlan p) ↔ DQ Q (dDraft p.dr) ∧ DQ Q (dSReq p.q) ∧ (Q p.au ∧ Q p.tmp) ∧
    (∀ l ∈ p.hx, ∀ y ∈ l, Q y.1) ∧ DQ Q (dLink p.prev) := by simp [dPlan, dHX, -Prod.forall]
theorem DQ.req {q} (h : DQ Q (dSReq q)) : DQ Q (dHd q.hd) ∧ ∀ c ∈ q.cells, DQ Q (dCell c) := by
  simp only [dSReq, dq_list, forall_mem_cons, dq_dl] at h; exact ⟨h.1, h.2.2.2.1⟩
/-- a position but for its path -/
abbrev PosQ (Q : W → Prop) (p : Pos W U Bool) : Prop := AllQ Q [p.o, p.x, p.z, p.f, p.t] ∧ DQ Q (dRow p.row)
/-- a V witness but for what is read from the chain -/
abbrev OwnQ (Q : W → Prop) (w : VWit W U Bool) : Prop :=
  AllQ Q [w.al, w.rho, w.tr, w.gr, w.kF] ∧ (∀ p ∈ w.pos, PosQ Q p) ∧ DQ Q (dLink w.prev)
theorem dq_vw {w} : DQ Q (dVW w) ↔ OwnQ Q w ∧ (Q w.rt ∧ Q w.hr ∧ Q w.sp) ∧ (∀ p ∈ w.pos, PathQ Q p.path) ∧ RowsQ Q w.hist := by
  simp only [dVW, dPos, dq_list, forall_mem_cons, dq_ws, dq_dl, dq_dn, dq_db, dq_path, not_mem_nil, OwnQ, PosQ, RowsQ, AllQ, dq_row]
  simp only [false_imp_iff, implies_true, and_true, true_and, imp_and, forall_and]
  constructor <;> intro h <;> simp only [h, and_self, true_and, and_true] <;> grind
theorem dq_vfact {x} : DQ Q (dFact (.v x)) ↔ AllQ Q [x.anc, x.Ap, x.A, x.u, x.cmF] ∧ ∀ g ∈ x.g, Q g.2.1 ∧ Q g.2.2 := by
  simp [dFact, -Prod.forall]

variable (o P) in
/-- what the slot of virtual actions owes -/
def VirtPub : Prop := ∀ {Q}, Closed o Q → ∀ {h r} e, Q h → DQ Q (dRow r) → Q (P.vt.a (val o) h r) ∧
  Q (P.vt.g (val o) h e r).1 ∧ Q (P.vt.g (val o) h e r).2 ∧ Q (P.vt.key (val o) h e r).2.1
theorem virtPub_empty (h : P.vt = .empty) : VirtPub o P := fun c _ _ _ _ _ => h ▸ ⟨c.zero, c.zero, c.zero, c.zero⟩

theorem mem_chunks {α} {C n} {l k : List α} (m : k ∈ chunks C n l) : k ⊆ l := by
  induction n generalizing l with
  | zero => cases m
  | succ n ih => exact (mem_cons.1 m).elim (· ▸ take_subset _ _) fun m => (ih m).trans (drop_subset _ _)
theorem mkCells_zip {co : Nat → W} {rho x1 fee j s ow ls} {c l} (m : (c, l) ∈ (mkCells P co rho x1 fee j s ow ls).zip ls) :
    c.acts = l.map (·.1) ∧ (∀ b ∈ c.blinds, b ∈ l.map (·.2.1) ∨ ∃ i, b = co i) ∧ (∃ i, c.z = co i) ∧ c.rho = rho ∧
    ∀ f, c.fee = some f → fee = some f := by
  induction ls generalizing j s ow with
  | nil => simp at m
  | cons a r ih =>
    rcases mem_cons.1 m with e | m
    · cases e
      exact ⟨rfl, fun b m => (mem_append.1 m).imp_right fun m => let ⟨_, _, e⟩ := mem_map.1 m; ⟨_, e.symm⟩, ⟨_, rfl⟩, rfl,
        fun f e => by simp only at e; split at e; exact e; cases e⟩
    · exact ih m
theorem mkCells_len {co : Nat → W} {rho x1 fee j s ow ls} : (mkCells P co rho x1 fee j s ow ls).length = ls.length := by
  induction ls generalizing j s ow <;> simp [mkCells, *]
theorem zip_of_mem {α β} {a : List α} {b : List β} (h : a.length = b.length) {x} (m : x ∈ a) : ∃ y, (x, y) ∈ a.zip b := by
  rw [← map_fst_zip (l₂ := b) (Nat.le_of_eq h)] at m; obtain ⟨y, q, rfl⟩ := mem_map.1 m; exact ⟨y.2, q⟩
/-- the key indices that the prover of p reads -/
def Plan.Key (p : Plan W) (j : Nat) : Prop :=
  ∃ z ∈ p.q.cells.zip p.hx, ∃ (i : Nat) (a : Act W) (y : HX W), z.1.acts[i]? = some a ∧ z.2[i]? = some y ∧ a.sp = true ∧ y.2.1 = j
theorem close_inv {Au low} {d : Draft W} {ord p} (e : d.close o P Au low ord = some p) : ∃ ls s au tau,
    let co := fun i : Nat => o.H DomainTagNumber.co [d.ck, o.H DomainTagNumber.dig (d.rc.getD d.ck :: ord.map fun i : Nat => o.num i), (val o).n (.ofNat i)]
    let cells := mkCells P co d.rho d.x1 (some (d.chg, d.rc.getD (co 0), d.w, d.cap)) 0 s (d.hd.coin == 0) ls
    let lks := cells.map (·.link o P au 0 (.ofNat cells.length))
    (∀ l ∈ ls, ∀ y ∈ l, some y ∈ d.acts) ∧ (au = Au.au o (co 2) ∨ au = d.au) ∧ (∀ x, tau = some x → x = au) ∧ p.prev ∈ lks ∧
    p = ⟨{ d with hd.memo := [] }, ⟨{ d.hd with As := lks.map (·.cell (val o) P) }, 0, cells, [], tau⟩, au, co 2,
      ls.map (·.map (·.2.2)), p.prev, true⟩ := by
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨pv, g, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  refine ⟨_, _, _, _, fun l m y q => ?_, ?_, ?_, mem_of_getLast? g, rfl⟩
  · obtain ⟨i, _, e⟩ := mem_filterMap.1 (mem_chunks m q); exact mem_of_getElem? (Option.join_eq_some_iff.1 e)
  · split; exact .inl rfl; exact .inr rfl
  · intro x e; rw [e]; rfl
theorem close_key {Au low} {d : Draft W} {ord p j} (e : d.close o P Au low ord = some p) (k : p.Key j) :
    ∃ y, some y ∈ d.acts ∧ y.1.sp = true ∧ y.2.2.2.1 = j := by
  obtain ⟨ls, _, _, _, h, _, _, _, e⟩ := close_inv e
  obtain ⟨z, mz, i, a, y, e1, e2, sp, rfl⟩ := k
  rw [e, zip_map_right] at mz
  obtain ⟨⟨c, l⟩, m, rfl⟩ := mem_map.1 mz
  simp only [Prod.map, id, (mkCells_zip m).1, getElem?_map, Option.map_eq_some_iff] at e1 e2
  obtain ⟨t, et, rfl⟩ := e1; obtain ⟨t', et', rfl⟩ := e2
  cases et.symm.trans et'
  exact ⟨t, h l (of_mem_zip m).2 t (mem_of_getElem? et), sp, rfl⟩
theorem draft_key {live ks x q z d y} (e : draft o P live ks x q z = some d) (m : some y ∈ d.acts) (s : y.1.sp = true) :
    ∃ t ∈ q.ins, y.1.nt = t.2 ∧ y.2.1 = (ks t.1).bl ∧ y.2.2.2.1 = t.1.2 := by
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  split at e <;> obtain ⟨gr, hg, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e
  all_goals
    simp only [map_nil, append_nil, mem_append, mem_map] at m
    rcases m with ⟨t, m, e⟩ | ⟨t, m, e⟩
    · cases e; exact ⟨t.1, fst_mem_of_mem_zipIdx m, rfl, rfl, rfl⟩
    · split at e <;> cases e; cases s

namespace Closed
variable (c : Closed o Q)
include c
theorem cm {n : Note W} (h : DQ Q (dNote n)) : Q (n.cm o) := let ⟨a, b, d⟩ := dq_note.1 h; c.h3 (c.h2 d a) b (c.n _)
theorem mkOf {a b d e} (x : Q a) (y : Q b) (z : Q d) (v : Q e) : Q (mkOf (val o) P a b d e) := c.h4 (c.u x) y z (c.u v)
theorem hu (b : Hd W) : Q (b.u o) := by unfold Hd.u; split; exact c.zero; exact c.h1 (c.num _)
theorem m {b : Hd W} (h : DQ Q (dHd b)) : Q (b.m o P) := by
  obtain ⟨a, b, d⟩ := dq_hd.1 h
  refine c.H _ _ ?_
  simp only [AllQ, forall_mem_cons]
  exact ⟨c.pk .., c.n2 .., c.u (c.num _), c.u a, c.u (c.root _ _ (forall_mem_map.2 fun l m => c.H _ _ fun x q => d x (mem_chunks m q))),
    c.root _ _ b, nofun⟩
theorem rest {l : Link W U Bool} (h : DQ Q (dLink l)) : Q (l.rest (val o) P) ∧ Q (l.cell (val o) P) :=
  let ⟨a, b, d⟩ := dq_link.1 h; ⟨c.h3 b (c.u d) (c.pk ..), c.h2 a (c.h3 b (c.u d) (c.pk ..))⟩
theorem vfact {b : Body W} {anc} (h : DQ Q (dBody b)) (a : Q anc) (k) : DQ Q (dFact (.v (b.vpub o P anc k))) := by
  obtain ⟨h, f, g⟩ := dq_body.1 h
  have s := c.getD (dq_hd.1 h).2.1
  refine dq_vfact.2 ⟨?_, forall_mem_map.2 fun i _ => ?_⟩
  · simp only [AllQ, forall_mem_cons]
    exact ⟨a, s _, s _, c.hu _, by simp only [Body.vpub]; split; exact f; exact c.zero, nofun⟩
  · split
    · next e => exact g _ (mem_of_getElem? e)
    · exact ⟨c.zero, c.zero⟩
theorem sfact {b : Hd W} (h : DQ Q (dHd b)) (k) : DQ Q (dFact (.s (b.spub o P k))) := by
  have s := c.getD (dq_hd.1 h).2.1
  simp only [dFact, dq_tup, forall_mem_cons, dq_ws, dq_dn]
  exact ⟨⟨s _, c.m h, s _, nofun⟩, trivial, nofun⟩
theorem facts {k : Pack W} (h : DQ Q (dPack k)) : ∀ f ∈ k.facts o P, DQ Q (dFact f) := fun f m => by
  obtain ⟨y, my, m⟩ := mem_flatMap.1 m
  obtain ⟨i, _, m⟩ := mem_flatMap.1 m
  have := dq_pack.1 h y my
  rcases mem_append.1 m with m | m <;> split at m <;> simp only [not_mem_nil, mem_singleton] at m <;> subst m
  · exact c.vfact this.1 this.2 i
  · exact c.sfact (dq_body.1 this.1).1 i
theorem draft {live ks x} {q : Req (Note W) W} {z d} (e : draft o P live ks x q z = some d) (hz : Q z)
    (k : Q (ks (0, 0)).au ∧ Q (ks (0, 0)).hk) (i : ∀ y ∈ q.ins, DQ Q (dNote y.2) ∧ Q (ks y.1).bl)
    (t : ∀ y ∈ q.outs, Q y.1 ∧ Q y.2.2) (g : Q q.chg) (m : AllQ Q q.memo) : DQ Q (dDraft d) := by
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  generalize hv : o.H DomainTagNumber.ck _ = ck at e
  have hk : Q ck := hv ▸ c.h3 k.2 hz (c.H _ _ (by
    simp only [parW, AllQ, cons_append, nil_append, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap, map_nil]
    exact ⟨c.pk .., c.pk .., c.n2 .., c.h2 k.1 c.zero, c.H _ _ m, g, c.num _, c.pk .., c.n _, fun y q => c.cm (i y q).1,
      fun y q => ⟨(t y q).1, c.num _, (t y q).2, nofun⟩⟩))
  have co : ∀ j, Q (o.H DomainTagNumber.co [ck, (val o).n j]) := fun _ => c.h2 hk (c.n _)
  split at e <;> obtain ⟨gr, hg, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e
  case' isTrue =>
    have hg : Q gr := by
      obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact c.cm (i _ (mem_of_head? q)).1
  case' isFalse => have hg : Q gr := Option.some.inj hg ▸ c.hu _
  all_goals
    have r := c.h2 (t := DomainTagNumber.r) (co (.ofNat 0)) hg
    refine dq_draft.2 ⟨dq_hd.2 ⟨c.zero, nofun, m⟩, by simp only [AllQ, forall_mem_cons]; exact ⟨hk, k.1, co _, hg, r, g, nofun⟩,
      nofun, fun y my => ?_⟩
    simp only [map_nil, append_nil, mem_append, mem_map] at my
    rcases my with ⟨u, my, e⟩ | ⟨u, my, e⟩
    · cases e; have := i _ (fst_mem_of_mem_zipIdx my); exact ⟨dq_act.2 ⟨this.1, co _, nofun⟩, this.2, c.zero⟩
    · split at e <;> cases e
      have := t _ (fst_mem_of_mem_zipIdx my); have p := c.u (P := P) (k := .i_psi) (c.h2 (t := DomainTagNumber.pad) (c.u (P := P) (k := .i_pad_rho) r) (co (.ofNat (4 * u.2 + 2))))
      exact ⟨dq_act.2 ⟨dq_note.2 ⟨this.1, p, c.h2 this.2 p⟩, co _, nofun⟩, co _, co _⟩
theorem chg {q : SReq W} (h : DQ Q (dSReq q)) {n} (e : q.chg o P = some n) (f) : DQ Q (dNote (atFee n f)) := by
  obtain ⟨g, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨x, l, e⟩ := Option.bind_eq_some_iff.1 e1
  have := (dq_cell.1 (h.req.2 x (mem_of_getLast? l))).2.2.2 g e
  exact dq_note.2 ⟨this.1, c.u (c.getD (dq_hd.1 h.req.1).2.1 _), this.2⟩
variable (vp : VirtPub o P)
include vp
theorem link {x : Cell W} {au} (h : DQ Q (dCell x)) (a : Q au) (lo hi) : Q (alOf o P x.z lo hi) ∧ DQ Q (dLink (x.link o P au lo hi)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dq_cell.1 h
  have al : Q (alOf o P x.z lo hi) := c.h2 h3.1 (c.u (c.n2 ..))
  refine ⟨al, dq_link.2 ⟨c.H _ _ (forall_mem_cons.2 ⟨al, forall_mem_map.2 (forall_mem_map.2 fun b m => c.u (c.h2 a (h2 b m)))⟩),
    c.H _ _ ?_, h3.2⟩⟩
  refine forall_mem_append.2 ⟨forall_mem_append.2 ⟨forall_mem_map.2 fun y m => ?_, fun _ m => eq_of_mem_replicate m ▸ c.zero⟩,
    forall_mem_singleton.2 ?_⟩
  · obtain ⟨k1, k2, k3⟩ := dq_act.1 (h1 _ (fst_mem_of_mem_zipIdx m))
    unfold Act.a; split
    · refine (vp c 0 (c.h2 a ?_) (k3 _ ‹_›)).1
      rw [getD_eq_getElem?_getD]; cases e : x.blinds[y.2]? with
      | none => exact a
      | some b => exact h2 b (mem_of_getElem? e)
    · exact c.h2 k2 (c.u (c.cm k1))
  · split
    · next f e => exact c.h2 (c.u (c.h2 (h4 f e).2 (h4 f e).1)) (c.n2 ..)
    · exact c.zero
theorem close {low} {d : Draft W} {ord p} (e : d.close o P box low ord = some p) (h : DQ Q (dDraft d)) : DQ Q (dPlan p) := by
  obtain ⟨ls, s, au, tau, h1, h2, h3, h4, e⟩ := close_inv e
  obtain ⟨k1, k2, k3, k4⟩ := dq_draft.1 h
  have k2' := k2
  simp only [AllQ, forall_mem_cons] at k2'
  obtain ⟨ck, da, _, _, rho, chg, _⟩ := k2'
  have rc : ∀ x, Q x → Q (d.rc.getD x) := fun x q => by cases e : d.rc; exact q; exact k3 _ e
  generalize hc : (fun i : Nat => o.H DomainTagNumber.co _) = co at *
  have cq : ∀ i, Q (co i) := fun i => hc ▸ c.h3 ck (c.H _ _ (forall_mem_cons.2 ⟨rc _ ck, forall_mem_map.2 fun _ _ => c.num _⟩)) (c.n _)
  have a : Q au := h2.elim (· ▸ c.h1 (c.h1 (cq 2))) (· ▸ da)
  generalize hl : mkCells P _ _ _ _ _ _ _ _ = cells at *
  have cl : ∀ x ∈ cells, DQ Q (dCell x) := fun x m => by
    obtain ⟨l, m⟩ := zip_of_mem mkCells_len (hl ▸ m)
    obtain ⟨a1, a2, ⟨_, a3⟩, a4, a5⟩ := mkCells_zip m
    have i := fun y q => k4 y (h1 l (of_mem_zip m).2 y q)
    exact dq_cell.2 ⟨a1 ▸ forall_mem_map.2 fun y q => (i y q).1, fun b q => (a2 b q).elim
      (forall_mem_map.2 (fun y q => (i y q).2.1) b) fun ⟨_, e⟩ => e ▸ cq _, ⟨a3 ▸ cq _, a4 ▸ rho⟩,
      fun f e => Option.some.inj (a5 f e) ▸ ⟨chg, rc _ (cq 0)⟩⟩
  have lk := (forall_mem_map (P := fun l => DQ Q (dLink l))).2 fun x m => (c.link vp (cl x m) a 0 (.ofNat cells.length)).2
  have k1 := dq_hd.1 k1
  rw [e]
  refine dq_plan.2 ⟨dq_draft.2 ⟨dq_hd.2 ⟨k1.1, k1.2.1, nofun⟩, k2, k3, k4⟩, ?_, ⟨a, cq 2⟩,
    forall_mem_map.2 fun l m => forall_mem_map.2 fun y q => (k4 y (h1 l m y q)).2.2, lk _ h4⟩
  simp only [dSReq, dq_list, forall_mem_cons, dq_n, dq_ws, dq_dl, Option.mem_toList]
  exact ⟨dq_hd.2 ⟨k1.1, forall_mem_map.2 fun l m => (c.rest (lk l m)).2, k1.2.2⟩, trivial, fun x e => h3 x e ▸ a, cl, nofun, nofun⟩
theorem pair (pl : PubLaw o P Hs) {p : Pos W U Bool} {rho} (h : PosQ Q p) (r : Q rho) (e) :
    Q (p.key (val o) P e).2.1 ∧ Q (p.g0 (val o) P Hs rho e) ∧ Q (p.g1 (val o) P Hs rho e) := by
  obtain ⟨h, v⟩ := h
  simp only [AllQ, forall_mem_cons] at h
  obtain ⟨a, x, _, f, t, _⟩ := h
  have sel : ∀ {b u w}, Q u → Q w → Q ((val o).sel b u w) := fun {b _ _} u w => by cases b; exact w; exact u
  obtain ⟨_, v1, v2, v3⟩ := vp c e a v
  have k : Q (p.key (val o) P e).2.1 := sel v3 (c.mkOf x a t f)
  have y : Q (p.y (val o) P rho) := c.h2 (sel (c.u a) (c.u r)) (sel (c.h1 x) x)
  exact ⟨k, sel (pl.nf c _ k) (sel v1 (c.h3 (sel (c.h2 t y) f) (sel f (c.u y)) (c.n _))), sel (pl.nf c _ k) (sel v2 y)⟩
end Closed

theorem pos_mem {x : Cell W} {au e nk hx find ps} (h : x.pos o P au e nk hx find = some ps) : ∀ y ∈ ps,
    (y.path = noPath o P ∨ (y.leaf (val o) P x.rho e).1 = true ∧ find (y.leaf (val o) P x.rho e).2 = some y.path) ∧
    ∀ {Q}, Closed o Q → DQ Q (dCell x) → Q au → (∀ t ∈ hx, Q t.1) →
      (∀ (i : Nat) a t, x.acts[i]? = some a → hx[i]? = some t → a.sp = true → Q (nk t.2.1)) → PosQ Q y := fun y m => by
  obtain ⟨⟨bl, i⟩, mb, h⟩ := mapM_mem h y m
  have k : ∀ p : Pos W U Bool, (if (p.leaf (val o) P x.rho e).1 then (find (p.leaf (val o) P x.rho e).2).map ({ p with path := · })
      else some p) = some y → (p.path = noPath o P → y.path = noPath o P ∨ (y.leaf (val o) P x.rho e).1 = true ∧
        find (y.leaf (val o) P x.rho e).2 = some y.path) ∧ ∀ Q, PosQ Q p → PosQ Q y := fun p h => by
    split at h
    · next l => obtain ⟨q, f, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨fun _ => .inr ⟨l, f⟩, fun _ => id⟩
    · cases h; exact ⟨.inl, fun _ => id⟩
  refine ⟨(k _ h).1 (by split <;> rfl), fun {Q} c d a t n => (k _ h).2 Q ?_⟩
  obtain ⟨d1, d2, _⟩ := dq_cell.1 d
  have h := c.h2 (t := DomainTagNumber.ow) a (d2 _ (fst_mem_of_mem_zipIdx mb))
  have nr : DQ Q (dRow (noRow o P)) := dq_row.2 ⟨fun _ m => eq_of_mem_replicate m ▸ c.zero, fun _ m => eq_of_mem_replicate m ▸ c.zero⟩
  simp only [PosQ, AllQ, forall_mem_cons]
  split
  · next a y e1 e2 =>
    obtain ⟨k1, k2, k3⟩ := dq_act.1 (d1 _ (mem_of_getElem? e1)); obtain ⟨j1, j2, j3⟩ := dq_note.1 k1
    refine ⟨⟨h, ?_, k2, ?_, ?_, nofun⟩, by cases e : a.vr; exact nr; exact k3 _ e⟩ <;> dsimp only <;> split
    · exact n i a y e1 e2 ‹_›
    · exact t _ (mem_of_getElem? e2)
    · exact j2
    · exact c.h2 j3 j1
    · exact j3
    · exact c.zero
  · exact ⟨⟨h, c.zero, c.zero, c.zero, c.zero, nofun⟩, nr⟩
theorem wits_mem {p : Plan W} {nk an find hist sig ws} (h : p.wits o P nk an find hist sig = some ws) : ∀ w ∈ ws,
    (w.1.e = .ofNat (P.x an.n) ∧ w.1.rt = an.rt ∧ w.1.hr = an.hr ∧ w.1.sp = an.sp) ∧
    hist (w.1.pos.map (·.key (val o) P w.1.e)) = some w.1.hist ∧
    (∀ y ∈ w.1.pos, y.path = noPath o P ∨
      (y.leaf (val o) P w.1.rho w.1.e).1 = true ∧ find (y.leaf (val o) P w.1.rho w.1.e).2 = some y.path) ∧
    ∀ {Q}, Closed o Q → VirtPub o P → DQ Q (dPlan p) →
      (RowsQ Q sig → DQ Q (dWit (.s w.2))) ∧ ((∀ j, p.Key j → Q (nk j)) → OwnQ Q w.1) := fun w m => by
  obtain ⟨⟨⟨x, hx, lk, pv⟩, i⟩, mz, h⟩ := mapM_mem h w m
  obtain ⟨ps, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rows, e2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, e2, fun y m => (pos_mem e1 y m).1, fun {Q} c vp d => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := dq_plan.1 d
  obtain ⟨j, ej⟩ := getElem?_of_mem (fst_mem_of_mem_zipIdx mz)
  simp only [getElem?_zip_eq_some] at ej
  obtain ⟨j1, j2, j3, j4⟩ := ej
  have dc := d2.req.2 x (mem_of_getElem? j1)
  have lks := (forall_mem_map (P := fun l => DQ Q (dLink l))).2 fun x m => (c.link vp (d2.req.2 x m) d3.1 (.ofNat p.q.lo) (.ofNat p.q.hi)).2
  have al := (c.link vp dc d3.1 (.ofNat p.q.lo) (.ofNat p.q.hi)).1
  obtain ⟨_, c2, c3, c4⟩ := dq_cell.1 dc
  have dr := (dq_draft.1 d1).2.1
  refine ⟨fun s => ?_, fun k => ⟨?_, fun y m => (pos_mem e1 y m).2 c dc d3.1 (d4 _ (mem_of_getElem? j2)) fun i a t a1 a2 a3 =>
    k _ ⟨(x, hx), mem_of_getElem? (getElem?_zip_eq_some.2 ⟨j1, j2⟩), i, a, t, a1, a2, a3, rfl⟩,
    (mem_cons.1 (mem_of_getElem? j4)).elim (· ▸ d5) (lks _)⟩⟩
  · simp only [dWit, dq_tup, forall_mem_cons, dq_ws, dq_dn, dq_dl, dq_row]
    exact ⟨⟨d3.1, al, (c.rest (lks _ (mem_of_getElem? j3))).1, nofun⟩, c2, trivial, trivial, s, nofun⟩
  · simp only [AllQ, forall_mem_cons]
    refine ⟨al, c3.2, by split; exact dr _ (by simp); exact c.zero, by split; exact dr _ (by simp); exact c.zero, ?_, nofun⟩
    cases e : x.fee with
    | none => exact c.h2 c.zero c.zero
    | some f => exact c.h2 (c4 f e).2 (c4 f e).1
theorem guard_ok {p : Prop} [Decidable p] {u} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h; split at h; assumption; cases h
theorem prove_mem {a : Arch W (Hs.S W)} {nk p sig fee n k st} (h : prove o P Hs a nk p sig fee n = some (k, st)) : ∃ an ws,
    a.ancs[n]? = some an ∧ p.wits o P nk an (a.find o P n) (Hs.build o (a.views.take n)) sig = some ws ∧
    let b := p.body o P Hs (P.x an.n) fee ws
    k = [(b, an.n, an.word o P)] ∧ ∀ s ∈ st, ∃ w ∈ ws, ∃ i, (R o P Hs box (.v (b.vpub o P (an.word o P) i)) (.v [] w.1)).isSome = true ∧
      .own (.v (b.vpub o P (an.word o P) i)) (.v [] w.1) ∈ st ∧
      (s = .own (.v (b.vpub o P (an.word o P) i)) (.v [] w.1) ∨ s = .own (.s (b.spub o P i)) (.s w.2)) := by
  obtain ⟨an, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ws, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, g, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨an, ws, e, e1, rfl, fun s m => ?_⟩
  obtain ⟨⟨w, i⟩, mw, m⟩ := mem_flatMap.1 m
  have u := all_eq_true.1 (guard_ok g) (w, i) mw
  dsimp only at u
  exact ⟨w, fst_mem_of_mem_zipIdx mw, i, u, mem_flatMap.2 ⟨_, mw, .head _⟩, (mem_cons.1 m).imp_right mem_singleton.1⟩
section
variable (c : Closed o Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) {p : Plan W} {nk an find hist sig ws}
  (h : p.wits o P nk an find hist sig = some ws)
include c pl vp h
/-- the body needs no word of the chain -/
theorem bodyQ (d : DQ Q (dPlan p)) (k : ∀ j, p.Key j → Q (nk j)) (x fee) : DQ Q (dBody (p.body o P Hs x fee ws)) := by
  have r := (dq_plan.1 d).2.1
  refine dq_body.2 ⟨r.req.1, ?_, fun g m => ?_⟩
  · simp only [Plan.body]; cases e : p.q.chg o P with
    | none => exact c.zero
    | some n => exact c.cm (c.chg r e fee)
  · obtain ⟨w, mw, m⟩ := mem_flatMap.1 (mem_of_mem_take m)
    obtain ⟨y, my, rfl⟩ := mem_map.1 m
    have := ((wits_mem h w mw).2.2.2 c vp d).2 k
    exact (c.pair vp pl (this.2.1 y my) (this.1 _ (by simp)) _).2
/-- a V witness is the job's words, the anchor's opening, the paths and the rows -/
theorem vwQ {w} (m : w ∈ ws) (own : OwnQ Q w.1) (a : AncQ Q an)
    (f : ∀ y ∈ w.1.pos, (y.leaf (val o) P w.1.rho w.1.e).1 = true → find (y.leaf (val o) P w.1.rho w.1.e).2 = some y.path → PathQ Q y.path)
    (r : (∀ y ∈ w.1.pos.map (·.key (val o) P w.1.e), Q y.2.1) → hist (w.1.pos.map (·.key (val o) P w.1.e)) = some w.1.hist →
      RowsQ Q w.1.hist) : DQ Q (dWit (.v [] w.1)) := by
  obtain ⟨⟨_, e1, e2, e3⟩, g, q, _⟩ := wits_mem h w m
  simp only [dWit, dq_tup, forall_mem_cons, dq_dl]
  exact ⟨nofun, dq_vw.2 ⟨own, by rw [e1, e2, e3]; exact a, fun y my => (q y my).elim
    (fun e => e ▸ fun _ m => eq_of_mem_replicate m ▸ c.zero) fun e => f y my e.1 e.2,
    r (forall_mem_map.2 fun y my => (c.pair vp pl (own.2.1 y my) c.zero _).1) g⟩, nofun⟩
end
theorem dq_job (c : Closed o Q) {x w} : DQ Q (dJob o x w) ↔ DQ Q (dFact (.v { x with anc := zero o })) ∧ OwnQ Q w := by
  simp only [dJob, dq_cons, dq_vw, OwnQ, forall_mem_map, c.zero]; simp [RowsQ]
theorem blkQ {b : Blk W} (h : DQ Q (dl dPack b)) : AllQ Q b.leaves ∧ ∀ g ∈ (b.view o P).pairs, Q g.2.1 ∧ Q g.2.2 := by
  have k : ∀ y ∈ b.flatten, _ := fun y m => let ⟨k, mk, m⟩ := mem_flatten.1 m; (dq_body.1 (dq_pack.1 (dq_dl.1 h k mk) y m).1).2
  refine ⟨fun x m => ?_, fun g m => let ⟨y, my, _, e⟩ := mem_view.1 m; (k y my).2 _ e⟩
  obtain ⟨y, my, m⟩ := mem_flatMap.1 m
  exact forall_mem_append.2 ⟨forall_mem_map.2 fun g m => ((k y my).2 g m).1, forall_mem_singleton.2 (k y my).1⟩ x m
/-- the words of an archive are those of its blocks -/
theorem archQ {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) :
    (∀ l ∈ (arch o P Hs ch).leaves, AllQ Q l) ∧ ViewQ Q (arch o P Hs ch).views := by
  induction ch with
  | nil => simp [arch, Arch.init, ViewQ, acts]
  | cons b ch ih =>
    have ih := ih fun b m => h b (.tail _ m)
    have k := blkQ (o := o) (P := P) (h b (.head _))
    rw [show arch o P Hs (b :: ch) = (arch o P Hs ch).push o P Hs b from rfl, Arch.push]; split
    · exact ih
    · simp only [ViewQ, acts, flatMap_append, forall_mem_append, flatMap_singleton, forall_mem_singleton, append_nil]
      exact ⟨⟨ih.1, k.1⟩, ih.2, k.2⟩
theorem Chain.recentQ {ch s k m} (c : Chain o P Hs ch s) (h : ∀ b ∈ ch.take (ch.length - k), DQ Q (dl dPack b)) (l : k ≤ m) :
    ∀ t ∈ (ChainCircuits.arch o P Hs ch).leaves.drop m, AllQ Q t := by
  rw [c.arch.2.2, leaves, ← map_drop, drop_reverse]
  exact forall_mem_map.2 fun b q => (blkQ (o := o) (P := P) (h b (take_subset_take_left _ (by omega) (mem_reverse.1 q)))).1
theorem mem_store {a : Arch W (Hs.S W)} {s} : s ∈ a.store o P Hs ↔ ∃ i l, s = .own (.d i l) .d ∧
    ((∃ x ∈ a.leaves.flatten, ∃ p, a.find o P a.views.length x = some p ∧ i = 3 * a.born P x ∧ l = x :: x :: p.map (·.2)) ∨
     (∃ j, (j, l) ∈ Hs.store o a.views ∧ i = 3 * j + 1) ∨ ∃ j < P.x a.views.length, i = 3 * j + 2 ∧ l = zero o :: zero o ::
      root o DomainTagNumber.nd P.lgE (((a.views.drop (j * P.E)).take P.E).map (·.root)) :: Hs.pub o a.views j) := by
  simp only [Arch.store, mem_append, mem_filterMap, mem_map, Option.map_eq_some_iff, mem_range]
  constructor
  · rintro ((⟨x, m, p, e, rfl⟩ | ⟨y, m, rfl⟩) | ⟨j, l, rfl⟩)
    · exact ⟨_, _, rfl, .inl ⟨x, m, p, e, rfl, rfl⟩⟩
    · exact ⟨_, _, rfl, .inr (.inl ⟨_, m, rfl⟩)⟩
    · exact ⟨_, _, rfl, .inr (.inr ⟨j, l, rfl, rfl⟩)⟩
  · rintro ⟨_, _, rfl, ⟨x, m, p, e, rfl, rfl⟩ | ⟨j, m, rfl⟩ | ⟨j, l, rfl, rfl⟩⟩
    · exact .inl (.inl ⟨x, m, p, e, rfl⟩)
    · exact .inl (.inr ⟨_, m, rfl⟩)
    · exact .inr ⟨j, l, rfl⟩
/-- the store is written from the blocks -/
theorem ArchOk.storeQ {a : Arch W (Hs.S W)} (c : Closed o Q) (pl : PubLaw o P Hs) (h : ArchOk o P Hs a)
    (lv : ∀ l ∈ a.leaves, AllQ Q l) (vw : ViewQ Q a.views) : ∀ s ∈ a.store o P Hs, ∃ i l, s = .own (.d i l) .d ∧ AllQ Q l := fun s m => by
  obtain ⟨i, l, e, k⟩ := mem_store.1 m
  refine ⟨i, l, e, ?_⟩
  rcases k with ⟨x, m, p, f, _, rfl⟩ | ⟨j, m, _⟩ | ⟨j, _, _, rfl⟩
  · obtain ⟨t, mt, m⟩ := mem_flatten.1 m
    exact forall_mem_cons.2 ⟨lv t mt x m, forall_mem_cons.2 ⟨lv t mt x m, forall_mem_map.2 (h.findQ c lv f)⟩⟩
  · exact pl.store c vw _ m
  · have r : AllQ Q (a.views.map (·.root)) := h.root ▸ forall_mem_map.2 fun l m => c.root _ _ (lv l m)
    simp only [AllQ, forall_mem_cons]
    exact ⟨c.zero, c.zero, c.root _ _ (forall_mem_map.2 fun v m => r _ (mem_map_of_mem (mem_of_mem_drop (mem_of_mem_take m)))),
      pl.pub c vw j⟩
end DevicePrivacy.LedgerRules.ChainCircuits
