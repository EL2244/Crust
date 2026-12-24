import LedgerRules.CoreGame
import LedgerRules.SafeKnow
import LedgerRules.SafeMeets
/-! The recursive design never shows a seed or a signing key: its duties on what is known, and game key on free terms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Key
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop}

theorem cl_dn {x} : (dn x : Doc W).Cl Q ↔ True := iff_true_intro cl_n
theorem cl_db {x} : (db x : Doc W).Cl Q ↔ True := iff_true_intro cl_n
theorem cl_n' {x} : (Doc.n x : Doc W).Cl Q ↔ True := iff_true_intro cl_n
theorem cl_dl {α} {f : α → Doc W} {l} : (dl f l).Cl Q ↔ ∀ a ∈ l, (f a).Cl Q := cl_map
macro "cl_simp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [cl_dn, cl_db, cl_n', cl_dl, cl_list, cl_ws,
  cl_cons, cl_w, cl_tup, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and,
  Option.mem_toList] $[$loc]?)
theorem cl_link {l} : (dLink l).Cl Q ↔ Q l.rk ∧ Q l.b ∧ Q l.rho := by unfold dLink; cl_simp
theorem cl_note {n} : (dNote n).Cl Q ↔ Q n.pk ∧ Q n.psi ∧ Q n.rcm := by unfold dNote; cl_simp
theorem cl_hd {h} : (dHd h).Cl Q ↔ Q h.lane ∧ (∀ x ∈ h.As, Q x) ∧ ∀ x ∈ h.memo, Q x := by unfold dHd; cl_simp
theorem cl_body {b} : (dBody b).Cl Q ↔ (dHd b.toHd).Cl Q ∧ Q b.cmF ∧ ∀ g ∈ b.pairs, Q g.1 ∧ Q g.2 := by unfold dBody; cl_simp
theorem cl_pack {k} : (dPack k).Cl Q ↔ ∀ y ∈ k, (dBody y.1).Cl Q ∧ Q y.2.2 := by
  refine cl_map.trans ?_; unfold dEnt; cl_simp
theorem cl_act {a} : (dAct a).Cl Q ↔ (dNote a.nt).Cl Q ∧ Q a.th ∧ ∀ r, a.vr = some r → (dRow r).Cl Q := by unfold dAct; cl_simp
theorem cl_fv {x} : (dFact (.v x)).Cl Q ↔ (Q x.anc ∧ Q x.Ap ∧ Q x.A ∧ Q x.u ∧ Q x.cmF) ∧ ∀ g ∈ x.g, Q g.2.1 ∧ Q g.2.2 := by
  unfold dFact; cl_simp
theorem cl_fs {x} : (dFact (.s x)).Cl Q ↔ Q x.A ∧ Q x.m ∧ Q x.Ap := by unfold dFact; cl_simp
theorem cl_cell {c} : (dCell c).Cl Q ↔ (∀ a ∈ c.acts, (dAct a).Cl Q) ∧ (∀ x ∈ c.blinds, Q x) ∧ (Q c.z ∧ Q c.rho) ∧
    ∀ f, c.fee = some f → Q f.1 ∧ Q f.2.1 := by unfold dCell; cl_simp
def QItem (Q : W → Prop) (y : Act W × W × HX W) : Prop := (dAct y.1).Cl Q ∧ Q y.2.1 ∧ Q y.2.2.1
theorem cl_draft {d} : (dDraft d).Cl Q ↔ (dHd d.hd).Cl Q ∧ (Q d.ck ∧ Q d.au ∧ Q d.tr ∧ Q d.gr ∧ Q d.rho ∧ Q d.chg) ∧
    (∀ x, d.rc = some x → Q x) ∧ ∀ a ∈ d.acts, ∀ y, a = some y → QItem Q y := by unfold dDraft QItem dHX; cl_simp
theorem cl_plan {p} : (dPlan p).Cl Q ↔ (dDraft p.dr).Cl Q ∧ (dSReq p.q).Cl Q ∧ (Q p.au ∧ Q p.tmp) ∧
    (∀ l ∈ p.hx, ∀ y ∈ l, Q y.1) ∧ (dLink p.prev).Cl Q := by unfold dPlan dHX; cl_simp
theorem cl_sreq {q} (h : (dSReq q).Cl Q) : (dHd q.hd).Cl Q ∧ ∀ c ∈ q.cells, (dCell c).Cl Q := by
  unfold dSReq at h; cl_simp at h; exact ⟨h.1, h.2.2.1⟩
/-- a position, less its path -/
def QPos (Q : W → Prop) (p : Pos W U Bool) : Prop := (Q p.o ∧ Q p.x ∧ Q p.z ∧ Q p.f ∧ Q p.t) ∧ (dRow p.row).Cl Q
def QWit (Q : W → Prop) (w : VWit W U Bool) : Prop :=
  (Q w.al ∧ Q w.rho ∧ Q w.tr ∧ Q w.gr ∧ Q w.kF) ∧ (∀ p ∈ w.pos, QPos Q p) ∧ (dLink w.prev).Cl Q

theorem q_ite {b : Prop} [Decidable b] {x y} (a : Q x) (d : Q y) : Q (if b then x else y) := by split <;> assumption
theorem q_opt {x : Option W} {d} (a : ∀ y, x = some y → Q y) (b : Q d) : Q (x.getD d) := by
  cases x with
  | none => exact b
  | some y => exact a y rfl
theorem q_getD {l : List W} {i d} (a : ∀ x ∈ l, Q x) (b : Q d) : Q (l.getD i d) :=
  List.getD_eq_getElem?_getD ▸ q_opt (fun y e => a y (List.mem_of_getElem? e)) b
theorem mem_chunks {α} {C x} : ∀ {c} {l k : List α}, k ∈ chunks C c l → x ∈ k → x ∈ l
  | 0, _, _, h, _ => nomatch h
  | _ + 1, _, _, h, g => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_of_mem_take g
    · exact List.mem_of_mem_drop (mem_chunks h g)
theorem mkCells_mem {co : Nat → W} {rho x1 fee c} : ∀ {ls : List (List (Act W × W × HX W))} {j s ow},
    c ∈ mkCells P co rho x1 fee j s ow ls → ∃ l ∈ ls, c.acts = l.map (·.1) ∧ (∀ b ∈ c.blinds, b ∈ l.map (·.2.1) ∨ ∃ i, b = co i) ∧
      (∃ j, c.z = co (8 * j + 5)) ∧ c.rho = rho ∧ ∀ f, c.fee = some f → fee = some f
  | [], _, _, _, h => nomatch h
  | l :: r, _, _, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨l, .head _, rfl, fun b m => (List.mem_append.1 m).imp_right fun m => let ⟨_, _, e⟩ := List.mem_map.1 m; ⟨_, e.symm⟩,
        ⟨_, rfl⟩, rfl, fun f e => (ite_some e).2⟩
    · obtain ⟨k, a, b⟩ := mkCells_mem h; exact ⟨k, .tail _ a, b⟩
variable (o) in
/-- the coins drawn when draft d is closed in order ord -/
def co3 (d : Draft W) (ord : List Nat) (i : Nat) : W :=
  o.H DomainTagNumber.co [d.ck, o.H DomainTagNumber.dig (d.rc.getD d.ck :: ord.map fun i : Nat => o.num i), (val o).n (.ofNat i)]
theorem close_dr {Au low ord p} {d : Draft W} (e : d.close o P Au low ord = some p) : p.dr = { d with hd.memo := [] } ∧
    p.q.hd.memo = d.hd.memo ∧ p.tmp = co3 o d ord 2 ∧ p.q.cells ≠ [] ∧ (∀ c ∈ p.q.cells, ∃ j, c.z = co3 o d ord (8 * j + 5)) ∧
    p.q.hd.As = p.q.cells.map fun c => (c.link o P p.au 0 (.ofNat p.q.cells.length)).cell (val o) P := by
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨lk, hl, e⟩ := e
  cases e
  refine ⟨rfl, rfl, rfl, fun e => ?_, fun c m => let ⟨_, _, _, _, z, _⟩ := mkCells_mem m; z, List.map_map⟩
  dsimp only at e; rw [e] at hl; cases hl
/-- the notes of a plan are made of clean words -/
def QMade (Q : W → Prop) (p : Plan W) : Prop := (∀ x ∈ p.q.hd.As, Q x) ∧
  (∀ c ∈ p.q.cells, (∀ a ∈ c.acts, (dAct a).Cl Q) ∧ ∀ f, c.fee = some f → Q f.1 ∧ Q f.2.1) ∧
  ∀ a ∈ p.dr.acts, ∀ y, a = some y → QItem Q y
theorem qmade {p} (a : (dPlan p).Cl Q) : QMade Q p :=
  let ⟨a1, a2, _⟩ := cl_plan.1 a
  ⟨(cl_hd.1 (cl_sreq a2).1).2.1, fun c m => let k := cl_cell.1 ((cl_sreq a2).2 c m); ⟨k.1, k.2.2.2⟩, (cl_draft.1 a1).2.2.2⟩
theorem prove_inv {X} {ar : Arch W X} {nk p sig fee n z} (e : prove o P Hs ar nk p sig fee n = some z) : ∃ an find hist ws,
    p.wits o P nk an find hist sig = some ws ∧ fee < UInt64.size ∧
    z.1 = [(p.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)] ∧ ∀ s ∈ z.2, ∃ w ∈ ws, ∃ k,
      s = .own (.v ((p.body o P Hs (P.x an.n) fee ws).vpub o P (an.word o P) k)) (.v [] w.1) ∨
      s = .own (.s ((p.body o P Hs (P.x an.n) fee ws).spub o P k)) (.s w.2) := by
  obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
  replace e := bind_some e; obtain ⟨ws, hw, e⟩ := e
  replace e := bind_some e; obtain ⟨_, g, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  cases e
  refine ⟨an, _, _, ws, hw, of_decide_eq_true (Bool.and_eq_true_iff.1 (guard_some.1 g)).1, rfl, fun s hs => ?_⟩
  obtain ⟨⟨w, k⟩, m, hs⟩ := List.mem_flatMap.1 hs
  exact ⟨w, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m), k, (List.mem_cons.1 hs).imp id List.mem_singleton.1⟩

/-- numbers, hashes under the tags of public words, the coins of a draft, and what the slots print may be public -/
structure Open (o : Ops W) (P : Par) (Hs : Hist) (Q : W → Prop) : Prop where
  H : ∀ t xs, t ≠ DomainTagNumber.key ∧ t ≠ DomainTagNumber.ck ∧ t ≠ DomainTagNumber.co ∧ t ≠ DomainTagNumber.al → Q (o.H t xs)
  co : ∀ a b, Q (o.H DomainTagNumber.co [a, b])
  al : ∀ z r, Q z → Q (o.H DomainTagNumber.al [z, r])
  num : ∀ k, Q (o.num k)
  nf : ∀ mk j, Q (Hs.Nf (val o) mk j)
  vt : P.vt.on = true → ∀ x e r, Q x → (dRow r).Cl Q → Q (P.vt.g (val o) x e r).1 ∧ Q (P.vt.g (val o) x e r).2

namespace Open
variable (h : Open o P Hs Q)
include h
theorem z : Q (zero o) := h.num _
theorem u {c x} (a : Q x) : Q (u (val o) P c x) := q_ite h.z a
theorem hash {t xs} (ht : t ≠ DomainTagNumber.key ∧ t ≠ DomainTagNumber.ck ∧ t ≠ DomainTagNumber.co ∧ t ≠ DomainTagNumber.al := by decide) : Q (o.H t xs) := h.H t xs ht
theorem hu (b : Hd W) : Q (b.u o) := q_ite h.z h.hash
theorem link {au lo hi} {c : Cell W} (a : (dCell c).Cl Q) : (dLink (c.link o P au lo hi)).Cl Q :=
  cl_link.2 ⟨h.hash, h.hash, (cl_cell.1 a).2.2.1.2⟩

theorem draft {live ks x q z d} (hk : ∀ a, Q (ks a).au ∧ Q (ks a).bl) (hi : ∀ y ∈ q.ins, (dNote y.2).Cl Q)
    (ho : ∀ y ∈ q.outs, Q y.1) (hc : Q q.chg) (hm : ∀ x ∈ q.memo, Q x) (e : draft o P live ks x q z = some d) :
    (dDraft { d with ck := zero o }).Cl Q ∧ d.rc = none ∧ ∃ v, d.ck = o.H DomainTagNumber.ck [(ks (0, 0)).hk, z, v] := by
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  have key : ∀ {gr} {f : W → Option (Draft W)}, (∀ g, gr = some g → Q g) → (gr >>= f) = some d → ∃ g, Q g ∧ f g = some d :=
    fun a e => let ⟨g, p, q⟩ := bind_some e; ⟨g, a g p, q⟩
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  obtain ⟨gr, hg, e⟩ : ∃ g, Q g ∧ _ := by
    split at e
    · exact key (fun g a => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a; exact h.hash) e
    · exact key (fun g a => by cases a; exact h.hu _) e
  cases e
  refine ⟨cl_draft.2 ⟨cl_hd.2 ⟨h.z, nofun, hm⟩, ⟨h.z, (hk _).1, h.co .., hg, h.hash, hc⟩, nofun,
    all_app (all_app (List.forall_mem_map.2 fun ⟨y, i⟩ hy _ e => ?_) (List.forall_mem_map.2 fun ⟨y, i⟩ hy _ e => ?_)) nofun⟩,
    rfl, _, rfl⟩
  · cases e
    exact ⟨cl_act.2 ⟨hi y (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy)), h.co .., nofun⟩, (hk _).2, h.z⟩
  · cases (ite_none e).2
    exact ⟨cl_act.2 ⟨cl_note.2 ⟨ho y (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy)), h.u h.hash, h.hash⟩,
      h.co .., nofun⟩, h.co .., h.co ..⟩

theorem close {low ord p} {d : Draft W} (a : (dDraft { d with ck := zero o }).Cl Q) (e : d.close o P box low ord = some p) :
    (dHd p.q.hd).Cl Q ∧ (Q (co3 o d ord 0) → QMade Q p) ∧
    ((∀ i, Q (co3 o d ord i)) → (dPlan { p with dr.ck := zero o }).Cl Q) := by
  obtain ⟨a1, a2, a3, a4⟩ := cl_draft.1 a
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨lk, hl, e⟩ := e
  cases e
  have it : ∀ l ∈ chunks P.C (P.cells d.hd.n.toNat) (ord.filterMap fun i => (d.acts[i]?).join), ∀ y ∈ l, QItem Q y := fun l hl y hy => by
    obtain ⟨i, _, e⟩ := List.mem_filterMap.1 (mem_chunks hl hy)
    exact a4 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)) y rfl
  generalize hc : mkCells P _ _ _ _ _ _ _ _ = cells at hl ⊢
  have cm : Q (co3 o d ord 0) → ∀ c ∈ cells, (∀ a ∈ c.acts, (dAct a).Cl Q) ∧ ∀ f, c.fee = some f → Q f.1 ∧ Q f.2.1 := fun g c m => by
    obtain ⟨l, ml, e, _, _, _, f⟩ := mkCells_mem (hc ▸ m)
    exact ⟨e ▸ List.forall_mem_map.2 fun y hy => (it l ml y hy).1,
      fun _ e => by cases f _ e; exact ⟨a2.2.2.2.2.2, q_opt a3 g⟩⟩
  obtain ⟨b1, b2, b3⟩ := cl_hd.1 a1
  have as : ∀ au lo hi, ∀ x ∈ (cells.map (·.link o P au lo hi)).map (·.cell (val o) P), Q x :=
    fun _ _ _ => List.forall_mem_map.2 fun _ _ => h.hash
  refine ⟨cl_hd.2 ⟨b1, as _ _ _, b3⟩, fun g => ⟨as _ _ _, cm g, a4⟩, fun g => ?_⟩
  have cc : ∀ c ∈ cells, (dCell c).Cl Q := fun c m => by
    obtain ⟨l, ml, _, b, ⟨_, z⟩, r, _⟩ := mkCells_mem (hc ▸ m)
    refine cl_cell.2 ⟨(cm (g 0) c m).1, fun x mx => ?_, ⟨z ▸ g _, r ▸ a2.2.2.2.2.1⟩, (cm (g 0) c m).2⟩
    rcases b x mx with b | ⟨i, rfl⟩
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 b; exact (it l ml y my).2.1
    · exact g i
  obtain ⟨c, mc, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl)
  have tau : ∀ {b : Bool} {s x}, (if b then some (box.au o s) else none) = some x → Q x :=
    fun e => by cases (ite_some e).2; exact h.hash
  refine cl_plan.2 ⟨cl_draft.2 ⟨cl_hd.2 ⟨b1, b2, nofun⟩, a2, a3, a4⟩, ?_, ⟨q_opt (fun _ => tau) a2.2.1, g 2⟩,
    List.forall_mem_map.2 fun l hl => List.forall_mem_map.2 fun y hy => (it l hl y hy).2.2, h.link (cc c mc)⟩
  unfold dSReq; cl_simp
  exact ⟨cl_hd.2 ⟨b1, as _ _ _, b3⟩, fun _ => tau, cc⟩

theorem shut {p : Plan W} (a : (dPlan p).Cl Q) : (dPlan (p.shut o)).Cl Q := by
  obtain ⟨a1, a2⟩ := cl_plan.1 a
  obtain ⟨b1, b2, b3, _⟩ := cl_draft.1 a1
  exact cl_plan.2 ⟨cl_draft.2 ⟨b1, ⟨h.z, a2.2.1.1, b2.2.2⟩, b3, nofun⟩, a2⟩

theorem made {p : Plan W} (a : QMade Q p) (f) : ∀ n ∈ p.outs ++ (p.q.chg o P).toList.map (atFee · f), (dNote n).Cl Q := by
  refine all_app (fun n hn => ?_) (List.forall_mem_map.2 fun n hn => ?_)
  · unfold Plan.outs at hn
    split at hn
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨c, mc, mx⟩ := List.mem_flatMap.1 (List.mem_filter.1 hx).1
      exact (cl_act.1 ((a.2.1 c mc).1 x mx)).1
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hn
      obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases (ite_none e2).2
      exact (cl_act.1 (a.2.2 x hx y e1).1).1
  · obtain ⟨f, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hn)
    obtain ⟨c, p, s⟩ := Option.bind_eq_some_iff.1 e
    have := (a.2.1 c (List.mem_of_getLast? p)).2 f s
    exact cl_note.2 ⟨this.1, h.u (q_getD a.1 h.z), this.2⟩

theorem noRow : (dRow (noRow o P)).Cl Q := by
  unfold dRow dPath ChainCircuits.noRow; cl_simp
  exact ⟨fun _ a => List.eq_of_mem_replicate a ▸ h.z, fun _ a => List.eq_of_mem_replicate a ▸ h.z⟩

theorem pos {au e nk hx find ps} {c : Cell W} (a : (dCell c).Cl Q) (hk : ∀ j, Q (nk j)) (b : ∀ y ∈ hx, Q y.1)
    (s : c.pos o P au e nk hx find = some ps) : ∀ p ∈ ps, QPos Q p := by
  intro p hp
  obtain ⟨⟨bl, i⟩, _, s⟩ := mapM_mem s p hp
  have fin : ∀ {p0 : Pos W U Bool} {b : Bool} {f : Option (Path W Bool)},
      (if b then f.map ({ p0 with path := · }) else some p0) = some p → QPos Q p0 → QPos Q p := fun s t => by
    split at s
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 s; exact t
    · cases s; exact t
  refine fin s ?_
  split
  · rename_i x y ex ey
    obtain ⟨n, t, r⟩ := cl_act.1 ((cl_cell.1 a).1 x (List.mem_of_getElem? ex))
    obtain ⟨_, n2, n3⟩ := cl_note.1 n
    refine ⟨⟨h.hash, q_ite (hk _) (b y (List.mem_of_getElem? ey)), t, q_ite n2 h.hash, q_ite n3 h.z⟩, ?_⟩
    cases v : x.vr with
    | none => exact h.noRow
    | some w => exact r w v
  · exact ⟨⟨h.hash, h.z, h.z, h.z, h.z⟩, h.noRow⟩

theorem wits {p : Plan W} {nk an find hist sig ws} (a : (dPlan p).Cl Q) (hk : ∀ j, Q (nk j))
    (e : p.wits o P nk an find hist sig = some ws) : ∀ w ∈ ws, QWit Q w.1 := by
  obtain ⟨a1, a2, _, a4, a5⟩ := cl_plan.1 a
  intro w hw
  obtain ⟨⟨⟨c, hx, lk, pv⟩, i⟩, m, e⟩ := mapM_mem e w hw
  obtain ⟨mc, m⟩ := List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m))
  obtain ⟨mx, m⟩ := List.of_mem_zip m
  have cc := (cl_sreq a2).2 c mc
  replace e := bind_some e; obtain ⟨ps, s, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  cases e
  have d := (cl_draft.1 a1).2.1
  refine ⟨⟨h.al _ _ (cl_cell.1 cc).2.2.1.1, (cl_cell.1 cc).2.2.1.2, q_ite d.2.2.1 h.z, q_ite d.2.2.2.1 h.z, h.hash⟩, h.pos cc hk (a4 hx mx) s, ?_⟩
  rcases List.mem_cons.1 (List.of_mem_zip m).2 with rfl | m
  · exact a5
  · obtain ⟨c', mc', rfl⟩ := List.mem_map.1 m; exact h.link ((cl_sreq a2).2 c' mc')

theorem body {p : Plan W} {x fee ws} (a : (dHd p.q.hd).Cl Q) (b : P.vt.on = true → ∀ w ∈ ws, QWit Q w.1) :
    (dBody (p.body o P Hs x fee ws)).Cl Q := by
  refine cl_body.2 ⟨a, q_opt (fun y e => ?_) h.z, fun g hg => ?_⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact h.hash
  · obtain ⟨w, mw, m⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hg)
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    have v := fun on => h.vt on _ w.1.e _ ((b on w mw).2.1 y my).1.1 ((b on w mw).2.1 y my).2
    have s : ∀ {a b}, (P.vt.on = true → Q a) → Q b → Q ((val o).sel (y.isV (val o) P) a b) := fun f g => by
      unfold Pos.isV; split
      · exact q_ite (f ‹_›) g
      · exact g
    exact ⟨q_ite (h.nf ..) (s (fun on => (v on).1) h.hash), q_ite (h.nf ..) (s (fun on => (v on).2) (h.H _ _ (by split <;> decide)))⟩

theorem vpub {b : Body W} {anc} (a : (dBody b).Cl Q) (c : Q anc) (k) : (dFact (.v (b.vpub o P anc k))).Cl Q := by
  obtain ⟨a1, a2, a3⟩ := cl_body.1 a
  have s := (cl_hd.1 a1).2.1
  refine cl_fv.2 ⟨⟨c, q_getD s h.z, q_getD s h.z, h.hu _, q_ite a2 h.z⟩, List.forall_mem_map.2 fun i _ => ?_⟩
  split
  · exact a3 _ (List.mem_of_getElem? ‹_›)
  · exact ⟨h.z, h.z⟩
theorem spub {b : Body W} (a : (dBody b).Cl Q) (k) : (dFact (.s (b.spub o P k))).Cl Q :=
  have s := (cl_hd.1 (cl_body.1 a).1).2.1
  cl_fs.2 ⟨q_getD s h.z, h.hash, q_getD s h.z⟩

theorem prove {X} {ar : Arch W X} {nk p sig fee n z} (a : (dHd p.q.hd).Cl Q) (hk : ∀ j, Q (nk j))
    (v : P.vt.on = true → (dPlan p).Cl Q) (e : prove o P Hs ar nk p sig fee n = some z) : (dPack z.1).Cl Q ∧ ∀ s ∈ z.2,
      (∃ x w, s = .own (.v x) (.v [] w) ∧ (dFact (.v x)).Cl Q ∧ ((dPlan p).Cl Q → QWit Q w)) ∨
      ∃ x w, s = .own (.s x) w ∧ (dFact (.s x)).Cl Q := by
  obtain ⟨an, _, _, ws, hw, _, e1, e2⟩ := prove_inv e
  have b := h.body (x := P.x an.n) (fee := fee) a fun on => h.wits (v on) hk hw
  refine ⟨e1 ▸ cl_pack.2 (all_one ⟨b, h.hash⟩), fun s hs => ?_⟩
  obtain ⟨w, m, k, e | e⟩ := e2 s hs
  · exact .inl ⟨_, _, e, h.vpub b h.hash k, fun a => h.wits a hk hw w m⟩
  · exact .inr ⟨_, _, e, h.spub b k⟩

theorem job {x w} (a : (dFact (.v x)).Cl Q) (b : QWit Q w) : (dJob o x w).Cl Q := by
  obtain ⟨a1, a2⟩ := cl_fv.1 a
  refine cl_cons.2 ⟨cl_fv.2 ⟨⟨h.z, a1.2⟩, a2⟩, ?_⟩
  unfold dVW; cl_simp
  refine ⟨⟨h.z, h.z, h.z, b.1⟩, List.forall_mem_map.2 fun p hp => ?_, b.2.2⟩
  unfold dPos dPath; cl_simp; exact b.2.1 p hp

theorem agg {X} {ar : Arch W X} {op ks z} (a : ∀ k ∈ ks, (dPack k).Cl Q) (e : agg o P ar op ks = some z) : (dPack z.1).Cl Q := by
  unfold ChainCircuits.agg at e
  split at e
  · cases (ite_some e).2
    exact cl_pack.2 fun y hy => let ⟨k, p, q⟩ := List.mem_flatten.1 hy; cl_pack.1 (a k p) y q
  · cases e; exact cl_pack.2 fun y hy => cl_pack.1 (a _ List.mem_cons_self) y (List.mem_filter.1 hy).1
  · replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e
    exact cl_pack.2 (List.forall_mem_map.2 fun y hy => ⟨(cl_pack.1 (a _ List.mem_cons_self) y hy).1, h.hash⟩)
  · cases e

omit h in
theorem post (_ : Open o P Hs Q) {op ps f} (a : Q op.1) (b : ∀ f ∈ ps, (dFact f).Cl Q) (e : postF o P op ps = some f) : (dFact f).Cl Q := by
  unfold postF at e
  split at e
  · split at e <;> cases e
    obtain ⟨p, q⟩ := cl_fv.1 (b _ List.mem_cons_self)
    exact cl_fv.2 ⟨⟨a, p.2⟩, q⟩
  · cases e

variable {low ar}
theorem sign {sd s z} (e : (coreAt o P Hs low ar).sign sd s = some z) : ClSigs Q z.2 := by
  cases (ite_some e).2
  intro y hy
  dsimp only at hy
  split at hy
  · cases List.mem_singleton.1 hy; exact ⟨h.hash, h.hash⟩
  · cases hy
theorem proveC {ks dk ch pl ss hs f d co z} (a : (dHd pl.q.hd).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk)
    (v : P.vt.on = true → (dPlan pl).Cl Q) (e : (coreAt o P Hs low ar).prove ks dk ch pl ss hs f d co = some z) :
    (dPack z.1).Cl Q ∧ ClSteps (c := coreAt o P Hs low ar) Q z.2.1 ∧ Doc.Cl Q .nil := by
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨b, c⟩ := h.prove a hk v e'
  refine ⟨b, fun s hs => ?_, cl_nil⟩
  rcases c s hs with ⟨_, _, rfl, g, _⟩ | ⟨_, _, rfl, g⟩ <;> exact g
theorem claims {k : Pack W} (a : (dPack k).Cl Q) : ∀ f ∈ k.facts o P, (dFact f).Cl Q := fun f hf => by
  obtain ⟨y, my, m⟩ := List.mem_flatMap.1 hf
  obtain ⟨j, _, m⟩ := List.mem_flatMap.1 m
  obtain ⟨b, c⟩ := cl_pack.1 a y my
  rcases List.mem_append.1 m with m | m <;> split at m <;> first | cases List.mem_singleton.1 m | cases m
  · exact h.vpub b c j
  · exact h.spub b j
theorem jobC {ks ch pl ss f d} (a : (dPlan pl).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) :
    ((coreAt o P Hs low ar).job ks ch pl ss f d).1.Cl Q := by
  refine cl_dl.2 fun s hs => ?_
  generalize e : ChainCircuits.prove o P Hs _ _ pl _ _ _ = y at hs
  cases y with
  | none => cases hs
  | some y =>
    rcases (h.prove (cl_sreq (cl_plan.1 a).2.1).1 hk (fun _ => a) e).2 s hs with ⟨_, _, rfl, g, k⟩ | ⟨_, _, rfl, _⟩
    · exact h.job g (k a)
    · exact cl_nil
theorem aggC {ch op ks co z} (a : ∀ k ∈ ks, (dPack k).Cl Q) (e : (coreAt o P Hs low ar).agg ch op ks co = some z) :
    (dPack z.1).Cl Q := by
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact cl_pack.2 fun x hx => cl_pack.1 (h.agg a e') x (List.mem_mergeSort.1 hx)

/-- the recursive design meets the duties, for any source of public data -/
theorem duty {E : Env W} (kn : ∀ K x, (∀ k ∈ K, Q k) → E.knows K x = true → Q x) (co : ∀ t i, Q (E.coin t i))
    (me : ∀ t i, Q (E.memo t i)) (ns : ∀ k, Q (E.nseed k)) (ky : ∀ x r j, Q (key o x r j))
    (ck : ∀ xs, Q (o.H DomainTagNumber.ck xs) ∧ Q (o.H DomainTagNumber.co xs)) : Duty (coreAt o P Hs low ar) E Q where
  knows := kn
  coin := co
  memo := me
  nseed := ns
  pk _ := h.hash
  pak _ := cl_ws.2 (by cl_simp; exact ⟨h.hash, ky ..⟩)
  host _ := cl_ws.2 (by cl_simp; exact ⟨h.hash, ky .., ky .., ky ..⟩)
  disk0 := cl_nil
  part p _ ch q c z _ _ hq _ e := by
    obtain ⟨pl, e, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨d, e1, e2⟩ := Option.bind_eq_some_iff.1 ‹_ = some pl›
    obtain ⟨a, _, v, k⟩ := h.draft (fun _ => ⟨h.hash, ky ..⟩) (fun y hy => hq.1 _ (List.mem_map_of_mem hy))
      (fun y hy => (hq.2.1 y hy).1) hq.2.2.1 hq.2.2.2 e1
    obtain ⟨b1, b2⟩ := cl_plan.1 ((h.close a e2).2.2 fun _ => (ck _).2)
    obtain ⟨c1, c2, c3⟩ := cl_draft.1 b1
    exact ⟨cl_plan.2 ⟨cl_draft.2 ⟨c1, ⟨(close_dr e2).1 ▸ k ▸ (ck _).1, c2.2⟩, c3⟩, b2⟩, cl_nil, cl_nil⟩
  join pl ps od pl' a _ e := by
    obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 (ite_some e).2
    obtain ⟨a1, a2, _⟩ := cl_plan.1 a
    obtain ⟨b1, b2, b3⟩ := cl_draft.1 a1
    refine (h.shut ((h.close (cl_draft.2 ?_) e').2.2 fun _ => (ck _).2) :)
    exact ⟨cl_hd.2 ⟨(cl_hd.1 b1).1, (cl_hd.1 b1).2.1, (cl_hd.1 (cl_sreq a2).1).2.2⟩, ⟨h.z, b2.2⟩, b3⟩
  close _ _ _ a := a
  sreq _ _ a := (cl_plan.1 a).2.1
  sign _ _ _ _ e := h.sign e
  made _ f a := h.made (qmade a) f
  prove _ _ _ _ _ _ _ _ _ _ _ _ a _ _ e := h.proveC (cl_sreq (cl_plan.1 a).2.1).1 (fun _ => ky ..) (fun _ => a) e
  post op ps f a b e := h.post (cl_w.1 (cl_cons.1 a).1) b e
  claims _ a := h.claims a
  job _ _ _ _ _ _ _ a _ := ⟨h.jobC a fun _ => ky .., nofun⟩
  agg _ _ _ _ _ _ a e := h.aggC a e
  mkBlk _ _ _ a := cl_dl.2 fun k m => a k (List.mem_mergeSort.1 m)
  ask _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩
  serve _ _ _ _ _ _ e := nomatch e
  absorb _ _ _ _ _ _ _ := cl_nil
  accept _ _ _ _ _ _ _ _ _ := cl_nil
end Open

/-- all terms but the seed and the signing key of party p -/
def Pub (p : Nat) (x : Term) : Prop := x ≠ .seed p ∧ x ≠ .h DomainTagNumber.key (.ofList [.seed p])
theorem pub_known {p K x} (h : ∀ k ∈ K, Pub p k) (e : Term.known K x = true) : Pub p x := by
  have s : K.contains (.seed p) = false := Bool.eq_false_iff.2 fun a => (h _ (List.contains_iff_mem.1 a)).1 rfl
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · exact nomatch s.symm.trans e
  · simp only [Term.known, Term.built, Term.ofList, s, Bool.false_and, Bool.or_false] at e
    exact (h _ (List.contains_iff_mem.1 e)).2 rfl
theorem pub_h {lt p t xs} (ht : t ≠ DomainTagNumber.key) : Pub p ((symOps lt).H t xs) := ⟨nofun, fun e => ht (by injection e)⟩
theorem pub_num {p k} : Pub p (.num k) := ⟨nofun, nofun⟩
theorem open_hGap (lt p) (hv : P.vt.on = false) (two K) : Open (symOps lt) P (hGap P two K) (Pub p) where
  H _ _ t := pub_h t.1
  co _ _ := pub_h (lt := lt) (t := DomainTagNumber.co) (by decide)
  al _ _ _ := pub_h (lt := lt) (t := DomainTagNumber.al) (by decide)
  num _ := pub_num
  nf _ _ := pub_h (lt := lt) (t := DomainTagNumber.nf) (by decide)
  vt on := nomatch hv.symm.trans on

/-- On free terms, for every history and virtual slot that prints public words only: the coalition never knows an
    honest signing key, accounts have distinct payment keys, parties distinct verification keys. -/
theorem key_K {lt accts roles low ar mde} (op : ∀ p, Open (symOps lt) P Hs (Pub p))
    {ms : List (Move (coreAt (symOps lt) P Hs low ar))} {w} (r : run (symEnv accts roles lt) (World.start _) ms = some w) :
    win mde (symEnv accts roles lt) w .key = false := win_false fun t n _ => by
  rw [Bool.eq_false_iff]
  simp only [winAt, ne_eq, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  rintro ⟨_, a, _, ⟨nb, k⟩ | ⟨b, _, ⟨ne, e⟩ | ⟨ne, e⟩⟩⟩
  · have D := (op a.1).duty (E := symEnv accts roles lt) (low := low) (ar := ar) (fun _ _ => pub_known)
      (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ => ⟨nofun, nofun⟩) (fun _ => ⟨nofun, nofun⟩) (fun _ _ _ => ⟨nofun, nofun⟩)
      fun _ => ⟨pub_h (by decide), pub_h (by decide)⟩
    have c := run_clean D r fun p hp => ⟨fun e => nb (by injection e with e; exact e ▸ hp), nofun⟩
    exact (pub_known c.K k).2 rfl
  · have e : Term.h _ (.cons _ (.cons (.h _ (.cons (.h _ (.cons (.h _ (.cons (.seed a.1) _)) (.cons _ (.cons (.num a.2) _)))) _)) _)) =
      .h _ (.cons _ (.cons (.h _ (.cons (.h _ (.cons (.h _ (.cons (.seed b.1) _)) (.cons _ (.cons (.num b.2) _)))) _)) _)) := e
    simp only [Term.h.injEq, Term.cons.injEq, Term.seed.injEq, Term.num.injEq, Int.natCast_inj] at e
    exact ne (Prod.ext (by tauto) (by tauto))
  · have e : Term.h _ (.cons (.h _ (.cons (.seed a.1) _)) _) = .h _ (.cons (.h _ (.cons (.seed b.1) _)) _) := e
    simp only [Term.h.injEq, Term.cons.injEq, Term.seed.injEq] at e
    exact ne (by tauto)

theorem meets_key' (P : Par) (hv : P.vt.on = false) (two K mde) : Solo (design P two K) mde .key := fun lt _ _ _ _ _ r =>
  key_K (fun p => open_hGap lt p hv two K) r
theorem meets_key (P : Par) (hv : P.vt = .empty) (two K mde) : Solo (design P two K) mde .key :=
  meets_key' P (by rw [hv]; rfl) two K mde
end LedgerRules.ChainCircuits.Key
#print axioms LedgerRules.ChainCircuits.Key.meets_key
