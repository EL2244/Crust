import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.LedgerRules.TxidOrderDevice
import LedgerRules.SafeKnow
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Honest code writes the account word au only into the fields au of a plan. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace DevicePrivacy.LedgerRules.Criterion.AccountWord
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop}
theorem cl_dn {x} : (dn x : Doc W).Cl Q ↔ True := iff_true_intro cl_n
theorem cl_db {x} : (db x : Doc W).Cl Q ↔ True := iff_true_intro cl_n
theorem cl_n' {x} : (Doc.n x : Doc W).Cl Q ↔ True := iff_true_intro cl_n
theorem cl_dl {α} {f : α → Doc W} {l} : (dl f l).Cl Q ↔ ∀ a ∈ l, (f a).Cl Q := cl_map
local macro "cls" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [cl_dn, cl_db, cl_n', cl_dl, cl_list, cl_ws,
  cl_cons, cl_w, cl_tup, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and,
  Option.mem_toList] $[$loc]?)
theorem cl_link {l} : (dLink l).Cl Q ↔ Q l.rk ∧ Q l.b ∧ Q l.rho := by unfold dLink; cls
theorem cl_note {n} : (dNote n).Cl Q ↔ Q n.pk ∧ Q n.psi ∧ Q n.rcm := by unfold dNote; cls
theorem cl_hd {h} : (dHd h).Cl Q ↔ Q h.lane ∧ (∀ x ∈ h.As, Q x) ∧ ∀ x ∈ h.memo, Q x := by unfold dHd; cls
theorem cl_body {b} : (dBody b).Cl Q ↔ (dHd b.toHd).Cl Q ∧ Q b.cmF ∧ ∀ g ∈ b.pairs, Q g.1 ∧ Q g.2 := by unfold dBody; cls
theorem cl_pack {k} : (dPack k).Cl Q ↔ ∀ y ∈ k, (dBody y.1).Cl Q ∧ Q y.2.2 := by
  refine cl_map.trans ?_; unfold dEnt; cls
theorem cl_act {a} : (dAct a).Cl Q ↔ (dNote a.nt).Cl Q ∧ Q a.th ∧ ∀ r, a.vr = some r → (dRow r).Cl Q := by unfold dAct; cls
theorem cl_fv {x} : (dFact (.v x)).Cl Q ↔ (Q x.anc ∧ Q x.Ap ∧ Q x.A ∧ Q x.u ∧ Q x.cmF) ∧ ∀ g ∈ x.g, Q g.2.1 ∧ Q g.2.2 := by
  unfold dFact; cls
theorem cl_cell {c} : (dCell c).Cl Q ↔ (∀ a ∈ c.acts, (dAct a).Cl Q) ∧ (∀ x ∈ c.blinds, Q x) ∧ (Q c.z ∧ Q c.rho) ∧
    ∀ f, c.fee = some f → Q f.1 ∧ Q f.2.1 := by unfold dCell; cls
def QItem (Q : W → Prop) (y : Act W × W × HX W) : Prop := (dAct y.1).Cl Q ∧ Q y.2.1 ∧ Q y.2.2.1
/-- a draft and a plan, less au -/
def QD (Q : W → Prop) (d : Draft W) : Prop := (dHd d.hd).Cl Q ∧ (Q d.ck ∧ Q d.tr ∧ Q d.gr ∧ Q d.rho ∧ Q d.chg) ∧
    (∀ x, d.rc = some x → Q x) ∧ ∀ a ∈ d.acts, ∀ y, a = some y → QItem Q y
def QP (Q : W → Prop) (p : Plan W) : Prop := QD Q p.dr ∧ (dSReq p.q).Cl Q ∧ Q p.tmp ∧ (∀ l ∈ p.hx, ∀ y ∈ l, Q y.1) ∧ (dLink p.prev).Cl Q
theorem QP.plan {p} (a : QP Q p) (b : Q p.au) (c : Q p.dr.au) : (dPlan p).Cl Q := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩ := a
  unfold dPlan dDraft dHX; cls; exact ⟨⟨a1, ⟨a2.1, c, a2.2⟩, a3, a4⟩, a5, ⟨b, a6⟩, a7⟩
theorem cl_sreq {q} (h : (dSReq q).Cl Q) : (dHd q.hd).Cl Q ∧ ∀ c ∈ q.cells, (dCell c).Cl Q := by
  unfold dSReq at h; cls at h; exact ⟨h.1, h.2.2.1⟩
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
theorem zi {α} {l : List α} {x i} (m : (x, i) ∈ l.zipIdx) : x ∈ l := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m)
theorem mem_chunks {α} {C x} : ∀ {c} {l k : List α}, k ∈ chunks C c l → x ∈ k → x ∈ l
  | 0, _, _, h, _ => nomatch h
  | _ + 1, _, _, h, g => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_of_mem_take g
    · exact List.mem_of_mem_drop (mem_chunks h g)
theorem mkCells_cl {co : Nat → W} {rho x1 fee} (hc : ∀ i, Q (co i)) (hr : Q rho) (hf : ∀ f, fee = some f → Q f.1 ∧ Q f.2.1) :
    ∀ (ls : List (List (Act W × W × HX W))) j s ow, (∀ l ∈ ls, ∀ y ∈ l, QItem Q y) →
      ∀ c ∈ mkCells P co rho x1 fee j s ow ls, (dCell c).Cl Q
  | [], _, _, _, _ => nofun
  | l :: r, _, _, _, h => by
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 h
    refine List.forall_mem_cons.2 ⟨cl_cell.2 ⟨List.forall_mem_map.2 fun y hy => (a y hy).1,
      all_app (List.forall_mem_map.2 fun y hy => (a y hy).2.1) (List.forall_mem_map.2 fun _ _ => hc _), ⟨hc _, hr⟩,
      fun f e => hf f (ite_some e).2⟩, mkCells_cl hc hr hf r _ _ _ b⟩
structure Op (o : Ops W) (P : Par) (Hs : Hist) (Q : W → Prop) : Prop where
  H : ∀ t xs, t ≠ DomainTagNumber.key ∧ t ≠ 0 → Q (o.H t xs)
  tau : ∀ xs, Q (box.au o (o.H DomainTagNumber.co xs))
  num : ∀ k, Q (o.num k)
  nf : ∀ mk j, Q (Hs.Nf (val o) mk j)
  vt : P.vt.on = false
namespace Op
variable (h : Op o P Hs Q)
include h
theorem z : Q (zero o) := h.num _
theorem u {c x} (a : Q x) : Q (u (val o) P c x) := q_ite h.z a
theorem hash {t xs} (ht : t ≠ DomainTagNumber.key ∧ t ≠ 0 := by decide) : Q (o.H t xs) := h.H t xs ht
theorem hu (b : Hd W) : Q (b.u o) := q_ite h.z h.hash
theorem link {au lo hi} {c : Cell W} (a : (dCell c).Cl Q) : (dLink (c.link o P au lo hi)).Cl Q :=
  cl_link.2 ⟨h.hash, h.hash, (cl_cell.1 a).2.2.1.2⟩
theorem draft {live ks x q z d} (hk : ∀ a, Q (ks a).bl) (hi : ∀ y ∈ q.ins, (dNote y.2).Cl Q)
    (ho : ∀ y ∈ q.outs, Q y.1) (hc : Q q.chg) (hm : ∀ x ∈ q.memo, Q x) (e : draft o P live ks x q z = some d) :
    QD Q d ∧ d.au = (ks (0, 0)).au := by
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  have key : ∀ {gr} {f : W → Option (Draft W)}, (∀ g, gr = some g → Q g) → (gr >>= f) = some d → ∃ g, Q g ∧ f g = some d :=
    fun a e => let ⟨g, p, q⟩ := bind_some e; ⟨g, a g p, q⟩
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  obtain ⟨gr, hg, e⟩ : ∃ g, Q g ∧ _ := by
    split at e
    · exact key (fun g a => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a; exact h.hash) e
    · exact key (fun g a => by cases a; exact h.hu _) e
  cases e
  refine ⟨⟨cl_hd.2 ⟨h.z, nofun, hm⟩, ⟨h.hash, h.hash, hg, h.hash, hc⟩, nofun,
    all_app (all_app (List.forall_mem_map.2 fun ⟨y, i⟩ hy _ e => ?_) (List.forall_mem_map.2 fun ⟨y, i⟩ hy _ e => ?_)) nofun⟩, rfl⟩
  · cases e; exact ⟨cl_act.2 ⟨hi y (zi hy), h.hash, nofun⟩, hk _, h.z⟩
  · cases (ite_none e).2
    exact ⟨cl_act.2 ⟨cl_note.2 ⟨ho y (zi hy), h.u h.hash, h.hash⟩, h.hash, nofun⟩, h.hash, h.hash⟩
theorem close {low ord p} {d : Draft W} (a : QD Q d) (e : d.close o P box low ord = some p) :
    QP Q p ∧ p.dr.au = d.au ∧ (p.au = box.au o p.tmp ∧ Q p.au ∨ p.au = d.au ∧ d.acts ≠ []) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨lk, hl, e⟩ := e
  cases e
  have it : ∀ l ∈ chunks P.C (P.cells d.hd.n.toNat) (ord.filterMap fun i => (d.acts[i]?).join), ∀ y ∈ l, QItem Q y := fun l hl y hy => by
    obtain ⟨i, _, e⟩ := List.mem_filterMap.1 (mem_chunks hl hy)
    exact a4 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)) y rfl
  generalize hc : mkCells P _ _ _ _ _ _ _ _ = cells at hl ⊢
  have cc : ∀ c ∈ cells, (dCell c).Cl Q := hc ▸ mkCells_cl (fun _ => h.hash) a2.2.2.2.1
    (fun f e => by cases e; exact ⟨a2.2.2.2.2, q_opt a3 h.hash⟩) _ _ _ _ it
  obtain ⟨c, mc, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl)
  obtain ⟨b1, b2, b3⟩ := cl_hd.1 a1
  refine ⟨⟨⟨cl_hd.2 ⟨b1, b2, nofun⟩, a2, a3, a4⟩, ?_, h.hash,
    List.forall_mem_map.2 fun l hl => List.forall_mem_map.2 fun y hy => (it l hl y hy).2.2, h.link (cc c mc)⟩, rfl, ?_⟩
  · unfold dSReq; cls
    exact ⟨cl_hd.2 ⟨b1, List.forall_mem_map.2 fun _ _ => h.hash, b3⟩, fun _ e => by cases (ite_some e).2; exact h.tau _, cc⟩
  · dsimp only; split
    · exact .inl ⟨rfl, h.tau _⟩
    · next n => exact .inr ⟨rfl, fun e => n (by simp [e])⟩
theorem shut {p : Plan W} (a : QP Q p) : QP Q (p.shut o) := ⟨⟨a.1.1, ⟨h.z, a.1.2.1.2⟩, a.1.2.2.1, nofun⟩, a.2⟩
theorem made {p : Plan W} (a : QP Q p) (f) : ∀ n ∈ p.outs ++ (p.q.chg o P).toList.map (atFee · f), (dNote n).Cl Q := by
  have a2 := cl_sreq a.2.1
  refine all_app (fun n hn => ?_) (List.forall_mem_map.2 fun n hn => ?_)
  · unfold Plan.outs at hn
    split at hn
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨c, mc, mx⟩ := List.mem_flatMap.1 (List.mem_filter.1 hx).1
      exact (cl_act.1 ((cl_cell.1 (a2.2 c mc)).1 x mx)).1
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hn
      obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases (ite_none e2).2
      exact (cl_act.1 (a.1.2.2.2 x hx y e1).1).1
  · obtain ⟨f, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hn)
    obtain ⟨c, p, s⟩ := Option.bind_eq_some_iff.1 e
    have := (cl_cell.1 (a2.2 c (List.mem_of_getLast? p))).2.2.2 f s
    exact cl_note.2 ⟨this.1, h.u (q_getD (cl_hd.1 a2.1).2.1 h.z), this.2⟩
theorem noRow : (dRow (noRow o P)).Cl Q := by
  unfold dRow dPath ChainCircuits.noRow; cls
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
theorem wits {p : Plan W} {nk an find hist sig ws} (a : QP Q p) (hk : ∀ j, Q (nk j))
    (e : p.wits o P nk an find hist sig = some ws) : ∀ w ∈ ws, QWit Q w.1 := by
  obtain ⟨a1, a2, _, a4, a5⟩ := a
  intro w hw
  obtain ⟨⟨⟨c, hx, lk, pv⟩, i⟩, m, e⟩ := mapM_mem e w hw
  obtain ⟨mc, m⟩ := List.of_mem_zip (zi m)
  obtain ⟨mx, m⟩ := List.of_mem_zip m
  have cc := (cl_sreq a2).2 c mc
  replace e := bind_some e; obtain ⟨ps, s, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  cases e
  have d := a1.2.1
  refine ⟨⟨h.hash, (cl_cell.1 cc).2.2.1.2, q_ite d.2.1 h.z, q_ite d.2.2.1 h.z, h.hash⟩, h.pos cc hk (a4 hx mx) s, ?_⟩
  rcases List.mem_cons.1 (List.of_mem_zip m).2 with rfl | m
  · exact a5
  · obtain ⟨c', mc', rfl⟩ := List.mem_map.1 m; exact h.link ((cl_sreq a2).2 c' mc')
theorem body {p : Plan W} {x fee ws} (a : QP Q p) : (dBody (p.body o P Hs x fee ws)).Cl Q := by
  refine cl_body.2 ⟨(cl_sreq a.2.1).1, q_opt (fun y e => ?_) h.z, fun g hg => ?_⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact h.hash
  · obtain ⟨w, mw, m⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hg)
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    have v : y.isV (val o) P = false := by rw [Pos.isV, h.vt]; rfl
    simp only [Pos.g0, Pos.g1, v]
    exact ⟨q_ite (h.nf ..) h.hash, q_ite (h.nf ..) (h.H _ _ (by split <;> decide))⟩
theorem vpub {b : Body W} {anc} (a : (dBody b).Cl Q) (c : Q anc) (k) : (dFact (.v (b.vpub o P anc k))).Cl Q := by
  obtain ⟨a1, a2, a3⟩ := cl_body.1 a
  have s := (cl_hd.1 a1).2.1
  refine cl_fv.2 ⟨⟨c, q_getD s h.z, q_getD s h.z, h.hu _, q_ite a2 h.z⟩, List.forall_mem_map.2 fun i _ => ?_⟩
  split
  · exact a3 _ (List.mem_of_getElem? ‹_›)
  · exact ⟨h.z, h.z⟩
theorem prove {X} {ar : Arch W X} {nk p sig fee n z} (a : QP Q p) (hk : ∀ j, Q (nk j))
    (e : prove o P Hs ar nk p sig fee n = some z) : (dPack z.1).Cl Q ∧ ∀ x l w, .own (.v x) (.v l w) ∈ z.2 → (dJob o x w).Cl Q := by
  obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
  replace e := bind_some e; obtain ⟨ws, hw, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  cases e
  have b := h.body (x := P.x an.n) (fee := fee) (ws := ws) a
  refine ⟨cl_pack.2 (all_one ⟨b, h.hash⟩), fun x l w hs => ?_⟩
  obtain ⟨⟨w, k⟩, m, hs⟩ := List.mem_flatMap.1 hs
  rcases List.mem_cons.1 hs with e | hs
  · cases e
    obtain ⟨a1, a2⟩ := cl_fv.1 (h.vpub b (anc := an.word o P) h.hash k); have b := h.wits a hk hw w (zi m)
    refine cl_cons.2 ⟨cl_fv.2 ⟨⟨h.z, a1.2⟩, a2⟩, ?_⟩
    unfold dVW; cls
    refine ⟨⟨h.z, h.z, h.z, b.1⟩, List.forall_mem_map.2 fun p hp => ?_, b.2.2⟩
    unfold dPos dPath; cls; exact b.2.1 p hp
  · cases List.mem_singleton.1 hs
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
end Op
end DevicePrivacy.LedgerRules.Criterion.AccountWord
