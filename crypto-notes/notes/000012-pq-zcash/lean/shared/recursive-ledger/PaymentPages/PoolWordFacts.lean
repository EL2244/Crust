import LedgerRules.DeviceEndTheorem
import LedgerRules.EitherVersionOneReading
/-! Word-level facts for the pool's half. -/
namespace LedgerRules.Safe
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS LedgerRules.Safe.Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {ch : List (Blk W × List (Mt W))} {b : Body W}
/-- a shown nullifier: the note is a leaf below the top block, and an input of every whole run on that body -/
theorem WitS.spent (w : WitS F Sg D ch) {x : HN W} (pk : x.2.pk = x.1.pk o P) (k : x.calls (F.N 0).sc (P.x ch.length + 1) ⊆ D) (l : x.2.cm o ∈ leafs o ch)
    (mb : b ∈ bodies (ch.map (·.1))) {g} (mg : g ∈ b.pairs) (e : g.1 = Hs.Nf (val o) (x.1.mkk o P x.2) b.x) :
    x.2.cm o ∈ leafs o ch.tail ∧ ∀ p, Ran o P D p → p.2.hd.m o P = b.m o P → (p.2.display o P).rest = 0 → x.2 ∈ p.2.acts true := by
  obtain ⟨c, Z, eb, H, L⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
  obtain ⟨h, an⟩ := H.body z mz
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  obtain ⟨_, _, q⟩ := h.ap ma
  obtain ⟨i, _, li, ex, _⟩ := an _ q.lt
  have := P.x_mono li; simp only [viewsM, length_map, length_reverse] at this
  obtain ⟨s, _, n⟩ := Fam.hit c h pk k ma (any_eq_true.2 ⟨z.b.x.toNat, mem_range.2 (by omega), Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 (by simpa [HN.nf] using e)))⟩)
  obtain ⟨_, _, u, mu, cu, _, v, f, _⟩ := H.birth c h an s
  obtain ⟨_, m1, m2⟩ := mem_flatten.1 l
  obtain ⟨_, u', mu', cu', f', v', _⟩ := H.leaf_made c (fun _ t => k (mem_append_left _ (mem_append_left _ t))) m1 m2
  cases H.psi c mu mu' (f.trans ((congrArg Note.psi n :).trans f'.symm))
  have sp := (mem_filter.1 s).2
  refine ⟨?_, fun p r t z0 => ?_⟩
  · obtain ⟨j, l, el, m, _, n, l1, l2, _⟩ := H.under c an q.lt (q.path (cx c _) sp).1 q.len (q.path (cx c _) sp).2 (c.nz q.cmT)
    have : (z.t, z.b.x.toNat, a.g) ∈ actsT (viewsM o P (ch.map (Fam.mb o))) := H.actsT ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem mg⟩
    obtain ⟨y, my, t⟩ := mem_flatMap.1 this
    obtain ⟨_, _, t⟩ := mem_map.1 t
    have lt := (List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 my)).1
    rw [(Prod.mk.inj t).1] at lt; simp only [viewsM, length_map, length_reverse] at lt
    obtain _ | ⟨y, ch⟩ := ch; · cases el
    simp only [leavesM, map_cons, reverse_cons, map_append, length_cons] at el lt
    rw [getElem?_append_left (by simp; omega)] at el
    exact mem_flatten.2 ⟨_, mem_of_getElem? el, cu' ▸ cu ▸ m⟩
  · obtain ⟨hd, sh⟩ := Fam.shown c h r t
    have : a.note o P = x.2 := by rw [n, ← v, v']
    exact (sh.complete hd z0).1.symm.subset (this ▸ mem_map_of_mem s)
/-- a note among the leaves of a body is an output of the whole run, or the fee note -/
theorem WitS.outs (w : WitS F Sg D ch) (mb : b ∈ bodies (ch.map (·.1))) {p} (r : Ran o P D p) (t : p.2.hd.m o P = b.m o P) (z0 : (p.2.display o P).rest = 0) (cd : p.2.conds = [])
    {n : Note W} (k : noteC o n ⊆ D) (m : n.cm o ∈ b.leaves) : n ∈ p.2.acts false ∨ n.cm o = b.cmF := by
  obtain ⟨c, Z, eb, H, L⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
  have h := (H.body z mz).1
  obtain ⟨hd, sh⟩ := Fam.shown c h r t
  have u := mem_map.2 (h.leaf (cx c _) m ⟨_, k (.head _), rfl⟩)
  rw [(h.words (cx c _)).1] at u
  refine (mem_append.1 u).imp (fun u => ?_) mem_singleton.1
  obtain ⟨a, ma, e⟩ := mem_map.1 u
  obtain ⟨y, my, f⟩ := mem_map.1 ((sh.complete hd z0).2.1.symm.subset (mem_map_of_mem ma))
  rw [c.note k (r.2 y my) (e.symm.trans (congrArg Prod.fst f).symm)]; simpa [cd] using my
variable (o P) in
def chgC (X : PS W) (au vr : W) (b : Body W) : List (Call W) := (X.change o P au vr b).flatMap fun g =>
  noteC o g.nt ++ [(DomainTagNumber.rcm, [X.seedC o vr g.j g.nt.v, g.nt.psi]), (DomainTagNumber.sk, [X.key o vr 2 0, X.par o, o.num (6 : Nat), o.num (g.j + 2 ^ 128 * g.nt.v.toNat : Nat)])]
theorem change_inv (on : ∀ c, P.off c = false) {X : PS W} {au vr g} (h : g ∈ X.change o P au vr b) : b.memo.head? = some (X.par o) ∧ (∃ m ∈ X.mine o P au vr b.toHd, g = ⟨g.nt, m.1, zero o, []⟩) ∧
    (g.nt.cm o = b.cmF ∨ g.nt.rcm = o.H DomainTagNumber.rcm [X.seedC o vr g.j g.nt.v, g.nt.psi]) := by
  simp only [change, on, mem_flatMap, Option.mem_toList, mem_map, mem_filter, mem_cons, Bool.false_or, beq_iff_eq] at h
  obtain ⟨m, a, _, ⟨u, e⟩, rfl⟩ := h
  have a' := a
  obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨_, p, a⟩ := Option.bind_eq_some_iff.1 a
  refine ⟨?_, ⟨m, a', rfl⟩, ?_⟩
  · unfold PS.parse at p; split at p
    · next g => rw [g, (Option.ite_none_right_eq_some.1 p).1]; rfl
    · cases p
  · obtain rfl | ⟨u, _, rfl⟩ := u; · exact .inl e
    split at a <;> cases a; exact .inr rfl
/-- a change row and an opened entry never share cm -/
theorem change_apart (c : Cx o P D) (n : (b.cmF :: b.pairs.flatMap fun g => [g.1, g.2]).Nodup) {X : PS W} {V : Vs W} {au vr ik pkOf vr' g g'} (k : chgC o P X au vr b ⊆ D)
    (k' : PD.rdC o P V ik pkOf vr' b ⊆ D) (h : g ∈ X.change o P au vr b) (h' : g' ∈ V.incoming o P ik pkOf b ∨ g' ∈ V.s.sent o P vr' b) : g.nt.cm o ≠ g'.nt.cm o := fun e => by
  obtain ⟨t, m, rfl, a⟩ := PD.rds_opens c.ok.on h'
  have k1 := append_subset.1 fun _ q => k (mem_flatMap.2 ⟨g, h, q⟩)
  have k2 : gotC o V.s t.1 t.2.1 t.2.2 ⊆ D := fun _ q => k' (mem_flatMap.2 ⟨t, m, q⟩)
  simp only [gotC, cons_subset] at k1 k2
  obtain u | u := (change_inv c.ok.on h).2.2
  · exact (nodup_cons.1 n).1 (mem_flatMap.2 ⟨_, a.2.2.2, u ▸ e ▸ .head _⟩)
  · have q := c.note k1.1 (cons_subset.2 ⟨k2.1, cons_subset.2 ⟨k2.2.1, nil_subset _⟩⟩) e
    have := (cons.inj (c.nc.args k1.2.1 k2.2.2.1 (u.symm.trans (q ▸ congrArg Note.rcm a.2.2.1))).2).1
    exact absurd (c.nc.args k1.2.2.1 k2.2.2.2.1 this).1 (by decide)
/-- one row per cm, over all states of one account's scan -/
theorem scan_one (c : Cx o P D) (n : (b.cmF :: b.pairs.flatMap fun g => [g.1, g.2]).Nodup) {V V' : Vs W} (one : V.s.par o = V'.s.par o → V = V') {au vr g g'}
    (k : ∀ X ∈ [V, V'], PD.rdC o P X (X.s.key o vr 0 0) (fun j _ => some ((pakV o au vr j).pk o P)) vr b ++ chgC o P X.s au vr b ⊆ D)
    (h : g ∈ V.scan o P au vr b) (h' : g' ∈ V'.scan o P au vr b) (e : g.nt.cm o = g'.nt.cm o) : g = g' := by
  have k1 := append_subset.1 (k V (.head _)); have k2 := append_subset.1 (k V' (.tail _ (.head _)))
  rw [Vs.mem_scan, ← or_assoc] at h h'
  obtain h | h := h <;> obtain h' | h' := h'
  · exact (PD.once c.ok.on c.nc c.num k1.1 k2.1 (h.imp_right (·.1)) (h'.imp_right (·.1)) e).1
  · exact (change_apart c n k2.2 k1.1 h' (h.imp_right (·.1)) e.symm).elim
  · exact (change_apart c n k1.2 k2.1 h (h'.imp_right (·.1)) e).elim
  · obtain ⟨p, ⟨m, a, u⟩, -⟩ := change_inv c.ok.on h; obtain ⟨p', ⟨m', a', u'⟩, -⟩ := change_inv c.ok.on h'
    cases one (Option.some.inj (p.symm.trans p')); cases a.symm.trans a'
    rw [u, u', c.note (fun _ q => k1.2 (mem_flatMap.2 ⟨g, h, mem_append_left _ q⟩)) (fun _ q => k1.2 (mem_flatMap.2 ⟨g', h', mem_append_left _ q⟩)) e]
theorem scan_up {Q} {V : Vs W} {au vr} : V.scan o (upP P Q) au vr b = V.scan o P au vr b := by cases V <;> rfl
open DefaultFormat LedgerRules.ChainCircuits.DevicePress
theorem page_cnt {ys} : ∀ {l : List (Note W × ChainCircuits.Shown W)} {pp}, l.mapM (page o P ys) = some pp → (∀ x ∈ l, x.2.fp = zero o → x.2.first = true → x.1.v = 0) →
    l.countP (·.1.v != 0) ≤ (pp.flatten.filterMap fun | .to f v => some (f, v) | _ => none).countP (·.2 != 0) + pp.flatten.countP fun | .own .. => true | _ => false
  | [], _, _, _ => Nat.zero_le _
  | x :: l, _, h, s => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, a, _, b, rfl⟩ := h
    have := page_cnt b fun y m => s y (.tail _ m)
    have t := s x (.head _)
    rw [flatten_cons, filterMap_append, countP_append, countP_append, countP_cons]
    unfold page at a; split at a
    · cases a; simp only [countP_cons, ite_true]; split <;> omega
    split at a
    · cases a; simp_all
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a; simp only [filterMap_cons, filterMap_nil, countP_cons]; omega
/-- two own pages: one output of value is not a payment -/
theorem few_of {R : ChainCircuits.Reads W} {A d H'} {ρ : Rel R} {N' : Slot o (F.at' ρ.t) H'} (c' : Cx o (F.at' ρ.t) D) (la : Lawful o A) (k : ρ.Ok F A d)
    (dc : devC N'.sc (ρ.c.avk o d ρ.sd) ρ.F.q ++ calls o P ρ.Y ρ.ys ρ.who ⊆ D) (few : ρ.r.2.countP (fun | .pg (.own ..) => true | _ => false) ≤ 2) :
    (ρ.F.q.acts false).countP (·.v != 0) ≤ ρ.M.pay.countP (·.2.1 != 0) + 1 ∧ ρ.F.q.conds = [] := by
  obtain ⟨p, pe⟩ := k.facts
  obtain ⟨B, a, _, pf, _⟩ := pressK_iff.1 p
  have on := Table.dev_on B (mem_of_find?_eq_some a)
  obtain ⟨fe, e, -⟩ := whole_shape on pf k.wh
  obtain ⟨p1, pp, p2, -, eb⟩ := press_inv pe
  have p0 := (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) p1).1).1
  obtain ⟨_, ls, _, _, _, _, ll, _, _, er⟩ := (pressL_iff c'.ok.on fe).1 p1
  have u := page_cnt p2 fun x m z f => (BranchPress.press_lines c' (la.of k.mem) k.pi p0 (append_subset.1 dc).1 x m).elim (fun t => (t.2 f).1) fun ⟨y, my, u, _⟩ =>
    (c'.nc.ne (dc (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), .head _⟩)))) (u.symm.trans z)).elim
  have ap := isPerm_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k.yes).1).1).1).1
  have f2 : (Pg.base ρ.r.2).countP (fun | .own .. => true | _ => false) ≤ 2 := by
    rw [Pg.base, countP_filterMap]; refine Nat.le_trans (Nat.le_of_eq (countP_congr fun x _ => ?_)) few; rcases x with (_ | _ | _ | _) | _ <;> simp
  simp only [Prod.mk.injEq] at er eb u
  obtain ⟨f, fe⟩ := Option.isSome_iff_exists.1 fe
  rw [eb, er.1.1.1] at ap f2; rw [er.1.1.1, er.1.1.2.1] at u
  have ap := ap.countP_eq (·.2 != 0)
  have : ((ρ.F.q.acts false).zip (ls.map fun y => { y with kept := ρ.c.own o (F.at' ρ.t) ρ.ln ρ.F.q && y.kept })).countP (·.1.v != 0) = (ρ.F.q.acts false).countP (·.v != 0) := by
    conv => rhs; rw [← map_fst_zip (l₁ := ρ.F.q.acts false) (l₂ := ls.map fun y => { y with kept := ρ.c.own o (F.at' ρ.t) ρ.ln ρ.F.q && y.kept }) (by simp [ll, SReq.paid]), countP_map]
    rfl
  simp only [SReq.display, SReq.chg, fe, Option.map_some, Option.toList_some, map_cons, map_nil, filterMap_append, filterMap_cons, filterMap_nil, append_nil, countP_append, countP_cons,
    countP_nil, countP_map, Function.comp_def, ite_true, this] at ap f2 u
  exact ⟨Nat.le_trans u (Nat.add_le_add (Nat.le_of_eq ap) (by omega)), e⟩
end LedgerRules.Safe
