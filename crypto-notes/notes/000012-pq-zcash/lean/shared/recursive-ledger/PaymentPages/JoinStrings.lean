import PaymentPages.PoolHalf
import PaymentPages.PaymentRead
import WalletProgram.CallList
/-! Strings, fingerprints, KEM calls: what pool_half asks of the join. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress LedgerRules.ChainCircuits.DefaultFormat
variable (S : Setup) (k : Key)
def whoOf (strs : List (List W4)) : List (Mean W4) := (strs.filter (owns S k)).filterMap fun s => (adrOf S s).map fun y => ⟨y.1, k.au, k.vr, y.2.j, 0⟩
def lfpC (q : Lane.Out Nat) : _root_.Lane.Cl Nat := (Lane.tOut, [q.kind, 0, q.d, q.w])
def strD (strs : List (List W4)) : List (Safe.Call W4) := strs.flatMap fun s => (adrOf S s).toList.flatMap fun y => PS.fpC S.o y.1.s y.2
def strB (strs : List (List W4)) : List (_root_.Lane.Cl Nat) := (strs.filterMap outOf).map lfpC
/-- k's own address at the index of each row, and Sent's calls -/
def covD (n : Nat) (b : Body W4) : List (Safe.Call W4) := let P := (br S n).par; (DefaultFormat.all S.T.tab).flatMap fun V =>
  (V.scan S.o P k.au k.vr b).flatMap (fun g => PS.fpC S.o V.s (V.adr S.o P k.au k.vr g.j)) ++ PD.rdC S.o P V k.vr (fun _ _ => none) k.vr b
/-- the picked version, k's own strings, the pairs of b -/
def kemX (Y : Vs W4) (vr : W4) (who : List (Mean W4)) (b : Body W4) : List Call := ((DefaultFormat.all S.T.tab).zipIdx.filter (·.1.s.par S.o == Y.s.par S.o)).flatMap fun V => who.flatMap fun m => b.pairs.zipIdx.map fun g =>
  let ik := V.1.s.key S.o m.vr 0 0; let ovk := V.1.s.key S.o vr 1 0; let f := (m.pg S.o S.b0.par).1
  match V.1 with
  | .inl X => .kem V.2 (X.dk S.o ik (X.scope S.o ik m.j)) (S.o.H DomainTagNumber.sm [ovk, f, g.1.1, S.o.num g.2])
  | .inr X => .kemD V.2 ik m.j (S.o.H DomainTagNumber.sm [ovk, X.lab S.o b.toHd, f, g.1.1, S.o.num g.2]) (X.lab S.o b.toHd)
variable {S k} {a : Cs} {strs : List (List W4)}
theorem Good.cross (g : Good S a) {x y} (u : x ∈ a.D) (v : y ∈ a.B) : S.o.H x.1 x.2 ≠ .ofNat (hN S.net y.1 y.2) := fun e =>
  nomatch g.same _ (Cs.pool (.inl u)) _ (Cs.lane (mem_map_of_mem v)) _ rfl rfl (congrArg some ((W4.ofNat_toNat _).symm.trans e.symm))
theorem mem_madeP {c b x i} (h : i ∈ madeP S k c b x) : ∃ r ∈ poolN S k c.length x, item S r = i := by
  simp only [madeP, made, Tx.rows, Option.toList_none, flatMap_nil, filter_nil, map_nil, append_nil, mem_map, mem_filter] at h
  obtain ⟨r, ⟨j, -⟩, rfl⟩ := h; exact ⟨r, ded_sub_P.subset j, rfl⟩
theorem adr_spec {s y} (h : adrOf S s = some y) : y.1 ∈ DefaultFormat.all S.T.tab ∧ y.1.s.has y.2.j = true := by
  obtain ⟨b, _, h⟩ := exists_of_findSome?_eq_some h
  obtain ⟨⟨_, m⟩, _, u, _⟩ := getPub_spec b.on h; exact ⟨row_all m, u⟩
theorem who_ok : ∀ m ∈ whoOf S k strs, m.Z ∈ DefaultFormat.all S.T.tab ∧ m.Z.s.has m.j = true := fun m h => by
  obtain ⟨_, _, h⟩ := mem_filterMap.1 h; obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 h; exact adr_spec u
/-- a string whose fingerprint is a listed pool call's value is a pool address -/
theorem str_pool (g : Good S a) (z : zero S.o = .z) (sb : strB strs ⊆ a.B) {s x} (m : s ∈ strs) (u : x ∈ a.D) (e : fpOf S s = S.o.H x.1 x.2) :
    outOf s = none ∧ ∃ y, adrOf S s = some y ∧ fpOf S s = y.1.s.fp S.o y.2 := by
  cases h : outOf s with
  | some q => exact (g.cross u (sb (mem_map_of_mem (mem_filterMap.2 ⟨s, m, h⟩))) (by rw [← e, fpOf, h]; rfl)).elim
  | none => cases h' : adrOf S s with
    | none => exact (g.nc.ne u (by rw [← e, fpOf, h, h', z]; rfl)).elim
    | some y => exact ⟨rfl, y, rfl, by rw [fpOf, h, h']; rfl⟩
theorem owns_iff {s y} (o : outOf s = none) (h : adrOf S s = some y) : owns S k s = true ↔ y.2 = y.1.adr S.o S.b0.par k.au k.vr y.2.j := by
  obtain ⟨V, y⟩ := y; cases V <;> simp [owns, o, h, Vs.adr]
theorem pay_fp {R D} {F : Fam S.o S.b0.par S.Hs} {ρ : Rel R} (ok : ρ.Ok F S.T S.b0.d) (tr : ρ.M.pay = trips ρ.r.2) (kc : calls S.o S.b0.par ρ.Y ρ.ys ρ.who ⊆ D) :
    ∀ t ∈ ρ.M.pay, ∃ x ∈ D, t.1 = S.o.H x.1 x.2 := fun t m => by
  have on := (F.ok ρ.t).on
  obtain ⟨p1, pp, p2, _, e⟩ := press_inv ok.facts.2
  have m := (trips_sub _).subset (mem_map_of_mem (f := fun y => (y.1, y.2.1)) (tr ▸ m))
  dsimp only at e p2
  rw [tos, e, filterMap_append, filterMap_cons_none rfl, filterMap_map, (filterMap_eq_nil_iff (l := Option.toList _)).2 (by intro _ _; rfl), append_nil] at m
  erw [(pages on p2).1] at m
  obtain ⟨x, m, e⟩ := mem_map.1 m; obtain ⟨m, f⟩ := mem_filter.1 m
  have p0 := (pressN_inv _ _ _ _ _ on (pressL_inv _ _ _ _ _ (on _) p1).1).1
  simp only [ChainCircuits.press, BranchPress.chkB_eq ok.pi, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at p0
  obtain ⟨_, _, ls, ck, _, _, _, _, -, el, -⟩ := p0
  obtain ⟨mm, l, _, _, _, ll, h, rfl⟩ := (Vs.chk_iff on).1 ck
  obtain ⟨w, mw, ew⟩ := mem_map.1 (el ▸ (of_mem_zip m).2)
  have nz : w.fp ≠ zero S.o := by rw [← ew] at f; simpa using (Bool.and_eq_true_iff.1 f).2
  have et : t.1 = w.fp := by rw [← (Prod.mk.inj e).1, ← ew]
  rcases mem_append.1 mw with mw | mw
  · obtain ⟨i, hi, rfl⟩ := getElem_of_mem mw
    have := h (_, l[i]) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem (ll ▸ hi), getElem?_eq_getElem hi⟩))
    split at this; exact (nz (congrArg Shown.fp this)).elim
    split at this; exact (nz (congrArg Shown.fp this)).elim
    have : ∃ y ∈ ρ.ys, l[i].fp = ρ.Y.s.fp S.o y.a := by
      revert this; cases ρ.Y <;> intro this
      · obtain ⟨y, i, _, k⟩ := (PS.line_iff on).1 this; exact ⟨y, mem_of_find?_eq_some i, congrArg Shown.fp k⟩
      · obtain ⟨y, i, _, k⟩ := (PD.line_iff on).1 this; exact ⟨y, mem_of_find?_eq_some i, congrArg Shown.fp k⟩
    obtain ⟨y, my, u⟩ := this
    exact ⟨_, kc (mem_append_left _ (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), .head _⟩)), et.trans u⟩
  · obtain ⟨_, _, rfl⟩ := mem_map.1 mw; exact (nz rfl).elim
variable (g : Good S a) (z : zero S.o = .z) (sb : strB strs ⊆ a.B)
include g z sb
theorem hw_of {s f} (m : s ∈ strs) (o : owns S k s = true) (u : ∃ x ∈ a.D, f = S.o.H x.1 x.2) (e : fpOf S s = f) :
    ∃ m ∈ whoOf S k strs, m.au = k.au ∧ m.vr = k.vr ∧ (m.pg S.o S.b0.par).1 = f := by
  obtain ⟨x, u, rfl⟩ := u
  obtain ⟨n, y, h, w⟩ := str_pool g z sb m u e
  exact ⟨_, mem_filterMap.2 ⟨s, mem_filter.2 ⟨m, o⟩, by rw [h]; rfl⟩, rfl, rfl, by rw [← e, w]; exact congrArg (y.1.s.fp S.o) ((owns_iff n h).1 o).symm⟩
theorem cov_of (num : Safe.NumInj S.o) (la : Lawful S.o S.T) (sd : strD S strs ⊆ a.D) {c b bd i s} {x : Tx} (eb : x.body = some bd) (cd : covD S k c.length bd ⊆ a.D)
    (mi : i ∈ madeP S k c b x) (u : ∃ x ∈ a.D, i.to.1 = S.o.H x.1 x.2) (m : s ∈ strs) (e : fpOf S s = i.to.1) : owns S k s = true := by
  obtain ⟨w, u, ew⟩ := u
  obtain ⟨n, y, h, f⟩ := str_pool g z sb m u (e.trans ew)
  have on := (br S c.length).on
  obtain ⟨r, mi', rfl⟩ := mem_madeP mi
  simp only [notes0, Tx.rows, eb, Option.toList_none, Option.toList_some, flatMap_nil, filter_nil, map_nil, append_nil, filterMap_nil, flatMap_singleton, mem_map, mem_filter, mem_eraseDups, mem_flatMap] at mi'
  obtain ⟨⟨⟨V, mV, mr⟩, -⟩, -⟩ := mi'
  have k1 : PS.fpC S.o y.1.s y.2 ⊆ a.D := fun _ q => sd (mem_flatMap.2 ⟨s, m, by rw [h]; simpa using q⟩)
  obtain ⟨my, hy⟩ := adr_spec h; have ly := (la.of my).lt hy
  have aj (P) (j) : (V.adr S.o P k.au k.vr j).j = j := by cases V <;> rfl
  rcases Vs.mem_scan.1 mr with q | q | q
  · have : V.s.has r.j = true ∧ r.fp = V.s.fp S.o (V.adr S.o (br S c.length).par k.au k.vr r.j) := by
      cases V; exact (PS.incoming_sound on q).imp_right (·.2.1); exact (PD.incoming_sound on q).imp_right (·.2.1)
    obtain ⟨p, t⟩ := PD.fp_binds g.nc num k1 (fun _ v => cd (mem_flatMap.2 ⟨V, mV, mem_append_left _ (mem_flatMap.2 ⟨r, mr, v⟩)⟩)) ly (by rw [aj]; exact (la.of mV).lt this.1) (f.symm.trans (e.trans this.2))
    obtain rfl := la.one _ my _ mV p
    exact (owns_iff n h).2 (by rw [t, aj, adr_par on S.b0.on])
  · obtain ⟨t, mt, rfl, op⟩ := PD.rds_opens on (ik := k.vr) (pkOf := fun _ _ => none) (.inr q.1)
    have := (g.nc.args (k1 (.head _)) (cd (mem_flatMap.2 ⟨V, mV, mem_append_right _ (mem_flatMap.2 ⟨t, mt, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩)⟩)) (f.symm.trans (e.trans op.2.1))).2
    simp only [cons.injEq] at this
    obtain rfl := la.one _ my _ mV this.1
    have j := num _ _ (by omega) (by have := op.1; omega) this.2.1
    have := q.2; rw [on, ← j, PS.has_out hy] at this; cases this
  · simp only [PS.change, mem_flatMap, mem_map] at q
    obtain ⟨_, _, _, _, rfl⟩ := q; exact (g.nc.ne u ew.symm).elim
omit z sb in
theorem nb_of (la : Lawful S.o S.T) {vr Y} {b : Body W4} (mY : Y ∈ DefaultFormat.all S.T.tab) (kx : kemX S Y vr (whoOf S k strs) b ⊆ a.X) : ∀ m ∈ whoOf S k strs, ∀ (p : Nat), ∀ u ∈ b.pairs[p]?,
    ¬ Y.Bad S.o (Y.s.key S.o m.vr 0 0) m.j (Y.s.key S.o vr 1 0) (m.pg S.o S.b0.par).1 u.1 p b.toHd := fun m mm p u hu bad => by
  obtain ⟨v, hv⟩ := getElem?_of_mem mY
  have := g.kem _ (mem_append_right _ (kx (mem_flatMap.2 ⟨(Y, v), mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 hv, beq_self_eq_true _⟩, mem_flatMap.2 ⟨m, mm, mem_map.2 ⟨(u, p), mem_zipIdx_iff_getElem?.2 hu, rfl⟩⟩⟩)))
  have lj := (la.of (who_ok m mm).1).lt (who_ok m mm).2
  cases Y <;> simp only [Call.fails, hv, Option.any_some, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, lj, decide_true, Bool.true_and, bne_eq_false_iff_eq] at this
  · exact bad ⟨this.1.2, this.2⟩
  · exact bad this
end LedgerRules.HushGames.OnceLinks
