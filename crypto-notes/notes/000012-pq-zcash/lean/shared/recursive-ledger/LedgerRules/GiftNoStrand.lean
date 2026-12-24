import LedgerRules.GiftMemo
import LedgerRules.CoFundingSafety
import LedgerRules.EntryPerCellCheck
/-! No strand with shares: own lines as without shares; a gift's line means that the payee's scan finds the note. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Vs
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {V : Vs W} {D : List (Safe.Call W)} {Au : Auth} {N : Slot o P Hs}
  {Sg : W × W → Prop} {z : WB W} {ys : List (Payee W)} {gs : List (Payee W × W)} {au vr : W} {r : W × FReq W}
theorem at_pair (c : Cx o P D) (h : BOk Au N Sg D z) {k i th} {n : Note W} (a : Safe.At o P D z.b.As k i (o.H DomainTagNumber.ao [th, n.cm o])) (m : (DomainTagNumber.ao, [th, n.cm o]) ∈ D)
    (ac : Safe.noteC o n ⊆ D) : z.b.pairs[k * P.C + i]? = some (n.cm o, n.psi) ∧ k * P.C + i < 2 ^ 64 := by
  obtain ⟨lt, a⟩ := c.at_ks h a m ac
  simp only [WB.ks, getElem?_map] at a
  obtain ⟨g, eg, a⟩ := Option.map_eq_some_iff.1 a
  split at a; swap; cases a
  rename_i on
  have pk := h.cell lt (a := ⟨g.1.2, (z.vw k).rho, g.2⟩) (mem_filterMap.2 ⟨g, mem_of_getElem? eg, ite_eq_left on⟩)
  have e1 := (getElem?_zip_eq_some.1 eg).1
  have ic : i < P.C := WB.glen (o := o) (z := z) k ▸ (List.getElem?_eq_some_iff.1 e1).1
  simp only [WB.x, Body.vpub, getElem?_map, getElem?_range ic, Option.map_some, Option.some.injEq] at e1
  split at e1; swap; rw [← e1] at on; cases on
  rename_i u pr
  unfold AP.key at a
  split at a; cases a
  split at a; cases a
  rename_i n1 n2
  obtain ⟨e0, e2, _⟩ := pk.out c (by rw [AP.out, Bool.eq_false_of_ne_true n1, Bool.eq_false_of_ne_true n2]; rfl)
  have a := (Key.out.inj a).1
  have := (List.getElem?_eq_some_iff.1 pr).1; have := h.count; have := c.ok.sum.2
  refine ⟨pr.trans (congrArg some ((congrArg Prod.snd e1).trans ?_)), by omega⟩
  exact Prod.ext (e0.trans a) (e2.trans (c.cm (pk.pos (.head _)) (ac (.head _)) a).2.1)
theorem cut_eq {e e' : List W} (h : cut o e = cut o e') (l : 5 ≤ e'.length) : ∃ a b c d f c' f' t, e = a :: b :: c :: d :: f :: t ∧ e' = a :: b :: c' :: d :: f' :: t := by
  have n : e.length = e'.length := by simpa [cut] using congrArg length h
  match e, e', (n ▸ l : 5 ≤ e.length), l with
  | _ :: _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _ :: _, _, _ => simp [cut] at h; simp [h]
variable (o P V D gs) in
/-- every account whose address has the fingerprint shown finds the note, with this text, unless the KEM fails on the coin in the request -/
def Given (b : Body W) (n : Note W) (l : ChainCircuits.Shown W) : Prop := l.first = true ∧ l.kept = false ∧ l.fp ≠ zero o ∧ ∃ y ∈ gs, o.H DomainTagNumber.stx y.1.text = l.text ∧ ∀ au' vr' j,
  let a := V.adr o P au' vr' j; let ik := V.s.key o vr' 0 0
  V.s.has j = true → fpC o V.s a ⊆ D → l.fp = V.s.fp o a → n.pk = a.pk ∧ ∀ pkOf, pkOf j a.pk = some a.pk → ⟨n, j, l.fp, y.1.text⟩ ∈ V.incoming o P ik pkOf b ∨
    ∃ k p, (V.fix y.2).Bad o ik j k l.fp (n.cm o) p b.toHd
theorem gift_deliv (c : Cx o P D) (L : PS.Law o V.s) (fc : ∀ y ∈ gs, fpC o V.s y.1.a ⊆ D) {b : Body W} {m s} {x : Cond W} (pa : V.s.parse o b.memo = some m)
    (pp : b.pairs[x.j * P.C + x.i]? = some (x.nt.cm o, x.nt.psi)) (pl : x.j * P.C + x.i < 2 ^ 64) (hl : V.gift o P gs b.toHd m.2 x = some s) : Given o P V D gs b x.nt s := by
  have on := c.ok.on
  simp only [gift, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, Bool.and_eq_true, contains_iff_mem, Bool.not_eq_true'] at hl
  obtain ⟨y, fy, _, ⟨w, me⟩, hl⟩ := hl
  obtain ⟨e, me, q⟩ := mem_map.1 me
  have my := mem_of_find?_eq_some fy; have fy := fc y my
  obtain X | X := V
  · obtain ⟨_, f, t, rfl⟩ := (PS.line_iff on).1 hl
    cases mem_singleton.1 (mem_of_find?_eq_some f)
    have L' : PS.Law o { X with enc := fun ek _ => X.enc ek y.2 } := ⟨L.1, L.2, L.3, L.4⟩
    refine ⟨by simp [face, w], w, c.nc.ne (fy (.head _)), y, my, rfl, fun au' vr' j hj k e => ?_⟩
    have e := (PS.fp_binds c.nc c.num fy k (t.lt L') (L.lt hj) e).2
    obtain rfl : y.1.a.j = j := congrArg Adr.j e
    refine ⟨(congrArg Note.pk t.nt).trans (congrArg Adr.pk e), fun pkOf w => (PS.recv_entry (k := X.key o (zero o) 1 0) on L' t pl pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl))
      (by rw [congrArg Adr.pk e]; exact w)).imp (fun r => ?_) (⟨_, _, ·⟩)⟩
    obtain ⟨_, _, _, _, _, _, _, _, rfl, q'⟩ := cut_eq q (by simp [entry, fix, PS.entry, mid])
    erw [show PS.entry o _ _ _ _ _ = _ from q'] at r
    refine mem_eraseDups.2 (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_flatMap.2 ⟨_, me, mem_filterMap.2 ⟨X.scope o (X.key o vr' 0 0) y.1.a.j, mem_range.2 (Nat.mod_lt _ L.g), Eq.trans ?_ r⟩⟩⟩)
    simp only [PS.recv, fin, opn, plc, pkIn, rOf, PS.ct, Nat.add_comm 6, drop_succ_cons]; rfl
  · obtain ⟨_, f, t, rfl⟩ := (PD.line_iff on).1 hl
    cases mem_singleton.1 (mem_of_find?_eq_some f)
    have L' : PS.Law o (PD.s { X with mu := fun _ => X.mu y.2 }) := L
    refine ⟨by simp [face, w], w, c.nc.ne (fy (.head _)), y, my, rfl, fun au' vr' j hj k e => ?_⟩
    have e := (PS.fp_binds c.nc c.num fy k (t.lt L') (L.lt hj) e).2
    obtain rfl : y.1.a.j = j := congrArg Adr.j e
    refine ⟨(congrArg Note.pk t.nt).trans (congrArg Adr.pk e), fun pkOf w => (PD.recv_entry (k := X.s.key o (zero o) 1 0) (ad := X.lab o b.toHd) on L' t pl pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl))
      (by rw [congrArg Adr.pk e]; exact w)).imp (fun r => ?_) (⟨_, _, ·⟩)⟩
    obtain ⟨_, _, _, _, _, _, _, _, rfl, q'⟩ := cut_eq q (by simp [entry, fix, PD.entry, mid])
    erw [show PD.entry o _ _ _ _ _ _ = _ from q'] at r
    refine mem_eraseDups.2 (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, me, Eq.trans ?_ r⟩⟩)
    simp only [PD.recv, PD.ct, fin, opn, plc, pkIn, rOf, PS.ct, Nat.add_comm 6, drop_succ_cons]; rfl
theorem pressedF (c : Cx o P D) (L : PS.Law o V.s) (h : BOk Au N Sg D z) (rn : RanF o P D r) (hd : r.2.q.hd = z.b.toHd) {ls}
    (ck : V.chkF o P ys gs au vr r.2 = some ls) (fc : ∀ y ∈ ys ++ gs.map (·.1), fpC o V.s y.a ⊆ D) : ∃ l g u : List (ChainCircuits.Shown W),
    ls = l ++ (r.2.q.chg o P).toList.map (fun _ => kept o) ++ g ++ u ∧ u.length = r.2.tl.toList.length ∧
    (∀ t, r.2.tl = some t → (r.2.tail o P).1 ≠ 0 → ∃ y ∈ gs, y.1.a.pk = t.2.2.1 ∧ V.s.has y.1.a.j ∧ u = [⟨V.s.fp o y.1.a, zero o, true, false⟩]) ∧
    l.length = (r.2.q.outsAt P).length ∧ g.length = r.2.q.conds.length ∧
    (∀ x ∈ (r.2.q.outsAt P).zip l, PD.Delivered o P V D au vr z.b x.1.1 x.2 ∧ (x.2.fp = zero o → x.2.first = false) ∨ Void o x.1.1 x.2) ∧
    (∀ n, r.2.q.chg o P = some n → ∃ g ∈ V.s.change o P au vr z.b, g.nt = atFee n z.b.fee.toNat) ∧ ∀ x ∈ r.2.q.conds.zip g, Given o P V D gs z.b x.1.nt x.2 := by
  have on := c.ok.on
  simp only [chkF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, mapM_zip] at ck
  obtain ⟨m', pa', _, ck, g, ⟨gl, gk⟩, u, ⟨ul, uk⟩, rfl⟩ := ck
  obtain ⟨m, l, pa, _, a, b, f, rfl⟩ := (chk_iff on).1 ck
  obtain ⟨_, dv⟩ := rn.dev
  rw [hd] at pa pa' a f gk
  have ch {u y} (t : V.s.mine o P au vr z.b.toHd = some u) (s : y ∈ (z.b.cmF, atFee u.2.1 z.b.fee.toNat) :: z.b.pairs.map fun g => (g.1, u.2.2 g.2))
      (r : y.2.cm o = y.1) : ∃ g ∈ V.s.change o P au vr z.b, g.nt = y.2 :=
    ⟨_, mem_flatMap.2 ⟨u, Option.mem_toList.2 t, mem_map_of_mem (mem_filter.2 ⟨s, by simp [r]⟩)⟩, rfl⟩
  refine ⟨l, g, u, rfl, ul, fun t et n => ?_, b, gl, fun ⟨⟨n, p⟩, s⟩ my => ?_, fun n k => ?_, fun x mx => ?_⟩
  · rw [et] at ul uk; obtain ⟨s, rfl⟩ := length_eq_one_iff.1 ul
    have := uk (t, s) (.head _); simp only [refund, on, Bool.false_or, beq_iff_eq, n, ite_false] at this
    obtain ⟨a, f, rfl⟩ := Option.map_eq_some_iff.1 this; obtain ⟨y, my, rfl⟩ := mem_map.1 (mem_of_find?_eq_some f)
    have := find?_some f; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact ⟨y, my, this.1, this.2, rfl⟩
  · obtain ⟨pp, pl⟩ : z.b.pairs[p]? = some (n.cm o, n.psi) ∧ p < 2 ^ 64 := by
      have m := (of_mem_zip my).1
      simp only [SReq.outsAt, mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at m
      obtain ⟨⟨x, j⟩, ex, ⟨y, i⟩, ⟨ea, v, s⟩, rfl, rfl⟩ := m
      obtain ⟨u, v, w⟩ := dv.raw.2.2 j i x y ex ea v s
      exact at_pair c h (hd ▸ u) v w
    have := f _ my; split at this
    · next t =>
      obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
      have e := beq_iff_eq.1 e
      obtain ⟨g, a, b⟩ := ch t (.tail _ (mem_map_of_mem (mem_of_getElem? pp))) (congrArg (Note.cm o) e)
      cases this; exact .inl ⟨⟨fun _ => ⟨g, mem_scan.2 (.inr (.inr a)), b.trans e⟩, .inl ⟨rfl, g, a, b.trans e⟩⟩, fun _ => rfl⟩
    · split at this
      · next t => cases this; exact .inr (by simpa [void, on, Void, blank] using t)
      · exact .inl (line_deliv (w := true) c L (fun y m => fc y (mem_append_left _ m)) pa pp pl this)
  · obtain ⟨u, t, rfl⟩ := a n k
    exact ch t (.head _) (congrArg Prod.fst (cons.inj ((c.shownF h dv hd).chg _ k).2.2.1).1).symm
  · obtain ⟨u, v, s, e, _⟩ := dv.cond x.1 (of_mem_zip mx).1
    simp only [condC, cons_subset, append_subset] at s
    obtain ⟨pp, pl⟩ := at_pair c h ⟨_, _, hd ▸ u, s.2.2.1, s.1, v, e⟩ s.2.1 s.2.2.2
    exact gift_deliv c L (fun y m => fc _ (mem_append_right _ (mem_map_of_mem m))) pa' pp pl (gk x mx)
/-- the holder's entry passes: some coin m gives its words -/
theorem cut_entry {k k' h y n p} : ∃ m, cut o (V.entry o k h y n p) = cut o ((V.fix m).entry o k' h y n p) := by
  cases V <;> exact ⟨_, rfl⟩
end LedgerRules.ChainCircuits.Vs
#print axioms LedgerRules.ChainCircuits.Vs.pressedF
#print axioms LedgerRules.ChainCircuits.Vs.cut_entry
