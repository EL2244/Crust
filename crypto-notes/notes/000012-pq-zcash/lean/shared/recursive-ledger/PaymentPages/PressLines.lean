import PaymentPages.PoolWordFacts
/-! Lines of a press: named ones are on public indices, others on inner ones. -/
namespace LedgerRules.Safe
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS LedgerRules.Safe.Fam DefaultFormat LedgerRules.ChainCircuits.DevicePress
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {R : ChainCircuits.Reads W} {A : Table W} {d : Nat} {H'} {ρ : Rel R} {N' : Slot o (F.at' ρ.t) H'}
theorem lines_of (c' : Cx o (F.at' ρ.t) D) (la : Lawful o A) (k : ρ.Ok F A d) (dc : devC N'.sc (ρ.c.avk o d ρ.sd) ρ.F.q ⊆ D) : let l := ρ.r.1.1.1.outs.zip ρ.r.1.1.2.2.2.2.1
    ρ.r.1.1.1.outs = ρ.F.q.acts false ∧ (l.filter fun x => x.2.first && x.2.fp != zero o).map (fun x => (x.2.fp, x.1.v)) ~ ρ.M.pay.map (fun y => (y.1, y.2.1)) ∧
    ∀ x ∈ l, x.2.fp = zero o ∨ ∃ y ∈ ρ.ys, x.2.fp = ρ.Y.s.fp o y.a ∧ y.a.j < 2 ^ 128 ∧ (y.a.j < 2 ^ 127 ↔ x.2.first = true) := by
  have on := c'.ok.on; have L := la.of k.mem
  obtain ⟨p1, pp, p2, -, eb⟩ := press_inv k.facts.2
  have pr := (pressN_inv _ _ _ _ _ on (pressL_inv _ _ _ _ _ (on _) p1).1).1
  have ap := isPerm_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k.yes).1).1).1).1
  dsimp only at eb p2 pr
  rw [eb, filterMap_append, filterMap_cons_none rfl, filterMap_map, (filterMap_eq_nil_iff (l := Option.toList _)).2 (by intro _ _; rfl), append_nil] at ap
  erw [(pages on p2).1] at ap
  generalize ρ.r.1.1.1 = dp at *; generalize ρ.r.1.1.2.2.2.2.1 = ls at *
  simp only [ChainCircuits.press, BranchPress.chkB_eq k.pi, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at pr
  obtain ⟨_, _, _, ck, _, _, ⟨_, _⟩, sg, rfl, rfl, _⟩ := pr
  obtain ⟨rfl, _⟩ := c'.sign sg dc
  refine ⟨rfl, ap, fun x mx => ?_⟩
  obtain ⟨m, l, _, _, _, b, f, rfl⟩ := (Vs.chk_iff on).1 ck
  obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := PS.zip_lines b (by rw [outsAt_fst]; exact mx)
  have := f _ my; split at this; · cases this; exact .inl rfl
  split at this; · cases this; exact .inl rfl
  have j {y : ChainCircuits.Payee W} (h : (if y.own then ρ.Y.s.inner y.a.j else ρ.Y.s.has y.a.j) = true) : y.a.j < 2 ^ 127 ↔ (!y.own) = true := by
    have := L.ver; cases e : y.own <;> simp only [e, has, inner, beq_iff_eq, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, iff_true, iff_false] at h ⊢ <;> omega
  revert this L j; cases ρ.Y <;> intro L this j
  · obtain ⟨y, f, t, rfl⟩ := (PS.line_iff on).1 this; exact .inr ⟨y, mem_of_find?_eq_some f, rfl, t.lt L, j t.j⟩
  · obtain ⟨y, f, t, rfl⟩ := (PD.line_iff on).1 this; exact .inr ⟨y, mem_of_find?_eq_some f, rfl, t.lt L, j t.j⟩
/-- a row of Sent has a fingerprint other than 0, which names its index -/
theorem sent_fp (c : Cx o P D) {V Y : Vs W} {ik pk vr b g} (k : PD.rdC o P V ik pk vr b ⊆ D) (m : g ∈ V.s.sent o P vr b) : g.fp ≠ zero o ∧ noteC o g.nt ⊆ D ∧ (g.nt.cm o, g.nt.psi) ∈ b.pairs ∧
    ∀ a : Adr W, fpC o Y.s a ⊆ D → a.j < 2 ^ 128 → g.fp = Y.s.fp o a → g.j = a.j := by
  obtain ⟨t, mt, rfl, a⟩ := PD.rds_opens c.ok.on (ik := ik) (pkOf := pk) (.inr m)
  have k : gotC o V.s t.1 t.2.1 t.2.2 ⊆ D := fun _ q => k (mem_flatMap.2 ⟨t, mt, q⟩)
  simp only [gotC, cons_subset] at k
  refine ⟨a.2.1 ▸ c.nc.ne k.2.2.2.2.2.1, cons_subset.2 ⟨k.1, cons_subset.2 ⟨k.2.1, nil_subset _⟩⟩, a.2.2.2, fun y u j e => ?_⟩
  have := c.num _ _ (by have := a.1; omega) (by omega) (cons.inj (cons.inj (c.nc.args k.2.2.2.2.2.1 (u (.head _)) (a.2.1.symm.trans e)).2).2).1
  omega
theorem pay_pub (c : Cx o P D) (c' : Cx o (F.at' ρ.t) D) (la : Lawful o A) (k : ρ.Ok F A d) (dc : devC N'.sc (ρ.c.avk o d ρ.sd) ρ.F.q ++ calls o P ρ.Y ρ.ys ρ.who ⊆ D)
    {V : Vs W} {ik pk vr b g} (kr : PD.rdC o P V ik pk vr b ⊆ D) (m : g ∈ V.s.sent o P vr b) (t : (g.fp, g.nt.v, g.text) ∈ ρ.M.pay) : g.j < 2 ^ 127 := by
  obtain ⟨-, p, f⟩ := lines_of c' la k (append_subset.1 dc).1
  obtain ⟨x, mx, e⟩ := mem_map.1 (p.symm.subset (mem_map_of_mem t)); obtain ⟨mx, n⟩ := mem_filter.1 mx
  simp only [Bool.and_eq_true, bne_iff_ne] at n
  obtain ⟨y, my, u, v, w⟩ := (f x mx).resolve_left n.2
  rw [(sent_fp c kr m).2.2.2 y.a (fun _ s => dc (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), s⟩)))) v ((Prod.mk.inj e).1.symm.trans u)]
  exact w.2 n.1
end LedgerRules.Safe
