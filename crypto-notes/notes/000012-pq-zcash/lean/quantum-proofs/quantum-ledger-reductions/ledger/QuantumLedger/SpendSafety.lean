import QuantumLedger.ValidWordExistence
/-! Dbl, Dev, Lost, Thf from existence, BIND, no clear collision and no flagged form. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}
namespace Ex
variable {V : View P} {C C1 : List P.Cl} {Ω : P.Item → P.Omega} (X : Ex V C C1 Ω)
include X

/-- A form with a logged m keeps to the logged plan. -/
theorem plan {u} (hu : u ∈ V.items) {z} (hz : z ∈ V.lg) (em : P.tid u.1.f.sd = P.tid (z.2.sd (V.A z.1))) :
    u.1.f.sd = z.2.sd (V.A z.1) ∧ (∀ i < u.1.f.sd.n, (Ω u).c u.2 i = P.cw ((z.2.plan (V.A z.1)).c i)) ∧
    u.1.f.fee ≤ z.2.cap ∧ u.1.f.l ≤ z.2.lmax ∧ u.1.f.cm0 = ((V.A z.1).op (z.2.change (V.A z.1) u.1.f.fee)).cm := by
  obtain ⟨sd, ea⟩ := X.logged hu hz em
  obtain ⟨eB, eo, et, -, en⟩ := Call.na.inj ea
  have v := X.v0 hu
  have ok := X.cl.approved z hz
  have t := X.cl.tie u hu
  have two := (X.ok hu).fmt.two
  obtain ⟨rc, rn⟩ := plan_read (θ := (Ω u).θ) eB (X.b _ _ _ (v.tag.symm.trans (congrArg Prod.fst eB)))
  replace rn : (Ω u).nums u.2 = (z.2.w, z.2.cap, z.2.lmax) := rn ok.cap ok.wlt ok.lmx
  have c := v.chg
  have f := v.fee
  have l := v.last
  rw [rn] at c f l
  refine ⟨sd, fun i hi => rc i (lt_of_lt_of_eq hi en), f, l, ?_⟩
  have o := t.outs
  rw [Form.cms, ← (X.ok hu).fmt.shape, List.range_succ_eq_map, List.map_cons] at o
  rw [Omega.vout, X.b.unm ((v.tv 0 (by omega)).symm.trans et)] at c
  have ex := msk_unm (t.x 0 (by omega)) (P.rv (z.2.rcm0 (V.A z.1)))
  rw [Nat.eq_sub_of_add_eq c] at ex
  rw [(List.cons.inj o).1, com, ccall, eo, et, ← ex, sd]
  rfl

theorem no_lost (nm : ¬ Miss V.A V.lg) : ¬ Lost V.A V.lg V.ch := by
  rintro ⟨x, hx, z, hz, em, h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, -, f, -, d⟩ := X.plan he hz em
  have ok := X.cl.approved z hz
  have two := ok.two
  rcases h with h | ⟨j, b, u, v, rcm, text, coin, py, h⟩
  · refine h (List.mem_flatMap.mpr ⟨_, hx, List.mem_filter.mpr ⟨List.mem_append_right _ ?_, ?_⟩⟩)
    · obtain ⟨m, hm⟩ : ∃ m, z.2.n - 1 = m + 1 := ⟨z.2.n - 2, by omega⟩
      simp [a, Req.sd, hm, List.range'_succ, Req.change, Req.rcm0]
      exact ⟨f.trans ok.cap, ok.wlt⟩
    · have := ok.wlt
      simp only [Req.change, Form.cms, List.getElem?_cons_zero, d, decide_eq_true_eq, and_true]; omega
  · obtain ⟨j1, jn, uj, eo⟩ := id py
    have dec : P.Dec ((V.A b).dk u) (P.Enc ((V.A b).ek u) (v, rcm, text) coin) = some (v, rcm, text) := by
      by_contra c; exact nm ⟨z, hz, j, b, u, v, rcm, text, coin, py, c⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have jl : j < z.2.n - 1 := by omega
    refine h (List.mem_flatMap.mpr ⟨_, hx, List.mem_filter.mpr ⟨List.mem_append_left _ ?_, ?_⟩⟩)
    · refine List.mem_flatMap.mpr ⟨((z.2.outs (j + 1)).ent, j + 1), ?_, List.mem_filterMap.mpr ⟨u, List.mem_range.mpr uj, ?_⟩⟩
      · rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
        simp [a, Req.sd, jl, add_comm]
      · simp [eo, Out.ent, dec, a, Req.sd]
    · have := ok.vout _ jn
      rw [eo] at this
      simp only [Form.cms, List.getElem?_cons_succ, a, Req.sd, decide_eq_true_eq]
      refine ⟨this, ?_⟩
      simp [jl, add_comm 1 j, eo, Out.op, Out.ow, Out.v, Out.rv, Acct.op, Opening.cm, Opening.op, Opening.ak, Acct.ak, Acct.N]

theorem shown {u} (hu : u ∈ V.items) {o} (ho : o ∈ V.named) {i} (sh : Shows u.1.f i o) {a m} (nf : ¬ V.Flag m u i o a) :
    ∃ z ∈ leaves V.items, z.cm = o.cm ∧ Spends V.ch (u, i) o.nf (P.era z.t) := by
  have r := X.right X.b hu ho sh nf
  have t := X.cl.tie u hu
  obtain ⟨β, h1, h2⟩ := r.leaf
  rw [← chain_upto] at h1
  obtain ⟨z, hz, rfl, e⟩ := (note_leaf fun y hy => X.cl.tie y (mem_upto.mp hy).1).mp h1
  obtain ⟨m, lt⟩ := leaves_upto.mp hz
  exact ⟨z, m, e, (t.n0 i sh.1).trans (congrArg P.name r.y0), fun hp => (t.n1 hp i sh.1).trans (congrArg P.name (r.y1 hp)),
    era_mono (lt.le.trans (X.ok hu).since), h2⟩

theorem items_nodup : V.items.Nodup := (List.pairwise_flatMap.mp (nodup X.cl.valid)).2.imp_of_mem fun {y y'} hy _ h e => by
  subst e
  have m := List.mem_map_of_mem (f := fun j => (y, j)) (List.mem_range.mpr (lt_of_lt_of_le two_pos (X.ok hy).fmt.two))
  exact h _ m _ m rfl
theorem one_m : (V.ch.map fun x => P.tid x.f.sd).Nodup := by
  rw [List.map_map]
  exact X.items_nodup.map_on fun u hu u' hu' e => X.plan_once (X.differ (u.1.t + u'.1.t)) hu hu' (by omega) (by omega)
    (congrArg (·.a) (X.same_m hu (X.parts.2.2.2.2.1 u' hu' (by simp [tieCalls])) e))
theorem dbl_at {k k' : Fin V.items.length} {i i' o} (ho : o ∈ V.named) (ne : (k, i) ≠ (k', i')) (s : Shows V.items[k].1.f i o)
    (s' : Shows V.items[k'].1.f i' o) (m a a') : V.Flag m V.items[k] i o a ∨ V.Flag m V.items[k'] i' o a' := by
  by_contra c
  have hu := List.getElem_mem k.2
  have hu' := List.getElem_mem k'.2
  obtain ⟨z, hz, a, p⟩ := X.shown hu ho s fun f => c (.inl f)
  obtain ⟨z', hz', a', p'⟩ := X.shown hu' ho s' fun f => c (.inr f)
  obtain rfl := X.cm_inj hz hz' (a.trans a'.symm)
  have := Prod.mk.inj (window X.cl.valid (a := (_, i)) (b := (_, i')) (mem_leaves.mpr ⟨hu, s.1⟩)
    (mem_leaves.mpr ⟨hu', s'.1⟩) p p')
  exact ne (Prod.ext (Fin.ext (X.items_nodup.getElem_inj_iff.mp this.1)) this.2)
theorem no_dbl {m} (nf : ¬ V.Flagged m) : ¬ Dbl V.ch V.named := by
  rintro (⟨o, ho, k, k', i, i', ne, s, s'⟩ | ⟨k, k', ne, e⟩ | nd)
  · refine (X.dbl_at (k := k.cast (List.length_map _)) (k' := k'.cast (List.length_map _)) ho (by simpa using ne)
      (by simpa using s) (by simpa using s') m none none).elim ?_ ?_ <;>
      exact fun f => nf ⟨_, List.getElem_mem _, _, o, ho, none, by simp, f⟩
  · exact ne (Fin.ext ((X.one_m.getElem_inj_iff (hi := by simpa using k.2) (hj := by simpa using k'.2)).mp (by simpa using e)))
  · exact nd X.no_equal
theorem dev_at (h : Dev V.A V.lg V.ch V.named) : ∃ u ∈ V.items, ∃ z ∈ V.lg, ∃ o ∈ V.named, ∃ i, V.Astray u z i o := by
  obtain ⟨x, hx, z, hz, em, h⟩ := h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, sm, b, c, d⟩ := X.plan hu hz em
  rcases h with h | h | h | h | ⟨o, ho, i, hi, h | h⟩
  · exact absurd a h
  · omega
  · omega
  · exact absurd d h
  · obtain ⟨y, hy, e⟩ := X.named (X.differ _) hu le_rfl hi (h.1 ▸ sm i hi)
    obtain ⟨s, dead⟩ := X.takes (a := (u, i)) (mem_leaves.mpr ⟨hu, hi⟩) hy ho e
    exact (h.2.elim (fun c => c ⟨s.n0, s.n1⟩) dead).elim
  · exact ⟨u, hu, z, hz, o, ho, i, em, h⟩
end Ex

theorem Clear.thf_at {V : View P} {C C1 : List P.Cl} (X : Clear V C C1) (b : P.Bind) {u} (hu : u ∈ V.items) {o}
    (ho : o ∈ V.named) {a i} (h : ThfAt V.A V.lg a o u.1.f i) (m) :
    V.Flag m u i o (some a) ∨ ForgeAt V.A V.lg a o u.1.f u.2 i := by
  refine or_iff_not_imp_left.mpr fun nf => ?_
  obtain ⟨kd, sh, no⟩ := h
  have r := X.right b hu ho sh nf
  exact ⟨r.ver a rfl kd, fun ⟨q, hq, em⟩ => no ⟨q, hq, em,
    lt_of_lt_of_eq sh.1 (congrArg (·.n) (X.logged hu hq em.symm).1), r.logged _ hq em.symm⟩⟩
end BindingLedger.Par
