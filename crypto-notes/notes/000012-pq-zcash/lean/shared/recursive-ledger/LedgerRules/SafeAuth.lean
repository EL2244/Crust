import LedgerRules.OneBody
/-! Openings of a cell word are unique: V against V (non-malleability), V against a device (authority).
    Two bodies, or a body and a device, may run under different parameters. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist}

def noteC (n : Note W) : List (Call W) := [cmC o (kOf (val o) n.rcm n.pk) n.psi n.v, (DomainTagNumber.k, [n.rcm, n.pk])]
/-- handle and payment key of an address -/
def keyC (k : PK W) : List (Call W) := [(DomainTagNumber.ow, [k.au, k.bl]), (DomainTagNumber.nk, [k.nk]), (DomainTagNumber.pk, [k.hd o, o.H DomainTagNumber.nk [k.nk]])]
def rkC (al au : W) (blinds : List W) : List (Call W) := (DomainTagNumber.rk, al :: blinds.map (owOf (val o) au)) :: blinds.map fun b => (DomainTagNumber.ow, [au, b])
def svn (n : Note W) : W × Nat := (n.cm o, n.v.toNat)

/-- what a word under B fixes -/
inductive Key (W : Type) | off | spend (n : Note W) | out (cm : W) (v : U) | virt (a : W)
def insOf (ks : List (Key W)) : List (Note W) := ks.filterMap fun | .spend n => some n | _ => none
def outsOf (ks : List (Key W)) : List (W × Nat) := ks.filterMap fun | .out c v => some (c, v.toNat) | _ => none
def virtOf (ks : List (Key W)) : List W := ks.filterMap fun | .virt a => some a | _ => none
def AP.key (a : AP W) : Key W := if a.p.sp then .spend (a.note o P) else
  if a.isV o P then .virt (P.vt.a (val o) a.p.o a.p.row) else .out (a.cm o P) a.p.v
def WB.ks (z : WB W) (k : Nat) : List (Key W) := ((z.x o P k).g.zip (z.vw k).pos).map fun q =>
  if q.1.1 then AP.key o P ⟨q.1.2, (z.vw k).rho, q.2⟩ else .off
def WB.fo (z : WB W) (k : Nat) : Option (W × U × U) :=
  if k + 1 = z.c then some ((z.vw k).kF, (z.vw k).w, (z.vw k).cap) else none
def Opn (D : List (Call W)) (d : W) : Key W → Prop
  | .off => d = zero o
  | .spend n => (∃ th, (DomainTagNumber.as, [th, n.cm o]) ∈ D ∧ d = o.H DomainTagNumber.as [th, n.cm o]) ∧ noteC o n ⊆ D
  | .out c v => (∃ th, (DomainTagNumber.ao, [th, c]) ∈ D ∧ d = o.H DomainTagNumber.ao [th, c]) ∧ ∃ a b, cmC o a b v ∈ D ∧ c = cmOf (val o) a b v
  | .virt a => VT o D d ∧ a = d
def FeeO (D : List (Call W)) (f : W) : Option (W × U × U) → Prop
  | none => f = zero o | some x => feeC o x.1 x.2.1 x.2.2 ∈ D ∧ f = feeDesc (val o) P x.1 x.2.1 x.2.2
/-- the link lk opens to the slots ks and the fee slot fe -/
def COpn (D : List (Call W)) (lk : Lk W) (ks : List (Key W)) (fe : Option (W × U × U)) : Prop :=
  linkC o P lk ⊆ D ∧ ∃ (L : List (W × Key W)) (f : W), (DomainTagNumber.B, L.map (·.1) ++ [f]) ∈ D ∧
    lk.b = o.H DomainTagNumber.B (L.map (·.1) ++ [f]) ∧ ks = L.map (·.2) ∧ (∀ e ∈ L, Opn o D e.1 e.2) ∧ FeeO o P D f fe

theorem map_snd_eq {α β : Type} {R : α → β → Prop} (fn : ∀ {a b b'}, R a b → R a b' → b = b') {L L' : List (α × β)}
    (h : ∀ e ∈ L, R e.1 e.2) (h' : ∀ e ∈ L', R e.1 e.2) (e : L.map (·.1) = L'.map (·.1)) : L.map (·.2) = L'.map (·.2) := by
  induction L generalizing L' with
  | nil => cases L' <;> simp_all
  | cons a L ih => cases L' with
    | nil => simp at e
    | cons b L' =>
      simp only [map_cons, cons.injEq] at e ⊢
      exact ⟨fn (h a (.head _)) (e.1 ▸ h' b (.head _)), ih (fun x m => h x (.tail _ m)) (fun x m => h' x (.tail _ m)) e.2⟩

theorem flat_idx {α β : Type} {f : α → List β} {g : Nat → List β} {l : List α} {a : Nat}
    (h : ∀ i x, l[i]? = some x → f x = g (a + i)) : l.flatMap f = (range' a l.length).flatMap g := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [flatMap_cons, length_cons, range'_succ, flatMap_cons, h 0 x rfl, ih (a := a + 1) fun i y e => by rw [h (i + 1) y e]; congr 1; omega]
    rfl
theorem subperm_fm {α β : Type} {a b : List α} (f : α → Option β) (h : a <+~ b) : a.filterMap f <+~ b.filterMap f :=
  let ⟨l, p, s⟩ := h; ⟨l.filterMap f, p.filterMap f, s.filterMap f⟩
/-- entries at distinct places -/
theorem pick {α γ : Type} (L : Nat → List α) (J : List Nat) (I : List γ) (j i : γ → Nat) (f : γ → α)
    (nd : (I.map fun x => (j x, i x)).Nodup) (h : ∀ x ∈ I, j x ∈ J ∧ (L (j x))[i x]? = some (f x)) : I.map f <+~ J.flatMap L := by
  have := subperm_fm (fun y => some y.2) (subperm_of_subset (l₁ := I.map fun x => ((j x, i x), f x))
    (l₂ := J.flatMap fun k => (L k).zipIdx.map fun y => ((k, y.2), y.1)) (.of_map Prod.fst (by rwa [map_map])) fun y m => by
      obtain ⟨x, mx, rfl⟩ := mem_map.1 m
      exact mem_flatMap.2 ⟨_, (h x mx).1, mem_map.2 ⟨(_, _), mem_zipIdx_iff_getElem?.2 (h x mx).2, rfl⟩⟩)
  simpa [filterMap_flatMap, filterMap_map, Function.comp_def, map_flatMap, zipIdx_map_fst] using this
theorem fm_ks {β} (f : Key W → Option β) (h : f .off = none) (z : WB W) (J : List Nat) :
    (J.flatMap (z.ks o P)).filterMap f = (J.flatMap (z.cell o P)).filterMap fun a => f (a.key o P) := by
  simp only [filterMap_flatMap, WB.ks, WB.cell, filterMap_map, filterMap_filterMap]
  congr 1; funext k; congr 1; funext q; cases e : q.1.1 <;> simp [e, h]
theorem cnt {α} (f : α → Key W) (h : ∀ a, f a ≠ .off) (l : List α) :
    (insOf (l.map f)).length + (outsOf (l.map f)).length + (virtOf (l.map f)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [insOf, outsOf, virtOf, map_cons, filterMap_cons] at ih ⊢
    cases e : f a <;> simp only [length_cons] <;> first | omega | exact (h a e).elim

variable {o P} {P' : Par} {D : List (Call W)} (c : Cx o P D)
include c
theorem Cx.par (c' : Cx o P' D) : ∃ v : Par, P' = { v with off := P.off } :=
  ⟨P', by rw [show P.off = P'.off from funext fun x => (c.ok.on x).trans (c'.ok.on x).symm]⟩
theorem Cx.note {n n' : Note W} (a : noteC o n ⊆ D) (b : noteC o n' ⊆ D) (e : n.cm o = n'.cm o) : n = n' := by
  simp only [noteC, cons_subset] at a b
  obtain ⟨k, p, v⟩ := c.cm a.1 b.1 e
  obtain ⟨r, q⟩ := c.two a.2.1 b.2.1 k
  cases n; cases n'; simp_all
omit c in
theorem Opn.tag {d k} (a : Opn o D d k) : k = .off ∨ ∃ t, Tag o D t d ∧
    match k with | .spend _ => t = DomainTagNumber.as | .out .. => t = DomainTagNumber.ao | _ => 128 ≤ t := by
  cases k with
  | off => exact .inl rfl
  | virt => obtain ⟨t, l, x⟩ := a.1; exact .inr ⟨t, x, l⟩
  | _ => obtain ⟨_, x⟩ := a.1; exact .inr ⟨_, ⟨_, x⟩, rfl⟩
theorem Cx.opn {d k k'} (a : Opn o D d k) (b : Opn o D d k') : k = k' := by
  rcases a.tag with rfl | ⟨t, x, u⟩ <;> rcases b.tag with rfl | ⟨t', x', u'⟩
  · rfl
  · exact (c.nz x' a).elim
  · exact (c.nz x b).elim
  cases c.tag x x'
  cases k <;> cases k' <;> simp only [DomainTagNumber.as, DomainTagNumber.ao] at u u' <;> try omega
  · rfl
  · exact (c.nz x a).elim
  · obtain ⟨⟨_, m, e⟩, n⟩ := a; obtain ⟨⟨_, m', e'⟩, n'⟩ := b
    rw [c.note n n' (c.two m m' (e.symm.trans e')).2]
  · obtain ⟨⟨_, m, e⟩, _, _, n, r⟩ := a; obtain ⟨⟨_, m', e'⟩, _, _, n', r'⟩ := b
    have := (c.two m m' (e.symm.trans e')).2
    rw [this, (c.cm n n' (r.symm.trans (this.trans r'))).2.2]
  · exact (c.nz x b).elim
  · rw [a.2, b.2]
theorem Cx.feeH {f x} (a : FeeO o P D f (some x)) : f = o.H DomainTagNumber.f [x.1, (val o).n2 x.2.1 x.2.2] := by
  simpa only [feeDesc, u_on c.ok.on, uN_on c.ok.on, vH] using a.2
theorem Cx.feeo {f k k'} (a : FeeO o P D f k) (b : FeeO o P D f k') : k = k' := by
  cases k <;> cases k'
  · rfl
  · exact (c.nc.ne b.1 ((c.feeH b).symm.trans a)).elim
  · exact (c.nc.ne a.1 ((c.feeH a).symm.trans b)).elim
  · obtain ⟨e1, e2, e3⟩ := c.fee a.1 b.1 (a.2.symm.trans b.2)
    rw [Prod.ext e1 (Prod.ext e2 e3)]
theorem Cx.copn {l l' ks ks' f f'} (a : COpn o P D l ks f) (b : COpn o P D l' ks' f')
    (e : l.cell (val o) P = l'.cell (val o) P) : l = l' ∧ ks = ks' ∧ f = f' := by
  obtain ⟨a, L, x, m, q, rfl, s, g⟩ := a
  obtain ⟨b, L', x', m', q', rfl, s', g'⟩ := b
  cases c.link a b e
  obtain ⟨e1, e2⟩ := append_inj' (c.nc.args m m' (q.symm.trans q')).2 rfl
  cases e2
  exact ⟨rfl, map_snd_eq (R := Opn o D) c.opn s s' e1, c.feeo g g'⟩
/-- an output shown at place i of another opening of the same cell -/
theorem Cx.cond {l l' ks f as d y v} {i : Nat} (a : COpn o P D l ks f) (b : linkC o P l' ⊆ D) (m' : (DomainTagNumber.B, as) ∈ D)
    (q' : l'.b = o.H DomainTagNumber.B as) (e : l.cell (val o) P = l'.cell (val o) P) (h : as[i]? = some d) (p : Opn o D d (.out y v)) :
    ks[i]? = some (.out y v) := by
  obtain ⟨a, L, x, m, q, rfl, s, g⟩ := a
  cases c.link a b e
  cases (c.nc.args m m' (q.symm.trans q')).2
  rcases Nat.lt_or_ge i L.length with lt | ge
  · rw [getElem?_append_left (by simpa), getElem?_map, getElem?_eq_getElem lt] at h
    cases h
    rw [getElem?_map, getElem?_eq_getElem lt, Option.map_some, c.opn (s _ (getElem_mem lt)) p]
  · rw [getElem?_append_right (by simpa)] at h
    cases mem_singleton.1 (mem_of_getElem? h)
    obtain ⟨_, m1, e1⟩ := p.1
    cases f with
    | none => exact (c.nc.ne m1 (e1.symm.trans g)).elim
    | some y => cases (c.nc.args m1 g.1 (e1.symm.trans (c.feeH g))).1
theorem Cx.ap_note {a : AP W} (h : posC o P a.rho a.p ⊆ D) (s : a.p.sp = true) : noteC o (a.note o P) ⊆ D := by
  obtain ⟨_, k, f, _⟩ := sp_eq (o := o) c.ok.on s a.rho
  simp only [posC, s, ite_true, cons_subset, k, f] at h
  exact cons_subset.2 ⟨h.1, cons_subset.2 ⟨h.2.2.2.1, nil_subset _⟩⟩

variable {Au Au' : Auth} {Hs' : Hist} {N : Slot o P Hs} {N' : Slot o P' Hs'} {Sg Sg' : W × W → Prop} {z z' : WB W}
theorem Cx.apO {k a} (h : APk N D z k a) : Opn o D (a.p.a (val o) P a.rho) (a.key o P) := by
  unfold AP.key
  cases v : a.isV o P
  · rw [(real_eq c.ok.on v a.rho 0).1]
    cases s : a.p.sp
    · exact ⟨⟨_, h.pos (by simp [posC, s, AP.cm]), rfl⟩, _, _, h.pos (.head _), rfl⟩
    · exact ⟨⟨a.p.z, h.pos (by simp [posC, s, note_cm s, AP.cm]), by rw [note_cm s]; rfl⟩, c.ap_note h.pos s⟩
  · have e : a.p.a (val o) P a.rho = P.vt.a (val o) a.p.o a.p.row := by simp [Pos.a, show a.p.isV (val o) P = true from v]
    rw [(h.ok.kind v).1, e]; exact ⟨(N.va (isV_on v) _ _).mono (h.virt v).1, rfl⟩
theorem Cx.bodyO (h : BOk Au N Sg D z) {k} (hk : k < z.c) :
    COpn o P D (z.lk o P k) (z.ks o P k) (z.fo k) ∧ z.A o k = (z.lk o P k).cell (val o) P := by
  obtain ⟨v, _, cs, _⟩ := h.v k hk
  have hB : (DomainTagNumber.B, descs o P (z.x o P k) (z.vw k)) ∈ D := cs (by simp [callsV])
  have hf : feeC o (z.vw k).kF (z.vw k).w (z.vw k).cap ∈ D := cs (by simp [callsV])
  have hl : linkC o P ((z.vw k).link (val o) P (z.x o P k)) ⊆ D := fun _ m => cs (by simp [callsV, m])
  let L : List (W × Key W) := ((z.x o P k).g.zip (z.vw k).pos).map fun q =>
    (if q.1.1 then q.2.a (val o) P (z.vw k).rho else zero o, if q.1.1 then AP.key o P ⟨q.1.2, (z.vw k).rho, q.2⟩ else .off)
  have e : descs o P (z.x o P k) (z.vw k) = L.map (·.1) ++
      [if (z.x o P k).last then feeDesc (val o) P (z.vw k).kF (z.vw k).w (z.vw k).cap else zero o] := by
    simp only [descs, on_zip, L, map_map]; rfl
  refine ⟨⟨hl, L, _, e ▸ hB, by rw [← e]; rfl, by simp only [L, map_map]; rfl, fun y m => ?_, ?_⟩, v.cell⟩
  · obtain ⟨q, mq, rfl⟩ := mem_map.1 m
    cases on : q.1.1
    · rfl
    · exact c.apO (a := ⟨q.1.2, _, q.2⟩) (h.cell hk (mem_filterMap.2 ⟨q, mq, by simp [on]⟩))
  · have : (z.x o P k).last = decide (k + 1 = z.c) := rfl
    unfold WB.fo; rw [this]; by_cases l : k + 1 = z.c <;> simp only [l, decide_true, decide_false, ite_true, ite_false]
    · exact ⟨hf, rfl⟩
    · rfl
/-- a cell word fixes the link, the actions and the fee slot -/
theorem Cx.cell_inj (c' : Cx o P' D) (h : BOk Au N Sg D z) (h' : BOk Au' N' Sg' D z') {k k'} (hk : k < z.c) (hk' : k' < z'.c)
    (e : z.A o k = z'.A o k') : z.lk o P k = z'.lk o P' k' ∧ z.ks o P k = z'.ks o P' k' ∧ z.fo k = z'.fo k' := by
  obtain ⟨v, rfl⟩ := c.par c'
  exact c.copn (c.bodyO h hk).1 (c'.bodyO h' hk').1 ((c.bodyO h hk).2.symm.trans (e.trans (c'.bodyO h' hk').2))
omit c in
theorem ins_cells (J : List Nat) : insOf (J.flatMap (z.ks o P)) = ((J.flatMap (z.cell o P)).filter (·.p.sp)).map (·.note o P) := by
  rw [insOf, fm_ks _ _ _ rfl, ← filterMap_eq_filter, map_filterMap]
  congr 1; funext a; cases s : a.p.sp <;> cases v : a.isV o P <;> simp [AP.key, s, v, Option.guard]
omit c in
theorem mv_ins : (z.mv o P).ins = insOf ((range z.c).flatMap (z.ks o P)) := (ins_cells _).symm
theorem Cx.mv_outs (h : BOk Au N Sg D z) : (z.mv o P).outs = outsOf ((range z.c).flatMap (z.ks o P)) := by
  have : (z.mv o P).outs = (z.outs o P).map fun a => (a.cm o P, a.p.v.toNat) := map_congr_left fun a m => by
    obtain ⟨m, s⟩ := mem_filter.1 m
    obtain ⟨k, _, y⟩ := h.ap m
    rw [(y.out c s).1]
  rw [this, outsOf, fm_ks _ _ _ rfl, WB.outs, ← filterMap_eq_filter, map_filterMap]
  congr 1; funext a; cases s : a.p.sp <;> cases v : a.isV o P <;> simp [AP.key, AP.out, s, v, Option.guard]
theorem Cx.count (h : BOk Au N Sg D z) :
    (z.mv o P).ins.length + (z.mv o P).outs.length + (virtOf ((range z.c).flatMap (z.ks o P))).length = z.b.n.toNat := by
  have := cnt (AP.key o P) (fun a => by unfold AP.key; split; nofun; split <;> nofun) (z.aps o P)
  rw [← h.count.2.2.1, ← h.aps_pairs c, length_map, ← this, mv_ins, c.mv_outs h]
  simp only [insOf, outsOf, virtOf, fm_ks, filterMap_map]; rfl
theorem Cx.cells (h : BOk Au N Sg D z) : 0 < z.c ∧ z.c < 2 ^ 16 :=
  ⟨(h.cells c).1, by have := h.count.2.1; have := (h.cells c).2.2; have := c.ok.sum.2; omega⟩
/-- NON-MALLEABILITY: the id fixes the signed part, the inputs, the outputs, every link, descriptor and the fee slot. -/
theorem Cx.same_id (c' : Cx o P' D) (h : BOk Au N Sg D z) (h' : BOk Au' N' Sg' D z') (e : z.b.m o P = z'.b.m o P) :
    z.b.toHd = z'.b.toHd ∧ (z.mv o P).ins = (z'.mv o P').ins ∧ (z.mv o P).outs = (z'.mv o P').outs ∧
    ∀ k < z.c, z.lk o P k = z'.lk o P' k ∧ z.ks o P k = z'.ks o P' k ∧ z.fo k = z'.fo k := by
  have hd := c.hd (mC_sub h.hd) (mC_sub h'.hd) h.short h'.short e
  have n : z'.c = z.c := by simp only [WB.c, hd]
  have q := fun k (hk : k < z.c) => c.cell_inj c' h h' hk (n ▸ hk) (by simp only [WB.A, hd])
  rw [mv_ins, mv_ins, c.mv_outs h, c'.mv_outs h', n, flatMap_congr fun k m => (q k (mem_range.1 m)).2.1]
  exact ⟨hd, rfl, rfl, q⟩
/-- whoever opens rk of a cell that spends a note of key K opens it on K's authority word -/
theorem Cx.handle (h : BOk Au N Sg D z) {k a al au blinds} {K : PK W} (hk : k < z.c) (m : a ∈ z.cell o P k) (s : a.p.sp = true)
    (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) (rc : rkC o al au blinds ⊆ D)
    (e : rkOf (val o) P al (blinds.map (owOf (val o) au)) = (z.lk o P k).rk) : au = K.au := by
  have y := h.cell hk m
  obtain ⟨_, _, cs, _⟩ := h.v k hk
  simp only [rkC, keyC, cons_subset] at rc kc
  have os := (c.rk rc.1 (cs (by simp [callsV])) e).2
  obtain ⟨b, hb, eb⟩ := mem_map.1 (os ▸ mem_map_of_mem (f := fun p : Po W => p.o) (of_mem_zip y.mem).2)
  have p := y.pos
  simp only [posC, s, ite_true, cons_subset] at p
  simp only [AP.note, PK.pk, u_on c.ok.on, (sp_eq (o := o) c.ok.on s a.rho).1] at pk
  exact (c.two (rc.2 (mem_map_of_mem hb)) kc.1 (eb.trans (c.two p.2.2.1 kc.2.2.1 pk).1)).1
theorem Cx.owner (h : BOk Au N Sg D z) {k a} {K : PK W} (hk : k < z.c) (m : a ∈ z.cell o P k) (s : a.p.sp = true)
    (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) : (z.sw k).au = K.au := by
  obtain ⟨v, cs, _⟩ := h.s k hk
  obtain ⟨⟨l, _⟩, e⟩ := c.bodyO h hk
  simp only [callsS, append_subset, cons_subset, linkC] at cs l
  exact c.handle h hk m s kc pk (cons_subset.2 ⟨cs.1.1, cs.2⟩) (c.two cs.1.2.1 l.2.1 (v.opn.symm.trans e)).1

end LedgerRules.Safe
