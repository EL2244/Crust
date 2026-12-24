import LedgerRules.LiveMake
/-! The words of an honest body are distinct, or a collision is among the listed calls. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Sound o P Hs}

def noteC (o : Ops W) (n : Note W) : Call W := (DomainTagNumber.cm, [kOf (val o) n.rcm n.pk, n.psi, (val o).n n.v])
variable (o P) in
/-- nf: the calls of Nf -/
def itemC (nf : W → U → List (Call W)) (au rho : W) (e : U) (a : Item W) : List (Call W) := noteC o a.1.nt ::
  if a.1.sp then (DomainTagNumber.mk, [a.2.2.1, owOf (val o) au a.2.1, a.1.nt.rcm, a.1.nt.psi]) ::
    (nf (a.key o P au) e ++ nf (a.key o P au) (e + 1)) else [(DomainTagNumber.pad, [rho, a.2.2.1])]
variable (o P) in
/-- calls behind the words of a version at index e and a fee -/
def planC (nf : W → U → List (Call W)) (p : Plan W) (all : List (Item W)) (f : W × W × U × U) (e : U) (fee : Nat) : List (Call W) :=
  noteC o (atFee (p.change o f) fee) :: (DomainTagNumber.A, [p.prev.rk, p.prev.rest (val o) P]) :: all.flatMap (itemC o P nf p.au (p.rho o) e)
/-- calls behind the salts of the pads -/
def saltC (o : Ops W) (ck : W) (n : Nat) : List (Call W) := (List.range n).map fun i => (DomainTagNumber.co, [ck, (val o).n (.ofNat (4 * i + 2))])
def Item.words (Hs : Hist) (au : W) (e : U) (a : Item W) : List W := [(a.pair o P Hs au e).1, (a.pair o P Hs au e).2]

variable {D : List (Call W)} (c : NC o.H (zero o) D) (hP : P.Ok)
theorem shown_nodup {x : Nat} {l : List (W × W)} (h : (l.flatMap fun g => [g.1, g.2]).Nodup) : (shown (l.map (x, ·))).Nodup := by
  have : (shown (l.map (x, ·))).map Prod.snd = l.flatMap fun g => [g.1, g.2] := by
    simp [shown, dated, List.map_flatMap, List.flatMap_map]
  rw [← this, List.Nodup, List.pairwise_map] at h
  exact h.imp fun n e => n (congrArg _ e)
include c
theorem psi_of_cm {n n' : Note W} (a : noteC o n ∈ D) (b : noteC o n' ∈ D) (e : n.cm o = n'.cm o) : n.psi = n'.psi := by
  have := (c.args a b e).2; simp_all
theorem nf_ne {mk j t xs} (a : N.nfC mk j ⊆ D) (b : (t, xs) ∈ D) (ht : t ≠ DomainTagNumber.nf ∧ t < 64) : Hs.Nf (val o) mk j ≠ o.H t xs := by
  obtain ⟨t', ys, m, e, k⟩ := N.nf_tag mk j
  intro q; have := (c.args (a m) b (e ▸ q)).1; omega
section
variable {au rho gr : W} {e : U} {a b : Item W} {rg} (ha : ItemOk o P au rho gr a rg) (ca : itemC o P N.nfC au rho e a ⊆ D)
include ha ca
theorem word_cases {x} (m : x ∈ a.words (o := o) (P := P) Hs au e) :
    (a.1.sp = true ∧ ∃ j, x = Hs.Nf (val o) (a.key o P au) j ∧ N.nfC (a.key o P au) j ⊆ D ∧
      (DomainTagNumber.mk, [a.2.2.1, owOf (val o) au a.2.1, a.1.nt.rcm, a.1.nt.psi]) ∈ D) ∨
    (a.1.sp = false ∧ noteC o a.1.nt ∈ D ∧ (DomainTagNumber.pad, [rho, a.2.2.1]) ∈ D ∧ a.1.nt.psi = o.H DomainTagNumber.pad [rho, a.2.2.1] ∧
      (x = a.1.nt.cm o ∨ x = a.1.nt.psi)) := by
  unfold itemC at ca; unfold Item.words Item.pair at m
  cases s : a.1.sp
  · simp only [s, Bool.false_eq_true, if_false, List.cons_subset, List.mem_cons, List.not_mem_nil, or_false] at ca m
    exact .inr ⟨rfl, ca.1, ca.2.1, ha.psi s, m⟩
  · simp only [s, if_true, List.cons_subset, List.append_subset, List.mem_cons, List.not_mem_nil, or_false] at ca m
    rcases m with m | m
    · exact .inl ⟨rfl, _, m, ca.2.2.1, ca.2.1⟩
    · exact .inl ⟨rfl, _, m, ca.2.2.2, ca.2.1⟩
include hP in
theorem word_eq (hb : ItemOk o P au rho gr b rg) (cb : itemC o P N.nfC au rho e b ⊆ D) {x} (m : x ∈ a.words (o := o) (P := P) Hs au e)
    (m' : x ∈ b.words (o := o) (P := P) Hs au e) : (a.1.sp, a.1.nt.psi) = (b.1.sp, b.1.nt.psi) := by
  rcases word_cases c ha ca m with ⟨s, j, e1, n, k⟩ | ⟨s, n, k, p, e1⟩ <;>
    rcases word_cases c hb cb m' with ⟨s', j', e2, n', k'⟩ | ⟨s', n', k', p', e2⟩
  · have := (N.nf_inj c n n' (e1 ▸ e2)).1
    simp only [Item.key, mkOf, ChainCircuits.u_on o hP.on] at this
    have := (c.args k k' this).2
    simp_all
  · rcases e2 with e2 | e2
    · exact (nf_ne c n n' (by decide : DomainTagNumber.cm ≠ DomainTagNumber.nf ∧ DomainTagNumber.cm < 64) (e1 ▸ e2)).elim
    · exact (nf_ne c n k' (by decide) (e1 ▸ e2.trans p')).elim
  · rcases e1 with e1 | e1
    · exact (nf_ne c n' n (by decide : DomainTagNumber.cm ≠ DomainTagNumber.nf ∧ DomainTagNumber.cm < 64) (e2 ▸ e1)).elim
    · exact (nf_ne c n' k (by decide) (e2 ▸ e1.trans p)).elim
  · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · rw [s, s', psi_of_cm c n n' (e1.symm.trans e2)]
    · exact absurd (c.args n k' ((e1.symm.trans e2).trans p')).1 (by decide : DomainTagNumber.cm ≠ DomainTagNumber.pad)
    · exact absurd (c.args n' k ((e2.symm.trans e1).trans p)).1 (by decide : DomainTagNumber.cm ≠ DomainTagNumber.pad)
    · rw [s, s', ← e1, ← e2]
theorem words_nodup : (a.words (o := o) (P := P) Hs au e).Nodup := by
  unfold itemC at ca; unfold Item.words Item.pair
  cases s : a.1.sp
  · simp only [s, Bool.false_eq_true, if_false, List.cons_subset] at ca ⊢
    have : a.1.nt.cm o ≠ a.1.nt.psi := fun q => absurd (c.args ca.1 ca.2.1 (q.trans (ha.psi s))).1 (by decide : DomainTagNumber.cm ≠ DomainTagNumber.pad)
    simp [this]
  · simp only [s, if_true, List.cons_subset, List.append_subset] at ca ⊢
    have : Hs.Nf (val o) (a.key o P au) e ≠ Hs.Nf (val o) (a.key o P au) (e + 1) := fun q => by
      have := congrArg UInt64.toNat (N.nf_inj c ca.2.2.1 ca.2.2.2 q).2
      have l := e.toNat_lt; rw [UInt64.toNat_add] at this; simp at this; omega
    simp [this]
theorem chg_ne {n : Note W} {xs} (cn : noteC o n ∈ D) (cA : (DomainTagNumber.A, xs) ∈ D) (ps : n.psi = o.H DomainTagNumber.A xs) :
    n.cm o ∉ a.words (o := o) (P := P) Hs au e := by
  intro m
  rcases word_cases c ha ca m with ⟨s, j, e1, n1, k⟩ | ⟨s, n1, k, p, e1 | e1⟩
  · exact nf_ne c n1 cn (by decide : DomainTagNumber.cm ≠ DomainTagNumber.nf ∧ DomainTagNumber.cm < 64) e1.symm
  · exact absurd (c.args cA k ((ps.symm.trans (psi_of_cm c cn n1 e1)).trans p)).1 (by decide)
  · exact absurd (c.args cn k (e1.trans p)).1 (by decide : DomainTagNumber.cm ≠ DomainTagNumber.pad)
end
include hP
theorem PlanOk.nodup {p : Plan W} {nk all f x1 rg an find hist sig ws} (h : PlanOk o P p nk all f x1 rg)
    (e : p.wits o P nk an find hist sig = some ws) (x fee) (cs : planC o P N.nfC p all f (.ofNat (P.x an.n)) fee ⊆ D)
    (hk : (all.map fun a => (a.1.sp, a.1.nt.psi)).Nodup) :
    ((p.body o P Hs x fee ws).cmF :: (p.body o P Hs x fee ws).pairs.flatMap fun g => [g.1, g.2]).Nodup := by
  have cF : (p.body o P Hs x fee ws).cmF = (atFee (p.change o f) fee).cm o := by simp only [Plan.body, h.chg hP]; rfl
  simp only [planC, List.cons_subset] at cs
  have ci : ∀ a ∈ all, itemC o P N.nfC p.au (p.rho o) (.ofNat (P.x an.n)) a ⊆ D :=
    fun a m y my => cs.2.2 (List.mem_flatMap.2 ⟨a, m, my⟩)
  rw [h.pairs hP e, cF, List.flatMap_map, List.nodup_cons]
  constructor
  · intro m
    obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
    refine chg_ne c (h.item a ma) (ci a ma) cs.1 cs.2.1 ?_ m
    have := h.prevA (k := 0) rfl
    rw [if_pos rfl, h.lenAs] at this; exact this
  · rw [List.Nodup, List.pairwise_map] at hk
    refine List.pairwise_flatMap.2 ⟨fun a m => words_nodup c (h.item a m) (ci a m), hk.imp_of_mem fun {a b} ma mb n y my z mz q => ?_⟩
    exact n (word_eq c hP (h.item a ma) (ci a ma) (h.item b mb) (ci b mb) my (q ▸ mz))
/-- labels of a built plan are distinct when the inputs' psi are -/
theorem Built.labels (num : NumInj o) {Au ks nk x q ck p all f rg e fee} (h : Built o P Au ks nk x q ck p all f rg)
    (cs : planC o P N.nfC p all f e fee ⊆ D)
    (sc : saltC o ck q.outs.length ⊆ D) (hi : (q.ins.map (·.2.psi)).Nodup) :
    (all.map fun a => (a.1.sp, a.1.nt.psi)).Nodup := by
  have ci : ∀ a ∈ all, itemC o P N.nfC p.au (p.rho o) e a ⊆ D :=
    fun a m y my => cs (.tail _ (.tail _ (List.mem_flatMap.2 ⟨a, m, my⟩)))
  have ln := h.size.2; have := hP.sum.2
  have s1 : ((all.filter (·.1.sp)).map (·.1.nt.psi)).Nodup := by
    have := (h.ins.map (·.1.psi)).nodup_iff
    simp only [List.map_map] at this; exact this.2 hi
  have s2 : ((all.filter (!·.1.sp)).map (·.2.2.1)).Nodup := by
    obtain ⟨l, sb, pm⟩ := h.salt
    refine pm.nodup_iff.2 (List.Nodup.sublist (sb.map _) ?_)
    rw [List.Nodup, List.pairwise_map]
    refine List.nodup_range.imp_of_mem fun {i j} mi mj n q => n ?_
    have := (c.args (sc (List.mem_map_of_mem mi)) (sc (List.mem_map_of_mem mj)) q).2
    have := congrArg UInt64.toNat (num.n (List.singleton_inj.1 (List.cons.inj this).2))
    simp only [List.mem_range, UInt64.toNat_ofNat'] at *; omega
  rw [List.Nodup, List.pairwise_map] at s1 s2
  rw [← ((List.filter_append_perm (·.1.sp) all).map _).nodup_iff, List.Nodup, List.pairwise_map, List.pairwise_append]
  refine ⟨s1.imp fun n q => n (congrArg Prod.snd q), s2.imp_of_mem fun {a b} ma mb n q => n ?one, fun a ma b mb q => ?two⟩
  case one =>
    have ⟨ma, sa⟩ := List.mem_filter.1 ma; have ⟨mb, sb⟩ := List.mem_filter.1 mb
    have sa : a.1.sp = false := by simpa using sa
    have sb : b.1.sp = false := by simpa using sb
    have q : a.1.nt.psi = b.1.nt.psi := congrArg Prod.snd q
    rw [(h.ok.item a ma).psi sa, (h.ok.item b mb).psi sb] at q
    simpa using (c.args (ci a ma (by simp [itemC, sa])) (ci b mb (by simp [itemC, sb])) q).2
  case two =>
    have sa := (List.mem_filter.1 ma).2; have sb := (List.mem_filter.1 mb).2
    have q : a.1.sp = b.1.sp := congrArg Prod.fst q
    simp_all
end LedgerRules.ChainCircuits
