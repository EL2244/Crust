import LedgerRules.WordEvents
/-! Non-malleability on words (two bodies with one txid, on any branches, from their own witnesses alone); no value across ranges. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {J : Nat}
  {Hn : List (HN W)} {Ns : List (Note W)}
variable (o P Hs J Hn Ns) in
/-- what b does to known notes, b' does too; only the fee moves, out of the change -/
structure Follows (b b' : Body W) : Prop where
  hd : b.toHd = b'.toHd
  ins : ∀ x ∈ Hn, ∀ g ∈ b.pairs, x.hit o P Hs J g = true → ∃ g ∈ b'.pairs, x.hit o P Hs J g = true
  outs : ∀ n ∈ Ns, n.cm o ∈ b.pairs.map (·.1) → (n.cm o, n.psi) ∈ b'.pairs
  chg : ∀ n ∈ Ns, b.cmF = n.cm o → ∃ w : U, b.fee ≤ w ∧ b'.fee ≤ w ∧ n.v = w - b.fee ∧ b'.cmF = Note.cm o { n with v := w - b'.fee }
theorem Fam.follows (c : Cx o P D) {z z'} (h : F.B Sg D z) (h' : F.B Sg D z') (e : z.b.m o P = z'.b.m o P) (hJ : z'.b.x.toNat < J)
    (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D) (ns : ∀ n ∈ Ns, noteC o n ⊆ D) : Follows o P Hs J Hn Ns z.b z'.b := by
  have c1 := cx (F := F) c z.t; have c2 := cx (F := F) c z'.t
  obtain ⟨hd, ei, eo, q⟩ := c1.same_id c2 h h' e
  refine ⟨hd, fun x m g mg t => ?_, fun n m u => ?_, fun n m u => ?_⟩
  · obtain ⟨a, ma, rfl⟩ := h.pair c1 mg
    obtain ⟨s, k, _⟩ := Fam.hit c h (hn x m).1 (hn x m).2 ma t
    obtain ⟨a', ma', n⟩ := mem_map.1 (ei ▸ mem_map_of_mem s : a.note o P ∈ (F.mv z').ins)
    obtain ⟨m2, s'⟩ := mem_filter.1 ma'; have s := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap ma; obtain ⟨_, _, p'⟩ := h'.ap m2
    obtain ⟨f1, f2, f3, f4, _⟩ := c.scm (r := a'.rho) (r' := a.rho) p'.pos p.pos s' s ((note_cm s').symm.trans ((congrArg (Note.cm o) n).trans (note_cm s)))
    exact ⟨_, h'.aps_pairs c2 ▸ mem_map_of_mem m2, any_eq_true.2 ⟨_, mem_range.2 hJ, Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 ((p'.shows c2 s').1.trans
      (congrArg (Hs.Nf (val o) · _) (Eq.trans (show a'.mkk o P = a.mkk o P by simp only [AP.mkk, Pos.mkk, f1, f2, f3, f4]) k)))))⟩⟩
  · obtain ⟨k, mk, r⟩ := h.leaf c1 (mem_append_left _ u) ⟨_, ns n m (.head _), rfl⟩
    rcases mem_append.1 mk with s0 | s
    · obtain ⟨a, s, rfl⟩ := mem_map.1 s0
      obtain ⟨_, _, p⟩ := h.ap (mem_filter.1 s).1
      refine (Fam.pairs_of c h' (l := [n]) (forall_mem_singleton.2 (ns n m)) (subperm_of_subset (nodup_singleton _) fun _ y => ?_)).subset (.head _)
      cases mem_singleton.1 y
      exact eo ▸ mem_map.2 ⟨a, s, Prod.ext ((p.out c1 (mem_filter.1 s).2).1.trans r) (congrArg UInt64.toNat (c.cm (p.pos (.head _)) (ns n m (.head _)) r).2.2)⟩
    · cases mem_singleton.1 s
      exact absurd ((fst_sub _).1.subset (((h.chg c1).1.trans r).symm ▸ u)) (nodup_cons.1 h.nodup).1
  · obtain ⟨a1, a2, a3, a4, _⟩ := h.chg c1; obtain ⟨b1, _, b3, b4, _⟩ := h'.chg c2
    have n0 : z'.c = z.c := by simp only [WB.c, hd]
    have l := (h.cells c1).1
    have f := (q (z.c - 1) (by omega)).2.2
    simp only [WB.fo, n0, Nat.sub_add_cancel l, ite_true, Option.some.injEq, Prod.mk.injEq] at f
    obtain ⟨k, p, v⟩ := c.cm a2 (ns n m (.head _)) (a1.symm.trans u)
    rw [n0, ← f.2.1] at b4; rw [n0] at b3
    refine ⟨_, UInt64.le_trans a3 a4, UInt64.le_trans b3 b4, v.symm, b1.trans ?_⟩
    simp only [Mk.cm, WB.chg, WB.A, n0, ← f.1, ← f.2.1, ← show z.b.As = z'.b.As from congrArg Hd.As hd] at k p ⊢
    rw [k, p]; rfl
/-- Run p holds the change, runs l do not, all passed dNet: the rest of the bundle puts in at least what it takes out. -/
theorem Fam.no_cross (c : Cx o P D) {z p n} {l : List (SReq W)} (h : F.B Sg D z) (r : Ran o P D p) (e : p.2.hd.m o P = z.b.m o P)
    (g : p.2.chg o P = some n) (a : p.2.net o P ≤ toInt p.2.hd.vbal) (b : ∀ q ∈ l, q.fee = none ∧ q.net o P ≤ 0) :
    (((F.mv z).outs.map (·.2)).sum : Nat) - sumV ((p.2 :: l).flatMap (·.acts false)) ≤ sumV (F.mv z).ins - sumV ((p.2 :: l).flatMap (·.acts true)) := by
  obtain ⟨hd, s⟩ := Fam.shown c h r e
  obtain ⟨_, f, u, _⟩ := s.chg n g
  have u := congrArg Prod.snd (cons.inj u).1
  have k := h.bal (cx c _); have := n.v.toNat_lt
  have t : sumV (l.flatMap (·.acts true)) ≤ sumV (l.flatMap (·.acts false)) := by
    induction l with
    | nil => exact Int.le_refl _
    | cons q l ih =>
      have ih := ih fun x m => b x (.tail _ m); obtain ⟨b1, b2⟩ := b q (.head _)
      simp only [SReq.net, SReq.chg, b1, sumV, flatMap_cons, map_append, sum_append, Option.map_none, Option.toList, map_nil, sum_nil] at ih b2 ⊢; omega
  simp only [SReq.net, sumV_nat, g, hd, WB.mv, map_map, Function.comp_def, svn, AP.note, atFee, flatMap_cons, map_append, sum_append, Option.toList,
    map_cons, map_nil, sum_cons, sum_nil, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at a u f t ⊢
  omega
def Fam.dead (F : Fam o P Hs) : Fam o P (dead Hs) := { F with N := fun t => (F.N t).dead }
/-- a body that passes the native checks of height t, with witnesses in X -/
theorem body_one {t as t' y} {X : List (Nat × Fact W × Wit W)} {C} (b : BodyOk o (F.at' t) Hs as t' y) (hd : hdC o y.1.toHd ⊆ C)
    (k : ∀ f ∈ y.1.facts o (F.at' t) y.2.2, ∃ w, (t, f, w) ∈ X ∧ True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w)) :
    ∃ z, z.b = y.1 ∧ F.dead.B Sg (C ++ X.flatMap fun x => witC (F.N x.1).sc.core x.2) z := by
  classical
  refine ⟨wbOf o (F.at' t) (fun f => if h : ∃ w, (t, f, w) ∈ X ∧ True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w) then some h.choose else none) y.1 y.2.2 t 0,
    rfl, wb_body (F.ok t) b.count b.nodup b.vbal b.short (hd.trans (subset_append_left ..)) fun f mf => ?_⟩
  have g := k f mf
  refine ⟨_, dite_eq_left g, g.choose_spec.2.1, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, g.choose_spec.1, ?_⟩), g.choose_spec.2.2⟩
  generalize g.choose = w at q; cases f <;> cases w <;> exact q
/-- two bundles, under the rules of heights t and u -/
theorem nonmal_two (hP : P.Ok) (num : NumInj o) {t u as as' t' u' y y'} {X : List (Nat × Fact W × Wit W)} (b : BodyOk o (F.at' t) Hs as t' y)
    (b' : BodyOk o (F.at' u) Hs as' u' y') (e : y.1.m o P = y'.1.m o P) (hJ : y'.1.x.toNat < J) (pk : ∀ x ∈ Hn, x.2.pk = x.1.pk o P) {B} :
    let C := hdC o y.1.toHd ++ hdC o y'.1.toHd ++ Hn.flatMap (·.calls (F.N 0).sc J) ++ Ns.flatMap (noteC o) ++ B
    let cl := fun x : Nat × Fact W × Wit W => witC (F.N x.1).sc.core x.2
    (NC o.H (zero o) (C ++ X.flatMap cl) → ∀ a ∈ [(t, y), (u, y')], ∀ f ∈ a.2.1.facts o (F.at' a.1) a.2.2.2,
      ∃ w, (a.1, f, w) ∈ X ∧ True1 o (F.at' a.1) (upH Hs (F.h a.1)) (F.Au a.1) Sg (f, w)) →
    OrBad o.H (zero o) C X cl (Follows o P Hs J Hn Ns y.1 y'.1) := by
  intro C cl k
  refine orBad fun nc => ?_
  obtain ⟨z, e1, h⟩ := body_one (C := C) b (by simp [C]) (k nc _ (.head _))
  obtain ⟨z', e2, h'⟩ := body_one (C := C) b' (by simp [C]) (k nc _ (.tail _ (.head _)))
  have := Fam.follows (Hn := Hn) (Ns := Ns) (J := J) ⟨nc, num, hP⟩ h h' (e1 ▸ e2 ▸ e) (e2 ▸ hJ)
    (fun x m => ⟨pk x m, fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩))))⟩)
    fun n m _ q => mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨n, m, q⟩)))
  rw [e1, e2] at this; exact ⟨this.1, this.2, this.3, this.4⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.nonmal_two
