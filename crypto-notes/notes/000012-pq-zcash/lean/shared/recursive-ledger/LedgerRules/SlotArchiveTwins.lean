import LedgerRules.TwinArchives
import LedgerRules.SlotNaturality
import LedgerRules.RerunOrderFree
/-! The recursive design on two archives that hold the same bodies, block by block, in any order. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.OrderedCore
open LedgerRules.PassiveSlot
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {P : Par} {Hs : Hist} {Ok : OrdC}
/-- the builder, on views that hold the same pairs, answers under the new order whenever it answers under the old -/
def BLo (P : Par) (Hs : Hist) (Ok : OrdC) : Prop := ∀ {W} [DecidableEq W] {o : Ops W} {l}, Gap.Ord o.lt → Gap.Ord l → Ok (reO o l) →
  ∀ {vs vs' ps rows}, VP vs vs' → ViewQ (· ≠ zero o) vs → (nrm P Hs).build o vs ps = some rows → ∃ rows', (nrm P Hs).build (reO o l) vs' ps = some rows'
theorem ar_live {X} {a a' : Arch W X} (h : AR a a') : a'.live (reO o l) P (nrm P Hs) = a.live o P (nrm P Hs) := funext fun mk => by
  unfold Arch.live; rw [h.vw.len]; exact all_eq h.vw fun _ _ r => r.symm.all_eq
def SRStep (o : Ops W) (l : W → W → Bool) (P : Par) (Hs : Hist) (s s' : Stp W) : Prop := (∃ x w x' w', s = .own (.v x) (.v [] w) ∧ s' = .own (.v x') (.v [] w') ∧
  ChainCircuits.R o (emp P) (H1 P Hs) box (.v x) (.v [] w) = some [] ∧ ChainCircuits.R (reO o l) (emp P) (H1 P Hs) box (.v x') (.v [] w') = some [] ∧ dJob o x' w' = dJob o x w) ∨
  ∃ x w, s = .own (.s x) (.s w) ∧ s' = s
theorem key_lo (hl : PLaw (emp P) Hs Ok) {x w t ps find} {an : Anc W} (s : F2 (PS o (emp P) find w.rho w.e) w.pos ps) (m1 : w.e = .ofNat ((emp P).x an.n))
    (hf : ∀ y q, find y = some q → q.length = P.dI + P.dH ∧ (val o).climb DomainTagNumber.nd y q = an.rt)
    (hh : ps.length = P.C → t.map Row.shape = (H1 P Hs).shape ∧ (emp P).ok ((H1 P Hs).chk (val (reO o l)) an.hr w.e (ps.map (·.key (val (reO o l)) (emp P) w.e)) t) = true)
    (a : ChainCircuits.R o (emp P) (H1 P Hs) box (.v x) (.v [] w) = some []) : let w' := { w with rt := an.rt, hr := an.hr, sp := an.sp, hist := t, pos := ps }
    ChainCircuits.R (reO o l) (emp P) (H1 P Hs) box (.v { x with anc := an.word o (emp P) }) (.v [] w') = some [] ∧ dJob o { x with anc := an.word o (emp P) } w' = dJob o x w := by
  have st : ps.map stp = w.pos.map stp := s.map_eq fun _ _ _ _ ⟨_, q, _⟩ => by subst q; rfl
  refine ⟨?_, by unfold dJob; dsimp only; erw [st]; rfl⟩
  have a := (LedgerRules.ite_some a).1
  simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at a
  obtain ⟨⟨a1, ⟨a2, a3⟩, _⟩, a4⟩ := a
  obtain ⟨h1, h2⟩ := hh (s.len.trans a2)
  refine ite_eq_left ?_
  simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨a1, ⟨s.len.trans a2, all_eq_true.2 fun y' ny => ?_⟩, h1⟩, ?_⟩
  · obtain ⟨y, my, q, rfl, _, ⟨rfl, _⟩ | u⟩ := s.flip.left ny
    · exact all_eq_true.1 a3 y my
    · exact Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (hf _ _ u).1, (Bool.and_eq_true_iff.1 (all_eq_true.1 a3 y my)).2⟩
  unfold V at a4 ⊢; rw [gap_ok_append, gap_ok_append, Bool.and_eq_true, Bool.and_eq_true] at a4 ⊢
  refine ⟨⟨?_, ?_⟩, hl.chk_mono (on_keys _ _ _ (by simp only [VPub.on, length_map]; exact a1.trans (s.len.trans a2).symm)) h2⟩
  · replace a4 := a4.1.1
    rw [(link_stp ..).1, (link_stp (P := emp P) ..).2] at a4 ⊢; dsimp only at a4 ⊢; rw [st]
    exact Bool.and_eq_true_iff.2 ⟨Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 (congrArg (ancOf (val o) (emp P) · an.rt an.hr an.sp) m1.symm))), (Bool.and_eq_true_iff.1 a4).2⟩
  · replace a4 := a4.1.2
    simp only [Par.ok, all_flatMap] at a4 ⊢
    refine all_eq_true.2 fun ⟨g, y'⟩ ny => ?_
    obtain ⟨⟨g', y⟩, my, z, q, z', _, u⟩ := (s.zip x.g).flip.left ny
    dsimp only at z z' u; subst z z'
    have := all_eq_true.1 a4 _ my
    simp only [Pos.cks, all_append, all_cons, Bool.and_eq_true] at this ⊢
    refine ⟨⟨this.1.1, this.1.2.1, this.1.2.2.1, Bool.or_eq_true_iff.2 (.inr (Bool.or_eq_true_iff.2 ?_)), this.1.2.2.2.2⟩, this.2⟩
    rcases u with ⟨_, u⟩ | u
    · exact .inl (by show (!(g.1 && (y.leaf (val o) (emp P) w.rho w.e).1)) = true; rw [u, Bool.and_false]; rfl)
    · exact .inr (beq_iff_eq.2 (hf _ _ u).2)
theorem prove_lo (hP : (emp P).Ok) (h0 : Gap.Ord o.lt) (ho : Gap.Ord l) (hn : Safe.NumInj o) (hl : PLaw (emp P) Hs Ok) {a a' : Arch W (Hs.S W)}
    (A : ArchOk o (emp P) (H1 P Hs) a) (A' : ArchOk (reO o l) (emp P) (H1 P Hs) a') (ar : AR a a') (nz : ViewQ (· ≠ zero o) a.views)
    (bl : BLo (emp P) Hs Ok) (k1 : Ok (reO o l)) (wd : ∀ v ∈ a'.views, v.pairs.length ≤ P.room) {nk p fee n z}
    (e : prove o (emp P) (H1 P Hs) a nk p [] fee n = some z) :
    ∃ z', prove (reO o l) (emp P) (H1 P Hs) a' nk p [] fee n = some z' ∧ z'.1.map (·.1) = z.1.map (·.1) ∧ F2 (SRStep o l P Hs) z.2 z'.2 := by
  obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
  rw [proveWith_eq] at e; obtain ⟨ws, e, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 ‹Option.filter _ _ = some ws›
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
  have le := A.spec.anc.le ea; have le' : n ≤ a'.views.length := ar.vw.len ▸ le
  obtain ⟨an', ea'⟩ : ∃ y, a'.ancs[n]? = some y := ⟨_, getElem?_eq_getElem (by have := A'.spec.anc.len; omega)⟩
  obtain ⟨n1, _, ⟨sn, rn, hr⟩, _⟩ := A'.spec.anc.opn n an' ea'
  have n0 : an'.n = an.n := n1.trans (A.spec.anc.opn n an ea).1.symm
  obtain ⟨ws', e', r⟩ := wits_lo (find' := a'.find (reO o l) (emp P) n) n0 (fun x q u => by
    obtain ⟨j, u1, _⟩ := bind_some u; obtain ⟨lt, u2, _⟩ := findIdx?_eq_some_iff_getElem.1 u1
    obtain ⟨t, mt, s⟩ := (ar.lv.take n).left (getElem_mem lt)
    obtain ⟨q', u'⟩ := Option.isSome_iff_exists.1 ((A'.find hP ea' x).2 ⟨t, mt, s.subset (contains_iff_mem.1 u2)⟩)
    exact ⟨q', u', UInt64.toNat_inj.1 ((A'.born hP le' u').1.trans (ar.born ▸ (A.born hP le u).1.symm))⟩) (fun _ _ => bl h0 ho k1 (ar.vw.take n) (nz.take n)) e
  have e' : p.wits (reO o l) (emp P) nk an' (a'.find (reO o l) (emp P) n) ((H1 P Hs).build (reO o l) (a'.views.take n)) [] = some ws' :=
    Eq.trans (by krfl) e'
  have b : p.body (reO o l) (emp P) (H1 P Hs) ((emp P).x an'.n) fee ws' = p.body o (emp P) (H1 P Hs) ((emp P).x an.n) fee ws := by
    unfold Plan.body; simp only [flatMap_def]
    rw [n0, r.map_eq (f := fun w => w.1.pos.map fun y => (y.g0 (val o) (emp P) (H1 P Hs) w.1.rho w.1.e, y.g1 (val o) (emp P) (H1 P Hs) w.1.rho w.1.e))
      fun _ _ _ _ ⟨_, _, q, s⟩ => by subst q; exact s.map_eq fun _ _ _ _ ⟨_, q, _⟩ => by subst q; rfl]; rfl
  generalize p.body o _ _ _ fee ws = bd at *
  have ln : (a'.views.take n).length = an'.n := by rw [n1, length_take]; exact Nat.min_eq_left le'
  have key : ∀ x w w', w' ∈ ws' → WR o (emp P) (a'.find (reO o l) (emp P) n) an' w w' → ChainCircuits.R o (emp P) (H1 P Hs) box (.v x) (.v [] w.1) = some [] →
      ChainCircuits.R (reO o l) (emp P) (H1 P Hs) box (.v { x with anc := an'.word o (emp P) }) (.v [] w'.1) = some [] ∧
      dJob o { x with anc := an'.word o (emp P) } w'.1 = dJob o x w.1 := fun x ⟨w, _⟩ _ m ⟨t, ps, z, s⟩ a => by
    subst z; dsimp only at s
    obtain ⟨⟨m1, _⟩, m3, m4, _⟩ := wits_mem e' _ m
    refine key_lo hl s m1 (fun y q u => ⟨((A'.find hP ea' _).1 _ u).1, ((A'.find hP ea' _).1 _ u).2.1⟩) (fun a2 => ?_) a
    have := hl.build_ok (o := reO o l) ho hn rn (by rw [length_map]; exact a2) (forall_mem_map.2 fun y my _ => by
      show (birth (reO o l) (emp P) y.path).toNat ≤ _
      rcases m4 y my with u | ⟨_, u⟩
      · rw [u, birth_no]; exact Nat.zero_le _
      · rw [ln, n1]; exact ((A'.find hP ea' _).1 _ u).2.2) m3 fun v m => wd v (mem_of_mem_take m)
    unfold HistOk at this; rw [← hr, ln, ← m1] at this; exact this
  have vo := (vOk_iff o (emp P) (H1 P Hs) box).1 q2
  refine ⟨([(bd, an'.n, an'.word (reO o l) (emp P))], (tabOf (reO o l) (emp P) bd (an'.word (reO o l) (emp P)) ws').map fun y => .own y.1 y.2),
    Option.bind_eq_some_iff.2 ⟨an', ea', by
    rw [proveWith_eq, e', Option.filter_some, ite_eq_left, Option.map_some, b]
    rw [b, Bool.and_eq_true, ar_live ar, n0]
    refine ⟨Eq.trans (congrArg _ (all_eq r fun _ _ ⟨_, _, q, s⟩ => by subst q; exact all_eq s fun _ _ ⟨_, q, _⟩ => by subst q; rfl)) q1,
      (vOk_iff _ _ _ box).2 fun k w' u => ?_⟩
    obtain ⟨w, u', t⟩ := (OR.get r.flip k).left u
    exact (key _ _ _ (mem_of_getElem? u) t (vo k w u')).1⟩, rfl, ?_⟩
  have := (r.zipIdx 0).imp (S := fun y y' => F2 (SRStep o l P Hs) [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y.2)) (.v [] y.1.1), .own (.s (bd.spub o (emp P) y.2)) (.s y.1.2)]
      [.own (.v (bd.vpub o (emp P) (an'.word o (emp P)) y'.2)) (.v [] y'.1.1), .own (.s (bd.spub o (emp P) y'.2)) (.s y'.1.2)]) fun ⟨w, k⟩ m ⟨w', _⟩ m' ⟨u, u'⟩ => by
    cases u'
    have := vo k w (mem_zipIdx_iff_getElem?.1 m)
    refine .cons (.inl ⟨_, _, { bd.vpub o (emp P) (an.word o (emp P)) k with anc := an'.word o (emp P) }, _, rfl, rfl, this, key _ _ _ (fst_mem_of_mem_zipIdx m') u this⟩) (.cons (.inr ⟨_, _, rfl, ?_⟩) .nil)
    obtain ⟨_, _, rfl, _⟩ := u; rfl
  rw [show tabOf (reO o l) (emp P) bd (an'.word (reO o l) (emp P)) ws' = tabOf o (emp P) bd (an'.word o (emp P)) ws' by krfl]
  simp only [tabOf, map_flatMap]
  generalize ws.zipIdx = s at this; generalize ws'.zipIdx = s' at this
  induction this with | nil => exact .nil | cons x _ ih => exact x.app ih
end LedgerRules.Criterion.TwoOrders.OrderedCore
