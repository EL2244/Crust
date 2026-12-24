import LedgerRules.PrivacyReorderProve
import LedgerRules.SlotNaturality
import LedgerRules.RerunNodeArchive
/-! The core under two orders: Prove. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.OrderedCore
open LedgerRules.PassiveSlot
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {Hs : Hist} {Ok : OrdC}
abbrev H1 (P : Par) (Hs : Hist) := nrm (emp P) Hs
def SR (o : Ops W) (l : W → W → Bool) (P : Par) (Hs : Hist) (s s' : Stp W) : Prop := (∃ x w r, s = .own (.v x) (.v [] w) ∧ s' = .own (.v x) (.v [] { w with hist := r }) ∧
  ChainCircuits.R o (emp P) (H1 P Hs) box (.v x) (.v [] w) = some [] ∧ ChainCircuits.R (reO o l) (emp P) (H1 P Hs) box (.v x) (.v [] { w with hist := r }) = some []) ∨
  ∃ x w, s = .own (.s x) (.s w) ∧ s' = s
theorem prove_re (g : Agree Q o.lt l) (c : Closed o Q) (hP : (emp P).Ok) (ho : Gap.Ord l) (hn : Safe.NumInj o) (hl : PLaw (emp P) Hs Ok)
    {a : Arch W (Hs.S W)} (A : ArchOk (reO o l) (emp P) (H1 P Hs) a) (v : ViewQ Q a.views) (h0 : Gap.Ord o.lt) (k0 : Ok o) (k1 : Ok (reO o l)) (wd : ∀ v ∈ a.views, v.pairs.length ≤ P.room) {nk p fee n z}
    (e : prove o (emp P) (H1 P Hs) a nk p [] fee n = some z) :
    ∃ z', prove (reO o l) (emp P) (H1 P Hs) a nk p [] fee n = some z' ∧ z'.1 = z.1 ∧ F2 (SR o l P Hs) z.2 z'.2 := by
  obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
  rw [proveWith_eq] at e; obtain ⟨ws, e, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 ‹Option.filter _ _ = some ws›
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
  obtain ⟨ws', e', r⟩ := wits_rel (fun _ _ => hl.build_re g c h0 ho k0 k1 (v.take n)) e
  have e' : p.wits (reO o l) (emp P) nk an (a.find (reO o l) (emp P) n) ((H1 P Hs).build (reO o l) (a.views.take n)) [] = some ws' :=
    Eq.trans (by krfl) e'
  have b : p.body (reO o l) (emp P) (H1 P Hs) ((emp P).x an.n) fee ws' = p.body o (emp P) (H1 P Hs) ((emp P).x an.n) fee ws := by
    unfold Plan.body; simp only [flatMap_def]
    rw [r.map_eq (f := fun w => w.1.pos.map fun y => (y.g0 (val o) (emp P) (H1 P Hs) w.1.rho w.1.e, y.g1 (val o) (emp P) (H1 P Hs) w.1.rho w.1.e))
      fun _ _ _ _ ⟨_, q⟩ => by subst q; rfl]; rfl
  generalize p.body o _ _ _ fee ws = bd at *
  obtain ⟨n1, _, ⟨sn, rn, hr⟩, _⟩ := A.spec.anc.opn n an ea
  have ln : (a.views.take n).length = an.n := by rw [n1, length_take]; exact Nat.min_eq_left (A.spec.anc.le ea)
  have key : ∀ x w t s, ({ w with hist := t }, s) ∈ ws' → ChainCircuits.R o (emp P) (H1 P Hs) box (.v x) (.v [] w) = some [] →
      ChainCircuits.R (reO o l) (emp P) (H1 P Hs) box (.v x) (.v [] { w with hist := t }) = some [] := fun x w t s m a => by
    obtain ⟨⟨m1, _, m2, _⟩, m3, m4, _⟩ := wits_mem e' _ m
    have a := (LedgerRules.ite_some a).1
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨⟨a1, ⟨a2, a3⟩, _⟩, a4⟩ := a
    obtain ⟨h1, h2⟩ := hl.build_ok (o := reO o l) ho hn rn (by rw [length_map]; exact a2) (forall_mem_map.2 fun y my _ => by
      show (birth (reO o l) (emp P) y.path).toNat ≤ _
      rcases m4 y my with u | ⟨_, u⟩
      · rw [u, birth_no]; exact Nat.zero_le _
      · rw [ln, n1]; exact ((A.find hP ea _).1 _ u).2.2) m3 fun v m => wd v (mem_of_mem_take m)
    refine ite_eq_left ?_
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨a1, ⟨a2, a3⟩, h1⟩, ?_⟩
    unfold V at a4 ⊢; rw [gap_ok_append, Bool.and_eq_true] at a4 ⊢
    rw [← hr, ← m2, ln, ← m1] at h2
    exact ⟨a4.1, hl.chk_mono (on_keys _ _ _ (by simp only [VPub.on, length_map]; exact a1.trans a2.symm)) h2⟩
  have vo := (vOk_iff o (emp P) (H1 P Hs) box).1 q2
  refine ⟨([(bd, an.n, an.word (reO o l) (emp P))], (tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws').map fun y => .own y.1 y.2),
    Option.bind_eq_some_iff.2 ⟨an, ea, by
    rw [proveWith_eq, e', Option.filter_some, ite_eq_left, Option.map_some, b]
    rw [b, Bool.and_eq_true]
    refine ⟨Eq.trans (congrArg _ (all_eq r fun _ _ ⟨_, q⟩ => by subst q; rfl)) q1, (vOk_iff _ _ _ box).2 fun k w' u => ?_⟩
    obtain ⟨w, u', t, rfl⟩ := (OR.get r.flip k).left u
    exact key _ _ _ _ (mem_of_getElem? u) (vo k w u')⟩, rfl, ?_⟩
  have := (r.zipIdx 0).imp (S := fun y y' => F2 (SR o l P Hs) [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y.2)) (.v [] y.1.1), .own (.s (bd.spub o (emp P) y.2)) (.s y.1.2)]
      [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y'.2)) (.v [] y'.1.1), .own (.s (bd.spub o (emp P) y'.2)) (.s y'.1.2)]) fun ⟨w, k⟩ m ⟨w', _⟩ m' ⟨⟨t, u⟩, u'⟩ => by
    cases u; cases u'
    have := vo k w (mem_zipIdx_iff_getElem?.1 m)
    exact .cons (.inl ⟨_, _, _, rfl, rfl, this, key _ _ _ _ (fst_mem_of_mem_zipIdx m') this⟩) (.cons (.inr ⟨_, _, rfl, rfl⟩) .nil)
  rw [show tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws' = tabOf o (emp P) bd (an.word o (emp P)) ws' by krfl]
  simp only [tabOf, map_flatMap]
  generalize ws.zipIdx = s at this; generalize ws'.zipIdx = s' at this
  induction this with | nil => exact .nil | cons x _ ih => exact x.app ih
end LedgerRules.Criterion.TwoOrders.OrderedCore
