import LedgerRules.PrivacyReorderArchive
import LedgerRules.SlotNaturality
/-! The core under two orders: node, archive, relation, history rows. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.OrderedCore
open LedgerRules.PassiveSlot
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {Hs : Hist} {Ok : OrdC}
/-! The window's verdict does not depend on the order of the pairs. -/
theorem apply_perm (hP : P.Ok) (hl : PLaw P Hs Ok) {s s1} {b b' : Blk W} (f : b.flatten ~ b'.flatten) (p : b'.all Pack.one = b.all Pack.one) (e : apply o P (nrm P Hs) s b = .ok s1) :
    ∃ s2, apply (reO o l) P (nrm P Hs) s b' = .ok s2 := by
  obtain ⟨⟨a1, a2, a3⟩, a4, hs, a5, _⟩ := (apply_iff hP).1 e
  have g : (b.view o P).pairs ~ (b'.view (reO o l) P).pairs := f.flatMap_right _
  obtain ⟨u', z⟩ := hl.step_perm l g a5
  exact ⟨_, (apply_iff hP).2 ⟨⟨a1, ((f.flatMap_right _).append_right _).length_eq ▸ a2, by rw [p]; exact a3⟩,
    fun y m => a4 y (f.symm.subset m), _, z, rfl⟩⟩
variable (g : Agree Q o.lt l)
include g
theorem apply_re (hl : PLaw P Hs Ok) {s : St W (Hs.S W)} {b : Blk W} (a : AllQ Q ((nrm P Hs).doc s.hs).words) (h : DQ Q (dl dPack b)) :
    apply (reO o l) P (nrm P Hs) s b = apply o P (nrm P Hs) s b := by
  have : (nrm P Hs).step (reO o l) s.hs s.n (b.view (reO o l) P) = (nrm P Hs).step o s.hs s.n (b.view o P) :=
    Eq.trans (by krfl) (hl.step_re g a (blkQ h).2)
  unfold apply; rw [this]; krfl
variable (c : Closed o Q) (hP : P.Ok) (S : Sound o P (nrm P Hs))
include c
theorem R_re (hl : PLaw (emp P) Hs Ok) (f x) (h : DQ Q (dWit x)) : ChainCircuits.R (reO o l) (emp P) (nrm (emp P) Hs) box f x = ChainCircuits.R o (emp P) (nrm (emp P) Hs) box f x := by
  cases f <;> cases x <;> try rfl
  rename_i x ls w
  have : ∀ x, V (val (reO o l)) (emp P) (nrm (emp P) Hs) x w = V (val o) (emp P) (nrm (emp P) Hs) x w := fun x => by
    unfold V; erw [show (nrm (emp P) Hs).chk (val (reO o l)) _ _ _ _ = _ from hl.chk_re g c _ _ _ (dq_vw.1 (dq_tup.1 h _ (.tail _ (.head _)))).2.2.2]; rfl
  simp only [ChainCircuits.R, this]; krfl
include hP S
theorem stateQ (hl : PLaw P Hs Ok) {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) : AllQ Q ((nrm P Hs).doc (arch o P (nrm P Hs) ch).st.hs).words :=
  hl.pub.state c (archOk hP S ch).spec.run (archQ h).2
theorem arch_re (hl : PLaw P Hs Ok) : ∀ {ch : List (Blk W)}, (∀ b ∈ ch, DQ Q (dl dPack b)) → arch (reO o l) P (nrm P Hs) ch = arch o P (nrm P Hs) ch
  | [], _ => by krfl
  | b :: ch, h => by
    show Arch.push _ P _ (arch (reO o l) P _ ch) b = Arch.push _ P _ (arch o P _ ch) b
    rw [arch_re hl fun b m => h b (.tail _ m)]; unfold Arch.push
    rw [apply_re g hl (stateQ g c hP S hl fun b m => h b (.tail _ m)) (h b (.head _))]; krfl
end LedgerRules.Criterion.TwoOrders.OrderedCore
