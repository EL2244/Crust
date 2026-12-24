import HidingJoin.HidingAllFormats
import WordProgramProof.ProfileTest
/-! hideZ for an image of the row profile: the seal hides for every format and statement. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL CellTableRel SignatureCalls AP ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im
attribute [local irreducible] instFintypeQ
variable {τ ρ : Type} {I : Im} {f : ℕ → AdF} {c : Crt} {aL : ℕ → AdL τ ρ} {k : Lk} {kv : List KeccakPrograms.HI} {R : Rw} {r : ℕ} {lab : List TowerField.K} {pin : Rows.D}
attribute [local irreducible] hdSeal disjSeal exact Lf.parts partsS noIdle coreJ Un lfB lX lfX VO.Cm VO.Cs VO.Up sec places in
theorem okF_fm (o : okF I f c aL k kv R r lab pin = true) : I.hdSeal ∧ ∀ i < I.nf, let s := I.vX i; let l := (I.cX c i s).1; s.CoreJ ∧ VO.Cm s.k.f l.1 l.2 ∧ l.1.nv = s.k.f.LN + 9 := by
  simp only [okF, partsE, okV, partsV, tasks_iff, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, Bool.and_eq_true] at o
  refine ⟨o.1.1.1, fun i l => ?_⟩
  have := o.2.1.2.2.2 i l; simp only [fmtX, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨coreJ_of rfl rfl this.1.1, this.1.2.1.1, this.1.2.1.2.1⟩
attribute [local irreducible] okF ByteImages.raw Im.tie Im.tab rngK hw su sec lX Vs.prv in
theorem hideZ (o : okF I f c aL k kv R r lab pin = true) : ∀ i < I.nf, ∀ x, ZBits ((I.vX i).sx I.la x) (I.lX i (I.vX i)).1 x := fun i l x W W' _ _ Y a a' b n b' p q t S _ => by
  obtain ⟨h, u⟩ := okF_fm o; obtain ⟨u, d, e⟩ := u i l
  simp only [hdSeal, Bool.and_eq_true, decide_eq_true_eq] at h
  have h13 : hw I.m 13 = 0 := congrArg (·.getD 10 0) h.1.1.1.1.1.2.1
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h.2 i (List.mem_range.2 (by unfold FOneLane.Im.nf FOneLane.Im.ns at l; omega)))).1
  obtain ⟨r1, r2⟩ := roomX (I := I) (i := i) (by omega)
  rw [mul_add] at r2
  exact Vs.zk (s := (I.vX i).sx I.la x) ⟨r1, (Nat.le_add_right ..).trans r2, d.1.1.2.2.1, (congrArg (7 + ·) e).trans (add_left_comm ..)⟩ (u.sx _ x) (fun i c => (b i c).imp_right fun z l => z (Nat.le_of_add_le_add_left (r2.trans l))) n
    (fun i c => (b' i c).imp_right fun z l => z (Nat.le_of_add_le_add_left (r2.trans l))) p q t S
#print axioms hideZ
end TowerProofs.SlotPrograms
