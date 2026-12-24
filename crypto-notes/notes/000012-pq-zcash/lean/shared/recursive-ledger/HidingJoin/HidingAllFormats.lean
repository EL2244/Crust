import TowerBytes.NoExtraSealRow
import TowerZeroKnowledge.SealRankTests
import HidingJoin.LeafHidingShapes
/-! Hiding from the test: an image that passes okX has both lanes in the class of the leaf theorems, and ZBits for every format and statement. -/
open Finset Classical
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL CellTableRel SignatureCalls AP
attribute [local irreducible] instFintypeQ
theorem roomX {I : Im} {i} (h : 2 + (I.vX i).jj ≤ I.su i 4 ∧ I.su i 4 ≤ 6 ∧ 1 ≤ I.su i 5) : let s := I.vX i; 128 * 3072 ≤ s.N1 ∧ 2 ^ s.ub * (s.MU + s.blk * s.NU) ≤ 128 * (I.lX i s).1.k := by
  intro s
  obtain ⟨g, e, l⟩ : ∃ g, (s.hb - 2 - s.jj = g ∧ s.ub = g + 15) ∧ g ≤ 4 := ⟨_, by have : s.hb = min (I.su i 4) 6 := rfl; have : 2 + s.jj ≤ _ := h.1; rw [Vs.ub]; exact ⟨⟨rfl, by omega⟩, by omega⟩⟩
  refine ⟨by rw [Vs.N1, Vs.MU, e.1, e.2]; clear e; interval_cases g <;> norm_num, ?_⟩
  have lm : ∀ {a b}, a ≤ b → lg a ≤ lg b := fun {a b} u => by
    unfold lg; split; omega
    rw [if_neg (by omega), Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have k : (I.vC i).k.f.LN ≤ s.k.f.LN := max_le_max_left _ (Nat.sub_le_sub_right (lm (show I.su i 3 / 128 * s.NU * 2 ^ (s.hb - 2) ≤ (max 1 (I.su i 3 / 128) * s.NU + s.MU) * 2 ^ (s.hb - 2 - s.jj) from (lt_or_ge (I.su i 3) 128).elim (fun u => by simp [Nat.div_eq_of_lt u]) fun u => by
    rw [show s.jj = 0 by have : 7 ≤ _ := lm u; show 7 - (min (lg (I.su i 3) - 3) 16 + 3) = 0; omega]; exact Nat.mul_le_mul_right _ (Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (le_max_right ..))))) _)
  have n : 0 < (I.vC i).k.f.lv.length := by simp [vC, two, vsOf, fmtS]; exact h.2.2
  have : (I.lX i s).1.k = s.k.f.mf * 2 ^ ((GSeal.ImagePinning.q0 (I.vC i)).lk - ((I.vC i).k.f.lv.getLastD (GSeal.ImagePinning.q0 (I.vC i))).lk) := by
    have v : s.k.f.lv = (I.vC i).k.f.lv.map fun x => { x with lk := x.lk + s.k.f.LN - (I.vC i).k.f.LN } := rfl
    simp only [lX, lu, lus, GSeal.ImagePinning.q0, v]; generalize (I.vC i).k.f.lv = w at n
    obtain _ | ⟨a, w⟩ := w; cases n
    simp only [List.map_cons, List.zipIdx_cons, List.headD_cons, List.getLastD_cons, List.getLastD_map]; congr 2; omega
  rw [this, show s.k.f.mf = ((s.blk * s.NU + s.MU) * 2 ^ (s.hb - 2 - s.jj) * 256 + 2 ^ _ - 1) / 2 ^ _ from rfl, e.1, e.2, add_comm s.MU]
  generalize s.blk * s.NU + s.MU = a; generalize hd : 2 ^ (_ - _) = d; have : 0 < d := hd ▸ Nat.two_pow_pos _
  have := Nat.lt_div_mul_add (a := a * 2 ^ g * 256 + d - 1) this
  rw [show 2 ^ (g + 15) * a = 128 * (a * 2 ^ g * 256) by ring]; omega
/-- the conclusion of Vs.zk for all tables of bits on the clients' units -/
def ZBits (s : Vs) (L : VO.Lu) (x : ℕ → Q) : Prop := let B := fun W : T2 Q => ∀ i c, Bit (W i c) ∧ (2 ^ s.ub * (s.blk * s.NU) ≤ i → W i c = 0)
  ∀ W W' n g Y a a', B W → s.Hon (fun i => W (s.ix i)) x → B W' → (∀ ρ y, Fq (a ρ y)) → (∀ ρ y, Fq (a' ρ y)) → n ≤ L.t → ∀ S (v : List Q), s.Sh L x n g Y (v.getD · 0) →
  (pr fun ω : s.Om L => play S (s.prv L x 0 n g (s.tO L W ω) (AP.ex0 ω.2)) [] = some v ∧ Vs.Col L Y (s.tO L W ω) a) = pr fun ω : s.Om L => play S (s.prv L x 1 n g (s.tO L W' ω) (AP.ex0 ω.2)) [] = some v ∧ Vs.Col L Y (s.tO L W' ω) a'
variable {τ ρ : Type} {f : ℕ → AdF} {c : Crt} {aL : ℕ → AdL τ ρ}
attribute [local irreducible] okX raw tie tab rngK hw su sec lX Vs.prv in
theorem geoX {I : Im} {pin} (o : I.okX f c aL pin = true) : ∀ i < I.nf, let s := I.vX i; let L := (I.lX i s).1; (s.CoreJ ∧ s.Geo L ∧ L.N < 2 ^ 32) ∧ s.N0 + 2 ^ s.ub * (s.blk * s.NU) ≤ 128 * L.k := fun i l => by
  obtain ⟨h, -, u⟩ := okX_fm o; obtain ⟨u, d, e⟩ := u i l
  simp only [hdSeal, Bool.and_eq_true, decide_eq_true_eq] at h
  have h13 : hw I.m 13 = 0 := congrArg (·.getD 10 0) h.1.1.1.1.1.2.1
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h.2 i (List.mem_range.2 (by unfold FOneLane.Im.nf FOneLane.Im.ns at l; omega)))).1
  obtain ⟨r1, r2⟩ := roomX (I := I) (i := i) (by omega)
  rw [mul_add] at r2
  exact ⟨⟨u, ⟨r1, (Nat.le_add_right ..).trans r2, d.1.1.2.2.1, (congrArg (7 + ·) e).trans (add_left_comm ..)⟩, d.1.1.1⟩, r2⟩
attribute [local irreducible] okX lX vX Vs.prv in
/-- the program of format i on the statement x is that of gsX -/
theorem hideZ {I : Im} {pin} (o : I.okX f c aL pin = true) : ∀ i < I.nf, ∀ x, ZBits ((I.vX i).sx I.la x) (I.lX i (I.vX i)).1 x := fun i l x W W' _ _ Y a a' b n b' u v k S _ => have ⟨⟨y, z, _⟩, r⟩ := geoX o i l
  Vs.zk (s := (I.vX i).sx I.la x) z (y.sx _ x) (fun i c => (b i c).imp_right fun z l => z (Nat.le_of_add_le_add_left (r.trans l))) n (fun i c => (b' i c).imp_right fun z l => z (Nat.le_of_add_le_add_left (r.trans l))) u v k S
attribute [local irreducible] opn okX tX in
theorem hideL {m pin} (o : (opn m).okX f c aL pin = true) : ∀ j < 2, let l := ((opn m).tSeal f).lf j; ∃ h : l.Ok, ∀ j2 ≤ 24,
    Lf.Hid h j2 (mkMin j2 (np l.nl.cb l.nl.NI) l.nl.ZN l.nl.t (8 * l.nl.CX)) ∧ Lf.Hid h j2 (mkAll l.nl.ZN (8 * l.nl.CX)) :=
  fun j l => ⟨((okX_all o).2.2.1.2 j ((tSeal_k (I := opn m) (f := f)).1 ▸ l)).1, fun _ => Lf.hid _⟩
#print axioms hideZ
#print axioms hideL
end TowerProofs.ByteImages.FTwoLanes.Im
