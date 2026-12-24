import Refine.MoulinMajorityFull.Proof.AuditZero
import Refine.MoulinMajorityFull.Proof.PointsSpecDivide
import Refine.MoulinMajorityFull.Proof.PointsSpecOpen
import Refine.MoulinMajorityFull.Proof.PointsSpecSymbols
import Refine.MoulinMajorityFull.Proof.QuorumLoops
import Refine.MoulinMajorityFull.Proof.WireBitsPack
import Refine.MoulinMajorityFull.Proof.WireBitsValues
open Common MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable {G : Setup}

theorem olds_le (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) : #t.parties ≤ 128 := by
  have := card_le_card_of_injOn (s := t.parties) (t := Icc 1 128) G.point (fun j _ => by simpa using point_le hG j)
    ((point_injOn hG t.committee).mono (by simpa using old_subset ht))
  simpa using this
theorem rounders_of {c : quorum.Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) (hG : G.Ok) (ht : t.Ok) :
    Rounders c #t.rounders fun p => t.partyList[p]?.elim 0 t.number := by
  have l : c.old.val.length = #t.parties := by simpa [Task.partyList] using congrArg List.length h.old
  have f := f_bounds hG ht; have m := olds_le hG ht; have r := rounders_card hG ht; have e := h.f
  refine ⟨by omega, ?_, fun i hi => ?_⟩
  · have big := Code.usize_big
    have n := allParties_length_le hG ht
    have o : t.partyList.length = #t.parties := length_sort _
    refine spec_mono (quorum_places_spec h (by unfold MoulinMajorityFull.Small; unfold allParties at n; omega) .Rounders) fun x hx => ⟨hx.1, ?_⟩
    rw [hx.2, placesOf]; omega
  · have lo : i.val < t.partyList.length := by rw [Task.partyList, length_sort]; omega
    unfold Quorum.number Quorum.point Quorum.is_new
    rw [if_pos (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [if_neg (by scalar_tac), spec_ok, List.getElem?_eq_getElem lo, Option.elim_some, Task.number,
      if_neg (disjoint_left.1 (disjoint_old_new ht) ((mem_sort _).1 (List.getElem_mem lo)))]
    have := congrArg (·[i.val]?) h.old
    simp only [List.getElem?_map, List.getElem?_eq_getElem lo, List.getElem?_eq_getElem (show i.val < c.old.val.length by omega)] at this
    rw [hy, ← Option.some.inj this, hx]; simp

theorem bits_p : field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS.val = 44 := by unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS; rfl
theorem bits_q : field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS.val = 23 := by unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS; rfl
theorem residues_tab {F : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {l : List F} {n f} (h : Tab (Is L) l n f) :
    (∀ a ∈ l, L.good a) ∧ Bits.residues L l = (List.range n).map fun i => (f i).val := by
  refine ⟨fun a ha => ?_, List.ext_getElem (by simp [h.1]) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (h.2 i hi).1
  · simp [Bits.residues, (h.2 i (by simpa using h1)).2]
theorem writes : Writes := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  refine ⟨fun s n f hn h => ?_, fun s n f hn h => ?_⟩
  · refine spec_mono (Bits.write_values_spec fpLaws rfl (by rw [bits_p]; decide) s (residues_tab h).1 (by rw [bits_p, h.1]; omega))
      fun v e => ?_
    rw [e, bits_p, (residues_tab h).2, Bits.pack_one]; rfl
  · refine spec_mono (Bits.write_values_spec fqLaws rfl (by rw [bits_q]; decide) s (residues_tab h).1 (by rw [bits_q, h.1]; omega))
      fun v e => ?_
    rw [e, bits_q, (residues_tab h).2, Bits.pack_one]; rfl

def readP (y : Bytes) (n : ℕ) : Moulin.Fp := (MoulinMajority.unpack [(false, 40)] y n).1
def readQ (y : Bytes) (n : ℕ) : Fq := (MoulinMajority.unpack [(true, 40)] y n).2
theorem len_spec (v : wire.Vector) (hc : v.count.val = 40) (hb : v.bits.val ≤ 64) : v.len ⦃ k => k.val = (40 * v.bits.val + 7) / 8 ⦄ := by
  unfold wire.Vector.len
  step as ⟨i, hi⟩
  have : i.val = v.bits.val := by scalar_tac
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  rw [hk, hj, hc, this]; rfl
theorem middle_spec (n : Usize) (h : n.val = 40) : wire.Vector.values n ⦃ v => v.len ⦃ k => k.val = 220 ⦄ ⦄ := by
  unfold wire.Vector.values
  refine spec_bind fpLaws.modulus fun _ _ => (spec_ok _).2 (spec_mono (len_spec _ h (by rw [bits_p]; decide)) fun k e => ?_)
  rw [e, bits_p]
theorem fits_of [MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) {c : quorum.Quorum}
    (hf : c.f.val + 1 ≤ c.w.val) (ho : c.w.val ≤ c.old.val.length) (hn : c.w.val ≤ 128) : Fits40 L c := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  intro s hs
  refine spec_mono (points_Fit_at_zero_spec L s c.f (by rw [hs, List.length_take]; omega)) fun F' h rows hg hl => ?_
  have e1 : F'.parties.val = c.w.val := by rw [h.1, hs]; simp [FitL.atZero, FitL.new, ho]
  have e2 : F'.opens.val = 1 := by rw [h.2.1]; rfl
  have e3 : F'.weights.val.length ≤ 129 := by
    have := h.2.2.2.2.2
    rw [← h.2.2.1, ← h.1, ← h.2.1, List.length_map] at this; omega
  have : rows.val.length * F'.weights.val.length ≤ 5120 * 129 := Nat.mul_le_mul (by omega) e3
  refine spec_mono (points_Fit_read_spec L F' _ h rows hg (by omega) (by omega) (by omega)
    (by rw [hl, e1, Nat.mul_div_cancel _ (by omega)]) (by omega) (by omega)) fun r e => ?_
  rw [hs] at e; exact e
theorem opens_of {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {c : quorum.Quorum} {b : U32} (hB : I.BITS = ok b)
    {h : Bool} (hb : b.val = width h) {rd} (hr : ∀ y : Bytes, y.length = Form.size [(h, 40)] → ∀ i < 40,
      rd y i = (Bits.win (Bits.num y) (width h * i) (width h) : ZMod m)) (fit : Fits40 L c) : Opens40 L c (Form.size [(h, 40)]) rd := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have w : width h ≤ 64 ∧ 0 < width h ∧ Form.size [(h, 40)] ≤ 220 := by cases h <;> decide
  refine ⟨fun n hn => ?_, fun s v hs hv => ?_, fit⟩
  · simp only [wire.Vector.of, hB, bind_tc_ok]
    refine spec_bind L.modulus fun _ _ => (spec_ok _).2 (spec_mono (len_spec _ hn (by dsimp only; omega)) fun k e => ?_)
    rw [e, Bits.size_one, ← hb]
  · have n : 8 * s.val.length / b.val = 40 := by rw [hs, hb, Bits.count_of_size]
    refine spec_mono (Bits.read_into_spec L hB (by omega) (by omega) s v (by omega) (by omega)) fun r ⟨l, e1, e2, e3⟩ => ⟨l, e1, ?_⟩
    rw [n, hb] at e3
    have len : l.length = 40 := by simpa [Bits.taken] using congrArg List.length e3
    refine ⟨len, fun i hi => ⟨e2 _ (List.getElem_mem _), ?_⟩⟩
    rw [hr _ (by rw [Rust.bytes_length, hs]) i (len ▸ hi)]
    have := List.getElem_of_eq e3 (i := i) (by simpa using hi)
    simpa only [List.getElem_map, Bits.taken, List.getElem_ofFn] using this
theorem opens_p {c} (fit : Fits40 fpLaws c) : Opens40 fpLaws c 220 readP :=
  opens_of (h := false) rfl bits_p (fun y hy i hi => by rw [readP, Bits.unpack_one _ hy hi]; rfl) fit
theorem opens_q {c} (fit : Fits40 fqLaws c) : Opens40 fqLaws c 115 readQ :=
  opens_of (h := true) rfl bits_q (fun y hy i hi => by rw [readQ, Bits.unpack_one _ hy hi]; rfl) fit
end Refine.MoulinMajorityFull.Audit
