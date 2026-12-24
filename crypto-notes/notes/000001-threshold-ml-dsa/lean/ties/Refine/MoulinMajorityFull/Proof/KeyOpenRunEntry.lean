import Refine.MoulinMajorityFull.Proof.KeyOpenRunTReads
import Refine.MoulinMajorityFull.Proof.KeyOpenSaid
import Refine.MoulinMajorityFull.Proof.KeyRows
import Refine.MoulinMajorityFull.Proof.OpenLand
open Common MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def moreT (g : Weights) (o : OutputShares) : Vals := cat (2, 0) (o .testBits) (rowsOn g (movedValues o))

omit X in
theorem moreT_cut (g : Weights) (o : OutputShares) : cut (23, 21) (moreT g o) = moreT g o := by
  funext i
  ext <;> simp only [cut, moreT, cat, rowsOn] <;> split_ifs <;> first | rfl | omega

omit X in
theorem said_pack (t : MoulinMajority.Task G) {keep : OutputShares} {made : key.Made} (hm : MadeIs made keep) (sy : open.Symbols field.Fp)
    {own : Vals} (hg : Goods fpLaws sy.values.val) (hv : sy.values.val.map fpLaws.val = halfRow halfP own (groupsN 1536 t.f))
    (g : Weights) (w : alloc.vec.Vec (Array I16 1280#usize)) (hw : w.val.length = 21)
    (hwg : ∀ l (hl : l < 21) i (hi : i < 1280), weightAt w l i = ((g ⟨l, hl⟩ ⟨i, hi⟩).val : ℤ) - 128) :
    key.said sy made w ⦃ e => Rust.bytes e.val = MoulinMajority.pack (tForm t) (cat (ceilDiv 1536 (t.f + 1), ceilDiv 0 (t.f + 1)) own (moreT g keep)) ⦄ := by
  have hgs : groupsN 1536 t.f = ceilDiv 1536 (t.f + 1) := groupsN_eq_per _ _
  have hglen : ceilDiv 1536 (t.f + 1) ≤ 1536 := Nat.div_le_of_le_mul (by omega)
  have hlen : sy.values.val.length = ceilDiv 1536 (t.f + 1) := by
    rw [← List.length_map (f := fpLaws.val), hv, halfRow_length, hgs]
  have hE := open_entry_spec field.Fp.Insts.Moulin_majority_fullOpenOpens fpLaws fp_bits (by decide) sy hg
    (by rw [hlen]; have := hglen; scalar_tac)
  refine spec_mono (said_spec sy made keep hm w hw _ hE (by simp [Bits.wrote, hlen]; omega)) fun e he => ?_
  rw [he]
  have pc : ∀ (x y : Bool × ℕ) (l : Form) (v : Vals), MoulinMajority.pack (x :: y :: l) v = MoulinMajority.pack [x] v ++ MoulinMajority.pack (y :: l) (skip (span x) v) := by
    intro x y l v; simp [MoulinMajority.pack]
  simp only [tForm, pc, Bits.pack_one, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_))
  ·
    congr 1
    rw [show Bits.residues fpLaws sy.values.val = (sy.values.val.map fpLaws.val).map ZMod.val by
      simp [Bits.residues, List.map_map], hv]
    simp only [halfRow, Bits.wordsOf, List.map_map, hgs, Task.groups]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.1 hi
    simp [cat, halfP, this]
  ·
    congr 1
    simp only [Bits.wordsOf]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.1 hi
    simp [skip, span, cat, moreT, Task.groups, this]
  ·
    refine congrArg (Bits.wrote 44) ?_
    simp only [Bits.wordsOf]
    apply List.map_congr_left
    intro l hl'
    have hl := List.mem_range.1 hl'
    have e : (skip (span (false, 2)) (skip (span (false, t.groups 1536))
        (cat (ceilDiv 1536 (t.f + 1), ceilDiv 0 (t.f + 1)) own (moreT g keep))) l).1 = (rowsOn g (movedValues keep) l).1 := by
      simp [skip, span, cat, moreT, Task.groups]
      intro h
      exact absurd h (by omega)
    simp only [Bool.false_eq_true, if_false]
    rw [e, rowsOn_fst g (movedValues keep) l hl]
    refine congrArg ZMod.val (congrArg₂ (· + ·) ?_ ?_)
    · rw [← Fin.sum_univ_eq_sum_range (fun i => (weightAt w l i : Moulin.Fp) * (keep .key i).1)]
      apply Finset.sum_congr rfl
      intro k _
      rw [hwg l hl k k.2]
      have hk : k.val < 1280 := k.2
      simp [movedValues, cat, hk, Fin.ofNat, Nat.mod_eq_of_lt hl]
    · simp [movedValues, cat]
  ·
    refine congrArg (Bits.wrote 23) ?_
    simp only [Bits.wordsOf]
    apply List.map_congr_left
    intro l hl'
    have hl := List.mem_range.1 hl'
    have e : (skip (span (false, 21)) (skip (span (false, 2)) (skip (span (false, t.groups 1536))
        (cat (ceilDiv 1536 (t.f + 1), ceilDiv 0 (t.f + 1)) own (moreT g keep)))) l).2 = (rowsOn g (movedValues keep) l).2 := by
      have h0 : t.f / (t.f + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [skip, span, cat, moreT, ceilDiv, h0]
    simp only [if_true]
    rw [e, rowsOn_snd g (movedValues keep) l hl]
    refine congrArg ZMod.val (congrArg₂ (· + ·) ?_ ?_)
    · rw [← Fin.sum_univ_eq_sum_range (fun i => (weightAt w l i : Fq) * (keep .tieMask i).2)]
      apply Finset.sum_congr rfl
      intro k _
      rw [hwg l hl k k.2]
      simp [movedValues, cat, Fin.ofNat, Nat.mod_eq_of_lt hl]
    · simp [movedValues, cat]

end Refine.MoulinMajorityFull
