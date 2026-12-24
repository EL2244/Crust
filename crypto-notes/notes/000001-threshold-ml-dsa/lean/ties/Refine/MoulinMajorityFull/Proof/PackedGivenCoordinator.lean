import Refine.MoulinMajorityFull.Proof.Game.Run.Lens
import Refine.MoulinMajorityFull.Proof.PackedGivenCalls
import Refine.MoulinMajorityFull.Proof.WireBits
open Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {t : MoulinMajority.Task G}

theorem holdsP_goods (l : List U64) (hl : ∀ a ∈ l, FpOk a) :
    HoldsP l l.length (ofP fun i => (l.map fpOf).getD i 0) := by
  unfold HoldsP
  apply List.ext_getElem (by simp [Rust.nats])
  intro i h1 h2
  have hi : i < l.length := by simpa [Rust.nats] using h1
  simp only [Rust.nats, List.getElem_map, List.getElem_range, ofP, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, fpOf]
  exact (ZMod.val_natCast_of_lt (hl _ (List.getElem_mem hi))).symm

theorem pointsL_length_le {K : Type} [_root_.Field K] (tab : List K) (c w f place first : ℕ) (vals : List K) :
    (pointsL tab c w f place first vals).length ≤ vals.length / w := by
  unfold pointsL; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

def givenWide (t : MoulinMajority.Task G) (j : ℕ) (V : List (ZMod P)) : List (ZMod P) :=
  pointsL (tableL (sPts t) (slotsOf t) t.f) #t.parties t.slots t.f j 0 V
def givenKept (t : MoulinMajority.Task G) (j : ℕ) (V : List (ZMod P)) : List (ZMod P) :=
  if j < #t.signers then pointsL (tableL (wPts t) [0] t.f) #t.signers 1 t.f j 0 V else []

@[step] theorem given_part_spec (ht : Ok t) {gv : packed.given.Gives} (hg : GivesIs gv t)
    (sides : Std.Array (alloc.vec.Vec field.Fp) 3#usize) (j : Usize) (hj : j.val < #t.parties)
    (g0 : Goods fpLaws sides.val[0]!.val) (g1 : Goods fpLaws sides.val[1]!.val)
    (h0 : sides.val[0]!.val.length % t.slots = 0) (hs0 : sides.val[0]!.val.length ≤ 2 ^ 24)
    (hs1 : sides.val[1]!.val.length ≤ 2 ^ 24) :
    packed.given.given_part gv sides j ⦃ bytes =>
      let W := givenWide t j.val (sides.val[0]!.val.map fpLaws.val)
      let K := givenKept t j.val (sides.val[1]!.val.map fpLaws.val)
      Rust.bytes bytes.val = pack [(false, W.length)] (ofP fun i => W.getD i 0) ++ pack [(false, K.length)] (ofP fun i => K.getD i 0) ⦄ := by
  have hsc := seat_counts ht
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hs0l : (sides.val[0]!).val.length = (sides.val[0]).val.length := by simp
  unfold packed.given.given_part
  step as ⟨v0, hv0⟩
  have gv0 : Goods fpLaws v0.val := by rw [hv0]; simpa using g0
  have hl0 : v0.val.length = (sides.val[0]!).val.length := by rw [hv0]; simp
  have hTl : gv.to_parties.weights.val.length = #t.parties * #t.parties * t.slots := by
    have := congrArg List.length hg.partiesTable; simp [tableL, sPts_length, slotsOf] at this; exact this
  step with given_table_points_spec fpLaws gv.to_parties j 0#usize (alloc.vec.Vec.deref v0) (alloc.vec.Vec.new field.Fp)
    hg.partiesGood (by simpa [Code.deref_val] using gv0) (by simp [Goods, alloc.vec.Vec.new])
    (by rw [hg.partiesCount]; omega) (by rw [hg.partiesCount]; exact hj) (by rw [hg.partiesWidth]; omega)
    (by rw [hTl, hg.partiesWidth, hg.partiesCount]; apply le_of_eq; ring) (by rw [hg.partiesCount]; omega)
    (by rw [hg.partiesWidth]; omega) (by simp only [Code.deref_val, hl0, hg.partiesWidth]; exact h0)
    (by simp only [Code.deref_val, hl0, alloc.vec.Vec.new]; simp) as ⟨wide, gw, ew⟩
  have hW : wide.val.map fpLaws.val = givenWide t j.val ((sides.val[0]!).val.map fpLaws.val) := by
    rw [ew]; simp only [hg.partiesTable, hg.partiesCount, hg.partiesWidth, hg.partiesF,
      Code.deref_val, hv0, givenWide]
    simp
  have gw' : ∀ a ∈ wide.val, FpOk a := gw
  have hwl : wide.val.length ≤ 2 ^ 24 := by
    have := congrArg List.length hW
    rw [List.length_map, givenWide] at this
    have h1 := pointsL_length_le (tableL (sPts t) (slotsOf t) t.f) #t.parties t.slots t.f j.val 0 ((sides.val[0]!).val.map fpLaws.val)
    have h2 := Nat.div_le_self (sides.val[0]!).val.length t.slots
    simp only [List.length_map] at h1
    omega
  step with shape_keeps_spec hg.shape j as ⟨b, hb⟩
  have hkc : #t.signers ≤ 128 := by omega
  have hKl : gv.to_signers.weights.val.length = #t.signers * #t.signers * 1 := by
    have := congrArg List.length hg.keepTable; simp [tableL, wPts, seats_length] at this; simpa using this
  split
  · rename_i hbt
    have hjw : j.val < #t.signers := by simpa [hb] using hbt
    step as ⟨v1, hv1⟩
    have gv1 : Goods fpLaws v1.val := by rw [hv1]; simpa using g1
    have hl1 : v1.val.length = (sides.val[1]!).val.length := by rw [hv1]; simp
    step with given_table_points_spec fpLaws gv.to_signers j 0#usize (alloc.vec.Vec.deref v1) (alloc.vec.Vec.new field.Fp)
      hg.keepGood (by simpa [Code.deref_val] using gv1) (by simp [Goods, alloc.vec.Vec.new])
      (by rw [hg.keepCount]; omega) (by rw [hg.keepCount]; exact hjw) (by rw [hg.keepWidth]; omega)
      (by rw [hKl, hg.keepWidth, hg.keepCount]; apply le_of_eq; ring) (by rw [hg.keepCount]; omega)
      (by rw [hg.keepWidth]; omega) (by simp only [Code.deref_val, hg.keepWidth]; exact Nat.mod_one _)
      (by simp only [Code.deref_val, hl1, alloc.vec.Vec.new]; simp) as ⟨kept, gk, ek⟩
    have hK : kept.val.map fpLaws.val = givenKept t j.val ((sides.val[1]!).val.map fpLaws.val) := by
      rw [ek]; simp only [hg.keepTable, hg.keepCount, hg.keepWidth, hg.keepF, Code.deref_val, hv1, givenKept, if_pos hjw]
      simp
    have gk' : ∀ a ∈ kept.val, FpOk a := gk
    have hkl : kept.val.length ≤ 2 ^ 24 := by
      have := congrArg List.length hK
      rw [List.length_map, givenKept, if_pos hjw] at this
      have h1 := pointsL_length_le (tableL (wPts t) ([0] : List (ZMod P)) t.f) #t.signers 1 t.f j.val 0 ((sides.val[1]!).val.map fpLaws.val)
      simp only [List.length_map, Nat.div_one] at h1
      omega
    step with Bits.write_p (s := alloc.vec.Vec.deref wide) (n := wide.val.length) (by simpa [Code.deref_val] using holdsP_goods wide.val gw')
      (by omega) as ⟨by0, hby0⟩
    step with Bits.write_p (s := alloc.vec.Vec.deref kept) (n := kept.val.length) (by simpa [Code.deref_val] using holdsP_goods kept.val gk')
      (by omega) as ⟨by1, hby1⟩
    have l0 : by0.val.length ≤ 2 ^ 27 := by
      have := congrArg List.length hby0; rw [Rust.bytes_length, pack_length_size, Bits.size_one] at this; simp [MoulinMajority.width] at this; omega
    have l1 : by1.val.length ≤ 2 ^ 27 := by
      have := congrArg List.length hby1; rw [Rust.bytes_length, pack_length_size, Bits.size_one] at this; simp [MoulinMajority.width] at this; omega
    step with Code.extend_spec by0 (alloc.vec.Vec.deref by1) (by simp [Code.deref_val]; omega) as ⟨r, er⟩
    rw [er, Rust.bytes_append, Code.deref_val, hby0, hby1, ← hW, ← hK, List.length_map, List.length_map]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; rfl
  · rename_i hbt
    have hjw : ¬ j.val < #t.signers := by simpa [hb] using hbt
    have gk' : ∀ a ∈ (alloc.vec.Vec.new field.Fp).val, FpOk a := by simp [alloc.vec.Vec.new]
    step with Bits.write_p (s := alloc.vec.Vec.deref wide) (n := wide.val.length) (by simpa [Code.deref_val] using holdsP_goods wide.val gw')
      (by omega) as ⟨by0, hby0⟩
    step with Bits.write_p (s := alloc.vec.Vec.deref (alloc.vec.Vec.new field.Fp)) (n := 0)
      (by simpa [Code.deref_val, alloc.vec.Vec.new] using holdsP_goods [] (by simp)) (by omega) as ⟨by1, hby1⟩
    have l0 : by0.val.length ≤ 2 ^ 27 := by
      have := congrArg List.length hby0; rw [Rust.bytes_length, pack_length_size, Bits.size_one] at this; simp [MoulinMajority.width] at this; omega
    have l1 : by1.val.length = 0 := by
      have := congrArg List.length hby1; rw [Rust.bytes_length, pack_length_size, Bits.size_one] at this; simpa using this
    step with Code.extend_spec by0 (alloc.vec.Vec.deref by1) (by simp [Code.deref_val]; omega) as ⟨r, er⟩
    rw [er, Rust.bytes_append, Code.deref_val, hby0, hby1, ← hW, List.length_map]
    simp only [givenKept, if_neg hjw, List.length_nil]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; rfl

end Refine.MoulinMajorityFull.Packed
