import LargeTables.Witness.Controls.Wire
import LargeTables.Proof.Rings.Basic
import LargeTables.Proof.Wire.Honest.Stock

/-! # Controls on messages: the own point of a keeper, one blind for all signers, and the label of the pads of List -/
noncomputable section
namespace LargeTables.Witness.Controls.OnWire
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeTables.Wire LargeTables.Wire.Calm
open MoulinTables (Name Item)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {g : Tables R} {C C' : Finset p.Party} {key : Key} {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K}
  {m : p.Party → Mine R} {l : Listing p}

/-- **With the own point from the reply, a false number passes the whole test.** Let f other honest signers be left beside the keeper k. Their points and the sum of
their MACs on these points are what they sent. For each report of the numbers, some value in place of the keeper's own points passes the test with them. -/
theorem memory_needed (hR : R.Ok) (v : View p) {k : p.Party} (card : #((v.list.signers \ C).erase k) = p.f) (y : p.Party → Numbers R) :
    ∃ own, holdsOf g C ⟨(v.list.signers \ C).erase k, y, ∑ j ∈ (v.list.signers \ C).erase k, g (.mac (numbered v) j k (y j))⟩ v k own := by
  set U := (v.list.signers \ C).erase k
  have kU : k ∉ U := notMem_erase _ _
  let a := R.long.slots.a R.base
  obtain ⟨w, hw⟩ := (Points.isUnit_weight (R.long.slots.slot R.base) (insert k U) k).exists_right_inv
  let d (i : Fin 16) : R.long.A := (v.numbers.getD i 0).val
  let own : Numbers R := fun i => w * (d i • R.long.lane R.first - ∑ j ∈ U, R.long.pts.weight a (insert k U) j * y j i)
  refine ⟨own, erase_subset_erase _ sdiff_subset, card, ?_, fun i _ => ?_⟩
  · dsimp only
    rw [sum_ite_mem, univ_inter]
    refine sum_congr rfl fun j hj => congrArg (fun z => (g (.mac (numbered v) j k z) : R.K)) (funext fun i => ?_)
    rw [Proof.at, Ring.extend_mem _ (mem_insert_of_mem hj), update_of_ne (ne_of_mem_erase hj)]
  · have e (s) : Proof.at ⟨U, y, s⟩ k own a i = d i • R.long.lane R.first := by
      simp only [Proof.at, Ring.extend]
      rw [sum_insert kU, update_self, sum_congr rfl fun t ht => by rw [update_of_ne (ne_of_mem_erase ht)], ← mul_assoc, hw]
      ring
    rw [e, map_smul, ← mul_one (R.long.lane R.first), Sums.tr_lane, Sums.out_one, Pi.one_apply, smul_eq_mul, mul_one, ZMod.val_natCast, hR.sizes.2,
      Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]

variable (h : Fits C C' key n V b m l) (A : Mat)
include h
/-- The sum toward a corrupt owner, with no chain. -/
theorem corrupt_sum (chals : List Chal) {v : View p} (hv : v.list = l) (ch : p.chain = false) {i : Fin 16} (hi : i.val < l.positions.length) (rel : Released v i)
    {k : p.Party} (hk : k ∈ l.signers ∩ C) : ∑ j ∈ l.signers \ C, (((msgOf g C (m j) j chals A 0 (.release v)).1 : Fin 16 → Terms R × Terms R) i).1 k =
      ranked (b (position v i).attempt) l.signers k * (1 - bitOf V R v i) := by
  subst hv
  let β (j : p.Party) := ((m j).kit (position v i).kit).bit (cellOf v i)
  let π : Sym2 p.Party → Fin 16 → Terms R × Terms R := g (.pads (.release v))
  have bit (j) (c : j ∉ C) : β j = R.ptsK.fill R.slotK C' (bitOf V R v i) 0 j := by
    rw [show β j = _ from h.shared.bit _ (h.item rfl hi).2 j c _, bitOf, cellOf]; simp only [passes_cell]
  have e (j) (hj : j ∈ v.list.signers \ C) : (((msgOf g C (m j) j chals A 0 (.release v)).1 : Fin 16 → Terms R × Terms R) i).1 k =
      R.ptsK.weight R.slotK v.list.signers j * ((m j).attempt (position v i).attempt).blindOf v.list.signers k * (1 - β j) +
        ∑ x ∈ (v.list.signers \ C).erase j, signed j x ((π s(j, x) i).1 k) := by
    have ne : k ≠ j := fun e => (mem_sdiff.1 hj).2 (e ▸ (mem_inter.1 hk).2)
    simp only [msgOf, bodiesOf, Label.gather, Prod.fst_add, Pi.add_apply, if_pos (And.intro rel (mem_inter.1 hk).1), Mine.term, Calm.keysOf, Finset.sum_apply,
      Prod.fst_sum, signed_apply, signed_fst, Pi.single_eq_of_ne ne, ch, Bool.false_eq_true, false_and, if_false, Prod.fst_zero, Pi.zero_apply, add_zero]
    rfl
  rw [sum_congr rfl e, sum_add_distrib, Proof.Pad.sum_signed _ fun s => (π s i).1 k, add_zero,
    h.blinded (h.item rfl hi).1 k ((Points.Shares.const _ _ _ _ 1).sub (h.fills _)) fun j c => by rw [bit j c]]
/-- **With one blind for all signers, a refused response opens.** With one attempt a list and a corrupt signer k, let all blinds of the attempt be equal. The sum
toward k shows the blind, so the sums toward the others give the keys of their locks at each verdict, and the response opens. -/
theorem blinds_needed (chals : List Chal) {v : View p} (hv : v.list = l) (ch : p.chain = false) (counts : v.counts = [1]) {k : p.Party} (hk : k ∈ l.signers ∩ C)
    {x : R.K} (same : b (position v 0).attempt = fun _ => x) :
    let u (j : p.Party) : (Fin 16 → Terms R × Terms R) × (Fin 16 → Vec 5 Fq) := msgOf g C (m j) j chals A 0 (.release v)
    ∑ j ∈ l.signers \ C, weighted (R := R) l.signers j ((u j).2 0 - lockAt g v 0 j (∑ t ∈ l.signers \ C, (((u t).1 0).1 j - ((u t).1 0).1 k))) =
      V.masks (position v 0).attempt + modq (scale (chals.getD 0 0) key.2.1) := by
  intro u
  have pos : (0 : Fin 16).val < l.positions.length := List.length_pos_iff.2 h.len.1
  have rel : Released v (0 : Fin 16) := by simp [Wire.Released, View.sent, counts]
  have z : cover' g v 0 = 0 := funext fun j => by simp [cover', ch]
  have rk {j : p.Party} (hj : j ∈ l.signers) : ranked (fun _ : Fin p.T => x) l.signers j = x := by
    have o := congrArg (x * ·) (h.ranked_one hj)
    simpa only [ranked, mul_sum, Pi.one_apply, mul_one] using o
  have e := h.release_shut (g := g) A chals hv pos rel (keyAt g .lock v 0)
  simp only [Fin.val_zero, sub_self, z, Pi.zero_apply, Prod.snd_zero, sub_zero] at e
  rw [sum_eq_zero (s := l.signers \ C) (f := fun j => weighted (R := R) l.signers j 0) fun j _ => by funext t; simp [weighted], add_zero] at e
  refine Eq.trans (sum_congr rfl fun j hj => ?_) e
  have a := (h.release_sum (g := g) A chals hv pos rel hj).1
  have c := corrupt_sum (g := g) h A chals hv ch pos rel hk
  simp only [z, Pi.zero_apply, Prod.fst_zero, sub_zero, Fin.val_zero, same, rk (mem_sdiff.1 hj).1, rk (mem_inter.1 hk).1] at a c
  refine congrArg (fun k => weighted (R := R) _ j (_ - lockAt g v 0 j k)) ?_
  rw [sum_sub_distrib]
  exact (congrArg₂ (· - ·) a c).trans (add_sub_cancel_left _ _)
/-- **With no list in the label of the pads, the coin opens on two lists.** Let two lists have the same signers and coin, and let their pads be equal. Then terms
for either list, in any mix, sum to the coin, although no list is complete. -/
theorem label_needed {l' : Listing p} (hS : l'.signers = l.signers) (hn : l'.coin = l.coin)
    (same : (g (.pads (.list l')) : Sym2 p.Party → R.K) = g (.pads (.list l))) (O : Finset p.Party) :
    ∑ j ∈ l.signers \ C, (if j ∈ O then ((msgOf g C (m j) j [] A 0 (.list l')).1 : R.K) else (msgOf g C (m j) j [] A 0 (.list l)).1) = R.enc (V.coins l.coin) := by
  rw [← h.list_sum (g := g) A]
  refine sum_congr rfl fun j _ => ?_
  rw [ite_eq_right_iff.2 fun _ => ?_]
  simp only [msgOf, bodiesOf, Label.gather, Mine.term, Calm.keysOf, hS, hn, same]
omit h in
/-- **Witness.** The honest stock on messages meets the premise Fits, for each list on it. -/
theorem fits_met (H : Bytes → Out) (Q : ℕ) (named : Item → Named R) (v : Choices p) (run : Runs C Q v key) (wired : Clerk.Wired C C' named key)
    (hl : #l.signers = p.T ∧ l.coin < 2 ∧ (l.positions ≠ [] ∧ l.positions.length ≤ 16) ∧ ∀ x ∈ l.positions, x.attempt < v.stock ∧ x.kit < 2 * v.stock) :
    ∀ r ∈ (opening H g C Q C' key named v).support, ∃ b, Fits C C' key v.stock r.2.2.vault b r.2.2.desk.mine l := fun r hr =>
  let ⟨b, o⟩ := (partStock p R H g C C' Q key named v run wired).2.1 r hr
  ⟨b, wired.1, wired.2.1, wired.2.2.1, o.shared, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩

end LargeTables.Witness.Controls.OnWire
