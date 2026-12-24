import Refine.SeedEngine.Proof.Honest.LinkRows
import Refine.SeedEngine.Proof.Order
/-! # The product of the leaves and the weighted slack -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Joined
open Aeneas Aeneas.Std Rust seed_engine Finset Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Batch.Proof.Link
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf hat AcceptsAt extend extendIndex)
open Common (Bytes)
variable {P : Plan} {x v : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {g : Bytes}

theorem bits_of (h : Typed P x) {w c : ℕ} (hw : IsWire P w .Bit c) (i : ℕ) :
    ((x.values w).ks.getD i 0 = 0 ∨ (x.values w).ks.getD i 0 = 1) ∧ (c ≤ i → (x.values w).ks.getD i 0 = 0) := by
  by_cases t : (x.values w).There
  · have p := h.values w hw.1 t
    rw [hw.2.1, hw.2.2] at p
    generalize x.values w = u at p
    cases u with
    | k l =>
      obtain ⟨e, p⟩ := p
      refine ⟨?_, fun hi => List.getD_eq_default _ _ (e ▸ hi)⟩
      by_cases hi : i < l.length
      · obtain ⟨a, h1, h2⟩ := (p.resolve_left (by simp)).2 _ (List.getElem_mem hi)
        rw [Vec.ks, List.getD_eq_getElem _ _ hi, ← h2]
        obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
        · exact .inl (digits_zero _)
        · exact .inr (digits_one _)
      · exact .inl (List.getD_eq_default _ _ (not_lt.1 hi))
    | _ => simp [Vec.ks]
  · rw [not_not.1 t]; simp [Vec.ks]
/-- The gains of c numbers of w bits. -/
theorem lanes_sum (w c : ℕ) (u : Vec) (η : ℕ → Expo) : (∑ i ∈ range (w * c), if u.ks.getD i 0 = 1 then η i else 0) =
    ∑ t ∈ range c, ∑ i : Fin w, (decide (u.ks.getD (w * t + i) 0 = 1)).toNat * η (t * w + i) := by
  rw [Nat.mul_comm, sum_mul_range']
  refine sum_congr rfl fun t _ => ?_
  rw [sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_comm w t]
  split_ifs with c
  · rw [decide_eq_true c]; simp
  · rw [decide_eq_false c]; simp
theorem pw_inj {a b : Expo} : gen ^ a.val = gen ^ b.val ↔ a = b := by
  refine ⟨fun h => ZMod.val_injective _ (pow_injOn_Iio_orderOf ?_ ?_ h), fun h => h ▸ rfl⟩ <;>
    rw [fields.2.2.1] <;> exact ZMod.val_lt _
theorem leaves_prod (h : LinkOk P) (ht : Typed P x) (hd : d ∈ dealers P) :
    ∏ b : List.Vector Bool d.depth.val, leaves P y χ x d b.toList = gen ^ (d.sums.val.map fun u => let m := u.modulus.val
      ∑ t ∈ range (sumCount m), χ (9 * m + t) * ((sumZ P y x d m t : Expo) - numberN x u t - modValue m * numberK x u t)).sum.val := by
  have D := h.dealers d hd
  rw [leaves_gain h (fun _ _ => bits_of ht) D]
  congr 3
  refine List.map_congr_left fun u hu => ?_
  have hm := (sums_modulus D hu).1
  dsimp only
  rw [lanes_sum, lanes_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have b1 : ∑ i : Fin (widthN u.modulus.val), ((decide ((x.values u.nu_bits.val).ks.getD (widthN u.modulus.val * t + i) 0 = 1)).toNat : Expo) *
      etaN u.modulus.val χ (t * widthN u.modulus.val + i) = -(χ (9 * u.modulus.val + t) * numberN x u t) := by
    rw [numberN, SeedEngine.number, Nat.cast_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [etaN_at hm i.isLt, Nat.cast_mul]; ring
  have b2 : ∑ i : Fin (widthK u.modulus.val), ((decide ((x.values u.quotients.val).ks.getD (widthK u.modulus.val * t + i) 0 = 1)).toNat : Expo) *
      etaK u.modulus.val χ (t * widthK u.modulus.val + i) = -(χ (9 * u.modulus.val + t) * (modValue u.modulus.val * numberK x u t)) := by
    rw [numberK, SeedEngine.number, Nat.cast_sum, mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [etaK_at i.isLt, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]; ring
  rw [b1, b2]
  ring
theorem list_sub {α R : Type} [AddCommGroup R] (l : List α) (f g : α → R) : (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

theorem productSlack : ProductSlack := by
  intro P x y χ e h ht d hd
  rw [leaves_prod h ht hd, claimOf, pw_inj, ← sub_eq_zero, list_sub]
  refine Eq.congr_left (congrArg _ (List.map_congr_left fun u _ => ?_))
  dsimp only
  rw [claimed, ← sum_range fun t => χ (9 * u.modulus.val + t) * ((e u t : Expo) - modValue u.modulus.val), ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [slack]
  push_cast
  ring

theorem lanes_at {w c t : ℕ} (ht : t < c) (n : ℕ → ℕ) (i : Fin w) :
    decide ((inLanes w c n).ks.getD (w * t + i) 0 = 1) = (n t).testBit i := by
  have hi := i.isLt
  have lt : w * t + i < w * c := by nlinarith
  rw [inLanes, Vec.ks, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  cases (n t).testBit i <;> simp
theorem residues_of {m : ℕ} {l : List ℕ} (h : ∀ z ∈ l, z < modValue m) : residues m (ofResidues m l) = l := by
  unfold residues ofResidues
  unfold modValue at h
  split <;> rename_i e
  · rw [if_pos e] at h
    rw [Vec.qs, List.map_map]
    exact (List.map_congr_left fun z hz => ZMod.val_cast_of_lt (h z hz)).trans (List.map_id _)
  · rw [if_neg e] at h
    rw [Vec.ss, List.map_map]
    exact (List.map_congr_left fun z hz => ZMod.val_cast_of_lt (h z hz)).trans (List.map_id _)
theorem noteE_lt (u : Sums) (t : ℕ) : noteE P y v d u t < modValue u.modulus.val := by
  have p := modValue_pos u.modulus.val
  have := Int.emod_lt_of_pos ((sumZ P y v d u.modulus.val t : ℤ) - nuAt v u t) (b := modValue u.modulus.val) (by omega)
  unfold noteE; omega
theorem note_at {u : Sums} (e : replyAt P v u.gaps.val = noteOf P y v d u) {t : ℕ} (ht : t < sumCount u.modulus.val) :
    noteAt P v u t = noteE P y v d u t := by
  rw [noteAt, e, noteOf, residue, residues_of fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; exact noteE_lt u a]
  simp [List.getD_eq_getElem?_getD, ht]
theorem honest_product (h : LinkOk P) (hs : Shaped P y) (ht : Typed P v) (hd : d ∈ dealers P) (H : DealsTruly P y g χ v d) :
    ∏ b : List.Vector Bool d.depth.val, leaves P y χ v d b.toList = claimOf χ d (noteAt P v) := by
  refine (productSlack P v y χ _ h ht d hd).2 (List.sum_eq_zero fun z hz => ?_)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  refine sum_eq_zero fun t t9 => ?_
  have t9 := mem_range.1 t9
  obtain ⟨e1, e2, e3⟩ := H.sums u hu
  obtain ⟨k1, k2⟩ := slacks P y v h hs d hd u hu t
  have n1 : numberN v u t = nuAt v u t := by
    simp only [numberN, e1, bitsOfN, lanes_at t9]
    exact preimage_sum (sums_modulus (h.dealers d hd) hu).1 (residue_lt ..)
  have n2 : numberK v u t = quotientK P y v d u t := by
    simp only [numberK, e2, bitsOfK, lanes_at t9]
    exact (SeedEngine.Proof.sum_testBit _ (quotientK P y v d u t)).trans (Nat.mod_eq_of_lt k1)
  rw [n1, n2, note_at e3 t9, k2, Int.cast_zero, mul_zero]

theorem pair_sub {a b : List K} (h : a.length = b.length) : pair ((Vec.k a).sub (.k b)).ks = pair a + pair b := by
  have e (i : ℕ) : ((Vec.k a).sub (.k b)).ks.getD i 0 = a.getD i 0 + b.getD i 0 := by
    by_cases c : i < a.length
    · simp [Vec.sub, Vec.add, Vec.neg, Vec.ks, List.getD_eq_getElem?_getD, c, h ▸ c, negK]
    · simp [Vec.sub, Vec.add, Vec.neg, Vec.ks, List.getD_eq_getElem?_getD, c, h ▸ c]
  funext i
  simp only [pair, e, Pi.add_apply, Prod.mk_add_mk]

theorem honestRows : HonestRows := by
  intro P y g χ v hp h ha hs ht d hd e H
  refine (rowsAccept P y g χ v hp h ha d hd e).2 ?_
  obtain ⟨a, -, b⟩ := honestParts g d.owner.val (leaves P y χ v d) d.depth.val (v.values (listMask P d)).ks 0
  have e1 := H.list
  simp only [enterList, update_self] at e1
  have m := H.mask
  have e2 := H.reply
  generalize v.values (listMask P d) = u at *
  cases u with
  | k l =>
    rw [← honest_product h hs ht hd H, partOf, e2, e1, pair_sub (a.trans m.1.symm)]
    exact b
  | _ => simp [Vec.Fills] at m

end Refine.SeedEngine.Batch.Proof.Joined
