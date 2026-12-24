import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.Relay.Open.Add
/-! # The bytes of bundles give their points back -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bundles
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m : ℕ}

theorem lies_sub {x y : K} (hx : Lies m x) (hy : Lies m y) : Lies m (x - y) := by
  rw [sub_eq_add_neg, negK]; exact hx.add hy
theorem lies_inverse (h : Degree m) {x : K} (hx : Lies m x) : Lies m (Ring.inverse x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc, e⟩ := Rings.inverse_inE h ha
  exact ⟨c, hc, e.symm⟩
theorem lies_prod (h : Degree m) {ι : Type} {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, Lies m (f i)) : Lies m (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => Lies.mul h) (.one h) hf
theorem lies_point {t : keys.Terms} (h : Valid t) {j : ℕ} (hj : j < t.n.val) : Lies (degreeOf t) (pointE (degreeOf t) j) :=
  ⟨j + 1, by have := points_fit h; omega, rfl⟩
theorem lies_slot {t : keys.Terms} (h : Valid t) {s : ℕ} (hs : s < t.slots.val) : Lies (degreeOf t) (slotE t s) :=
  ⟨_, by have := (degree_of h).2; have := Nat.two_pow_pos (degreeOf t); split <;> omega, (slotE_eq t s).symm⟩
theorem lies_plane (h : Degree m) (n : ℕ) (b : Bytes) (i : ℕ) : Lies m (planePoint m n b i) :=
  .sum fun _ _ => (Lies.bit h _).mul h ((Lies.zeta h).pow h _)
theorem lies_getD {l : List K} (hl : ∀ y ∈ l, Lies m y) (i : ℕ) : Lies m (l.getD i 0) := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact hl _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ (not_lt.1 c)]; exact .zero

theorem pack_bit {l : List ℕ} (hl : ∀ x ∈ l, x < 2 ^ 1) {i : ℕ} (hi : i < l.length) : ((number (pack 1 l)).testBit i).toNat = l[i] := by
  have e := unpack_pack hl
  unfold unpack at e
  split at e
  · have e := Option.some.inj e
    have := List.getElem_of_eq e (i := i) (by simpa using hi)
    rw [← this, Nat.toNat_testBit]
    simp [split]
  · cases e

/-- The planes of some points of E give these points back. -/
theorem planePoint_planeBytes (h : Degree m) {n i : ℕ} (h8 : 8 ∣ n) (hi : i < n) (f : ℕ → K) (hf : Lies m (f i)) (rest : Bytes) :
    planePoint m n (planeBytes m ((List.range n).map f) ++ rest) i = f i := by
  rw [← Relay.planePoint_take h8 hi, List.take_left' (planeBytes_length h8 _ (by simp))]
  obtain ⟨a, ha, e⟩ := hf
  obtain ⟨k, rfl⟩ := h8
  rw [← e, inE, digits_eq _ ha]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  congr 2
  let L := (List.range m).map fun c => pack 1 (((List.range (8 * k)).map f).map fun y => ((coords m y).testBit c).toNat)
  have len : ∀ x ∈ L, x.length = k := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    simp only [pack_length, List.length_map, List.length_range]; omega
  have one := chunk_flatten len (i := c) (by simpa [L] using hc)
  have p : ∀ k : ℕ, 256 ^ k = 2 ^ (8 * k) := fun k => by rw [pow_mul]; norm_num
  have two : (number ((L.flatten.drop (k * c)).take k)).testBit i = (number L.flatten).testBit (c * (8 * k) + i) := by
    rw [Take.number_take, Take.number_drop, p, p, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow]
    congr 1; ring
  have three := pack_bit (l := ((List.range (8 * k)).map f).map fun y => ((coords m y).testBit c).toNat)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Bool.toNat_lt _) (i := i) (by simpa using hi)
  rw [show planeBytes m ((List.range (8 * k)).map f) = L.flatten from List.flatMap_def, ← two, one]
  simp only [L, List.getElem_map, List.getElem_range] at three ⊢
  rw [three, ← e, coords_inE h ha]

/-- The bundle of residues gives its points back. -/
theorem residuePoints_bundles (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g rest : Bytes) :
    residuePoints P r (bundles k P x r g ++ rest) = some ((List.range (bundle P r .Residue)).map fun i => (residuePoint k P x r g i).val) := by
  have e := unpackQ_pack (l := (List.range (bundle P r .Residue)).map fun i => (residuePoint k P x r g i).val) fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ZMod.val_lt _
  rw [residuePoints, piece, bundles, List.append_assoc, List.append_assoc, List.drop_left' (planeBytes_length Framed.eight_dvd _ (by simp)),
    List.take_left' (by simp [ringBytes])]
  simpa using e

/-- The coordinates of a sum of bits along the powers of the image of z. -/
theorem coords_bits (h : Degree m) {v : ℕ → K} (hv : ∀ c, ∃ b, v c = bitK b) {c : ℕ} (hc : c < m) :
    bitK ((coords m (∑ b ∈ range m, zeta m ^ b * v b)).testBit c) = v c := by
  choose f hf using hv
  rw [sum_congr rfl fun b _ => by rw [hf b, mul_comm], sum_inE, coords_inE h (ofBits_lt le_rfl _), Nat.testBit_ofBits_lt _ _ hc, hf]

/-- With two or more slots all holders are targets and prepare. -/
theorem all_targets {P : Plan} (h : OnFields P) (hs : 1 < P.terms.slots.val) :
    preparers P = 2 ^ P.terms.n.val - 1 ∧ allTargets P = List.range P.terms.n.val ∧ members (preparers P) = range P.terms.n.val := by
  obtain ⟨a, -, -, b⟩ := h.parties
  have b := b hs h.kind.1
  have n := h.n_le
  have c : preparers P ||| P.parties.outsiders.val = 2 ^ P.terms.n.val - 1 :=
    le_antisymm (by omega) (b ▸ Nat.left_le_or)
  refine ⟨b, ?_, ?_⟩
  · rw [allTargets, c, listed, show 32 = P.terms.n.val + (32 - P.terms.n.val) by omega, List.range_add, List.filter_append,
      List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp), List.append_nil]
  · ext j
    simp only [b, mem_members, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, mem_range]
    omega

/-- The lanes of a packed place among those of its slot. -/
theorem lanes_at {α : Type} {P : Plan} {ring : Ring} {s : ℕ} {l : List ℕ} (v : ℕ → List α) (z : α) {i : ℕ} (hi : i < l.length)
    (hv : ∀ p ∈ packedIn P ring s l, (v p).length = (step P p).count.val) (hp : l[i]! ∈ packedIn P ring s l) :
    lanesIn P ring s (l.take i) + (step P l[i]!).count.val ≤ lanesIn P ring s l ∧ ∀ a < (step P l[i]!).count.val,
      ((packedIn P ring s l).flatMap v).getD (lanesIn P ring s (l.take i) + a) z = (v l[i]!).getD a z := by
  have e : packedIn P ring s l = packedIn P ring s (l.take i) ++ l[i]! :: packedIn P ring s (l.drop (i + 1)) := by
    have := (List.mem_filter.1 hp).2
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi, ← getElem!_pos l i hi]
    simp only [packedIn, List.filter_append]
    rw [List.filter_cons, if_pos this]
  have len : ((packedIn P ring s (l.take i)).flatMap v).length = lanesIn P ring s (l.take i) := by
    rw [List.length_flatMap, lanesIn]
    exact congrArg _ (List.map_congr_left fun p h => hv p (e ▸ List.mem_append_left _ h))
  refine ⟨?_, fun a ha => ?_⟩
  · conv_rhs => rw [lanesIn, e]
    simp [lanesIn]
  · rw [e, List.flatMap_append, List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left, List.flatMap_cons,
      List.getD_append _ _ _ _ (by rwa [hv _ hp])]

end Refine.SeedEngine.Batch.Proof.Bundles
