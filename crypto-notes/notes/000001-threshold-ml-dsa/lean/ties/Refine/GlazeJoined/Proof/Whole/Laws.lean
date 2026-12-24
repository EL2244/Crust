import Refine.GlazeJoined.Proof.Whole.Roots
import Refine.GlazeJoined.Proof.Relation.Placed
/-! # The witness meets the laws of a block -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)
open Prover

section
variable {rows : ℕ} {pairs : List (ℕ × ℕ)} {W : ℕ → F}
theorem value_apply (g : Law) : value rows pairs W g = ∑ p ∈ range (17 * rows), g.1 p * W p +
    (pairs.map fun r => ∑ c ∈ range 17, g.2.1 (17 * r.1 + c, 17 * r.2 + c) * (W (17 * r.1 + c) * W (17 * r.2 + c))).sum + g.2.2 := rfl
theorem value_const (a : F) : value rows pairs W (const a) = a := by simp [value_apply, const]
theorem value_entry {p : ℕ} (h : p < 17 * rows) : value rows pairs W (entry p) = W p := by
  simp only [value_apply, entry, Pi.zero_apply, zero_mul, sum_const_zero, List.map_const', List.sum_replicate, smul_zero, add_zero]
  rw [sum_eq_single p (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (fun n => absurd (mem_range.2 h) n), Pi.single_eq_same, one_mul]
theorem value_times (hn : pairs.Nodup) {p p' : ℕ} (h : p % 17 = p' % 17) (hm : (p / 17, p' / 17) ∈ pairs) : value rows pairs W (times p p') = W p * W p' := by
  simp only [value_apply, times, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zero_add]
  rw [← List.sum_toFinset _ hn, sum_eq_single (p / 17, p' / 17), sum_eq_single (p % 17)]
  · rw [Nat.div_add_mod, h, Nat.div_add_mod, Pi.single_eq_same, one_mul]
  · intro c hc e
    rw [Pi.single_eq_of_ne, zero_mul]
    intro q; have := congrArg Prod.fst q; have := mem_range.1 hc; simp only at *; omega
  · exact fun n => absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) n
  · rintro ⟨a, b⟩ _ e
    refine sum_eq_zero fun c hc => ?_
    rw [Pi.single_eq_of_ne, zero_mul]
    intro q; have := mem_range.1 hc
    obtain ⟨q1, q2⟩ := Prod.mk.inj q
    exact e (Prod.ext (by simp only; omega) (by simp only; omega))
  · exact fun n => absurd (List.mem_toFinset.2 hm) n
theorem value_ranged {bit : ℕ → Law} {first n R : ℕ} {x : ℤ} (h : ∀ i < n, value rows pairs W (bit (first + i)) = ((split R n x).1[i]! : ℕ))
    (z : (split R n x).2 = 0) : value rows pairs W (ranged bit first n R) = x := by
  rw [ranged, map_sum, ← split_cast z]
  exact sum_congr rfl fun i m => by rw [map_smul, h i (mem_range.1 m), smul_eq_mul]
end
theorem pick (n k : ℕ) (w : ℕ → F) : ∑ i ∈ range n, w i * (if i = k then 1 else 0) = if k < n then w k else 0 := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]

/-- The entries W are those of the witness, and the flips turn the committed bits into its bits. -/
structure Entries (L : Layout) (b : Block) (s : Input) (x : Leaf) (r : ℤ) (G : List ℤ) (m : Sent) (W : ℕ → F) : Prop where
  (hat : ∀ j < 128, W j = (hat b.kappa).getD j 0) (nu : ∀ j : Fin 4, W (128 + j) = b.nu j)
  (leaf : ∀ i < 267, W leafPlaces[i]! = x.entries.getD i 0) (later : ∀ i < 133, W laterPlaces[i]! = (laterT b s x r).getD i 0)
  (tests : ∀ j < L.rows, W (533 + j) + ∑ i ∈ range 257, (G[257 * j + i]! : F) * (x.a[i]! : ℤ) = (m.z[j]! : ℤ))
  (bit : ∀ i < 215, W (L.bits + i) = 0 ∨ W (L.bits + i) = 1)
  (flips : ∀ k < 9, ∀ i < Prover.sizeOf k, let d : F := m.flips[Prover.firstOf k + i]!; d + (1 - 2 * d) * W (L.bits + (Prover.firstOf k + i)) = ((partT b s x r k).1[i]! : ℕ))

theorem laws_met {L b s x r G m W} (hL : L = narrow ∨ L = wide) (hs : s.Formed) (ha : x.a.length = 257) (fits : Fits b s x r) (h : Entries L b s x r G m W) :
    ∀ g ∈ laws L s G m, value 49 L.pairs W g = 0 := by
  obtain ⟨b1, b2, p1, p2, p3⟩ := Rel.pairs_hold hL
  have nd := (Rel.laws_placed' L hL).1
  obtain ⟨⟨j1, j2, -⟩, left, links⟩ := fits
  obtain ⟨-, s1, s2, -⟩ := hs
  set φ := value 49 L.pairs W
  have ent {p : ℕ} (hp : p < 833) : φ (entry p) = W p := value_entry hp
  have sqr {p : ℕ} (hp : p < 136) : φ (times p p) = W p * W p := value_times nd rfl (p3 p hp).1
  have prd {p q : ℕ} (hp : p < 136) (e : q = 136 + p) : φ (times p q) = W p * W q := e ▸ value_times nd (by omega) (p3 p hp).2
  have cst (a : F) : φ (const a) = a := value_const a
  have len : (residues x.a).length = 257 := by rw [residues, List.length_map, ha]
  have wa (i : ℕ) (hi : i < 257) : W (272 + i) = (x.a[i]! : ℤ) := by
    have : ∀ i < 257, leafPlaces[i]! = 272 + i := by decide +kernel
    rw [← this i hi, h.leaf i (by omega), Leaf.entries, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega), residues,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map, getElem!_pos x.a i (by omega)]
  have tail (i : ℕ) (hi : i < 10) : W leafPlaces[257 + i]! = ([(x.j.1 : F), x.j.2] ++ List.ofFn x.e ++ List.ofFn x.mu).getD i 0 := by
    rw [h.leaf _ (by omega), Leaf.entries, List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left,
      List.append_assoc]
  have w271 : W 271 = x.j.1 := tail 0 (by omega)
  have w134 : W 134 = x.j.2 := tail 1 (by omega)
  have we (p : Fin 4) : W (264 + p) = x.e p := by
    have := tail (2 + p) (by omega); rw [← add_assoc, (leaf_get p p.isLt).1] at this; rw [this]; fin_cases p <;> rfl
  have wm (p : Fin 4) : W (529 + p) = x.mu p := by
    have := tail (6 + p) (by omega); rw [← add_assoc, (leaf_get p p.isLt).2] at this; rw [this]; fin_cases p <;> rfl
  have wphi (j : ℕ) (hj : j < 128) : W (136 + j) = phiT s x j := by
    rw [← later_get.1 j hj, h.later j (by omega), laterT, List.getD_append _ _ _ _ (by simpa using hj), getD_rng _ _ hj]
  have rest (i : ℕ) (hi : i < 5) : W laterPlaces[128 + i]! =
      (residues [(roomT b s).sqrt, r, (fT s x)[256]!, n1T b s x, if firstT s x = 31 then 1 else 0]).getD i 0 := by
    rw [h.later _ (by omega), laterT, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
  have w132 : W 132 = ((roomT b s).sqrt : ℤ) := later_get.2.1 ▸ rest 0 (by omega)
  have w133 : W 133 = r := later_get.2.2.1 ▸ rest 1 (by omega)
  have w268 : W 268 = ((fT s x)[256]! : ℤ) := later_get.2.2.2.1 ▸ rest 2 (by omega)
  have w269 : W 269 = n1T b s x := later_get.2.2.2.2.1 ▸ rest 3 (by omega)
  have w270 : W 270 = if firstT s x = 31 then 1 else 0 := by
    rw [show W 270 = ((if firstT s x = 31 then 1 else 0 : ℤ) : F) from later_get.2.2.2.2.2 ▸ rest 4 (by omega)]; split <;> simp
  let bit (i : ℕ) : Law := const (m.flips[i]! : ℕ) + (1 - 2 * ((m.flips[i]! : ℕ) : F)) • entry (L.bits + i)
  have vb (k : ℕ) (hk : k < 9) (i : ℕ) (hi : i < Prover.sizeOf k) : φ (bit (Prover.firstOf k + i)) = ((partT b s x r k).1[i]! : ℕ) := by
    have := first_succ k hk
    rw [map_add, map_smul, cst, ent (by omega)]; exact h.flips k hk i hi
  have rng (k : ℕ) (hk : k < 9) (h1 : k ≠ 1) : φ (ranged bit (Prover.firstOf k) (Prover.sizeOf k) (reachOf s.row.N1 s.row.slack k)) = ((valsT b s x r)[k]! : ℤ) := by
    have := left k hk h1
    rw [partT, if_neg h1] at this
    exact value_ranged (fun i hi => by rw [vb k hk i hi, partT, if_neg h1]) this
  have sh (i : ℕ) (hi : i < 63) : φ (bit (17 + i)) = if i = shellT s x then 1 else 0 := by
    rw [show 17 + i = Prover.firstOf 1 + i from rfl, vb 1 (by omega) i hi, partT, if_pos rfl, getElem!_pos _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    split <;> simp
  have f1 : firstT s x < 32 := Nat.mod_lt _ (by norm_num)
  have sl : shellT s x < 63 := by unfold shellT; split <;> omega
  have shells (n : ℕ) (hn : n ≤ 63) (w : ℕ → F) : φ (∑ i ∈ range n, w i • bit (17 + i)) = if shellT s x < n then w (shellT s x) else 0 := by
    rw [map_sum, ← pick]; exact sum_congr rfl fun i m => by rw [map_smul, sh i (by have := mem_range.1 m; omega), smul_eq_mul]
  have upper (w : ℕ → F) : φ (∑ u ∈ range 32, w u • bit (17 + (31 + u))) = if firstT s x = 31 then w ((x.j.2 + s.shifts.2) % 32) else 0 := by
    rw [map_sum, sum_congr rfl fun i m => by rw [map_smul, sh _ (by have := mem_range.1 m; omega), smul_eq_mul]]
    unfold shellT
    split_ifs with q
    · simp only [Nat.add_left_cancel_iff]; rw [pick, if_pos (Nat.mod_lt _ (by norm_num))]
    · exact sum_eq_zero fun i _ => by rw [if_neg (by omega), mul_zero]
  have on (M : List ℤ) (t : ℕ) : φ (∑ i ∈ range 257, ((M[257 * t + i]! : ℤ) : F) • entry (272 + i)) = ∑ i ∈ range 257, (M[257 * t + i]! : F) * (x.a[i]! : ℤ) := by
    rw [map_sum]; exact sum_congr rfl fun i m => by have := mem_range.1 m; rw [map_smul, ent (by omega), wa i this, smul_eq_mul]
  have fget (t : ℕ) (ht : t < 257) : (((fT s x)[t]! : ℤ) : F) = ∑ i ∈ range 257, (s.rotation[257 * t + i]! : F) * (x.a[i]! : ℤ) := by
    rw [fT, getElem!_pos _ _ (by simpa using ht), List.getElem_map, List.getElem_range, Int.cast_sum]; simp only [Int.cast_mul]
  have fe (y : F) : eval (residues ((fT s x).take 256)) y = ev ((fT s x)[·]!) y := by
    rw [ev_list _ (by simp [fT])]
    exact sum_congr rfl fun t m => by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.1 m)]
  have ff (y : F) : φ (∑ t ∈ range 256, y ^ t • ∑ i ∈ range 257, ((s.rotation[257 * t + i]! : ℤ) : F) • entry (272 + i)) = ev ((fT s x)[·]!) y := by
    rw [map_sum]; exact sum_congr rfl fun t m => by rw [map_smul, on, ← fget t (by have := mem_range.1 m; omega), smul_eq_mul, mul_comm]
  have cc (y : F) : eval (residues s.c.toList) y = ev (s.c.toList[·]!) y := ev_list _ (Vector.length_toList ..) y
  have r0 : φ (ranged bit 0 17 (2 ^ 17 - 1)) = ((4101 ^ 2 - Glaze.sq x.a : ℤ) : F) := rng 0 (by omega) (by omega)
  have r2 : φ (ranged bit 80 13 (2 ^ 13 - 1)) = ((r - low[shellT s x]! : ℤ) : F) := rng 2 (by omega) (by omega)
  have r3 : φ (ranged bit 93 13 (2 ^ 13 - 1)) = ((high[shellT s x]! - r : ℤ) : F) := rng 3 (by omega) (by omega)
  have r4 : φ (ranged bit 106 17 (2 ^ 17 - 1)) = ((roomT b s - (roomT b s).sqrt ^ 2 : ℤ) : F) := rng 4 (by omega) (by omega)
  have r5 : φ (ranged bit 123 17 (2 ^ 17 - 1)) = ((2 * (roomT b s).sqrt - (roomT b s - (roomT b s).sqrt ^ 2) : ℤ) : F) := rng 5 (by omega) (by omega)
  have r6 : φ (ranged bit 140 22 (2 * s.row.N1).toNat) = ((n1T b s x + s.row.N1 : ℤ) : F) := rng 6 (by omega) (by omega)
  have r7 : φ (ranged bit 162 20 (2 ^ 20 - 1)) = ((innerT b s x - 2 ^ 20 * n1T b s x + 2 ^ 19 : ℤ) : F) := rng 7 (by omega) (by omega)
  have r8 : φ (ranged bit 182 33 (2 * s.row.slack).toNat) = ((slackT b s x r + s.row.slack : ℤ) : F) := by
    have := rng 8 (by omega) (by omega)
    rw [reachOf, if_neg (by omega), if_pos rfl, show Prover.firstOf 8 = 182 by decide, show Prover.sizeOf 8 = 33 by decide] at this
    simp only [valsT, List.getElem!_cons_succ, List.getElem!_cons_zero] at this
    exact this
  unfold laws
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff, List.forall_mem_cons, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩, fun j hj => ?_⟩, ?_, ?_, ?_, ?_, nofun⟩, fun j => ?_⟩, fun j => ?_⟩, fun j hj => ?_⟩
  · rw [map_sub, ent (by omega), show φ _ = _ from value_times nd rfl (p1 i hi)]
    rcases h.bit i hi with e | e <;> rw [e] <;> simp
  · rw [map_sub, map_add, r0, cst, map_sum, sum_congr rfl fun i m => by
      rw [show φ _ = _ from value_times nd rfl (p2 i (mem_range.1 m)), wa i (mem_range.1 m)], ← sq_cast _ _ ha]
    push_cast; ring
  · have := shells 63 le_rfl 1
    simp only [Pi.one_apply, one_smul, if_pos sl] at this
    rw [map_sub, this, cst, sub_self]
  · have := upper 1
    simp only [Pi.one_apply, one_smul] at this
    rw [map_sub, this, ent (by omega), w270, sub_self]
  · rw [map_sub, map_add, shells 31 (by omega) fun i => ((i + 32 - s.shifts.1) % 32 : ℕ), map_smul, ent (by omega), ent (by omega), w270, w271, smul_eq_mul]
    have e : firstT s x = (x.j.1 + s.shifts.1) % 32 := rfl
    unfold shellT
    split_ifs with q q' q'
    · omega
    · rw [show (31 + 32 - s.shifts.1) % 32 = x.j.1 by omega]; ring
    · rw [show (firstT s x + 32 - s.shifts.1) % 32 = x.j.1 by omega]; ring
    · omega
  · rw [map_sub, upper fun i => ((i + 32 - s.shifts.2) % 32 : ℕ), prd (by omega) (by omega), w134, w270]
    split_ifs
    · rw [show ((x.j.2 + s.shifts.2) % 32 + 32 - s.shifts.2) % 32 = x.j.2 by omega]; ring
    · ring
  · rw [map_sub, map_sub, shells 63 le_rfl fun i => (low[i]! : ℕ), r2, ent (by omega), w133, if_pos sl]; push_cast; ring
  · rw [map_sub, map_sub, shells 63 le_rfl fun i => (high[i]! : ℕ), r3, ent (by omega), w133, if_pos sl]; push_cast; ring
  · rw [map_sub, map_add, map_add, r4, cst, sqr (by omega), w132, map_sum, sum_congr rfl fun j m => by
      rw [map_smul, sqr (by have := mem_range.1 m; omega), h.hat j (mem_range.1 m), cc, cc, smul_eq_mul], pad_sum, roomT, kcT]
    push_cast; ring
  · rw [map_sub, map_sub, r4, r5, map_smul, ent (by omega), w132, smul_eq_mul]; push_cast; ring
  · rw [map_sub, map_smul, map_add, map_smul, map_smul, ff, ff, ent (by omega), wphi j hj, phiT, fe, fe, div_eq_inv_mul]; exact sub_self _
  · rw [map_sub, ent (by omega), on, w268, fget 256 (by omega), sub_self]
  · rw [map_add, map_sub, map_sub, map_add, r7, cst, prd (by omega) (by omega), map_smul, ent (by omega), map_sum, sum_congr rfl fun j m => by
      rw [prd (by have := mem_range.1 m; omega) rfl, h.hat j (mem_range.1 m), wphi j (mem_range.1 m), phiT, fe, fe, cc, cc], half_parseval,
      w132, w268, w269, innerT, kcT, smul_eq_mul]
    push_cast; ring
  · rw [map_add, map_sub, ent (by omega), cst, r6, w269]; push_cast; ring
  · rw [map_add, map_sub, map_add, map_add, map_sub, ent (by omega), cst, cst, map_smul, map_smul, prd (by omega) (by omega), sqr (by omega), r8,
      show W (264 + s.attempt % 4) = _ from we (Fin.ofNat 4 s.attempt), w133, w269, slackT, smul_eq_mul, smul_eq_mul, Int.cast_add, ZMod.coe_valMinAbs]
    push_cast; ring
  · rw [map_sub, map_add, ent (by omega), cst, map_sum, sum_range, wm, ← (links j).1,
      sum_congr rfl fun (p : Fin 4) _ => by rw [map_smul, ent (by omega), we, smul_eq_mul], sub_self]
  · rw [map_sub, map_add, ent (by omega), cst, map_sum, h.nu, ← (links j).2,
      sum_congr rfl fun p m => by have := mem_range.1 m; rw [map_smul, ent (by omega), h.hat p this, smul_eq_mul], sub_self]
  · rw [map_sub, map_add, ent (by omega), cst, on, h.tests j hj, sub_self]

end Refine.GlazeJoined.Whole
