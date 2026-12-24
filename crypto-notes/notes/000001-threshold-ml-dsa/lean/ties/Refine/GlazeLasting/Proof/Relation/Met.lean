import Refine.GlazeLasting.Proof.Relation.Text
import Refine.GlazeLasting.Proof.Argue.Value
import Refine.GlazeJoined.Proof.Whole.Laws
/-! # The witness meets the laws of a merged block -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange many sample)
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover GlazeJoined.Whole Argue Merged GlazeLasting.Relation

/-- The map φ reads a law on the entries W. -/
structure Reads (φ : Law →ₗ[F] F) (W : ℕ → F) : Prop where
  (ent : ∀ p < 2096, φ (entry p) = W p) (sqr : ∀ p, p < 131 ∨ 338 ≤ p ∧ p < 2096 → φ (times p p) = W p * W p)
  (prd : ∀ p < 131, φ (times p (131 + p)) = W p * W (131 + p)) (cst : ∀ a, φ (const a) = a)
theorem ranged_value {φ : Law →ₗ[F] F} {bit : ℕ → Law} {first n R : ℕ} {x : ℤ} (h : ∀ i < n, φ (bit (first + i)) = ((split R n x).1[i]! : ℕ))
    (z : (split R n x).2 = 0) : φ (ranged bit first n R) = x := by
  rw [ranged, map_sum, ← split_cast z]
  exact sum_congr rfl fun i m => by rw [map_smul, h i (mem_range.1 m), smul_eq_mul]
/-- The entries W are those of the witness, and the flips turn the committed bits into its bits. -/
structure Entries (b : Block) (s : Input) (x : Leaf) (r : ℤ) (G : List ℤ) (m : Sent) (W : ℕ → F) : Prop where
  (hat : ∀ j < 128, W j = (hat b.kappa).getD j 0)
  (leaf : ∀ i < 264, W leafEntries[i]! = x.entries.getD i 0) (later : ∀ i < 133, W laterEntries[i]! = (laterT b s x r).getD i 0)
  (tests : ∀ j < 70, W (268 + j) + ∑ i ∈ range 257, (G[257 * j + i]! : F) * (x.a[i]! : ℤ) = (m.z[j]! : ℤ))
  (bit : ∀ i < 215, W (595 + i) = 0 ∨ W (595 + i) = 1)
  (flips : ∀ k < 9, ∀ i < GlazeJoined.Prover.sizeOf k, let d : F := m.flips[firstOf k + i]!
    d + (1 - 2 * d) * W (595 + (firstOf k + i)) = ((partT b s x r k).1[i]! : ℕ))
  (held : ∀ t < 128, ∀ i < (reach t).2.1, W ((reach t).1 + 806 + i) = ((split (2 * (reach t).2.2) (reach t).2.1 (b.kappa[t]! + (reach t).2.2)).1[i]! : ℕ))
  (heldBit : ∀ i < 1286, W (810 + i) = 0 ∨ W (810 + i) = 1)

theorem laws_met {φ b s x r G m W} (R : Reads φ W) (hs : s.Formed) (ha : x.a.length = 257) (fits : Fits b s x r) (h : Entries b s x r G m W) :
    ∀ g ∈ laws s G m, φ g = 0 := by
  obtain ⟨⟨j1, j2, -, -, -, inr⟩, left, links⟩ := fits
  obtain ⟨-, s1, s2, -⟩ := hs
  have ent {p : ℕ} (hp : p < 2096) : φ (entry p) = W p := R.ent p hp
  have sqr {p : ℕ} (hp : p < 131 ∨ 338 ≤ p ∧ p < 2096) : φ (times p p) = W p * W p := R.sqr p hp
  have prd {p q : ℕ} (hp : p < 131) (e : q = 131 + p) : φ (times p q) = W p * W q := e ▸ R.prd p hp
  have cst (a : F) : φ (const a) = a := R.cst a
  have len : (residues x.a).length = 257 := by rw [residues, List.length_map, ha]
  have wa (i : ℕ) (hi : i < 257) : W (338 + i) = (x.a[i]! : ℤ) := by
    have : ∀ i < 257, leafEntries[i]! = 338 + i := by decide +kernel
    rw [← this i hi, h.leaf i (by omega), Merged.Leaf.entries, List.append_assoc, List.getD_append _ _ _ _ (by omega), residues,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map, getElem!_pos x.a i (by omega)]
  have tail (i : ℕ) (hi : i < 7) : W leafEntries[257 + i]! = ([(x.j.1 : F), x.j.2, x.e] ++ List.ofFn x.mu).getD i 0 := by
    rw [h.leaf _ (by omega), Merged.Leaf.entries, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left]
  have w271 : W 262 = x.j.1 := tail 0 (by omega)
  have w134 : W 130 = x.j.2 := tail 1 (by omega)
  have we : W 263 = x.e := tail 2 (by omega)
  have wm (p : Fin 4) : W (264 + p) = x.mu p := by
    have := tail (3 + p) (by omega)
    rw [show 257 + (3 + p.val) = 259 + (1 + p.val) by omega, leaf_get _ (by omega), ← add_assoc] at this; rw [this]; fin_cases p <;> rfl
  have wphi (j : ℕ) (hj : j < 128) : W (131 + j) = phiT s x j := by
    rw [← later_get.1 j hj, h.later j (by omega), laterT, List.getD_append _ _ _ _ (by simpa using hj), getD_rng _ _ hj]
  have rest (i : ℕ) (hi : i < 5) : W laterEntries[128 + i]! =
      (residues [(roomT b s).sqrt, r, (fT s x)[256]!, n1T b s x, if firstT s x = 31 then 1 else 0]).getD i 0 := by
    rw [h.later _ (by omega), laterT, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
  have w132 : W 128 = ((roomT b s).sqrt : ℤ) := later_get.2.1 ▸ rest 0 (by omega)
  have w133 : W 129 = r := later_get.2.2.1 ▸ rest 1 (by omega)
  have w268 : W 259 = ((fT s x)[256]! : ℤ) := later_get.2.2.2.1 ▸ rest 2 (by omega)
  have w269 : W 260 = n1T b s x := later_get.2.2.2.2.1 ▸ rest 3 (by omega)
  have w270 : W 261 = if firstT s x = 31 then 1 else 0 := by
    rw [show W 261 = ((if firstT s x = 31 then 1 else 0 : ℤ) : F) from later_get.2.2.2.2.2 ▸ rest 4 (by omega)]; split <;> simp
  let bit (i : ℕ) : Law := const (m.flips[i]! : ℕ) + (1 - 2 * ((m.flips[i]! : ℕ) : F)) • entry (595 + i)
  have vb (k : ℕ) (hk : k < 9) (i : ℕ) (hi : i < GlazeJoined.Prover.sizeOf k) : φ (bit (firstOf k + i)) = ((partT b s x r k).1[i]! : ℕ) := by
    have := first_succ k hk
    rw [map_add, map_smul, cst, ent (by omega)]; exact h.flips k hk i hi
  have rng (k : ℕ) (hk : k < 9) (h1 : k ≠ 1) : φ (ranged bit (firstOf k) (GlazeJoined.Prover.sizeOf k) (reachOf s.row.N1 s.row.slack k)) = ((valsT b s x r)[k]! : ℤ) := by
    have := left k hk h1
    rw [partT, if_neg h1] at this
    exact ranged_value (fun i hi => by rw [vb k hk i hi, partT, if_neg h1]) this
  have sh (i : ℕ) (hi : i < 63) : φ (bit (17 + i)) = if i = shellT s x then 1 else 0 := by
    rw [show 17 + i = firstOf 1 + i from rfl, vb 1 (by omega) i hi, partT, if_pos rfl, getElem!_pos _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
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
  have on (M : List ℤ) (t : ℕ) : φ (∑ i ∈ range 257, ((M[257 * t + i]! : ℤ) : F) • entry (338 + i)) = ∑ i ∈ range 257, (M[257 * t + i]! : F) * (x.a[i]! : ℤ) := by
    rw [map_sum]; exact sum_congr rfl fun i m => by have := mem_range.1 m; rw [map_smul, ent (by omega), wa i this, smul_eq_mul]
  have fget (t : ℕ) (ht : t < 257) : (((fT s x)[t]! : ℤ) : F) = ∑ i ∈ range 257, (s.rotation[257 * t + i]! : F) * (x.a[i]! : ℤ) := by
    rw [fT, getElem!_pos _ _ (by simpa using ht), List.getElem_map, List.getElem_range, Int.cast_sum]; simp only [Int.cast_mul]
  have fe (y : F) : eval (residues ((fT s x).take 256)) y = ev ((fT s x)[·]!) y := by
    rw [ev_list _ (by simp [fT])]
    exact sum_congr rfl fun t m => by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.1 m)]
  have ff (y : F) : φ (∑ t ∈ range 256, y ^ t • ∑ i ∈ range 257, ((s.rotation[257 * t + i]! : ℤ) : F) • entry (338 + i)) = ev ((fT s x)[·]!) y := by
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
    rw [reachOf, if_neg (by omega), if_pos rfl, show firstOf 8 = 182 by decide, show GlazeJoined.Prover.sizeOf 8 = 33 by decide] at this
    simp only [valsT, List.getElem!_cons_succ, List.getElem!_cons_zero] at this
    exact this
  have kap (t : ℕ) (ht : t < 128) : φ (coefficient t) = (b.kappa[t]! : ℤ) := by
    have : coefficient t = ranged entry ((reach t).1 + 806) (reach t).2.1 (2 * (reach t).2.2) - const (reach t).2.2 := by
      unfold coefficient reach; split
      · rfl
      · rw [show 10 + 10 * t + 806 = 816 + 10 * t by omega]; rfl
    rw [this, map_sub, ranged_value (x := b.kappa[t]! + (reach t).2.2) (fun i hi => ?_) (inr _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)), cst]
    · push_cast; ring
    · rw [ent (by unfold reach at hi ⊢; split_ifs at hi ⊢ <;> simp only at hi ⊢ <;> omega), h.held t ht i hi]
  unfold laws
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff, List.forall_mem_cons, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩, fun j hj => ?_⟩, ?_, ?_, ?_, ?_, nofun⟩, fun j => ?_⟩, fun j hj => ?_⟩,
    fun j hj => ?_⟩, fun i hi => ?_⟩
  · rw [map_sub, ent (by omega), sqr (by omega)]
    rcases h.bit i hi with e | e <;> rw [e] <;> simp
  · rw [map_sub, map_add, r0, cst, map_sum, sum_congr rfl fun i m => by
      rw [sqr (by have := mem_range.1 m; omega), wa i (mem_range.1 m)], ← sq_cast _ _ ha]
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
      we, w133, w269, slackT, smul_eq_mul, smul_eq_mul, Int.cast_add, ZMod.coe_valMinAbs]
    push_cast; ring
  · rw [map_sub, map_add, ent (by omega), cst, map_smul, ent (by omega), wm, we, ← links j, smul_eq_mul, sub_self]
  · rw [map_sub, map_add, ent (by omega), cst, on, h.tests j hj, sub_self]
  · have back (t : ℕ) (ht : t ≤ 256) : zeta j ^ (256 - t) = -(zeta j)⁻¹ ^ t := by rw [pow_sub₀ _ (zeta_ne j) ht, zeta_pow, inv_pow, neg_one_mul]
    rw [map_sub, map_add, ent (by omega), h.hat j hj, kap 0 (by omega), map_sum, hat_get _ hj, ev_adjoined _ (zeta_pow j), sub_eq_zero]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun t m => by
      rw [map_smul, kap t (mem_Ico.1 m).2, smul_eq_mul, back t (by have := mem_Ico.1 m; omega), sub_neg_eq_add])
  · rw [map_sub, ent (by omega), sqr (by omega)]
    rcases h.heldBit i hi with e | e <;> rw [e] <;> simp

/-! ## The value on places reads a law on entries -/
variable {W rows : ℕ}
theorem range_sum (n : ℕ) (f : ℕ → F) : ∑ i ∈ range n, f i = ((List.range n).map f).sum := rfl
def movedMap (W : ℕ) : Law →ₗ[F] Law := ⟨⟨moved W, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem reads (k : Rel.Known W rows) (V : ℕ → F) : Reads (valueOn W rows (pairs rows) (V ∘ entryAt W) ∘ₗ movedMap W) V := by
  have pf := Rel.place_facts k; have sz := k.size; have sp := Rel.spots k
  have app (g : Law) : (valueOn W rows (pairs rows) (V ∘ entryAt W) ∘ₗ movedMap W) g = ∑ p ∈ range (W * rows), g.1 (entryAt W p) * V (entryAt W p) +
      ∑ j ∈ range (W * (rows - 1)), g.2.1 (Rel.sp W rows j) * (V (Rel.sp W rows j).1 * V (Rel.sp W rows j).2) + g.2.2 := by
    have := congrArg List.sum (Rel.quad_eq (W := W) (by omega) (pairs rows) fun y => g.2.1 (entryAt W y.1, entryAt W y.2) * (V (entryAt W y.1) * V (entryAt W y.2)))
    rw [sp.count, ← range_sum, List.flatMap_def, List.sum_flatten, List.map_map] at this
    refine congrArg (· + g.2.2) (congrArg₂ (· + ·) rfl (Eq.trans ?_ this))
    exact congrArg List.sum (List.map_congr_left fun r _ => range_sum ..)
  have two (j : ℕ) (hj : j < W * (rows - 1)) (a c : ℕ) (e : Rel.sp W rows j = (a, c)) :
      (valueOn W rows (pairs rows) (V ∘ entryAt W) ∘ₗ movedMap W) (times a c) = V a * V c := by
    simp only [app, times, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, add_zero]
    rw [sum_eq_single j (fun i m q => by rw [Pi.single_eq_of_ne fun z => q (Rel.sp_inj k (mem_range.1 m) hj (z.trans e.symm)), zero_mul])
      (fun n => absurd (mem_range.2 hj) n), e, Pi.single_eq_same, one_mul]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => two _ (by omega) _ _ (sp.far p hp), fun a => by simp [app, const]⟩
  · simp only [app, entry, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [sum_eq_single (place W p) (fun i m q => by rw [Pi.single_eq_of_ne fun z => q (by rw [← z, (pf i (mem_range.1 m)).2.2.2]), zero_mul])
      (fun n => absurd (mem_range.2 (pf p (by omega)).1) n), (pf p (by omega)).2.1, Pi.single_eq_same, one_mul]
  · rcases hp with hp | hp
    · exact two p (by omega) _ _ (sp.self p hp)
    · have := sp.late (p - 338) (by omega)
      rw [show 338 + (p - 338) = p by omega] at this
      exact two _ (by omega) _ _ this

end Refine.GlazeLasting.Prover
