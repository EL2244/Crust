import Refine.GlazeJoined.Proof.Prove.Agree
/-! # From the words to the verdict of the witness -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

attribute [local irreducible] shellT kcT fT partT valsT valuesT Has leafPlaces laterPlaces phiT
/-- The words w hold W at the places that a proof reads. -/
def Agrees (L : Layout) (w : List Fp) (W : ℕ → F) : Prop := ∃ g, Has w 833 g ∧ (∀ p ∈ leafPlaces, g p = W p) ∧ (∀ p ∈ laterPlaces, g p = W p) ∧
  ∀ i < 215, g (L.bits + i) = W (L.bits + i)
/-- The values before the groups of bits are written. -/
def before (L : Layout) (s : Input) (x : Leaf) (g : ℕ → F) (pad r f n : ℤ) : ℕ → F :=
  Function.update (Function.update (Function.update (Function.update (fun p => if 136 ≤ p ∧ p < 264 then phiT s x (p - 136) else
    Function.update (fun p => if L.bits + 17 ≤ p ∧ p < L.bits + 80 then if p - (L.bits + 17) = shellT s x then 1 else 0 else g p) 270
      (if firstT s x = 31 then 1 else 0) p) 132 pad) 133 r) 268 f) 269 n
theorem before_leaf {L s x g pad r f n} (hL : 533 ≤ L.bits) (p : ℕ) (h : p ∈ leafPlaces) : before L s x g pad r f n p = g p := by
  have := (leaf_mem p).1 h
  rw [before, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    if_neg (by omega), Function.update_of_ne (by omega), if_neg (by omega)]
theorem close {L : Layout} (hL : 533 ≤ L.bits) {b s x r} {g : ℕ → F} {w : List Fp} {off off2 : ℕ} {vals : List ℤ} {pad n : ℤ}
    (le : leafPlaces.length = x.entries.length) (g1 : ∀ i < 267, g leafPlaces[i]! = x.entries.getD i 0) (o2 : off2 = 0 ↔ Base b x r ∧ Links b s x)
    (agree : Base b x r → pad = (roomT b s).sqrt ∧ vals[0]! = (valsT b s x r)[0]! ∧ vals[4]! = (valsT b s x r)[4]! ∧ (0 ≤ vals[0]! → 0 ≤ vals[4]! →
      vals = valsT b s x r ∧ (∀ m < 9, |vals[m]!| < 2 ^ 62) ∧ n = n1T b s x ∧ Glaze.sq x.a ≤ 4101 ^ 2))
    (k : Wrote5 L s.row.N1 s.row.slack vals (before L s x g pad (r % 2 ^ 15) (fT s x)[256]! n) 9 w)
    (k6 : off = 0 ↔ off2 = 0 ∧ ∀ m < 9, m ≠ 1 → (split (reachOf s.row.N1 s.row.slack m) (sizeOf m) vals[m]!).2 = 0) :
    (off = 0 ↔ Fits b s x r) ∧ (off = 0 → Agrees L w (valuesT L b s x r) ∧ Glaze.sq x.a ≤ 4101 ^ 2) := by
  obtain ⟨gf, k3, k4, k5⟩ := k
  have pos (v : ℕ → ℤ) (h : ∀ m < 9, m ≠ 1 → (split (reachOf s.row.N1 s.row.slack m) (sizeOf m) (v m)).2 = 0) : 0 ≤ v 0 ∧ 0 ≤ v 4 :=
    ⟨(split_length ..).2.1 (h 0 (by omega) (by omega)), (split_length ..).2.1 (h 4 (by omega) (by omega))⟩
  have part (m : ℕ) (h : m ≠ 1) : partT b s x r m = split (reachOf s.row.N1 s.row.slack m) (sizeOf m) (valsT b s x r)[m]! := by
    unfold partT; exact if_neg h
  refine ⟨?_, fun h0 => ?_⟩
  · rw [k6, o2, Fits]
    refine ⟨fun ⟨⟨p, q⟩, z⟩ => ⟨p, fun m hm m1 => ?_, q⟩, fun ⟨p, z, q⟩ => ⟨⟨p, q⟩, fun m hm m1 => ?_⟩⟩
    · have := pos (vals[·]!) z
      rw [part m m1, ← ((agree p).2.2.2 this.1 this.2).1]; exact z m hm m1
    · have := pos ((valsT b s x r)[·]!) fun m hm m1 => part m m1 ▸ z m hm m1
      rw [((agree p).2.2.2 ((agree p).2.1 ▸ this.1) ((agree p).2.2.1 ▸ this.2)).1, ← part m m1]; exact z m hm m1
  obtain ⟨⟨base, -⟩, z⟩ := (k6.1 h0).imp o2.1 id
  have := pos (vals[·]!) z
  obtain ⟨a1, a2, a3, a4⟩ := (agree base).2.2.2 this.1 this.2
  have rr : r % 2 ^ 15 = r := Int.emod_eq_of_lt base.2.2.1 base.2.2.2.1
  refine ⟨⟨gf, k3, fun p hp => ?_, fun p hp => ?_, fun i hi => ?_⟩, a4⟩
  · have := (leaf_mem p).1 hp
    rw [values_leaf hL _ _ _ _ p hp, k4 p (by omega), before_leaf hL p hp]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [← getElem!_pos, g1 i (by rwa [leaf_len] at hi), placed, fold_zip _ _ _ leaf_nodup le i hi]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have := (later_mem _).1 hp
    rw [← getElem!_pos] at this ⊢
    rw [later_len] at hi
    rw [values_later hL _ _ _ _ i hi, k4 _ (by omega), laterT, before]
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := later_get
    by_cases c : i < 128
    · rw [g0 i c, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), if_pos (by omega), List.getD_append _ _ _ _ (by simpa using c),
        List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_range, Nat.add_sub_cancel_left]
    · rw [List.getD_append_right _ _ _ _ (by simpa using c), List.length_map, List.length_range]
      obtain rfl | rfl | rfl | rfl | rfl : i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 := by omega
      · rw [g1]; simp [residues, (agree base).1]
      · rw [g2, rr]; simp [residues]
      · rw [g3]; simp [residues]
      · rw [g4]; simp [residues, a3]
      · rw [g5]; simp [residues]
  · obtain ⟨m, hm, m1, m2⟩ := group_of i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m1
    rw [← add_assoc, values_bit _ _ _ _ m hm j (by omega)]
    by_cases c : m = 1
    · subst c
      have f : firstOf 1 = 17 ∧ sizeOf 1 = 63 := by decide
      rw [k4 _ (by omega), before, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), if_neg (by omega), Function.update_of_ne (by omega), if_pos (by omega), f.1, Nat.add_sub_cancel_left]
      unfold partT
      rw [if_pos rfl, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      split <;> simp
    · rw [k5 m hm c (a2 m hm) j (by omega), a1, part m c]

/-- What the product of kappa and c and the rotated direction give. -/
theorem product_facts {s : relation.Statement} (hf : (input s).Formed) (b : relation.Block) (x : relation.Pre) (r : ℤ) (kc : Glaze.Ints)
    (ek : ints kc.val = kcT (blockOf b) (input s)) (base : Base (blockOf b) (leafOf x) r) (z : Glaze.Ints) (ez : ip z = adjoined (ints b.kappa.val)) :
    (∀ t : ℕ, |(ints kc.val)[t]!| ≤ 2 ^ 25) ∧ Glaze.sq (kcT (blockOf b) (input s)) ≤ 2 ^ 58 := by
  have c1 : Glaze.Small 1 (ip s.c) := fun v m => by have := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v m; omega
  obtain ⟨y, -, p, q⟩ := spec_imp_exists (Glaze.mul_sparse_small s.c z 16 (by omega) c1 (ez ▸ adjoined_small fun v m => by
    have := base.2.2.2.2.2 v m; rw [abs_lt]; omega))
  have e : kcT (blockOf b) (input s) = (ip y).toList := by rw [p, ez]; unfold kcT; rfl
  have k (v : ℤ) (m : v ∈ kcT (blockOf b) (input s)) : |v| ≤ 2 ^ 25 := (q v (Vector.mem_toList_iff.1 (e ▸ m))).le
  refine ⟨fun t => ?_, (sq_le _ _ k).2.trans (by rw [e, Vector.length_toList]; norm_num)⟩
  rw [ek]
  by_cases c : t < (kcT (blockOf b) (input s)).length
  · rw [getElem!_pos _ t c]; exact k _ (List.getElem_mem c)
  · rw [getElem!_neg _ t c]; simp
theorem rot_le (s : relation.Statement) (t : ℕ) : |(input s).rotation[t]!| ≤ 2 ^ 15 := by
  by_cases c : t < s.rotation.val.length
  · have := bnd16 s.rotation.val[t]; simp only [input]; rw [ints_get _ _ c, abs_le]; omega
  · simp only [input]; rw [getElem!_neg _ t (by simpa using c)]; simp
theorem f_any (s : relation.Statement) (x : relation.Pre) (t : ℕ) : |(fT (input s) (leafOf x))[t]!| < 2 ^ 62 := (fT_le _ _ (2 ^ 31) (rot_le s) (fun t => by
  by_cases c : t < x.a.val.length
  · have := bnd32 x.a.val[t]; simp only [leafOf]; rw [ints_get _ _ c, abs_le]; omega
  · simp only [leafOf]; rw [getElem!_neg _ t (by simpa using c)]; simp) t).trans_lt (by norm_num)

end Refine.GlazeJoined.Prover
