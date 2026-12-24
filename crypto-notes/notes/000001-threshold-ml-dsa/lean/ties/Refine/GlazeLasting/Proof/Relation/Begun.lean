import Refine.GlazeLasting.Proof.Relation.Met
import Refine.GlazeLasting.Proof.Relation.Write
import Refine.GlazeJoined.Proof.Whole.Key
/-! # What both provers have when the laws are combined -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange many sample)
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover GlazeJoined.Whole Argue Merged GlazeLasting.Relation

variable {W L : ℕ} {S : Sizes W L}
theorem masks_facts {H b v i} (k : Rel.Known W S.rows) (h : masks H S b = some (v, i)) : v.length = W * S.rows ∧ (∀ j < 128, v.getD j 0 = (hat b.kappa).getD j 0) ∧
    (∀ j < 215, v.getD (595 + j) 0 = 0 ∨ v.getD (595 + j) 0 = 1) ∧ ∀ j < 1286, v.getD (810 + j) 0 = (held b.kappa 128).getD j 0 := by
  have sz := k.size
  simp only [masks, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨x, j⟩, hx, ⟨y, j'⟩, hy, rfl, -⟩ := h
  have lx : x.length = 467 := many_length hx
  have ly : y.length = W * S.rows - 2096 := many_length hy
  have lh : (held b.kappa 128).length = 1286 := by have := held_len b.kappa 128 le_rfl; rw [show (reach 128).1 = 1290 from rfl] at this; omega
  have l0 := hat_len b.kappa
  rw [← held_all]
  generalize hB : (List.range 215).map _ = B
  have lB : B.length = 215 := by rw [← hB, List.length_map, List.length_range]
  refine ⟨by simp only [List.length_append]; omega, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> simp only [getD_app, List.length_append, l0, lx, lB, lh]
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos hj]
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), show 595 + j - (128 + 467) = j by omega, ← hB, getD_rng _ _ hj]
    cases Nat.testBit _ _ <;> simp
  · rw [if_pos (by omega), if_neg (by omega), show 810 + j - (128 + 467 + 215) = j by omega]
theorem held_get (κ : List ℤ) (t : ℕ) (ht : t < 128) (i : ℕ) (hi : i < (reach t).2.1) : (held κ 128).getD ((reach t).1 - 4 + i) 0 =
    ((split (2 * (reach t).2.2) (reach t).2.1 (κ[t]! + (reach t).2.2)).1[i]! : ℕ) := by
  have sl := (split_length (2 * (reach t).2.2) (reach t).2.1 (κ[t]! + (reach t).2.2)).1
  have kf := held_len κ t ht.le
  have cutAt : keyBits κ = (keyBits κ).take t ++ split (2 * (reach t).2.2) (reach t).2.1 (κ[t]! + (reach t).2.2) :: (keyBits κ).drop (t + 1) := by
    rw [← List.singleton_append, ← List.append_assoc, ← keyBits_get _ t ht, List.take_append_drop]
  rw [held_all, cutAt, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, show List.map _ (List.flatMap _ (List.take t _)) = held κ t from rfl,
    List.getD_append_right _ _ _ _ (by omega), show (reach t).1 - 4 + i - (held κ t).length = i by omega,
    List.getD_append _ _ _ _ (by rw [List.length_map, sl]; exact hi), List.getD_eq_getElem _ _ (by rw [List.length_map, sl]; exact hi), List.getElem_map,
    getElem!_pos _ i (by omega)]
theorem held_bit (κ : List ℤ) (j : ℕ) : (held κ 128).getD j 0 = 0 ∨ (held κ 128).getD j 0 = 1 := by
  rw [held_all, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : ((keyBits κ).flatMap (·.1))[j]? with
  | none => exact .inl rfl
  | some v =>
    obtain ⟨y, m, e⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 m
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 ((split_length ..).2.2 _ e) <;> rw [h] <;> simp
theorem trials_facts {H T mask a f n i G masked z} (h : trials H T mask a f n i = some (some (G, masked, z))) :
    testMatrix H (withMask T masked) = some G ∧ Glaze.sq z ≤ narrow.bound ∧ (∀ x ∈ z, |x| ≤ 4 * sigma) ∧ ∃ y : List ℤ,
      masked = (List.range 70).map (fun j => ((y[j]! : ℤ) : F) - mask.getD (268 + j) 0) ∧
      z = (List.range 70).map fun j => y[j]! + ∑ t ∈ range 257, G[257 * j + t]! * a[t]! := by
  induction n generalizing i with
  | zero => cases h
  | succ n ih =>
    rw [trials] at h
    obtain ⟨⟨y, j⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨G', e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at e h
    split_ifs at h with k
    · cases h; exact ⟨e, k.2.2.1, k.2.2.2, y, rfl, rfl⟩
    · exact ih h
def byEntry (m : Sent) : ℕ → F := placed (leafEntries.zip m.leaf ++ (List.range' 268 m.masked.length).zip m.masked ++ laterEntries.zip m.later)
theorem offsets_facts (m : Sent) (h1 : m.leaf.length = 264) (h2 : m.masked.length = 70) (h3 : m.later.length = 133) :
    (∀ i < 264, byEntry m leafEntries[i]! = m.leaf.getD i 0) ∧ (∀ j < m.masked.length, byEntry m (268 + j) = m.masked.getD j 0) ∧
    (∀ i < 133, byEntry m laterEntries[i]! = m.later.getD i 0) ∧ ∀ p, p < 128 ∨ 595 ≤ p → byEntry m p = 0 := by
  have mid (p : ℕ) (h : p < 268 ∨ 268 + m.masked.length ≤ p) : p ∉ ((List.range' 268 m.masked.length).zip m.masked).map (·.1) := fun q => by
    have := List.mem_range'_1.1 (zip_fst _ _ _ q); omega
  unfold byEntry
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · have := (leaf_mem _).1 (List.getElem_mem (show i < leafEntries.length by rwa [leaf_len]))
    rw [← getElem!_pos] at this
    rw [placed_append, fold_other _ _ _ fun q => by have := (later_mem _).1 (zip_fst _ _ _ q); omega, placed_append, fold_other _ _ _ (mid _ (by omega))]
    exact fold_zip _ _ _ leaf_nodup (by rw [leaf_len, h1]) i (by rwa [leaf_len])
  · have := fold_zip (List.range' 268 m.masked.length) m.masked (placed (leafEntries.zip m.leaf)) List.nodup_range' (by simp) j (by simpa using hj)
    rw [getElem!_pos _ _ (by simpa using hj), List.getElem_range', one_mul] at this
    rw [placed_append, fold_other _ _ _ fun q => by have := (later_mem _).1 (zip_fst _ _ _ q); omega, placed_append, this]
  · rw [placed_append]; exact fold_zip _ _ _ later_nodup (by rw [later_len, h3]) i (by rwa [later_len])
  · rw [placed_append, fold_other _ _ _ fun q => by have := (later_mem _).1 (zip_fst _ _ _ q); omega, placed_append, fold_other _ _ _ (mid _ (by omega))]
    exact fold_other _ _ _ fun q => by have := (leaf_mem _).1 (zip_fst _ _ _ q); omega
/-- The sent entries have their lengths and ranges. -/
def Long (m : Sent) : Prop := m.leaf.length = 264 ∧ m.salt.length = 32 ∧ m.masked.length = 70 ∧ (m.z.length = 70 ∧ ∀ x ∈ m.z, |x| < 2 ^ 25) ∧
  m.later.length = 133 ∧ m.flips.length = 215 ∧ ∀ x ∈ m.flips, x < 2
theorem read_entries {B a} (m : Sent) (hs : Says B a (entryBits m)) (h : Long m) :
    readEntries B m.root m.test (some a) = (m, some (a + (entryBits m).length)) := by
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h
  have fl : m.flips.map (decide <| · = 1) = m.flips.flatMap (integerToBits · 1) := by
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun x q => ?_
    have := h8.2 x q
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    all_goals decide +kernel
  rw [entryBits, fl] at hs ⊢
  obtain ⟨hs, s8⟩ := hs.split; obtain ⟨hs, s7⟩ := hs.split; obtain ⟨hs, s6⟩ := hs.split; obtain ⟨hs, s5⟩ := hs.split
  obtain ⟨s3, s4⟩ := hs.split
  have r3 := s3.readF h3.symm; have r4 := s4.readB h4.symm
  have r5 := s5.readF h5.symm; have r7 := s7.readF h7.symm
  have r6 := s6.softs ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26) _ _ (fun x q a h => by
    have := abs_lt.1 (h6.2 x q)
    show (fun p : ℕ × Option ℕ => ((p.1 : ℤ) - 2 ^ 25, p.2)) (readN B 26 (some a)) = _
    rw [h.readN (by omega), Whole.bits_len]
    exact Prod.ext (by simp only; omega) rfl) h6.1.symm
  have r8 := s8.softs (readN B 1) _ _ (fun x q a h => by rw [h.readN (h8.2 x q), Whole.bits_len]) h8.1.symm
  simp only [List.length_append, ← add_assoc] at r3 r4 r5 r6 r7 r8 ⊢
  simp only [readEntries, bind, StateT.bind, pure, StateT.pure, r3, r4, r5, r6, r7, r8]
theorem Long.bits {m} (h : Long m) : (entryBits m).length = 22839 := by
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h
  simp only [entryBits, List.length_append, bitsF_length, bytes_bits, flat_length m.z _ 26 fun _ _ => Whole.bits_len .., List.length_map, h3, h4, h5, h6.1, h7, h8.1]
theorem less_get (w g : ℕ → F) (P : List ℕ) {i : ℕ} (h : i < P.length) : (less w g P).getD i 0 = w P[i]! - g P[i]! := by
  rw [less, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, getElem!_pos P i h]
theorem mixed_zero (φ : Law →ₗ[F] F) (l : List Law) (h : ∀ g ∈ l, φ g = 0) (γ : List F) : φ (mixed l γ) = 0 := by
  induction l generalizing γ with
  | nil => rw [GlazeJoined.Rel.mixed_nil, map_zero]
  | cons a l ih => rw [GlazeJoined.Rel.mixed_cons, map_add, map_smul, h a (by simp), ih fun g m => h g (by simp [m]), smul_zero, add_zero]

theorem opening_full (H s M V mask K) : withMask (opening H S s (fullOf M V mask K)) (fullOf M V mask K).masked = withMask (opening H S s M) K.2.1 := rfl
attribute [local irreducible] Merged.combined trials sealing masks opening laws testMatrix valuesT partT laterT less in
theorem begun_facts {H b hold s cap x r fresh c m g} (k : Rel.Known W S.rows) (ha : x.a.length = 257)
    (hp : begun H S b hold s cap x r fresh = some (.ok (c, m, g))) : s.Formed ∧ s.context = b.context ∧ ∃ mask i y G, masks H S b = some (mask, i) ∧
      sealing S (byPlace W mask) (coins H b.context b.seed) i = some y ∧ hold y.1 = some c ∧ (byPlace W mask).length = W * S.rows ∧
      (m.root = c.root ∧ m.test = c.test) ∧ testMatrix H (withMask (opening H S s m) m.masked) = some G ∧ Merged.combined H S s G m = some g ∧
      Glaze.sq m.z ≤ narrow.bound ∧ Long m ∧ m.salt = salt H b s.attempt ∧ m.leaf = less (placed (leafEntries.zip x.entries)) (mask.getD · 0) leafEntries ∧
      ∀ j, valueOn W S.rows (pairs S.rows) (fun p => (byPlace W mask).getD p 0 + offsets W m p) (g.getD j 0) = 0 := by
  rw [← bind_pure (begun ..), begun_bind] at hp
  split_ifs at hp with c0
  · cases hp
  obtain ⟨formed, ctx, -⟩ : s.Formed ∧ s.context = b.context ∧ _ := by simpa only [not_or, not_not] using c0
  rw [witness_eq] at hp
  by_cases fits : Fits b s x r
  swap
  · rw [if_neg fits] at hp; cases hp
  rw [if_pos fits] at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨⟨mask, i⟩, hm, c', ⟨y, sealed, hc⟩, t, ht, hp⟩ := hp
  rcases t with _ | ⟨G, masked, z⟩
  · cases hp
  obtain ⟨γ, hγ, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨rfl, hM, rfl⟩ : c' = c ∧ fullOf (headOf H b s (valuesT b s x r) mask c') (valuesT b s x r) mask (G, masked, z) = m ∧ γ = g := by
    simpa only [Option.pure_def, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] using hp
  obtain ⟨hG, bound, small, u, ym, yz⟩ := trials_facts ht
  obtain ⟨m1, m2, m4, m5⟩ := masks_facts k hm
  have op : withMask (opening H S s m) m.masked = withMask (opening H S s (headOf H b s (valuesT b s x r) mask c')) masked := by rw [← hM, opening_full]
  rw [hM] at hγ
  generalize hw : valuesT b s x r = w at *
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ : m.root = c'.root ∧ m.test = c'.test ∧ m.leaf = less w (mask.getD · 0) leafEntries ∧ m.salt = salt H b s.attempt ∧
    m.masked = masked ∧ m.z = z ∧ m.later = less w (mask.getD · 0) laterEntries ∧
    m.flips = (List.range' 595 215).map fun p => ((w p).val + (mask.getD p 0).val) % 2 := by rw [← hM]; simp only [fullOf, headOf, and_self]
  have l3 : m.leaf.length = 264 := by rw [e3, less, List.length_map, leaf_len]
  have l5 : m.masked.length = 70 := by rw [e5, ym]; simp
  have l7 : m.later.length = 133 := by rw [e7, less, List.length_map, later_len]
  obtain ⟨o1, o2, o3, o4⟩ := offsets_facts m l3 l5 l7
  have el : leafEntries.length = x.entries.length := by simp [leaf_len, Merged.Leaf.entries, residues, ha]
  have wl (i : ℕ) (hi : i < 264) : w leafEntries[i]! = x.entries.getD i 0 := by
    rw [← hw, values_leaf _ _ _ _ _ (by rw [getElem!_pos _ _ (by rwa [leaf_len])]; exact List.getElem_mem _)]
    exact fold_zip _ _ _ leaf_nodup el i (by rwa [leaf_len])
  have met := laws_met (G := G) (m := m) (reads k fun p => mask.getD p 0 + byEntry m p) formed ha fits
    ⟨fun j hj => by rw [o4 j (by omega), add_zero, m2 j hj],
     fun i hi => by rw [o1 i hi, e3, less_get _ _ _ (by rwa [leaf_len]), add_sub_cancel, wl i hi],
     fun i hi => by rw [o3 i hi, e7, less_get _ _ _ (by rwa [later_len]), add_sub_cancel, ← hw, values_later _ _ _ _ i hi],
     fun j hj => by
      rw [o2 j (by omega), e5, e6, ym, yz, getD_rng _ _ hj, add_sub_cancel, getElem!_pos ((List.range 70).map _) j (by simpa using hj), List.getElem_map, List.getElem_range]
      push_cast; rfl,
     fun i hi => by rw [o4 _ (by omega), add_zero]; exact m4 _ hi,
     fun n hn i hi => by
      have := first_succ n hn
      have one : (partT b s x r n).1[i]! ≤ 1 := by
        rw [getElem!_pos _ _ (by rwa [part_length])]
        have mem := List.getElem_mem (show i < (partT b s x r n).1.length by rwa [part_length])
        revert mem; generalize (partT b s x r n).1[i]'_ = v; intro mem
        unfold partT at mem
        split at mem
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem; split <;> omega
        · exact (split_length ..).2.2 _ mem
      have v1 : (1 : F).val = 1 := by decide +kernel
      simp only
      rw [o4 _ (by omega), add_zero, e8, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range', one_mul, ← hw, ← add_assoc,
        values_bit b s _ r n hn i hi, add_assoc]
      have two : (partT b s x r n).1[i]! = 0 ∨ (partT b s x r n).1[i]! = 1 := by omega
      rcases m4 (firstOf n + i) (by omega) with q | q <;> rw [q] <;> rcases two with q | q <;> rw [q] <;> norm_num [v1],
     fun t ht i hi => by
      have : 4 ≤ (reach t).1 ∧ (reach t).1 + (reach t).2.1 ≤ 1290 := by unfold reach; split <;> dsimp only <;> omega
      rw [o4 _ (by omega), add_zero, show (reach t).1 + 806 + i = 810 + ((reach t).1 - 4 + i) by omega, m5 _ (by omega), held_get _ t ht i hi],
     fun i hi => by rw [o4 _ (by omega), add_zero, m5 i hi]; exact held_bit ..⟩
  refine ⟨formed, ctx, mask, i, y, G, hm, sealed, hc, by simp [byPlace, m1], ⟨e1, e2⟩, op ▸ hG, hγ, e6 ▸ bound,
    ⟨l3, by rw [e4]; exact Glaze.Argument.read_length .., l5, ⟨by rw [e6, yz]; simp, fun v q => (small v (e6 ▸ q)).trans_lt (by decide)⟩, l7,
      by rw [e8]; simp, fun v q => by rw [e8] at q; obtain ⟨_, -, rfl⟩ := List.mem_map.1 q; omega⟩, e4, ?_, fun j => ?_⟩
  · rw [e3]; exact less_congr fun p q => by rw [← hw, values_leaf _ _ _ _ p q]
  have same : (fun p => (byPlace W mask).getD p 0 + offsets W m p) = (fun p => mask.getD p 0 + byEntry m p) ∘ entryAt W := funext fun p => by
    refine congrArg₂ (· + ·) ?_ rfl
    by_cases q : p < mask.length
    · rw [byPlace, getD_rng _ _ q]
    · have sz := k.size
      rw [List.getD_eq_default _ _ (by simpa [byPlace] using q), entryAt, if_neg (by omega), if_neg (by omega), List.getD_eq_default _ _ (by omega)]
  unfold Merged.combined combinations at hγ
  obtain ⟨M, -, rfl⟩ := Option.map_eq_some_iff.1 hγ
  rw [same, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases M[j]? with
  | none => exact map_zero _
  | some c => rw [Option.map_some, Option.getD_some, Rel.moved_mixed]; exact mixed_zero _ _ met c
theorem leaf_at {H b first x l mask i} (hl : leaves H S b first x = some l) (hm : masks H S b = some (mask, i)) {k : ℕ} (hk : k < x.length) :
    l[k]! = leafDigest H b.context (first + k) (salt H b (first + k)) (less (placed (leafEntries.zip x[k].entries)) (mask.getD · 0) leafEntries) := by
  rw [leaves, hm] at hl; cases hl
  rw [getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_zipIdx, zero_add]

end Refine.GlazeLasting.Prover
