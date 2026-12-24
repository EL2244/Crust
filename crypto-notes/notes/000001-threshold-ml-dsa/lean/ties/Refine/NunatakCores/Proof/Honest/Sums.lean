import Refine.NunatakCores.Proof.Honest.Base
import Fips204.Proof.Ntt
/-! # Blocks, the nonce and the release -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)

theorem shifted_length (ξ c s a w) : (shifted ξ c s a w).length = ξ.length := List.length_mapIdx
theorem shifted_get {ξ c s a w} {m : ℕ} (h : m < ξ.length) :
    (shifted ξ c s a w)[m]! = w * (res ξ[m]! + a * (intt (multiplyNTT (ntt c) (rq s[m / 256]!)))[m % 256]!) := by simp [shifted, h]
theorem residues_length {P : Pads} {s i x b} (e : P.residues s i x = some b) : b.length = (x.length * 23 + 7) / 8 := by
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [pack, le_length, List.length_map, (fold_residues rfl ey).1]
theorem get_at (a : Rq) {k : ℕ} (hk : k < 256) : a[k]! = a.get ⟨k, hk⟩ := by simp [hk, Vector.get]

theorem intt_sum (c : Rq) (S : ℕ) (s : ℕ → List Mldsa.Poly) (i : ℕ) {k : ℕ} (hk : k < 256) :
    (intt (multiplyNTT c (sharedPoly S s i)))[k]! = atQ S fun j => (intt (multiplyNTT c (rq (s j)[i]!)))[k]! := by
  have e : Fips204.Ntt.intt (c.get * (sharedPoly S s i).get) =
      fun k => ∑ j ∈ members S, weight pointQ 0 S j * Fips204.Ntt.intt (c.get * (rq (s j)[i]!).get) k := by
    refine Fips204.Ntt.intt_eq (funext fun r => ?_)
    have : ∀ w : ℕ → Fin 256 → Fq, Fips204.Ntt.ntt (fun k => ∑ j ∈ members S, weight pointQ 0 S j * w j k) r =
        ∑ j ∈ members S, weight pointQ 0 S j * Fips204.Ntt.ntt (w j) r := fun w => by
      simp only [Fips204.Ntt.ntt, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [this]
    simp only [Fips204.Ntt.ntt_intt, Pi.mul_apply]
    have g : (sharedPoly S s i).get r = atQ S fun j => (rq (s j)[i]!).get r := Vector.getElem_ofFn ..
    rw [g, atQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [get_at _ hk, Fips204.intt_get, Fips204.multiplyNTT_get, e, atQ]
  exact Finset.sum_congr rfl fun j _ => by rw [get_at _ hk, Fips204.intt_get, Fips204.multiplyNTT_get]

/-- The sum of messages L (ξ + a c s). -/
theorem sum_shifted {g S sh layer} (h : Team g S sh layer) (d : Bytes) {label i n o} (x : ℕ → items.Item) (c : Rq) (s : ℕ → List Mldsa.Poly)
    (a : Fq) {b : ℕ → Bytes} (hx : ∀ j ∈ members S, (x j).points.val.length = n)
    (e : ∀ j ∈ members S, (padsOf (sh j) (layer j) S d).residues label i
      (shifted (x j).points.val c ((s j).drop o) a (weight pointQ 0 S j)) = some (b j)) :
    (sumQ n ((listed S).map b)).map (pack 23) = some (shiftedSum n (sharedAt S x) c (fun r => sharedPoly S s (o + r)) a) := by
  rw [sum_residues (h.paired d) (fun j hj => by rw [shifted_length, hx j hj]) e, Option.map_some, shiftedSum]
  refine congrArg (some ∘ pack 23) (List.map_congr_left fun k hk => congrArg ZMod.val ?_)
  have hk := List.mem_range.1 hk
  rw [intt_sum _ _ _ _ (Nat.mod_lt _ (by norm_num)), sharedAt, atQ, atQ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : ((s j).drop o)[k / 256]! = (s j)[o + k / 256]! := by simp [List.getElem!_eq_getElem?_getD]
  rw [shifted_get (by rw [hx j hj]; exact hk), this]
  ring

theorem fold_values {P : Pads} {label i w n} : ∀ (L : List ℕ) (x : List ℤ), x.length = n →
    let y := L.foldl (fun x l => List.zipWith (fun (v : ℤ) (p : ℕ) => v + P.sign l * p) x
      (split w x.length (number (read (P.tape label i l) 0 (x.length * w / 8))))) x
    y.length = n ∧ ∀ k < n, y[k]! = x[k]! +
      (L.map fun l => ((P.sign l : ℤ) : ℤ) * ((split w n (number (read (P.tape label i l) 0 (n * w / 8))))[k]! : ℕ)).sum
  | [], _, hx => by simp [hx]
  | l :: L, x, hx => by
    obtain ⟨h1, h2⟩ := fold_values (P := P) (label := label) (i := i) (w := w) (n := n) L (List.zipWith (fun (v : ℤ) (p : ℕ) => v + P.sign l * p) x
      (split w x.length (number (read (P.tape label i l) 0 (x.length * w / 8))))) (by simp [hx])
    refine ⟨h1, fun k hk => ?_⟩
    rw [List.foldl_cons, h2 k hk, List.map_cons, List.sum_cons, ← add_assoc]
    simp [hx, hk]

/-- The sum of messages of values modulo 2^w. -/
theorem sum_values {S P} (h : Paired S P) (label : String) (i w n : ℕ) (x : ℕ → List ℤ) (hx : ∀ j ∈ members S, (x j).length = n) :
    (((listed S).map fun j => (P j).values label i w (x j)).mapM (unpack w n)).map (added (2 ^ w) n) =
      some ((List.range n).map fun k => ((∑ j ∈ members S, (x j)[k]!) % 2 ^ w).toNat) := by
  let y (j : ℕ) := (P j).others.foldl (fun x l => List.zipWith (fun (v : ℤ) (p : ℕ) => v + (P j).sign l * p) x
    (split w x.length (number (read ((P j).tape label i l) 0 (x.length * w / 8))))) (x j)
  have pos : (0 : ℤ) < 2 ^ w := by positivity
  have un : ∀ j ∈ listed S, (unpack w n ∘ fun j => (P j).values label i w (x j)) j = some ((y j).map fun v => (v % 2 ^ w).toNat) := fun j hj => by
    have := Batch.Proof.Codes.unpack_pack (w := w) (l := (y j).map fun v => (v % 2 ^ w).toNat) fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
      have := Int.emod_lt_of_pos u pos
      zify; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]; exact this
    rwa [List.length_map, (fold_values _ _ (hx j (mem_listed.1 hj))).1] at this
  rw [List.mapM_map, mapM_map _ _ un, Option.map_some, added]
  refine congrArg some (List.map_congr_left fun k hk => ?_)
  have hk := List.mem_range.1 hk
  have c := cancel h (fun j l => (((split w n (number (read ((P j).tape label i l) 0 (n * w / 8))))[k]! : ℕ) : ℤ))
    fun j hj l hl => by rw [h.tape j hj l hl]
  have tot : ∑ j ∈ members S, (x j)[k]! = ∑ j ∈ members S, (y j)[k]! := by
    rw [← add_zero (∑ j ∈ members S, (x j)[k]!), ← c, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => ((fold_values (P := P j) (label := label) (i := i) (w := w) (P j).others _ (hx j hj)).2 k hk).symm
  rw [tot, List.map_map, sum_listed]
  zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Finset.sum_int_mod (members S) _ fun j => (y j)[k]!]
  refine congrArg (· % _) (Finset.sum_congr rfl fun j hj => ?_)
  have := (fold_values (P := P j) (label := label) (i := i) (w := w) (P j).others _ (hx j hj)).1
  simp only [Function.comp]
  rw [getElem!_pos _ k (by simpa [y, this] using hk), getElem!_pos (y j) k (this ▸ hk), List.getElem_map,
    Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]

theorem release_sum {g S sh layer} (h : Team g S sh layer) (d : Bytes) (a : ℕ → items.Attempt) (u : ℕ → Bytes) (answers : List Bytes)
    (ha : ∀ j ∈ members S, FitAttempt g.profile (a j) ∧ (u j).length = 1280)
    (e : (listed S).mapM (fun j => releaseMessage (sh j) (layer j) S d (a j) (u j)) = some answers) :
    releases g.profile answers = some ((List.range 1280).map fun l => let y := ∑ j ∈ members S, (released (a j) (u j))[l]!
      match releaseBits g.profile with
      | some w => (y % 2 ^ w).toNat
      | none => ((y : Fq) + 8 * atQ S fun j => res (a j).joint.val[l]!).val) := by
  obtain ⟨e1, e2⟩ := of_mapM e
  subst e2
  have lr : ∀ j ∈ members S, (released (a j) (u j)).length = 1280 := fun j hj => by simp [released, (ha j hj).1.mask, (ha j hj).2]
  unfold releases
  rcases c : releaseBits g.profile with _ | w
  · have msg : ∀ j ∈ members S, releaseMessage (sh j) (layer j) S d (a j) (u j) = (padsOf (sh j) (layer j) S d).residues "nunatak-cores/release"
        (g.profile.stages.val + 2) (List.zipWith (fun (x : ℤ) (y : U32) => (x : Fq) + 8 * weight pointQ 0 S j * res y) (released (a j) (u j))
          (a j).joint.val) := fun j hj => by simp only [releaseMessage, (h.own j hj).1, (h.own j hj).2, c]
    have len : ∀ j ∈ members S, (List.zipWith (fun (x : ℤ) (y : U32) => (x : Fq) + 8 * weight pointQ 0 S j * res y) (released (a j) (u j))
        (a j).joint.val).length = 1280 := fun j hj => by rw [List.length_zipWith, lr j hj, ((ha j hj).1.joint c).2.1]; rfl
    have e' := fun j hj => (msg j hj).symm.trans (e1 j (mem_listed.2 hj))
    have whole : cut ((listed S).map fun j => (releaseMessage (sh j) (layer j) S d (a j) (u j)).getD default) 0 3680 =
        (listed S).map fun j => (releaseMessage (sh j) (layer j) S d (a j) (u j)).getD default := by
      rw [cut, List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj := mem_listed.1 hj
      exact List.take_of_length_le (by rw [List.drop_zero, residues_length (e' j hj), len j hj])
    dsimp only
    rw [whole, sum_residues (h.paired d) len e']
    refine congrArg some (List.map_congr_left fun k hk => congrArg ZMod.val ?_)
    have hk := List.mem_range.1 hk
    rw [atQ, Finset.mul_sum, Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have l1 := lr j hj
    have l2 := ((ha j hj).1.joint c).2.1
    rw [getElem!_pos _ k (by rw [len j hj]; exact hk), List.getElem_zipWith, getElem!_pos _ k (by omega), getElem!_pos _ k (by omega), mul_assoc]
  · dsimp only
    rw [← sum_values (h.paired d) "nunatak-cores/release" (g.profile.stages.val + 2) w 1280 _ lr]
    congr 2
    exact List.map_congr_left fun j hj => by
      have hj := mem_listed.1 hj
      simp only [releaseMessage, (h.own j hj).1, c, Option.getD_some]

end Refine.NunatakCores.Proof.Honest
