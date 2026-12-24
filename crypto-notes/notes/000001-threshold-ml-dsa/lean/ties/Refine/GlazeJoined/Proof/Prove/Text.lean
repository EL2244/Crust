import Refine.GlazeJoined.Proof.Prove.Bits
/-! # The parts of the text of the witness -/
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

section
variable (L : Layout) (b : Block) (s : Input) (x : Leaf) (r : ℤ)
def firstT : ℕ := (x.j.1 + s.shifts.1) % 32
def shellT : ℕ := if firstT s x = 31 then 31 + (x.j.2 + s.shifts.2) % 32 else firstT s x
def kcT : List ℤ := (Mldsa.intProduct (adjoined b.kappa) s.c).toList
def roomT : ℤ := s.row.b ^ 2 - Glaze.sq (kcT b s)
def fT : List ℤ := (List.range 257).map fun t => ∑ i ∈ range 257, s.rotation[257 * t + i]! * x.a[i]!
def innerT : ℤ := ∑ t ∈ range 256, (kcT b s)[t]! * (fT s x)[t]! + (roomT b s).sqrt * (fT s x)[256]!
def n1T : ℤ := roundedUp (innerT b s x) 20
def slackT : ℤ := (s.score - x.e (Fin.ofNat 4 s.attempt) - (s.row.C - r * (s.row.m0 * n1T b s x + s.row.m1 * r) : ℤ)).valMinAbs
def valsT : List ℤ := [4101 ^ 2 - Glaze.sq x.a, 0, r - low[shellT s x]!, high[shellT s x]! - r, roomT b s - (roomT b s).sqrt ^ 2,
  2 * (roomT b s).sqrt - (roomT b s - (roomT b s).sqrt ^ 2), n1T b s x + s.row.N1, innerT b s x - 2 ^ 20 * n1T b s x + 2 ^ 19, slackT b s x r + s.row.slack]
def partT (m : ℕ) : List ℕ × ℤ := if m = 1 then ((List.range 63).map fun i => if i = shellT s x then 1 else 0, 0)
  else split (reachOf s.row.N1 s.row.slack m) (sizeOf m) (valsT b s x r)[m]!
def phiT (j : ℕ) : F := (eval (residues s.c.toList) (zeta j) * eval (residues ((fT s x).take 256)) (zeta j)⁻¹ +
  eval (residues s.c.toList) (zeta j)⁻¹ * eval (residues ((fT s x).take 256)) (zeta j)) / 256
def laterT : List F := (List.range 128).map (phiT s x) ++ residues [(roomT b s).sqrt, r, (fT s x)[256]!, n1T b s x, if firstT s x = 31 then 1 else 0]
def Base : Prop := x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧ ∀ v ∈ b.kappa, -2 ^ 15 ≤ v ∧ v < 2 ^ 15
def Links : Prop := ∀ j : Fin 4, x.mu j + ∑ p : Fin 4, s.lambda[p.val]! j * x.e p = s.link j ∧
  b.nu j + ∑ i ∈ range 128, (s.upsilon[j.val]!).getD i 0 * (hat b.kappa).getD i 0 = s.tie j
def Fits : Prop := Base b x r ∧ (∀ m < 9, m ≠ 1 → (partT b s x r m).2 = 0) ∧ Links b s x
def valuesT : ℕ → F := placed <| leafPlaces.zip x.entries ++ laterPlaces.zip (laterT b s x r) ++
  (List.range' L.bits 215).zip ((((List.range 9).map (partT b s x r)).flatMap (·.1)).map Nat.cast)
theorem witness_eq : witness L b s x r = if Fits b s x r then some (valuesT L b s x r) else none := by
  unfold witness
  refine if_congr (Iff.trans (b := x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧
    (∀ v ∈ b.kappa, -2 ^ 15 ≤ v ∧ v < 2 ^ 15) ∧ (∀ p ∈ (List.range 9).map (partT b s x r), p.2 = 0) ∧ Links b s x) Iff.rfl ?_) rfl rfl
  simp only [Fits, Base, and_assoc, List.forall_mem_map, List.mem_range]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' ?_))))))
  refine ⟨fun h m hm _ => h m hm, fun h m hm => ?_⟩
  by_cases c : m = 1
  · rw [c]; rfl
  · exact h m hm c
end

theorem split_length (R n : ℕ) (x : ℤ) : (split R n x).1.length = n ∧ ((split R n x).2 = 0 → 0 ≤ x) ∧ ∀ y ∈ (split R n x).1, y ≤ 1 := by
  have key : (split R n x).1.length = n ∧ (x < 0 → (split R n x).2 = x) ∧ ∀ y ∈ (split R n x).1, y ≤ 1 := by
    induction n with
    | zero => simp [split]
    | succ n ih =>
      unfold split at ih ⊢
      rw [List.range_succ, List.foldl_concat]
      generalize List.foldl _ _ _ = p at ih ⊢
      obtain ⟨u, v⟩ := p
      dsimp only at ih ⊢
      split
      · exact ⟨by simp [ih.1], fun c => by have := ih.2.1 c; omega, by simpa [or_imp, forall_and] using ih.2.2⟩
      · exact ⟨by simp [ih.1], ih.2.1, by simpa [or_imp, forall_and] using ih.2.2⟩
  exact ⟨key.1, fun h => by by_contra c; have := key.2.1 (by omega); omega, key.2.2⟩
theorem part_length (b s x r) {m : ℕ} : (partT b s x r m).1.length = sizeOf m := by
  unfold partT; split
  · subst_vars; simp [sizeOf]
  · exact (split_length ..).1
theorem flat_get (f : ℕ → List ℕ) (h : ∀ m, (f m).length = sizeOf m) : ∀ n ≤ 9, ((List.range n).flatMap f).length = firstOf n ∧
    ∀ m < n, ∀ i < sizeOf m, ((List.range n).flatMap f)[firstOf m + i]! = (f m)[i]! := by
  intro n hn
  induction n with
  | zero => exact ⟨rfl, nofun⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have s := first_succ n (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, a, h, s.1], fun m hm i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
    · have := first_mono m (by omega) n (by omega) c; have := first_succ m (by omega)
      rw [← b m c i hi, getElem!_pos _ _ (by rw [List.length_append]; omega), List.getElem_append_left (by omega), getElem!_pos]
    · rw [getElem!_pos _ _ (by rw [List.length_append, h]; omega), List.getElem_append_right (by omega), getElem!_pos _ _ (by rw [h]; omega)]
      simp [a]
theorem leaf_mem (p : ℕ) : p ∈ leafPlaces ↔ 272 ≤ p ∧ p < 533 ∨ p = 271 ∨ p = 134 ∨ 264 ≤ p ∧ p < 268 := by
  simp only [leafPlaces, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]; omega
theorem later_mem (p : ℕ) : p ∈ laterPlaces ↔ 136 ≤ p ∧ p < 264 ∨ p = 132 ∨ p = 133 ∨ p = 268 ∨ p = 269 ∨ p = 270 := by
  simp only [laterPlaces, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
theorem later_nodup : laterPlaces.Nodup := by decide +kernel
theorem later_get : (∀ i < 128, laterPlaces[i]! = 136 + i) ∧ laterPlaces[128]! = 132 ∧ laterPlaces[129]! = 133 ∧ laterPlaces[130]! = 268 ∧
    laterPlaces[131]! = 269 ∧ laterPlaces[132]! = 270 := by decide +kernel
theorem leaf_get : ∀ i < 4, leafPlaces[259 + i]! = 264 + i ∧ leafPlaces[263 + i]! = 529 + i := by decide +kernel
theorem zip_fst {α β : Type} (l : List α) (m : List β) (p : α) (h : p ∈ (l.zip m).map (·.1)) : p ∈ l := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact (List.of_mem_zip hy).1

section
variable {L : Layout} (hL : 533 ≤ L.bits) (b : Block) (s : Input) (x : Leaf) (r : ℤ)
include hL
theorem values_leaf (p : ℕ) (h : p ∈ leafPlaces) : valuesT L b s x r p = placed (leafPlaces.zip x.entries) p := by
  have := (leaf_mem p).1 h
  rw [valuesT, placed_append, fold_other _ _ _ fun m => by have := List.mem_range'_1.1 (zip_fst _ _ _ m); omega, placed_append,
    fold_other _ _ _ fun m => by have := (later_mem p).1 (zip_fst _ _ _ m); omega]
theorem values_later (i : ℕ) (h : i < 133) : valuesT L b s x r laterPlaces[i]! = (laterT b s x r).getD i 0 := by
  have := (later_mem _).1 (List.getElem_mem (show i < laterPlaces.length by rwa [later_len]))
  rw [← getElem!_pos] at this
  rw [valuesT, placed_append, fold_other _ _ _ fun m => by have := List.mem_range'_1.1 (zip_fst _ _ _ m); omega, placed_append,
    fold_zip _ _ _ later_nodup (by simp [later_len, laterT, residues]) _ (by rwa [later_len])]
omit hL in
theorem values_bit (m : ℕ) (hm : m < 9) (i : ℕ) (hi : i < sizeOf m) : valuesT L b s x r (L.bits + firstOf m + i) = (partT b s x r m).1[i]! := by
  have s1 := first_succ m hm
  obtain ⟨a, g⟩ := flat_get (fun m => (partT b s x r m).1) (fun _ => part_length ..) 9 le_rfl
  have a : ((List.range 9).flatMap fun m => (partT b s x r m).1).length = 215 := a
  have := fold_zip (List.range' L.bits 215) (((List.range 9).flatMap fun m => (partT b s x r m).1).map Nat.cast)
    (placed (leafPlaces.zip x.entries ++ laterPlaces.zip (laterT b s x r))) List.nodup_range' (by rw [List.length_map, a, List.length_range'])
    (firstOf m + i) (by rw [List.length_range']; omega)
  rw [getElem!_pos _ _ (by rw [List.length_range']; omega), List.getElem_range', one_mul, ← add_assoc,
    List.getD_eq_getElem _ _ (by rw [List.length_map, a]; omega), List.getElem_map, ← getElem!_pos, g m hm i hi] at this
  rw [valuesT, placed_append, List.flatMap_map]
  exact this
end
theorem group_of : ∀ i < 215, ∃ m < 9, firstOf m ≤ i ∧ i < firstOf m + sizeOf m := by decide +kernel

end Refine.GlazeJoined.Prover
