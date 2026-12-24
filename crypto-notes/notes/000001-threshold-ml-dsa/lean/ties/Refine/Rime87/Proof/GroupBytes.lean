import Refine.Rime87.Proof.DescribeBytes
/-! # Public values and recovery data as bytes -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Common Rust Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

theorem slices_flatten {M : ℕ} : ∀ (L : List Bytes), (∀ x ∈ L, x.length = M) → slices L.flatten M L.length = L := by
  intro L h
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    have hl : L.flatten.length = M * L.length := by
      rw [List.length_flatten, List.map_congr_left (g := fun _ => M) fun y hy => h y (by simp [hy])]; simp [mul_comm]
    have hx := h x (by simp)
    rw [List.length_append, List.length_singleton, slices_succ, List.flatten_append, List.drop_left' hl]
    congr 1
    · rw [← ih fun y hy => h y (by simp [hy])]
      simp only [slices, List.length_map, List.length_range]
      rw [show (List.map (fun j => List.take M (List.drop (M * j) L.flatten)) (List.range L.length)).flatten = L.flatten from
        congrArg List.flatten (ih fun y hy => h y (by simp [hy]))]
      refine List.map_congr_left fun j hj => ?_
      have : M * j + M ≤ M * L.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (List.mem_range.1 hj)
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · simp [← hx]
theorem slices_lengths {x : Bytes} {M n : ℕ} (h : M * n ≤ x.length) : ∀ y ∈ slices x M n, y.length = M := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  have : M * j + M ≤ M * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (List.mem_range.1 hj)
  simp; omega

/-! ## Public values -/
variable (φ κ)
def idsLens : List ℕ := (parties (G φ κ)).map idsLen
/-- The place of the first image, the number of images, and the length of all. -/
def imagesAt0 : ℕ := 96 + (idsLens φ κ).sum
abbrev count : ℕ := (pieceSets (G φ κ)).length
def publicLen : ℕ := imagesAt0 φ κ + 5888 * count φ κ
/-- The bytes have the length of public values, and each value of an image lies below q. -/
def Decodes (b : Bytes) : Prop := b.length = publicLen φ κ ∧
  ∀ m < count φ κ, ∀ i < 256 * 8, (streamOf (b.drop (imagesAt0 φ κ + 5888 * m))).field 0 23 i < q
variable {φ κ}
theorem idsLens_le (h : ρ ∈ served) : (idsLens φ κ).sum ≤ 4096 := by
  have := masked_bounds ρ h
  refine (List.sum_le_card_nsmul _ 512 fun x hx => ?_).trans (by simp [idsLens]; omega)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [idsLen, above_length]; show 64 * (ρ.n - 1 - j.val + 1) ≤ 512; omega
theorem publicLen_le (h : ρ ∈ served) : publicLen φ κ ≤ 420000 := by
  have := idsLens_le (φ := φ) (κ := κ) h
  have := pieceSets_le (G := G φ κ) (masked_bounds ρ h).2.2
  unfold publicLen imagesAt0 count; omega
/-- The identifiers of party j. -/
abbrev idsOf (P : Public (G φ κ)) (j : Party (G φ κ)) : Bytes := (P.ids j).1.bytes ++ digs (P.ids j).2.1
theorem public_eq {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) : publicBytes (wire φ κ) P =
    P.rho.bytes ++ (P.sid.bytes ++ (((parties _).map (idsOf P)).flatten ++ ((pieceSets _).map fun C => Wide.of (P.img C)).flatMap wide)) := by
  have (j : Party (G φ κ)) : idsBytes (wire φ κ) (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2 = idsOf P j := by
    rw [idsBytes, (listed_iff.1 (h j)).2]; simp
  rw [publicBytes, List.flatMap_map, ← List.flatMap_def, List.append_assoc, List.append_assoc, List.flatMap_congr fun j _ => this j]
theorem idsOf_lengths {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) :
    ((parties _).map (idsOf P)).map List.length = idsLens φ κ := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ => by simp [digs_length, (listed_iff.1 (h j)).1, idsLen]; omega
theorem cuts_append : ∀ (L : List Bytes) (y : Bytes), cuts (L.map List.length) (L.flatten ++ y) = L
  | [], _ => rfl
  | x :: L, y => by simp [cuts, cuts_append L y]
theorem public_parts {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) {b : Bytes} (e : b = publicBytes (wire φ κ) P) :
    b.length = publicLen φ κ ∧ b.take 32 = P.rho.bytes ∧ (b.drop 32).take 64 = P.sid.bytes ∧
    cuts (idsLens φ κ) (b.drop 96) = (parties _).map (idsOf P) ∧
    ∀ m (hm : m < count φ κ) (i : Fin (8 * 256)), (streamOf (b.drop (imagesAt0 φ κ + 5888 * m))).field 0 23 i = (P.img (pieceSets _)[m] i).val := by
  rw [public_eq h] at e
  have l : ((parties _).map (idsOf P)).flatten.length = (idsLens φ κ).sum := by rw [List.length_flatten, idsOf_lengths h]
  have d32 := (congrArg (List.drop 32) e).trans (List.drop_left' (length_B _))
  have d96 := (List.drop_drop (i := 64) (j := 32) (l := b)).symm.trans ((congrArg (List.drop 64) d32).trans (List.drop_left' (length_B _)))
  rw [show 32 + 64 = 96 from rfl] at d96
  refine ⟨?_, by rw [e, List.take_left' (length_B _)], by rw [d32, List.take_left' (length_B _)],
    by rw [d96, ← idsOf_lengths h, cuts_append], fun m hm i => ?_⟩
  · rw [e]; simp only [List.length_append, length_B, l, flatMap_wide_length, List.length_map, publicLen, imagesAt0, count]; omega
  · rw [imagesAt0, Nat.add_assoc, ← List.drop_drop, d96, ← List.drop_drop, List.drop_left' l, drop_flatMap_wide,
      List.drop_eq_getElem_cons (by simpa using hm), List.flatMap_cons, ← wide_val, wide_front, List.getElem_map]
    exact Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))
theorem public_decodes {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) : Decodes φ κ (publicBytes (wire φ κ) P) :=
  have ⟨h1, _, _, _, h2⟩ := public_parts h rfl
  ⟨h1, fun m hm i hi => (h2 m hm ⟨i, by omega⟩).trans_lt (ZMod.val_lt _)⟩
theorem Decodes.exists {b : Bytes} (h : Decodes φ κ b) :
    ∃ P : Public (G φ κ), (∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) ∧ publicBytes (wire φ κ) P = b := by
  obtain ⟨hl, hq⟩ := h
  unfold publicLen imagesAt0 at hl
  obtain ⟨x, h1, h2⟩ := exists_parts (ι := Party (G φ κ)) (α := Dig × List Dig) (fun j x => x.2.length = (above j).length) idsLen
    (fun _ x => x.1.bytes ++ digs x.2) (fun j y hy => ⟨(fix 64 y, chunks 64 (y.drop 64)), by
      rw [chunks_length, List.length_drop, hy, idsLen]; omega, by
      rw [idsLen] at hy
      rw [bytes_fix _ (by omega), digs, flatMap_chunks (n := (above j).length) _ (by rw [List.length_drop]; omega), List.take_append_drop]⟩)
    _ parties_nodup (b.drop 96) (by rw [List.length_drop]; unfold idsLens at hl; omega)
  let P : Public (G φ κ) := ⟨fix 32 b, fix 64 (b.drop 32), fun j => ((x j).1, (x j).2, none),
    fun C i => ((streamOf (b.drop (imagesAt0 φ κ + 5888 * (pieceSets _).idxOf C))).field 0 23 i : ℕ)⟩
  have hP (j) : Listed j (P.ids j).2.1 (P.ids j).2.2 := listed_iff.2 ⟨h1 j (mem_parties j), rfl⟩
  refine ⟨P, hP, ?_⟩
  have e : ((pieceSets _).map fun C => Wide.of (P.img C)) = (List.range (count φ κ)).map fun k => (streamOf b).wide (imagesAt0 φ κ + 5888 * k) :=
    List.ext_getElem (by simp) fun k k1 k2 => by
      have hk : k < count φ κ := by simpa using k2
      simp only [List.getElem_map, List.getElem_range, P, pieceSets_nodup.idxOf_getElem]
      rw [← Nat.add_zero (imagesAt0 φ κ + 5888 * k), ← wide_drop]
      funext i
      exact congrArg (Fin.ofNat _) (ZMod.val_natCast_of_lt (hq k hk i (by omega)))
  rw [public_eq hP, e, write_wides _ _ _ (by unfold imagesAt0; omega), ← List.flatMap_def, h2, bytes_fix _ (by omega),
    bytes_fix _ (by rw [List.length_drop]; omega),
    List.take_of_length_le (l := b.drop (imagesAt0 φ κ)) (by rw [List.length_drop]; unfold imagesAt0; omega), imagesAt0, ← List.drop_drop]
  rw [show (List.map idsLen (parties (G φ κ))).sum = (idsLens φ κ).sum from rfl, List.take_append_drop,
    show 96 = 32 + 64 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ## Recovery data -/
variable (φ κ) in
/-- Bytes of a box. -/
def boxLen : ℕ := 32 * (ρ.n + (ρ.n - 1).choose (ρ.t - 1)) + 64
theorem secret_len (j : Party (G φ κ)) : 32 * secretLength j + 64 = boxLen (ρ := ρ) := by
  have : j.val < ρ.n := j.isLt
  rw [secretLength, held_length, boxLen]
  show 32 * (1 + (ρ.n - 1) + (ρ.n - 1).choose (ρ.t - 1)) + 64 = _
  congr 3; omega
theorem boxLen_le (h : ρ ∈ served) : boxLen (ρ := ρ) ≤ 1440 := by
  have := masked_bounds ρ h
  have := (choose_le (a := ρ.n - 1) (ρ.t - 1) (by omega)).2 (by omega)
  unfold boxLen; omega
variable (p : Description (G φ κ))
/-- What follows the description has the lengths of a view, public values and n certifications. -/
def Framed (c : Bytes) : Prop :=
  c.length = 64 + publicLen φ κ + (boxLen (ρ := ρ) + 4627) * ρ.n ∧ Decodes φ κ ((c.drop 64).take (publicLen φ κ))
variable {p}
theorem IsRecord.parts {b : Bytes} {y : RecoveryData (G φ κ)} (h : IsRecord p b y) : ∃ c, b = headBytes p ++ c ∧ Framed (φ := φ) (κ := κ) c ∧
    c.take 64 = y.view.bytes ∧ (c.drop 64).take (publicLen φ κ) = publicBytes (wire φ κ) y.publicValues ∧
    slices (c.drop (64 + publicLen φ κ)) (boxLen (ρ := ρ) + 4627) ρ.n = (parties _).map fun j => certBytes (y.certifications j) := by
  obtain ⟨h1, rfl⟩ := h
  have hd := public_decodes fun j => (h1 j).1
  have cl : ∀ x ∈ (parties (G φ κ)).map fun j => certBytes (y.certifications j), x.length = boxLen (ρ := ρ) + 4627 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp only [certBytes, boxBytes, List.length_append, length_B, (h1 j).2, secret_len]
  have s := slices_flatten _ cl
  have fl : ((parties (G φ κ)).map fun j => certBytes (y.certifications j)).flatten.length = (boxLen (ρ := ρ) + 4627) * ρ.n := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => boxLen (ρ := ρ) + 4627) cl, List.map_const']; simp [mul_comm]
  have e2 : (y.view.bytes ++ (publicBytes (wire φ κ) y.publicValues ++ ((parties (G φ κ)).map fun j => certBytes (y.certifications j)).flatten)).drop 64 = _ :=
    List.drop_left' (length_B _)
  refine ⟨_, by rw [recordBytes, List.flatMap_def, List.append_assoc, List.append_assoc], ⟨?_, ?_⟩, List.take_left' (length_B _), ?_, ?_⟩
  · simp only [List.length_append, length_B, hd.1, fl]; omega
  · rw [e2, List.take_left' hd.1]; exact hd
  · rw [e2, List.take_left' hd.1]
  · rw [← List.drop_drop, e2, List.drop_left' hd.1]; simpa using s
theorem Framed.exists {c : Bytes} (h : Framed (φ := φ) (κ := κ) c) : ∃ y, IsRecord p (headBytes p ++ c) y := by
  obtain ⟨hl, hd⟩ := h
  obtain ⟨P, hP, e⟩ := hd.exists
  have e' : ((parties (G φ κ)).map fun _ => boxLen (ρ := ρ) + 4627).sum = (boxLen (ρ := ρ) + 4627) * ρ.n := by simp [mul_comm]
  obtain ⟨x, h1, h2⟩ := exists_parts (ι := Party (G φ κ)) (α := Box × B 4627) (fun j x => x.1.1.length = 32 * secretLength j)
    (fun _ => boxLen (ρ := ρ) + 4627) (fun _ x => certBytes x) (fun j y hy => by
      have := secret_len j
      refine ⟨((y.take (32 * secretLength j), fix 64 (y.drop (32 * secretLength j))), fix 4627 (y.drop (boxLen (ρ := ρ)))), by simp; omega, ?_⟩
      rw [certBytes, boxBytes, bytes_fix _ (by simp; omega), bytes_fix_self _ (by simp; omega), ← List.take_add, this, List.take_append_drop])
    _ parties_nodup (c.drop (64 + publicLen φ κ)) (by rw [e']; simp; omega)
  refine ⟨⟨fix 64 c, P, x⟩, fun j => ⟨hP j, h1 j (mem_parties j)⟩, ?_⟩
  rw [recordBytes, h2, e, bytes_fix _ (by omega), List.take_of_length_le (l := c.drop (64 + _)) (by rw [e']; simp; omega),
    List.append_assoc, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
end Rime.Mldsa87.MaskedForm.Tie
