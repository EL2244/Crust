import Refine.RimeSeeded.Proof.DescribeBytes
import Refine.RimeSeeded.Proof.Entries
import Refine.Rime.Proof.GroupBytes
/-! # Public values and recovery data as bytes -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Common Rust
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n}

/-! ## Public values -/
variable (φ κ)
def idsLens : List ℕ := (parties (G φ κ)).map idsLen
/-- The place of the first image, the number of images, and the length of all. -/
def imagesAt0 : ℕ := 96 + (idsLens φ κ).sum
abbrev count : ℕ := (pieceSets (G φ κ)).length
def publicLen : ℕ := imagesAt0 φ κ + 4416 * count φ κ
/-- The bytes have the length of public values, and each value of an image lies below q. -/
def Decodes (b : Bytes) : Prop := b.length = publicLen φ κ ∧
  ∀ m < count φ κ, ∀ i < 256 * 6, (streamOf (b.drop (imagesAt0 φ κ + 4416 * m))).field 0 23 i < q
variable {φ κ}
theorem idsLens_le (h : ρ ∈ Estimates.rows) : (idsLens φ κ).sum ≤ 54000 := by
  have := line_bounds ρ h
  refine (List.sum_le_card_nsmul _ 5376 fun x hx => ?_).trans (by simp [idsLens]; omega)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  have := dealt_le h j
  unfold idsLen; omega
theorem publicLen_le (h : ρ ∈ Estimates.rows) : publicLen φ κ ≤ 990000 := by
  have := idsLens_le (φ := φ) (κ := κ) h
  have := pieces_le (φ := φ) (κ := κ) h
  unfold publicLen imagesAt0 count; omega
/-- The identifiers of party j. -/
abbrev idsOf (P : Public (G φ κ)) (j : Party (G φ κ)) : Bytes := digs (P.ids j)
theorem public_eq (P : Public (G φ κ)) : publicBytes P =
    P.rho.bytes ++ (P.sid.bytes ++ (((parties _).map (idsOf P)).flatten ++ ((pieceSets _).map fun C => Wide.of (P.img C)).flatMap wide)) := by
  rw [publicBytes, List.flatMap_map, ← List.flatMap_def, List.append_assoc, List.append_assoc]
theorem idsOf_lengths {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j)) :
    ((parties _).map (idsOf P)).map List.length = idsLens φ κ := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ => (digs_length _).trans (congrArg (64 * ·) (h j))
theorem public_parts {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j)) {b : Bytes} (e : b = publicBytes P) :
    b.length = publicLen φ κ ∧ b.take 32 = P.rho.bytes ∧ (b.drop 32).take 64 = P.sid.bytes ∧
    cuts (idsLens φ κ) (b.drop 96) = (parties _).map (idsOf P) ∧
    ∀ m (hm : m < count φ κ) (i : Fin (6 * 256)), (streamOf (b.drop (imagesAt0 φ κ + 4416 * m))).field 0 23 i = (P.img (pieceSets _)[m] i).val := by
  rw [public_eq] at e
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
theorem public_decodes {P : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j)) : Decodes φ κ (publicBytes P) :=
  have ⟨h1, _, _, _, h2⟩ := public_parts h rfl
  ⟨h1, fun m hm i hi => (h2 m hm ⟨i, by omega⟩).trans_lt (ZMod.val_lt _)⟩
theorem Decodes.exists {b : Bytes} (h : Decodes φ κ b) :
    ∃ P : Public (G φ κ), (∀ j, Listed j (P.ids j)) ∧ publicBytes P = b := by
  obtain ⟨hl, hq⟩ := h
  unfold publicLen imagesAt0 at hl
  obtain ⟨x, h1, h2⟩ := exists_parts (ι := Party (G φ κ)) (α := List Dig) (fun j x => Listed j x) idsLen
    (fun _ x => digs x) (fun j y hy => ⟨chunks 64 y, by rw [Listed, chunks_length, hy, idsLen]; simp, flatMap_chunks y hy⟩)
    _ parties_nodup (b.drop 96) (by rw [List.length_drop]; unfold idsLens at hl; omega)
  let P : Public (G φ κ) := ⟨fix 32 b, fix 64 (b.drop 32), x,
    fun C i => ((streamOf (b.drop (imagesAt0 φ κ + 4416 * (pieceSets _).idxOf C))).field 0 23 i : ℕ)⟩
  have hP (j) : Listed j (P.ids j) := h1 j (mem_parties j)
  refine ⟨P, hP, ?_⟩
  have e : ((pieceSets _).map fun C => Wide.of (P.img C)) = (List.range (count φ κ)).map fun k => (streamOf b).wide (imagesAt0 φ κ + 4416 * k) :=
    List.ext_getElem (by simp) fun k k1 k2 => by
      have hk : k < count φ κ := by simpa using k2
      simp only [List.getElem_map, List.getElem_range, P, pieceSets_nodup.idxOf_getElem]
      rw [← Nat.add_zero (imagesAt0 φ κ + 4416 * k), ← wide_drop]
      funext i
      exact congrArg (Fin.ofNat _) (ZMod.val_natCast_of_lt (hq k hk i (by omega)))
  have h3 : (parties (G φ κ)).flatMap (idsOf P) = (b.drop 96).take ((parties (G φ κ)).map idsLen).sum := h2
  rw [public_eq, e, write_wides _ _ _ (by unfold imagesAt0; omega), ← List.flatMap_def, h3, bytes_fix _ (by omega),
    bytes_fix _ (by rw [List.length_drop]; omega),
    List.take_of_length_le (l := b.drop (imagesAt0 φ κ)) (by rw [List.length_drop]; unfold imagesAt0; omega), imagesAt0, ← List.drop_drop]
  rw [show (List.map idsLen (parties (G φ κ))).sum = (idsLens φ κ).sum from rfl, List.take_append_drop,
    show 96 = 32 + 64 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ## Recovery data -/
/-- Bytes of a box. -/
def boxLen (ρ : Estimates.Row) : ℕ := 32 * (ρ.n - 1).choose (ρ.t - 1) + 64
theorem secret_len (j : Party (G φ κ)) : 32 * secretLength j + 64 = boxLen ρ := by
  rw [secretLength, held_length, boxLen]
theorem boxLen_le (h : ρ ∈ Estimates.rows) : boxLen ρ ≤ 2752 := by
  have := (row_facts ρ h).2.2.2
  unfold boxLen; omega
variable (p : Description (G φ κ))
/-- What follows the description has the lengths of a view, public values and n certifications. -/
def Framed (c : Bytes) : Prop :=
  c.length = 64 + publicLen φ κ + (boxLen ρ + 4627) * ρ.n ∧ Decodes φ κ ((c.drop 64).take (publicLen φ κ))
variable {p}
theorem IsRecord.parts {b : Bytes} {y : RecoveryData (G φ κ)} (h : IsRecord p b y) : ∃ c, b = headBytes p ++ c ∧ Framed (φ := φ) (κ := κ) c ∧
    c.take 64 = y.view.bytes ∧ (c.drop 64).take (publicLen φ κ) = publicBytes y.publicValues ∧
    slices (c.drop (64 + publicLen φ κ)) (boxLen ρ + 4627) ρ.n = (parties _).map fun j => certBytes (y.certifications j) := by
  obtain ⟨h1, rfl⟩ := h
  have hd := public_decodes fun j => (h1 j).1
  have cl : ∀ x ∈ (parties (G φ κ)).map fun j => certBytes (y.certifications j), x.length = boxLen ρ + 4627 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp only [certBytes, boxBytes, List.length_append, length_B, (h1 j).2, secret_len]
  have s := slices_flatten _ cl
  have fl : ((parties (G φ κ)).map fun j => certBytes (y.certifications j)).flatten.length = (boxLen ρ + 4627) * ρ.n := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => boxLen ρ + 4627) cl, List.map_const']; simp [mul_comm]
  have e2 : (y.view.bytes ++ (publicBytes y.publicValues ++ ((parties (G φ κ)).map fun j => certBytes (y.certifications j)).flatten)).drop 64 = _ :=
    List.drop_left' (length_B _)
  refine ⟨_, by rw [recordBytes, List.flatMap_def, List.append_assoc, List.append_assoc], ⟨?_, ?_⟩, List.take_left' (length_B _), ?_, ?_⟩
  · simp only [List.length_append, length_B, hd.1, fl]; omega
  · rw [e2, List.take_left' hd.1]; exact hd
  · rw [e2, List.take_left' hd.1]
  · rw [← List.drop_drop, e2, List.drop_left' hd.1]; simpa using s
theorem Framed.exists {c : Bytes} (h : Framed (φ := φ) (κ := κ) c) : ∃ y, IsRecord p (headBytes p ++ c) y := by
  obtain ⟨hl, hd⟩ := h
  obtain ⟨P, hP, e⟩ := hd.exists
  have e' : ((parties (G φ κ)).map fun _ => boxLen ρ + 4627).sum = (boxLen ρ + 4627) * ρ.n := by simp [mul_comm]
  obtain ⟨x, h1, h2⟩ := exists_parts (ι := Party (G φ κ)) (α := Box × B 4627) (fun j x => x.1.1.length = 32 * secretLength j)
    (fun _ => boxLen ρ + 4627) (fun _ x => certBytes x) (fun j y hy => by
      have := secret_len j
      refine ⟨((y.take (32 * secretLength j), fix 64 (y.drop (32 * secretLength j))), fix 4627 (y.drop (boxLen ρ))), by simp; omega, ?_⟩
      rw [certBytes, boxBytes, bytes_fix _ (by simp; omega), bytes_fix_self _ (by simp; omega), ← List.take_add, this, List.take_append_drop])
    _ parties_nodup (c.drop (64 + publicLen φ κ)) (by rw [e']; simp; omega)
  refine ⟨⟨fix 64 c, P, x⟩, fun j => ⟨hP j, h1 j (mem_parties j)⟩, ?_⟩
  rw [recordBytes, h2, e, bytes_fix _ (by omega), List.take_of_length_le (l := c.drop (64 + _)) (by rw [e']; simp; omega),
    List.append_assoc, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
end Rime.Tie.Seeded
