import Refine.Frazil.Statement.Batch
import Refine.Frazil.Proof.Profile.Calls
import Refine.SeedEngine.Proof.Gr.Lifts
import Rust.Std.Spec
/-! # Vectors, words and planes -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Script renaming vec → toVec

theorem big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
theorem toVec_val {α : Type} {l : List α} (h : l.length < 2 ^ 32) : (toVec l).val = l := by
  have := big
  rw [Refine.Frazil.Script.vec, dif_pos (by omega)]; simp
theorem toVec_le {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (toVec l).val = l := by
  rw [Refine.Frazil.Script.vec, dif_pos h]; simp
@[simp] theorem toVec_self {α : Type} (v : alloc.vec.Vec α) : toVec v.val = v := by
  rw [Refine.Frazil.Script.vec, dif_pos v.property]; exact alloc.vec.Vec.ext _ _ (by simp)
theorem toVec_of {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = toVec l := h ▸ (toVec_self v).symm
theorem toVec_nil {α : Type} : toVec ([] : List α) = alloc.vec.Vec.new α := (toVec_of (by simp)).symm
theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right two_pos (by rcases System.Platform.numBits_eq with e | e <;> omega)
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h this)
@[simp] theorem word_self (n : Usize) : word n.val = n := by
  obtain ⟨n⟩ := n
  exact congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _))
theorem word_of {x : Usize} {n : ℕ} (h : x.val = n) : x = word n := h ▸ (word_self x).symm
theorem words_of {v : alloc.vec.Vec U64} {l : List ℕ} (h : nats v.val = l) : v = words l := by
  subst h
  refine toVec_of ?_
  rw [nats, List.map_map]
  conv_lhs => rw [← List.map_id v.val]
  refine List.map_congr_left fun ⟨x⟩ _ => congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm
theorem planes_length {m n : ℕ} (count : ℕ) (y : ℕ → GR m n) : (planes count y).length = m * count := by
  simp [planes, List.length_flatMap]
theorem words_length {l : List ℕ} (h : l.length < 2 ^ 32) : (words l).val.length = l.length := by
  rw [words, toVec_val (by simpa using h), List.length_map]
/-- The low n bits of m planes are the coordinates of their points. -/
theorem planes_of {m n count : ℕ} (hm : Degree m) (h1 : 1 ≤ n) {v : List U64} (hv : v.length = m * count) {y : ℕ → GR m n}
    (e : ∀ i < count, laneG m n count v i = y i) : (nats v).map (· % 2 ^ n) = planes count y := by
  have key : ∀ k ≤ m, ((nats v).map (· % 2 ^ n)).take (k * count) =
      (List.range k).flatMap fun c => (List.range count).map fun i => (coordsG m n (y i))[c]! := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hl : (k + 1) * count ≤ v.length := hv ▸ Nat.mul_le_mul_right _ hk
      rw [List.range_succ, List.flatMap_append, ← ih (by omega), Nat.succ_mul, List.take_add]
      congr 1
      rw [Nat.succ_mul] at hl
      refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
      have hi : i < count := by simpa using h₂
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_take, List.getElem_drop, List.getElem_map,
        List.getElem_range]
      rw [← e i hi, laneG, coordsG, genG,
        SeedEngine.Proof.coordsOn_get (SeedEngine.Proof.monic_G hm n) (SeedEngine.Proof.degree_G hm h1) _ (show k < m by omega),
        getElem!_pos (nats v) _ (by simp; omega)]
  rw [planes, ← key m le_rfl, List.take_of_length_le (by simp [hv])]
theorem planes_full {m count : ℕ} (hm : Degree m) {v : List U64} (hv : v.length = m * count) {y : ℕ → GR m 64}
    (e : ∀ i < count, laneG m 64 count v i = y i) : nats v = planes count y := by
  rw [← planes_of hm (by norm_num) hv e, nats, List.map_map]
  exact List.map_congr_left fun x _ => (Nat.mod_eq_of_lt x.hBounds).symm
theorem planes_lt {m n count : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (y : ℕ → GR m n) : ∀ x ∈ planes count y, x < 2 ^ n := by
  intro x hx
  simp only [planes, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨c, hc, i, -, rfl⟩ := hx
  have s := SeedEngine.Proof.coordsOn_spec (SeedEngine.Proof.monic_G hm n) (SeedEngine.Proof.degree_G hm h1) (y i)
  rw [coordsG, genG, getElem!_pos (coordsOn _ m n _) c (hc.trans_eq s.1.symm)]
  exact s.2.1 _ (List.getElem_mem _)

end Refine.Frazil.Batch
