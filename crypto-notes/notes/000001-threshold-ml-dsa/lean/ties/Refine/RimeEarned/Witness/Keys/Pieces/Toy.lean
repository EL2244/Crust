import Refine.RimeEarned.Witness.Keys.Pieces.Draws
import Refine.RimeEarned.Witness.Keys.Sample
import Refine.RimeEarned.Witness.Keys.Tools
import Fips204.Proof.Transform
/-! # Toy functions for key generation on replicated pieces -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Toy
open Classical Rust Fips204 Finset RimeCapped Witness Witness.Keys
open Rime (ascii xorBytes)
set_option maxRecDepth 100000

/-- The seed and the enrolment of party i. -/
def seed (i : ℕ) : Bytes := List.replicate 64 (.ofNat 256 i)
def enr (i : ℕ) : Bytes := List.replicate 4160 (.ofNat 256 i)
/-- The hashes of sub-seeds repeat the first byte of the seed, and keys repeat the first byte of their seed. The streams of pieces
and noises give zero, and each sample of the key check has one value that passes the filters. All other values are zero, and all
tests pass. -/
def toy : Fns where
  shake _ _ := 0
  labelled _ _ _ := 0
  F _ p _ _ i := if p = 19 then termBytes.getD i 0 else 0
  identity k := List.replicate 2592 (k.headD 0)
  sign _ _ _ _ := some (Z 4627)
  verify _ _ _ _ := true
  stock _ _ _ _ := true
  ek k := List.replicate 1568 (k.headD 0)
  valid _ := true
  enc _ _ := (Z 1568, Z 32)
  dec _ _ := Z 32
  wide l x i := if l = ascii "rime-wider/sub-seed" ∨ l = ascii "rime-wider/sub-seed-64" then x.headD 0
    else if l = ascii "rime-wider/piece" then stream (bits five.gam) i
    else if l = ascii "rime-wider/noise" then stream (bits (five.v five.groups[number (x.drop (x.length - 8))]!.length)) i else 0
theorem sized : Sized toy :=
  ⟨fun _ => by simp only [toy, List.length_replicate, le_refl], fun _ _ _ _ _ h => by cases h; exact Z_length _,
    fun _ => List.length_replicate, fun _ _ => ⟨Z_length _, Z_length _⟩, fun _ _ => Z_length _⟩

/-- The tags of HW under which the toy gives zero. -/
def plain : List String := ["description", "entry", "key-identifier", "group", "salt", "opening", "coin-commitment", "contribution",
  "view", "draw", "run", "seal", "pair", "seed-digest", "keygen-mask"]
theorem HW_zero {t : String} (h : t ∈ plain) (l : List Bytes) (n : ℕ) : toy.HW t l n = Z n := by
  have : ∀ t ∈ plain, ¬ (ascii ("rime-wider/" ++ t) = ascii "rime-wider/sub-seed" ∨ ascii ("rime-wider/" ++ t) = ascii "rime-wider/sub-seed-64") ∧
    ascii ("rime-wider/" ++ t) ≠ ascii "rime-wider/piece" ∧ ascii ("rime-wider/" ++ t) ≠ ascii "rime-wider/noise" := by decide +kernel
  rw [← Z_eq, ← first_const, Fns.HW]
  congr 1; funext i
  simp only [Fns.flow, toy]
  rw [if_neg (this t h).1, if_neg (this t h).2.1, if_neg (this t h).2.2]
@[simp] theorem HW_description (l n) : toy.HW "description" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_group (l n) : toy.HW "group" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_salt (l n) : toy.HW "salt" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_opening (l n) : toy.HW "opening" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_coin (l n) : toy.HW "coin-commitment" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_contribution (l n) : toy.HW "contribution" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_view (l n) : toy.HW "view" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_draw (l n) : toy.HW "draw" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_seal (l n) : toy.HW "seal" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_pair (l n) : toy.HW "pair" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_digest (l n) : toy.HW "seed-digest" l n = Z n := HW_zero (by decide) l n
@[simp] theorem HW_mask (l n) : toy.HW "keygen-mask" l n = Z n := HW_zero (by decide) l n
@[simp] theorem H_zero (t l n) : toy.H t l n = Z n := (first_const 0 n).trans (Z_eq n)
theorem enrol_seed {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ 10) : enrol toy (seed i) = .ok (enr i) := by
  have z : seed i ≠ List.replicate 64 0 := fun c => by
    have := congrArg (fun l : Bytes => (l.headD 0).val) c
    simp only [seed, List.replicate_succ, List.headD_cons, Fin.ofNat, Fin.val_zero] at this
    omega
  have s (t : String) (x : Bytes) (n : ℕ) (h : ascii ("rime-wider/" ++ t) = ascii "rime-wider/sub-seed" ∨
      ascii ("rime-wider/" ++ t) = ascii "rime-wider/sub-seed-64") : (toy.HW t [seed i, x] (n + 1)).headD 0 = .ofNat 256 i := by
    rw [Fns.HW, first, List.range_succ_eq_map, List.map_cons, List.headD_cons, Fns.flow]
    simp only [toy]
    rw [if_pos h]; rfl
  have e : toy.identity (identitySeed toy (seed i)) ++ toy.ek (kemSeed toy (seed i)) = enr i := by
    show List.replicate 2592 ((identitySeed toy (seed i)).headD 0) ++ List.replicate 1568 ((kemSeed toy (seed i)).headD 0) = _
    rw [identitySeed, kemSeed, s _ _ 31 (.inl (by decide +kernel)), s _ _ 63 (.inr (by decide +kernel)), List.replicate_append_replicate, enr]
  rw [enrol, need_pos z]
  simp only [e, bind, Except.bind]
  rw [need_pos (show (enr i).length = 4160 from List.length_replicate)]; rfl
theorem verifies_toy (d : Description) (u : Bytes) (r j : ℕ) (b s : Bytes) : d.Verifies toy u r j b s := rfl

/-! ## Lists and vectors of zeros -/
theorem Z_zero : Z 0 = [] := by rw [Z]; rfl
theorem flat_sizes {α : Type} (l : List α) (f : α → ℕ) : (l.flatMap fun a => Z (f a)) = Z (l.map f).sum := by
  induction l with
  | nil => simp [Z]
  | cons a l ih => rw [List.flatMap_cons, ih, Z_append, List.map_cons, List.sum_cons]
theorem bits_zero (l : List Bool) (h : ∀ b ∈ l, b = false) : bitsToInteger l = 0 := by
  induction l with
  | nil => rw [bitsToInteger]; rfl
  | cons b l ih => rw [bitsToInteger, List.foldr_cons, ← Fips204.bitsToInteger_form, ih fun c hc => h c (.tail _ hc), h b (.head _)]; rfl
theorem unpacked_Z (m n p : ℕ) : unpacked m (Z n) p = 0 := by
  rw [unpacked, bits_zero _ fun b hb => ?_]; · rfl
  rw [bytesToBits] at hb
  obtain ⟨x, hx, hb⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  rw [Z] at hx
  rw [List.eq_of_mem_replicate hx] at hb
  exact (by rw [integerToBits]; decide : ∀ c ∈ integerToBits (0 : Fin 256) 8, c = false) b hb
theorem mapM_const {α β : Type} (l : List α) (x : β) : l.mapM (fun _ => some x) = some (l.map fun _ => x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl
theorem times_zero {P : Params} (A : Matrix P) {v : ℕ → ℤ} (h : ∀ p < 256 * P.l, v p = 0) {p : ℕ} (hp : p < 256 * P.k) :
    entries (A.times v) p = 0 := by
  have e : modq (polys P.l v) = .replicate _ (.replicate _ 0) := by
    refine Vector.ext fun l hl => Vector.ext fun i hi => ?_
    simp only [modq, toRq, polys, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [h _ (by omega)]; rfl
  rw [Matrix.times, matrixVectorNTT_intt, e, entries]
  simp [matrixVector, ringProduct, show p / 256 < P.k by omega, Nat.mod_lt]
theorem packed_zero {v : ℕ → ℤ} (h : ∀ p < 1536, v p = 0) : packed 23 6 v = Z 4416 := by
  have e (w : R) (hw : w ∈ (polys 6 v).toList) : simpleBitPack w (2 ^ 23 - 1) = Z 736 := by
    rw [← Z_eq]
    refine List.eq_replicate_iff.2 ⟨by rw [simpleBitPack_length]; rfl, fun y hy => ?_⟩
    rw [simpleBitPack, bitsToBytes] at hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    rw [bits_zero _ fun b hb => ?_]; · rfl
    obtain ⟨x, hx, hb⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop (List.mem_of_mem_take hb))
    obtain ⟨l, hl, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.1 hw)
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.1 hx)
    rw [integerToBits] at hb
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    simp only [polys, Vector.getElem_ofFn]
    rw [h _ (by omega)]; simp
  rw [packed, List.flatMap_congr e, flat_zero, Vector.length_toList]

/-! ## The matrix, the draws and the samples -/
def A : Matrix five.P := expands.choose
theorem matrix_A : matrix five (Z 32) = .ok A := by rw [matrix]; exact congrArg (must _) expands.choose_spec
attribute [irreducible] A
/-- Each piece. -/
def x₀ : ℕ → ℤ := (drawn_zero calm_piece).choose
theorem x₀_nil : Nil x₀ := (drawn_zero calm_piece).choose_spec.2
theorem piece_toy (s salt : Bytes) (m : ℕ) : piece toy five s salt m = some x₀ := by
  have f : toy.flow "piece" [s, salt, le 8 m] = stream (bits five.gam) := funext fun i => by
    rw [Fns.flow]
    simp only [toy]
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  rw [piece, f]
  exact (drawn_zero calm_piece).choose_spec.1
attribute [irreducible] x₀
theorem noise_toy (s : ℕ → Bytes) (salt : Bytes) {n : ℕ} (h : n < five.groups.length) : ∃ y, noise toy five s salt n = some y ∧ Nil y := by
  have b : n < 256 ^ 8 := h.trans_le ((rows_counted five (mem_rows.2 ⟨five_mem, five_facts.2.1⟩)).groups.1.trans (by norm_num))
  have f (k : Bytes) : toy.flow "noise" [k, salt, le 8 n] = stream (bits (five.v five.groups[n]!.length)) := funext fun i => by
    have e : [k, salt, le 8 n].flatten = (k ++ salt) ++ le 8 n := by simp
    rw [Fns.flow]
    simp only [toy]
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel), e, List.drop_left' (by simp; omega), number_le,
      Nat.mod_eq_of_lt b]
  rw [noise]
  simp only [f]
  exact drawn_zero (calm_group h)
theorem no_hits {x : ℕ → ℤ} (hx : Nil x) (k l : Bytes) (a e z : ℕ) : hits toy five x k l a e z = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ h => ?_)
  obtain ⟨I, hI⟩ := sample_some (φ := toy) (ρ := five) rfl rfl rfl le_rfl le_rfl (fun _ _ _ => rfl) fun _ _ _ => first_const 0 136
  have := h _ (hI k l s)
  have w {p : ℕ} (hp : p < 2816) : times termValue x p = 0 :=
    sum_eq_zero fun b hb => by rw [hx _ (by have := mem_range.1 hb; omega), mul_zero]
  rw [Row.energy, five_l, five_nP, sum_eq_zero fun p hp => by rw [w (by have := mem_range.1 hp; omega)]; rfl,
    sum_eq_zero fun p hp => by rw [w (by have := mem_range.1 hp; omega)]; simp] at this
  simp only [mul_zero, add_zero] at this
  exact absurd this (not_lt.2 (by positivity))
end Refine.RimeEarned.Pieces.Toy
