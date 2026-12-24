import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.KeyWorld
open Common
noncomputable section
namespace Rime.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
structure Toy where
  (n t : ℕ) (dist : PieceDist) (pairs : Bool) (weight : Fin n → Finset (Fin n) → Finset (Fin n) → ℕ)
  (check : Fin n → Finset (Fin n) → Pair → Bool) (redraw : Pair → Bool) (C : Finset (Fin n)) (h : Fin n) (F : Prf)
abbrev Toy.W (y : Toy) : World y.n := toyWorld y.n y.C y.h y.F
abbrev Toy.G (y : Toy) : Setting := ⟨y.n, y.t, y.dist, y.pairs, y.weight, y.check, y.redraw, y.W⟩
structure Toy.Fit (y : Toy) : Prop where
  (piece : ∀ K lab, y.dist.draw (y.F.use K (.piece lab)) = some 0)
  (id : ∀ K c lab, y.F.use K (.id c lab) = (0 : Dig)) (one : 1 ≤ y.t) (le : y.t ≤ y.n) (few : y.n ≤ 99)
  (check : ∀ i S, y.check i S 0 = true) (redraw : y.redraw 0 = true)

variable {G : Setting}
theorem mem_parts (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem lead_some (h₁ : 1 ≤ G.t) (h₂ : G.t ≤ G.n) (C : PieceSet G) : ∃ j, dealer C = some j := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ C.1 := by
    by_contra h; push Not at h
    have := C.2; rw [eq_univ_iff_forall.2 h, card_univ, Fintype.card_fin] at this; omega
  exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, by simpa using hj⟩)
theorem mem_led {C : PieceSet G} {j : Party G} (h : dealer C = some j) : C ∈ dealtBy j := by simp [dealtBy, mem_parts, h]
theorem sent_le (i j : Party G) : (sent i j).length ≤ G.width :=
  ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans (Nat.le_add_left _ _)
theorem secret_le (i : Party G) : secretLength i ≤ G.width := by
  have := List.length_filter_le (fun C : PieceSet G => decide (i ∉ C.1)) (pieceSets G); have := i.2
  unfold secretLength Setting.width held; split <;> omega
theorem length_others (i : Party G) : (others i).length = G.n - 1 := by
  have : others i = (List.finRange G.n).erase i := by
    rw [(List.nodup_finRange _).erase_eq_filter]; unfold others; congr 1; funext j; by_cases h : j = i <;> simp [h]
  rw [this, List.length_erase_of_mem (List.mem_finRange i), List.length_finRange]
theorem mem_above {i j : Party G} : j ∈ above i ↔ i < j := by simp [above]
theorem mem_below {i j : Party G} : j ∈ below i ↔ j < i := by simp [below]
theorem mem_others {i j : Party G} : j ∈ others i ↔ j ≠ i := by simp [others]
theorem mem_parties (j : Party G) : j ∈ parties G := List.mem_finRange j
theorem get_idx {ι α : Type} [BEq ι] [LawfulBEq ι] {l : List ι} {j : ι} (h : j ∈ l) (a : α) :
    (List.replicate l.length a)[l.idxOf j]? = some a := by
  rw [List.getElem?_replicate, if_pos (List.idxOf_lt_length_of_mem h)]

@[simp] theorem take_zero (m n : ℕ) : B.take m (0 : B n) = 0 := by funext i; simp [B.take, B.slice]
@[simp] theorem xor_zero {n : ℕ} (x : B n) : xor x 0 = x := by funext i; simp [xor]
@[simp] theorem wide_xor_zero (x : Wide) : Wide.xor x 0 = x := by funext i; simp [Wide.xor]
@[simp] theorem zero_wide_xor (x : Wide) : Wide.xor 0 x = x := by funext i; simp [Wide.xor]
@[simp] theorem wide_of_zero : Wide.of 0 = 0 := by funext i; simp [Wide.of]
@[simp] theorem wide_read_zero : Wide.read 0 = some 0 := by
  rw [Wide.read, if_pos (fun i => by simp)]; congr 1
@[simp] theorem image_zero : Common.image 0 0 = 0 := by funext i; simp [Common.image, Mat.app, ringMul, modq]
@[simp] theorem scaled_zero : scaled 0 = 0 := by simp [scaled]; rfl
@[simp] theorem shareOf_zero (i : Party G) (S : SignerSet G) : shareOf (fun _ => 0) i S = 0 := by simp [shareOf]
theorem hide_zero (x : List Key) (h : x.length ≤ G.width) : hide (G := G) x 0 = x := by
  refine List.ext_getElem (by simp [hide, h]) fun k _ _ => by simp [hide]
theorem hide_zeros {k : ℕ} (h : k ≤ G.width) : hide (G := G) (.replicate k 0) 1 = .replicate k 1 := by
  refine List.ext_getElem (by simp [hide, h]) fun k _ _ => by
    simp only [hide, List.getElem_zipWith, List.getElem_replicate, List.getElem_ofFn]
    funext b; exact Fin.ext (by simp [xor])
theorem hide_ones {k : ℕ} (h : k ≤ G.width) : hide (G := G) (.replicate k 1) 1 = .replicate k 0 := by
  refine List.ext_getElem (by simp [hide, h]) fun k _ _ => by
    simp only [hide, List.getElem_zipWith, List.getElem_replicate, List.getElem_ofFn]
    funext b; exact Fin.ext (by simp [xor])
theorem xorBytes_one {m : ℕ} (x : Bytes) (h : x.length ≤ m) :
    xorBytes x (1 : B m).bytes = x.map fun a => .ofNat 256 (a.val ^^^ 1) := by
  refine List.ext_getElem (by simp [xorBytes, B.bytes, h]) fun k _ _ => by simp [xorBytes, B.bytes]
theorem xor_zeros {m k : ℕ} (h : k ≤ m) : xorBytes (.replicate k 0) (1 : B m).bytes = .replicate k 1 := by
  rw [xorBytes_one _ (by simpa using h), List.map_replicate]; rfl
theorem xor_ones {m k : ℕ} (h : k ≤ m) : xorBytes (.replicate k 1) (1 : B m).bytes = .replicate k 0 := by
  rw [xorBytes_one _ (by simpa using h), List.map_replicate]; rfl
theorem b_one {m : ℕ} (h : 0 < m) : (1 : B m) ≠ 0 := fun e => by simpa using congrFun e ⟨0, h⟩
theorem wide_one : (1 : Wide) ≠ 0 := fun e => by simpa using congrFun e 0
@[simp] theorem wide_xor_self (x : Wide) : Wide.xor x x = 0 := by funext i; simp [Wide.xor]
theorem ones_ne {α : Type} [Zero α] [_root_.One α] (h : (1 : α) ≠ 0) (k : ℕ) : k = 0 ∨ List.replicate k (1 : α) ≠ .replicate k 0 := by
  cases k <;> simp [List.replicate_succ, h]
theorem secret_pos (i : Party G) : secretLength i ≠ 0 := by unfold secretLength; omega
theorem flat_zero (k : ℕ) : flat (List.replicate k 0) = List.replicate (32 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, flat, List.flatMap_cons, ← flat, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
    congr 1
theorem keys_zero (k : ℕ) : keys (List.replicate (32 * k) 0) = List.replicate k 0 := by
  rw [keys, List.length_replicate, Nat.mul_div_cancel_left _ (by decide), ← List.length_range (n := k), ← List.map_const', List.length_range]
  refine List.map_congr_left fun j _ => funext fun i => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
@[simp] theorem getD_zero {α : Type} [Zero α] (k j : ℕ) : (List.replicate k (0 : α))[j]?.getD 0 = 0 := by
  rw [List.getElem?_replicate]; split <;> rfl
theorem toySeed_inj {n : ℕ} (h : n ≤ 256) : Injective (toySeed n) := fun i j e => by
  have := congrArg (fun k : Key => (k 0).val) e
  have := i.2; have := j.2
  simp only [toySeed, Fin.val_zero, if_true, Fin.ofNat] at *
  ext; omega

theorem use_id (pw nw coin K c lab) : (toyF pw nw coin).use K (.id c lab) = (0 : Dig) := by
  funext i; simp [Prf.use, toyF, Block.cut]
theorem use_piece (pw nw coin K lab) : (toyF pw nw coin).use K (.piece lab) = zeroStr pw := by
  funext i; simp [Prf.use, toyF]
variable {y : Toy} {T : Signer y.G} (g : (z : Ora T) → z.Ans)
theorem val_piece (hy : y.Fit) (seed sid C) : val g (piece seed sid C) = some (0, 0) := by
  rw [piece, List.finRange_succ]
  simp only [pieceTries, val_bind, val_H, Option.bind_some, hy.piece, val_need]
  simp [hy.redraw]
theorem val_keyId (hy : y.Fit) (K sid i j) : val g (keyId K sid i j) = some 0 := by simp [keyId, hy.id]
end Rime.Live
