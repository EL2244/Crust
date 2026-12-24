import Rime.Mldsa87.Witness.Live.KeyEval
import Rime.Mldsa87.Witness.Live.KeyWorld
import Rime.Witness.Live.KeyZero
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live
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
@[simp] theorem wide_xor_zero (x : Wide) : Wide.xor x 0 = x := by funext i; simp [Wide.xor]
@[simp] theorem zero_wide_xor (x : Wide) : Wide.xor 0 x = x := by funext i; simp [Wide.xor]
@[simp] theorem wide_of_zero : Wide.of 0 = 0 := by funext i; simp [Wide.of]
@[simp] theorem wide_read_zero : Wide.read 0 = some 0 := by
  rw [Wide.read, if_pos (fun i => by simp)]; congr 1
@[simp] theorem image_zero : image 0 0 = 0 := by funext i; simp [image, Mat.app, ringMul, modq]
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
theorem wide_one : (1 : Wide) ≠ 0 := fun e => by simpa using congrFun e 0
@[simp] theorem wide_xor_self (x : Wide) : Wide.xor x x = 0 := by funext i; simp [Wide.xor]
theorem secret_pos (i : Party G) : secretLength i ≠ 0 := by unfold secretLength; omega
variable {y : Toy} {T : Signer y.G} (g : (z : Ora T) → z.Ans)
theorem val_piece (hy : y.Fit) (seed sid C) : val g (piece seed sid C) = some (0, 0) := by
  rw [piece, List.finRange_succ]
  simp only [pieceTries, val_bind, val_H, Option.bind_some, hy.piece, val_need]
  simp [hy.redraw]
theorem val_keyId (hy : y.Fit) (K sid i j) : val g (keyId K sid i j) = some 0 := by simp [keyId, hy.id]
end Rime.Mldsa87.Live
