import Rime.Counted.Proof.Steering.BestEq
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {v w : _root_.Cost.Val} {a b k m m' n N : ℕ}

abbrev Flat := Fin (6 * 256) → ℕ
def gridOf (f : Fin 6 → Fin 256 → Fq) : Grid := fun i k => phaseN (f i k)
theorem shows (w : Vec 6 Fq) : Shows (gridOf fun i k => w (finProdFinEquiv (i, k))) ((Vector.ofFn (phase w))[·]) := fun i k =>
  ⟨phaseN_le _, by simp only [Fin.getElem_fin, Vector.getElem_ofFn]; rfl⟩
theorem shows_column (A : Mat) (j : Fin 5) :
    Shows (gridOf fun i k => A i j k) ((Vector.ofFn (phase fun p => A p.divNat j p.modNat))[·]) := by
  simpa only [divNat_pair, modNat_pair] using shows fun p => A p.divNat j p.modNat
def valuesOf (W A₀ A₁ : Grid) (a b : ℕ) (p : Fin (6 * 256)) : ℕ :=
  (W p.divNat p.modNat + ext 65536 (A₁ p.divNat) (a + p.modNat) + ext 65536 (A₀ p.divNat) (b + p.modNat) + 2048) % 2 ^ 16
def keyOf (V : Flat) (p : Fin (6 * 256)) : ℕ := min (V p % 2 ^ 12) (4096 - V p % 2 ^ 12) * 2 ^ 11 + p
def nextKey (K : List ℕ) (b : ℕ) : ℕ := K.foldl (fun s k => if b ≤ k ∧ k < s then k else s) (2 ^ 23)
theorem foldl_least (b : ℕ) : ∀ (K : List ℕ) (s x : ℕ), (x ∈ K ∧ b ≤ x ∨ x = s) → x ≤ s → (∀ k ∈ K, b ≤ k → x ≤ k) →
    K.foldl (fun s k => if b ≤ k ∧ k < s then k else s) s = x
  | [], s, x, h, _, _ => by simpa [eq_comm] using h
  | k :: K, s, x, h, h', h'' => by
    have := h'' k (by simp)
    refine foldl_least b K _ x ?_ (by beta_reduce; split_ifs <;> omega) fun j e => h'' j (by simp [e])
    rcases h with ⟨h, hb⟩ | h
    · rcases List.mem_cons.1 h with h | h
      exacts [.inr (by beta_reduce; split_ifs <;> omega), .inl ⟨h, hb⟩]
    · exact .inr (by beta_reduce; split_ifs <;> omega)
theorem sorted_next {key : Fin n → ℕ} {L : List (Fin n)} (perm : L.Perm (List.finRange n)) (sorted : L.Pairwise fun p p' => key p < key p')
    (small : ∀ p, key p ≤ 2 ^ 23) {j b : ℕ} (hj : j < L.length) (h : b ≤ key L[j]) (h' : ∀ i (e : i < j), key L[i] < b) :
    nextKey (List.ofFn key) b = key L[j] := by
  refine foldl_least b _ _ _ (.inl ⟨List.mem_ofFn.2 ⟨_, rfl⟩, h⟩) (small _) fun k e hb => ?_
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (perm.symm.subset (List.mem_finRange p))
  rcases lt_trichotomy i j with g | rfl | g
  exacts [absurd (h' i g) (by omega), le_rfl, (List.pairwise_iff_getElem.1 sorted j i hj hi g).le]
def placeOf (k : ℕ) : Fin (6 * 256) := .ofNat _ (k % 2 ^ 11)
def thirdKeys (K : List ℕ) : ℕ × ℕ × ℕ := (nextKey K 0, nextKey K (nextKey K 0 + 1), nextKey K (nextKey K (nextKey K 0 + 1) + 1))
def offOf (V : Flat) : Vec 6 ℤ := fun p => 8 * ((V p % 4096 : ℕ) - 2048)
theorem nearest_eq (V : Flat) : let k := thirdKeys (List.ofFn (keyOf V)); nearest (offOf V) = [placeOf k.1, placeOf k.2.1, placeOf k.2.2] := by
  have rel : (fun p p' : Fin (6 * 256) => decide (16384 - |offOf V p| < 16384 - |offOf V p'| ∨
      16384 - |offOf V p| = 16384 - |offOf V p'| ∧ p ≤ p')) = fun p p' => decide (keyOf V p ≤ keyOf V p') := by
    funext p p'; have := p.isLt; have := p'.isLt
    rw [decide_eq_decide]; simp only [offOf, keyOf, Fin.le_def, abs_eq_max_neg]; omega
  have back (p) : placeOf (keyOf V p) = p := Fin.ext (by have := p.isLt; simp only [placeOf, keyOf, Fin.val_ofNat]; omega)
  have perm := List.mergeSort_perm (List.finRange (6 * 256)) fun p p' => decide (keyOf V p ≤ keyOf V p')
  have le := List.pairwise_mergeSort (le := fun p p' => decide (keyOf V p ≤ keyOf V p')) (by simp only [decide_eq_true_eq]; omega)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.finRange (6 * 256))
  have len := perm.length_eq
  rw [nearest, rel]
  generalize List.mergeSort _ _ = L at *
  have lt : L.Pairwise fun p p' => keyOf V p < keyOf V p' :=
    (le.and (perm.nodup_iff.2 (List.nodup_finRange _))).imp fun ⟨g, g'⟩ =>
      lt_of_le_of_ne (of_decide_eq_true g) fun e => g' ((back _).symm.trans (e ▸ back _))
  have small (p) : keyOf V p ≤ 2 ^ 23 := by have := p.isLt; unfold keyOf; omega
  rw [List.length_finRange] at len
  have step (i j) (hi : i < L.length) (hj : j < L.length) := List.pairwise_iff_getElem.1 lt i j hi hj
  have e0 := sorted_next perm lt small (j := 0) (b := 0) (by omega) (by omega) (by omega)
  have e1 := sorted_next perm lt small (j := 1) (b := keyOf V L[0] + 1) (by omega) (step _ _ _ _ (by omega)) fun i e => by
    obtain rfl : i = 0 := by omega
    omega
  have e2 := sorted_next perm lt small (j := 2) (b := keyOf V L[1] + 1) (by omega) (step _ _ _ _ (by omega)) fun i e => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [(step _ _ _ _ (by omega)).trans (Nat.lt_succ_self _), Nat.lt_succ_self _]
  simp only [thirdKeys, e0, e1, e2, back]
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ := L <;> first | rfl | simp at len
def setIf (f : Flat) (b : Bool) (p : Fin (6 * 256)) (y : ℕ) : Flat := if b then Function.update f p y else f
def mix (f g : Flat) (p : Fin (6 * 256) × Fin (6 * 256) × Fin (6 * 256)) (m : Fin 8) : Flat :=
  setIf (setIf (setIf f (m.val.testBit 0) p.1 (g p.1)) (m.val.testBit 1) p.2.1 (g p.2.1)) (m.val.testBit 2) p.2.2 (g p.2.2)
theorem mix_eq (f g : Flat) (p m x) :
    mix f g p m x = if ∃ e : Fin 3, m.val.testBit e ∧ [p.1, p.2.1, p.2.2][e.val]? = some x then g x else f x := by
  simp only [mix, setIf, Fin.exists_fin_succ, Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq, IsEmpty.exists_iff, or_false, zero_add, Nat.reduceAdd]
  cases m.val.testBit 0 <;> cases m.val.testBit 1 <;> cases m.val.testBit 2 <;>
    simp [Function.update_apply, eq_comm (a := x)] <;> grind
def highOf (V : Flat) : Flat := fun p => V p / 2 ^ 12
def highAlt (V : Flat) : Flat := fun p => (V p / 2 ^ 12 + if 2048 ≤ V p % 2 ^ 12 then 1 else 15) % 2 ^ 4
def lowOf (V : Flat) : Flat := fun p => V p % 2 ^ 12 * 2 ^ 3 + 49152
def lowAlt (V : Flat) : Flat := fun p => V p % 2 ^ 12 * 2 ^ 3 + if 2048 ≤ V p % 2 ^ 12 then 16384 else 81920
def placesOf (V : Flat) := let k := thirdKeys (List.ofFn (keyOf V)); (placeOf k.1, placeOf k.2.1, placeOf k.2.2)
def gridsOf (A : Mat) (W : Vec 6 Fq) : Grid × Grid × Grid :=
  (gridOf fun i k => W (finProdFinEquiv (i, k)), gridOf fun i k => A i 0 k, gridOf fun i k => A i 1 k)
theorem cell_at (V : Flat) (p : Fin (6 * 256)) (lt : V p < 2 ^ 16) (P : Prop) {d d' : Decidable P} :
    let s : ℤ := @ite _ P d (if 0 ≤ offOf V p then 1 else -1) 0
    ((V p / 4096 : ℕ) + s : ZMod 16).val = @ite _ P d' (highAlt V p) (highOf V p) ∧
      offOf V p - 32768 * s + 65536 = (@ite _ P d' (lowAlt V p) (lowOf V p) : ℕ) := by
  have iff : (0 : ℤ) ≤ 8 * ((V p % 4096 : ℕ) - 2048) ↔ 2048 ≤ V p % 2 ^ 12 := by omega
  simp only [offOf, highOf, highAlt, lowOf, lowAlt, iff]
  generalize V p = x at *
  split_ifs with g g' <;> refine ⟨?_, by omega⟩
  · rw [Int.cast_one, ← Nat.cast_succ, ZMod.val_natCast]; omega
  · rw [show ((-1 : ℤ) : ZMod 16) = (15 : ℕ) by decide, ← Nat.cast_add, ZMod.val_natCast]; omega
  · rw [Int.cast_zero, add_zero, ZMod.val_natCast]; omega
def cellsFrom (κ : Fin 4096) (V : Flat) : Cells := ⟨κ, fun m p => (V p / 4096 : ℕ) + Rime.flip (nearest (offOf V)) (offOf V) m p,
  fun m p => offOf V p - 32768 * Rime.flip (nearest (offOf V)) (offOf V) m p⟩
theorem cells_from (κ : Fin 4096) (V : Flat) : (let v := Vector.ofFn V
    let off : Vec 6 ℤ := fun p => 8 * ((v[p] % 4096 : ℕ) - 2048)
    let near := nearest off
    (⟨κ, fun m p => (v[p] / 4096 : ℕ) + Rime.flip near off m p, fun m p => off p - 32768 * Rime.flip near off m p⟩ : Cells)) =
    cellsFrom κ V := by
  have e (p : Fin (6 * 256)) : (Vector.ofFn V)[p] = V p := by simp
  simp only [e]; rfl
theorem values_eq {P : Phases} {W A₀ A₁ : Grid} (hW : Shows W (P.w[·])) (h₀ : Shows A₀ (P.a0[·])) (h₁ : Shows A₁ (P.a1[·])) (κ : Fin 4096) :
    (fun p => (P.a κ p + P.b κ p + 2048).val) = valuesOf W A₀ A₁ (512 - κ / 2 ^ 9) (512 - κ % 2 ^ 9) := funext fun p => by
  have := κ.isLt
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Phases.a, Phases.b, h₀.turn (show κ.val % 512 < 512 by omega), h₁.turn (show κ.val / 512 < 512 by omega), ← (hW i k).2,
    valuesOf, divNat_pair, modNat_pair]
  exact (congrArg ZMod.val (by push_cast; rfl)).trans (ZMod.val_natCast _ _)
theorem from_eq (κ : Fin 4096) {V : Flat} (lt : ∀ p, V p < 2 ^ 16) (m p) :
    ((cellsFrom κ V).w1 m p).val = mix (highOf V) (highAlt V) (placesOf V) m p ∧
      (cellsFrom κ V).o m p + 65536 = mix (lowOf V) (lowAlt V) (placesOf V) m p := by
  simp only [cellsFrom, mix_eq, Rime.flip, nearest_eq V]
  exact cell_at V p (lt p) _
def bestOf' (r : ℕ) (G : Grid × Grid × Grid) : Fin 4096 :=
  ((List.finRange 4096).argmin (scoreOf (rowsAt (rowOf (scoreAt r)) G.1 G.2.2) fun j k => keysAt G.2.1 (j + k))).getD 0
theorem cells_eq (A : Mat) (hid : ℕ) (W : Vec 6 Fq) : let G := gridsOf A W; let κ := bestOf' (radius hid) G
    cells A hid W = cellsFrom κ (valuesOf G.1 G.2.1 G.2.2 (512 - κ / 2 ^ 9) (512 - κ % 2 ^ 9)) := by
  have e := best_eq (P := phases A W) (shows W) (shows_column A 0) (shows_column A 1) hid
  refine (cells_from _ _).trans ?_
  rw [values_eq (P := phases A W) (shows W) (shows_column A 0) (shows_column A 1), e]
  rfl
end Rime.Counted.Steering.In
