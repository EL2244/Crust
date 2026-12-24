import Refine.Glaze.Witness.Reach.Prove
import Refine.Glaze.Proof.Nonce
import Refine.Glaze.Proof.Game.Laws.Loops
/-! # A tape that gives a small nonce -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
open Rime.Lemmas.Sampler (blk)
/-- The bytes of a string of the sampler. -/
def octet (j : ℕ) : Fin 256 := if 50 ≤ j ∧ j < 247 ∨ 286 ≤ j then 255 else 0
def pat (p : ℕ) : Bool := decide (400 ≤ p ∧ p < 1976 ∨ 2288 ≤ p ∧ p < 5440)
/-- 48 zeros, and 64 such strings. -/
def tapeAt (n : ℕ) : Fin 256 := if n < 48 then 0 else octet ((n - 48) % 680)
def v₁ : ℕ × ℕ := (115000 ^ 2 - 256 * 8, 8)
def v₂ : ℕ × ℕ := (12 * 20500 ^ 2 - 8 * 8184 ^ 2 - 256 * (12 * 8), 12 * 8)
theorem lanes₁ : ∀ g < 20, Gauss.tied 44 pat (blk v₁.1 v₁.2) g = false ∧
    Gauss.lane 44 pat (blk v₁.1 v₁.2) g (fun r => pat (48 * 44 + 177 + 20 * r + g)) = 8794 := by decide +kernel
theorem lanes₂ : ∀ g < 24, Gauss.tied 44 pat (blk v₂.1 v₂.2) (20 + g) = false ∧ Gauss.lane 44 pat (blk v₂.1 v₂.2) (20 + g)
    (fun r => pat (48 * 44 + 177 + 20 * (blk v₁.1 v₁.2).m.sum + 24 * r + g)) = 2442 := by decide +kernel
theorem bit_tape {F : Flow} (h : ∀ n < 43568, F n = tapeAt n) {i : ℕ} (hi : i < 64) : Nonce.bit 5 (read F 48 43520) i = pat := by
  funext p
  unfold Nonce.bit pat
  by_cases c : p < 5440
  swap; · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  have l : 136 * 5 * i + p / 8 < 43520 := by omega
  rw [decide_eq_true (by omega), Bool.true_and, getElem!_pos _ _ (by rw [Honest.read_length]; exact l)]
  simp only [Mldsa.read, List.getElem_ofFn]
  rw [h _ (by omega), tapeAt, if_neg (by omega), show (48 + (136 * 5 * i + p / 8) - 48) % 680 = p / 8 by omega, octet]
  split
  · rw [decide_eq_true (by omega)]
    have : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    generalize p % 8 = e at this
    interval_cases e <;> rfl
  · rw [decide_eq_false (by omega)]; simp
/-- The values of the draw. -/
def level (j : ℕ) : ℤ := if j < 5 then 8794 else 2442
theorem draw_tape {F : Flow} (h : ∀ n < 43568, F n = tapeAt n) (x D) : Nonce.draw 5 6 ⟨x, D, 0, 0, v₁, v₂, v₂⟩ F 48 =
    some ((List.range 11).map fun j => Vector.ofFn fun _ => level j, 43568) := by
  have lt (c : Fin 256) : c.val % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have no : Gauss.fails 5 6 (Nonce.bit 5 (read F 48 43520)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = false := by
    rw [Gauss.fails, List.any_eq_false]
    intro i hi
    rw [bit_tape h (List.mem_range.1 hi), List.filter_eq_nil_iff.2 fun g hg => ?_]
    · simp
    have := List.mem_range.1 hg
    split
    · rw [(lanes₁ g (by omega)).1]; simp
    · obtain ⟨e, rfl⟩ : ∃ e, g = 20 + e := ⟨g - 20, by omega⟩
      rw [(lanes₂ e (by omega)).1]; simp
  rw [Nonce.draw, Nonce.draw₂, firstKept_step]
  dsimp only
  rw [show (5 + 6) / 2 = 5 from rfl, show 64 * 5 * 136 = 43520 from rfl, no]
  simp only [Bool.false_eq_true, if_false, Option.elim_some, Option.bind_eq_bind, Option.bind_some, if_true, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq, and_true]
  refine List.map_congr_left fun j hj => congrArg _ (funext fun c => ?_)
  have := List.mem_range.1 hj
  have := c.isLt
  unfold level
  split
  · rw [Gauss.first, bit_tape h (lt c)]; exact (lanes₁ _ (by omega)).2
  · rw [Gauss.second, bit_tape h (lt c)]; exact (lanes₂ _ (by omega)).2
theorem product_zero (b : R) (i : Fin 256) : (Mldsa.intProduct (Vector.ofFn fun _ => 0) b)[i] = 0 := by
  rw [show (Mldsa.intProduct (Vector.ofFn fun _ => 0) b)[i] = _ from product_fn _ b i]
  simp [JointTest.polyMul, fn]
theorem centres_plain (x D g) (n : List R) (j) (hj : j < 11) (e) (he : e < 256) :
    roundedUp ((Nonce.centres 5 6 ⟨x, D, 0, 0, v₁, v₂, v₂⟩ g n)[j]!)[e]! 64 = (n[j]!)[e]! := by
  have z : Nonce.shift 5 6 ⟨x, D, 0, 0, v₁, v₂, v₂⟩ g n = Vector.ofFn fun _ => 0 := by
    have w (b : R) (i : Fin 256) : (Nonce.wide 0 b)[i] = 0 := by simp [Nonce.wide, show rounded 0 96 = 0 by decide]
    unfold Nonce.shift
    simp only [w]
    rfl
  rw [Nonce.centres, z, getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map, List.getElem_range, getElem!_pos _ e he,
    Vector.getElem_ofFn, product_zero, getElem!_pos _ e he]
  simp only [roundedUp, Fin.getElem_fin]
  omega
/-- The nonce lies within 224 of the draw. -/
def Near₅ (y : List R) : Prop := ∀ j < 11, ∀ e < 256, |(y[j]!)[e]! - level j| ≤ 224
theorem image_near {A} {k : Public} (hA : SameMatrix A k) (h0 : k.1.2 = 0) {y} (h : Near₅ y) :
    Nonce.image A y = List.ofFn fun x : Fin (6 * 256) => ((y[5 + x.val / 256]!)[x.val % 256]!).toNat := by
  have e1 : Fips204.toVec (.ofFn fun j : Fin 5 => y[j.val]!) = (pairOf y).1 := funext fun x => by
    rw [pairOf]; dsimp only; rw [getElem!_pos (c := y[x.val / 256]!) _ (Nat.mod_lt _ (by norm_num))]; simp [Fips204.toVec]
  have e2 : Fips204.toVec (.ofFn fun j : Fin 6 => y[5 + j.val]!) = (pairOf y).2 := funext fun x => by
    rw [pairOf]; dsimp only; rw [getElem!_pos (c := y[5 + x.val / 256]!) _ (Nat.mod_lt _ (by norm_num))]; simp [Fips204.toVec]
  have im : Nonce.image A y = List.ofFn fun x => (Common.image k.1.2 (pairOf y) x).val := by
    rw [Nonce.image, flat_list, Fips204.matrixVectorNTT_intt, Fips204.toVec_eq, Fips204.flat_add, Fips204.flat_modq,
      ← Fips204.toVec_eq, ← Fips204.toVec_eq, ← Fips204.app_toMat, e1, e2, same_matrix hA]
    rfl
  rw [im, h0]
  refine congrArg _ (funext fun x => ?_)
  have := abs_le.1 (h (5 + x.val / 256) (by omega) (x.val % 256) (by omega))
  rw [level, if_neg (by omega)] at this
  have e : Common.image 0 (pairOf y) x = (((y[5 + x.val / 256]!)[x.val % 256]! : ℤ) : Fq) := by
    simp [Common.image, Common.Mat.app, Common.ringMul, Common.modq, pairOf]
  rw [e, ← Int.natCast_inj, ZMod.val_intCast, Int.toNat_of_nonneg (by omega), Int.emod_eq_of_lt (by omega) (by show _ < ((8380417 : ℕ) : ℤ); omega)]
theorem build_tape {F : Flow} (h : ∀ n < 43568, F n = tapeAt n) {A} {k : Public} (hA : SameMatrix A k) (h0 : k.1.2 = 0) {x D g y j}
    (e : Nonce.build (l := 5) (k := 6) ⟨x, D, 0, 0, v₁, v₂, v₂⟩ A 8184 g F 48 = some (y, j)) :
    Near₅ y.y ∧ ∀ n : ℕ, y.cells[n]! = 0 := by
  rw [Nonce.build, retry_eq] at e
  obtain ⟨⟨a, i⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rw [Nonce.attempt, draw_tape h] at e1
  obtain ⟨_, e0, e1⟩ := Option.bind_eq_some_iff.1 e1
  obtain rfl := Option.some.inj e0
  obtain ⟨⟨z, i'⟩, e2, e1⟩ := Option.bind_eq_some_iff.1 e1
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e1)
  have near : Near₅ z := fun j hj c hc => by
    have := (Nonce.roundAll_mem e2).2.1 j (by simpa [Nonce.centres] using hj) c hc
    rwa [centres_plain _ _ _ _ j hj c hc, getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map, List.getElem_range,
      getElem!_pos (Vector.ofFn _) c hc, Vector.getElem_ofFn] at this
  have low (v) (hv : v ∈ Nonce.image A z) : v < 8184 := by
    rw [image_near hA h0 near] at hv
    obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hv
    have := abs_le.1 (near (5 + x.val / 256) (by omega) (x.val % 256) (by omega))
    rw [level, if_neg (by omega)] at this
    omega
  rw [if_pos fun c => absurd (low _ c) (by norm_num)] at e
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨near, fun n => ?_⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map]
  rcases c : (Nonce.image A z)[n]? with _ | v
  · rfl
  · exact Nat.div_eq_of_lt (low v (List.mem_of_getElem? c))
end Relay

end Refine.Glaze.Play
