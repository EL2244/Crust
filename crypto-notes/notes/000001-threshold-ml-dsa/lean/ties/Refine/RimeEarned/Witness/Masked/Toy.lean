import Refine.RimeEarned.Witness.Masked.Admit
import Refine.RimeEarned.Witness.Plain.Desk
/-! # Toy functions, a matrix and a file of zeros, and the nonce, at row 5 -/
noncomputable section
namespace Refine.RimeEarned.Masked
open Finset Fips204 Rust RimeCapped Plain
open RimeCapped.Witness (every_of)
open Rime (ascii)
open Rime.Lemmas.Sampler (blk)
set_option maxRecDepth 100000

/-! ## The functions -/
/-- The keys of order are zero at the places to take. The bytes of First set the high bits alone. -/
def keys (i : ℕ) : Fin 256 := if i % 4 = 0 ∧ ¬ taken (i / 4) then 1 else 0
def highs (i : ℕ) : Fin 256 := if 1440 ≤ i ∧ i < 7200 then 255 else 0
def toy : Fns := { Plain.toy with
  shake _ i := ballBytes.getD i 0
  labelled l x := if l = ascii "rime-earned/order" then keys else if l = ascii "rime-earned/draw" ∧ x.getD 80 0 = 1 then highs else 0 }
theorem H_zero {tag : String} (h : tag ∈ ["seeds", "low", "high", "echo", "wait", "fresh", "file", "pick"]) (l n) : toy.H tag l n = Z n := by
  have : ∀ t ∈ ["seeds", "low", "high", "echo", "wait", "fresh", "file", "pick"],
    ascii ("rime-earned/" ++ t) ≠ ascii "rime-earned/order" ∧ ascii ("rime-earned/" ++ t) ≠ ascii "rime-earned/draw" := by decide +kernel
  simp only [Fns.H, toy, (this tag h).1, (this tag h).2, if_false, false_and, first_zero]
theorem H_order (l n) : toy.H "order" l n = first keys n := by
  simp only [Fns.H, toy, show ascii ("rime-earned/" ++ "order") = ascii "rime-earned/order" by decide +kernel, if_true]
theorem echo_zero (b x) : echo toy b x = Z 16 := H_zero (by simp) _ _
theorem wait_zero (b) : wait toy b = Z 16 := H_zero (by simp) _ _
theorem block_zero (k u n l) : toy.block k u n l = Z 136 := first_zero _
theorem stream_eq : ∀ u < 5, ∀ j < 9, ∀ s < 6, ∀ n, toy.stream (Z 64) u j 0 s n = if u = 1 then first highs n else Z n := by
  have : ∀ u < 5, ∀ j < 9, ∀ s < 6, (framed [Z 64, le 1 u, le 2 j, le 2 0, le 1 s]).getD 80 0 = 1 ↔ u = 1 := by decide +kernel
  intro u hu j hj s hs n
  simp only [Fns.stream, Fns.H, toy, show ascii "rime-earned/draw" ≠ ascii "rime-earned/order" by decide +kernel,
    show ascii ("rime-earned/" ++ "draw") = ascii "rime-earned/draw" by decide +kernel, if_false, true_and, this u hu j hj s hs]
  split
  · rfl
  · exact first_zero n
/-- The value of each candidate, and each coefficient of a nonce. -/
def value : Bytes := ballBytes.take 48
def Y : ℤ := -20566
theorem shake_eq (x : Bytes) : first (toy.shake x) 48 = value := show first (ballBytes.getD · 0) 48 = _ by decide +kernel
theorem fit_eq : fit toy five value = some chal := by
  rw [fit, show short toy five value = some chal from ball_eq]; exact Option.filter_eq_some_iff.2 ⟨rfl, by simpa using passes⟩

/-! ## What the run asks of a row and of a key -/
structure Fair (ρ : Row) : Prop where
  (kind : ρ.kind = .pieces) (K : ρ.K = 9) (D : ρ.D = 19) (C : ρ.C = 304) (ng : ρ.ng = 10) (nl : ρ.nl = 2048) (m : ρ.m = 34)
  (l : ρ.l = 5) (k : ρ.k = 6) (nP : ρ.nP = 1536) (nR : ρ.nR = 170) (hash : ρ.P.lambda / 4 = 48) (words : 900 ≤ ρ.words)
  (den : (2 ^ 45 * ρ.lm * ρ.den ^ 2 : ℤ).toNat ⌈/⌉ ρ.den ^ 2 = 2 ^ 45 * ρ.lm)
  (lanes : ∀ g < 20, Gauss.tied 20 (fun x => decide (180 ≤ x ∧ x < 900)) (blk (2 ^ 40) ρ.b1) g = false ∧
    Gauss.lane 20 (fun x => decide (180 ≤ x ∧ x < 900)) (blk (2 ^ 40) ρ.b1) g (fun _ => false) = Y)
  (round : ρ.wide.coarse.round 0 0 = some 0 ∧ ρ.coarse.round 0 0 = some 0) (finer : ρ.finerAt 0 0 0 = some (0, 0))
  (low : 0 < most ρ.L0 ∧ 2304 ≤ room ρ.L0 2304 ∧ 0 < most ρ.L ∧ 11520 ≤ room ρ.L 11520) (high : 0 < most ρ.L'' ∧ 1530 ≤ room ρ.L'' 1530)
  (gain : ρ.dA / 2 / ρ.dA % ρ.L = 0)
  (rough : ((Int.bmod (ρ.L / 2 / ρ.L + RimeCapped.Group.phase 0 + RimeCapped.Group.phase 0 : ℕ) 65536).natAbs + 32768 / ρ.L) * ρ.L / 65536 = 0)
  (accepts : (2 ^ 65 * ρ.lm : ℤ) < 2 ^ 87 ∧ 0 < (exp (2 ^ 35 * (2 ^ 65 * ρ.lm : ℤ).toNat) 11 7).2 >>> 31 - 2 ^ 24)
  (fit : fit toy ρ value = some chal) (admits : Admits ρ places chal)
  (centred : tri (6 * (ρ.T * 2 ^ 40 / ρ.bW + 2 ^ 28)).sqrt (G / 2 - |place 0|) = 0)
theorem fair : Fair five := by
  constructor
  case fit => exact fit_eq
  case admits => exact admits
  all_goals decide +kernel
/-- The sums of zero in their two encodings. -/
def coarse (ρ : Row) : Bytes := ρ.encA (zeros 1536)
def fine (ρ : Row) : Bytes := ρ.encB (zeros 170)
/-- The matrix, the name and the key are zero, and the decoders read the sums of zero. -/
structure Bare (g : Group) : Prop extends Fair g.ρ where
  (gid : g.gid = Z 64) (A : g.A = .replicate _ (zero _)) (pk : g.pk = Z 1952)
  (lenA : (coarse g.ρ).length = g.ρ.lenA) (decA : g.ρ.decA (coarse g.ρ) = some (zeros 1536))
  (lenB : (fine g.ρ).length = g.ρ.lenB) (decB : g.ρ.decB (fine g.ρ) = some (zeros 170))
variable {g : Group}

/-! ## The matrix and the file -/
theorem Bare.times (h : Bare g) (v : ℕ → ℤ) : g.A.times v = zero _ := by rw [h.A, Matrix.times, matrixVectorNTT_intt, applied_zero]
def file : File := ⟨⟨Z 64, Z 64, Z 619072, 0⟩, 6⟩
theorem Bare.install (h : Bare g) : install toy g (Z 619072) = .ok file := by
  have e (p : ℕ) : co (pkDecode g.ρ.P g.pk).2[p / 256]! (p % 256) = 0 := by
    rw [h.pk, high_zero]
    by_cases c : p / 256 < g.ρ.P.k <;> simp [co, c, Nat.mod_lt]
    exact Vector.getElem_replicate _
  simp only [RimeEarned.install, need_pos (Z_length _), H_zero (tag := "file") (by simp), h.gid, e, mul_zero, h.k]
  rfl
theorem Bare.image (h : Bare g) (u : ℕ → ℤ) : file.image g u = 0 := funext fun p => by
  rw [File.image, h.times, entries_zero]; rfl
theorem Bare.off (h : Bare g) (e base) : file.off g e base = (RimeCappedLevers.File.lift 0 (e / 512), 0) := by
  have s : sgn 24 ((0 : ℕ) : ℤ) = 0 := by decide
  have c (w p) : file.centre w p = 0 := by
    simp only [RimeCappedLevers.File.centre, RimeCappedLevers.File.y, file, num_Z, s, mul_zero, sum_const_zero]; decide
  have t (e i) : file.turned e i = 0 := by
    simp only [RimeCappedLevers.File.turned, RimeCappedLevers.File.v0, file, num_Z, s, neg_zero, ite_self]
  simp only [File.off, File.centred, c, t, h.image, add_zero]
  rfl

/-! ## The nonce -/
theorem Fair.first {ρ : Row} (h : Fair ρ) : ∃ y, ρ.First (first highs (8 * ρ.words)) = some y ∧ ∀ p < 1280, y p = Y := by
  have w := h.words
  have key := h.lanes
  unfold Row.First
  rw [h.l]
  extract_lets X B
  have eX (i : ℕ) (hi : i < 64) : X i = fun x => decide (180 ≤ x ∧ x < 900) := funext fun x => by
    simp only [X]
    by_cases hx : x < ρ.words
    · rw [num, part_first _ (by omega), List.map_congr_left (g := fun _ => if 180 ≤ x ∧ x < 900 then 255 else 0) fun t ht => by
        rw [List.mem_range] at ht; exact if_congr (by omega) rfl rfl]
      split
      · rw [show number _ = 2 ^ 64 - 1 by decide +kernel, Nat.testBit_two_pow_sub_one]; simp [*]
      · rw [show number _ = 0 by decide +kernel]; simp only [Nat.zero_testBit, Bool.and_false]; simp only [*, decide_false]
    · simp only [hx, decide_false, Bool.false_and]; exact (decide_eq_false (by omega)).symm
  change ∀ g < 20, Gauss.tied _ _ B g = false ∧ Gauss.lane _ _ B g _ = Y at key
  clear_value X B
  have f : Gauss.fails 5 0 X B B = false := List.any_eq_false.2 fun i hi => by
    rw [eX i (List.mem_range.1 hi), List.filter_eq_nil_iff.2 fun g hg => by
      rw [ite_self, Bool.not_eq_true]; exact (key g (List.mem_range.1 hg)).1]
    decide
  refine ⟨_, if_neg (by rw [f]; decide), fun p hp => ?_⟩
  have e := eX (p % 256 % 64) (Nat.mod_lt _ (by norm_num))
  rw [Gauss.first, e, ← (key (4 * (p / 256) + p % 256 / 64) (by omega)).2]
  congr 1; funext r
  exact decide_eq_false (by omega)
/-- The nonce of each party in each attempt. -/
def Flat (x : Nonce) : Prop := (∀ p < 1280, x.y p = Y) ∧ ∀ p < 1536, x.k p = 0 ∧ x.n p = 0
theorem Bare.nonce (h : Bare g) {j : ℕ} (hj : j < 9) : ∃ x, nonce toy g.ρ g.A (Z 64) j = some x ∧ Flat x := by
  obtain ⟨y, hy, ey⟩ := h.first
  have r (p : ℕ) (hp : p < 1536) : (g.ρ.grid p).coarse.round (entries (g.A.times y) p)
      (num (toy.stream (Z 64) 2 j 0 (p / 256) 3072) (12 * (p % 256)) 12) = some 0 := by
    rw [h.times, entries_zero, stream_eq 2 (by norm_num) j hj _ (by omega), if_neg (by norm_num), num_Z, RimeCappedLevers.Row.grid]
    split
    exacts [h.round.1, h.round.2]
  have e := every_of (n := g.ρ.nP) fun p hp => Option.isSome_of_eq_some (r p (h.nP ▸ hp))
  have first_found {α : Type} (f : ℕ → Option α) (n : ℕ) (x : α) (h : f 0 = some x) : (List.range (n + 1)).findSome? f = some x := by
    rw [List.range_succ_eq_map, List.findSome?_cons, h]
  generalize hk : (fun i => ((g.ρ.grid i).coarse.round (entries (g.A.times y) i)
    (num (toy.stream (Z 64) 2 j 0 (i / 256) 3072) (12 * (i % 256)) 12)).getD default) = k at e
  refine ⟨⟨y, k, fun p => (g.ρ.grid p).gA (k p) - entries (g.A.times y) p⟩, first_found _ 1023 _ ?_, ey, fun p hp => ?_⟩
  · exact draw_of (by rw [stream_eq 1 (by norm_num) j hj 0 (by norm_num), if_pos rfl, hy]) e
  · have : k p = 0 := by rw [← hk]; simp only [r p hp, Option.getD_some]
    simp [this, h.times, entries_zero, RimeCapped.Row.gA]
end Refine.RimeEarned.Masked
