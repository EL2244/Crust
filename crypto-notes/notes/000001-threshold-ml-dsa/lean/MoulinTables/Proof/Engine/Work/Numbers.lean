import MoulinTables.Statement.Engine.Work
import MoulinTables.Proof.Engine.Digest.Sum
import MoulinTables.Proof.Engine.Opened.Figures
import MoulinTables.Proof.Engine.Opened.Solvers

/-! # The terms of the bounds in one count of work -/
noncomputable section
set_option exponentiation.threshold 1000
namespace MoulinTables.Work
open Finset Common SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open MoulinCores (bits)
open MoulinCores.Join
variable {W : ℕ} (hW : W ≤ 2 ^ 208)

include hW in
theorem mul_le {x y u v : ℝ} (hx : x ≤ u * W) (hy : y ≤ v * W) (y₀ : 0 ≤ y) (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) : x * y ≤ u * v * 2 ^ 208 * W := by
  have w : (W : ℝ) ≤ 2 ^ 208 := by exact_mod_cast hW
  calc _ ≤ u * W * (v * W) := mul_le_mul hx hy y₀ (by positivity)
    _ = u * v * W * W := by ring
    _ ≤ _ := by gcongr
include hW in
theorem sq_le {x u : ℝ} (hx : x ≤ u * W) (x₀ : 0 ≤ x) (u₀ : 0 ≤ u) : x ^ 2 ≤ u * u * 2 ^ 208 * W := sq x ▸ mul_le hW hx hx x₀ u₀ u₀

include hW in
/-- The terms behind the factors, for counts that are multiples of `W`. -/
theorem behind {N Q h m n u v t : ℕ} (hN : N ≤ 25) (r : Row) {ε x y a e o o' : ℝ} (hε : ε ≤ bits 256) (hh : h ≤ u * W) (hm : m + 1 ≤ v * W) (hn : n ≤ t * W) (end' : x ≤ y)
    (ho : 1.002 * (2 * t / 2 ^ 256 + v / 2 ^ 333 + (u + 2 ^ 18 * v) * v * 2 ^ 208 / 2 ^ 490) ≤ o) (ho' : ((u : ℝ) + 2 ^ 18 * v) * (u + 2 ^ 18 * v) * 2 ^ 208 / 2 ^ 512 ≤ o') :
    factors N * (2 * n * ε + r.floor Q h m + 2 ^ e * max (x + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512) (bits a)) ≤
      (bits 216 + 1.002 * (2 * Q * bits r.farBits)) + W * o + 1.002 * 2 ^ e * max (y + W * o') (bits a) := by
  have h₁ : (h : ℝ) ≤ u * W := by exact_mod_cast hh
  have m₁ : (m : ℝ) + 1 ≤ v * W := by exact_mod_cast hm
  have n₁ : (n : ℝ) ≤ t * W := by exact_mod_cast hn
  have s : (h : ℝ) + 2 ^ 18 * (m + 1) ≤ (u + 2 ^ 18 * v) * W := by linarith
  have q₁ := mul_le hW s m₁ (by positivity) (by positivity) (by positivity)
  have q₂ := sq_le hW s (by positivity) (by positivity)
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have far : 0 ≤ 2 * (Q : ℝ) * bits r.farBits := by have := bits_pos r.farBits; positivity
  have e₁ : 2 * n * ε ≤ 2 * t / 2 ^ 256 * W := (mul_le_mul_of_nonneg_left (hε.trans_eq (bits_ofNat 256)) (by positivity)).trans (by linarith)
  have o₁ := mul_le_mul_of_nonneg_left ho w
  have o₂ := mul_le_mul_of_nonneg_left ho' w
  have c : max (x + ((h : ℝ) + 2 ^ 18 * (m + 1)) ^ 2 * bits 512) (bits a) ≤ max (y + W * o') (bits a) := max_le_max_right _ (by rw [bits_ofNat 512]; linarith)
  have p₀ : (0 : ℝ) ≤ 2 ^ e := by positivity
  have p₁ := mul_le_mul_of_nonneg_left c p₀
  have p₂ : 0 ≤ 2 ^ e * max (y + W * o') (bits a) := mul_nonneg p₀ (le_max_of_le_right (bits_pos a).le)
  have f : r.floor Q h m ≤ 1 / 2 ^ 217 + 1 / 2 ^ 299 + (v / 2 ^ 333 + (u + 2 ^ 18 * v) * v * 2 ^ 208 / 2 ^ 490) * W + 2 * Q * bits r.farBits := by
    simp only [Row.floor, bits_ofNat 217, bits_ofNat 299, bits_ofNat 333, bits_ofNat 490]; linarith
  obtain ⟨f₀, f₁⟩ := factors_le hN
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e₁ f) p₁) f₀).trans
    ((mul_le_mul_of_nonneg_right (f₁.trans (by norm_num : (1.00181 : ℝ) ≤ 1.002)) (by positivity)).trans ?_)
  rw [bits_ofNat 216]; norm_num at o₁ ⊢; linarith

include hW in
/-- The error of the engine. -/
theorem engine {N : ℕ} (hN : N ≤ 25) {k₁ k₂ k₃ : ℕ} (h₁ : 2 ^ 256 ≤ k₁) (h₂ : 2 ^ 256 ≤ k₂) (h₃ : 2 ^ 256 ≤ k₃) :
    3 * (((N + 3) * (W + 2 * W) + W : ℕ) : ℝ) ^ 2 / (2 ^ 512 : ℕ) + W * (1 / (2 ^ 256 : ℕ) + 1 / (2 ^ 256 : ℕ)) + (W + 2 * W : ℕ) * (14 * (1 / k₁ + 1 / k₂ + 1 / k₃)) ≤ W * (1 / 2 ^ 248) := by
  have i {k : ℕ} (h : 2 ^ 256 ≤ k) : (1 : ℝ) / k ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  have a := sq_le hW (x := ((N + 3) * (W + 2 * W) + W : ℕ)) (u := 85) (by exact_mod_cast (by nlinarith : (N + 3) * (W + 2 * W) + W ≤ 85 * W)) (by positivity) (by norm_num)
  have b : ((W + 2 * W : ℕ) : ℝ) * (14 * (1 / k₁ + 1 / k₂ + 1 / k₃)) ≤ (W + 2 * W : ℕ) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 2 ^ 256)) := by
    have := i h₁; have := i h₂; have := i h₃; gcongr
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  generalize (((N + 3) * (W + 2 * W) + W : ℕ) : ℝ) ^ 2 = x at a ⊢
  push_cast at b ⊢; linarith

variable (low : 2 ^ 128 ≤ W)
include hW low in
/-- `Opened.Figures` at `W` calls of `H'` and of `F`. -/
theorem figures {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) (z : Specified.Sizes) (b p n m : ℕ) (hH : Fintype.card G.H ≤ 25) (hS : Fintype.card G.Sets ≤ 2 ^ 23)
    (deep : G.deep = 0) (width : X.width ≤ 27) (rowed : #X.rowed ≤ 3) (res : ∀ c ∈ X.rowed, 2 ^ 256 ≤ residues (G.ring c).Λ) (dg : Fintype.card G.Dg = 2 ^ 512)
    (fresh : Fintype.card V.Y.Fresh = 2 ^ 512) (key : Fintype.card V.S.Key = 2 ^ 256) (mac : Fintype.card G.Mac = 2 ^ 256) (fam : #G.family ≤ 2 ^ 16) (k : z.k = 2 ^ 256)
    (link : z.link = 0) (apart : z.apart ≤ 1) (most : z.most ≤ 4) (first : V.Y.first.keys ≤ 2) (hb : b ≤ 2 ^ 32) (δ : z.δ ≤ 1 / 2 ^ 247) (η : z.η ≤ 1 / 2 ^ 260)
    (hp : p ≤ W) (hn : n ≤ W) (hm : m ≤ 2 ^ 100) : V.error X z b p n m ≤ W * (1.01 / 2 ^ 236) := by
  have step : (G.perStep : ℝ) ≤ 2 ^ 21 := by exact_mod_cast perStep_le G hH fam
  have per : X.perCall ≤ 14 * (3 / 2 ^ 256) := by
    refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ (1 / 2 ^ 256) fun c hc => ?_).trans ?_) (by norm_num)
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast res c hc)
    · rw [nsmul_eq_mul, mul_one_div]; gcongr; exact_mod_cast rowed
  have per0 : 0 ≤ X.perCall := by unfold Profile.perCall; positivity
  let c : ℕ := 0 + p + m + 2 * m
  have hc : c ≤ 2 * W := by omega
  have calls : Counts.calls ⟨0 + p + m, m, m, m, m⟩ G = c := by simp [Counts.calls, deep, parts, c]
  have all : Counts.all ⟨0 + p + m, m, m, m, m⟩ X ≤ 60 * W := by
    have := Nat.mul_le_mul (show 1 + X.width ≤ 28 by omega) hc
    simp only [Counts.all, calls]; omega
  have keys : (1 + V.Y.first.keys + 3 * z.most * Fintype.card G.Sets) * (0 + p + m + m + m) ≤ 2 ^ 28 * W := by
    have := Nat.mul_le_mul (show 3 * z.most ≤ 12 by omega) hS
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 27 by omega) (show _ ≤ 2 * W by omega)).trans_eq (by ring)
  have lays : n + m + Fintype.card G.Sets * m ≤ W + 2 ^ 124 := by
    have := Nat.mul_le_mul hS hm; omega
  have units : (1 + b) * (0 + p + 2 * m + m) + m + n + (z.most + b) * (n + m + Fintype.card G.Sets * m) ≤ 2 ^ 34 * W := by
    have := Nat.mul_le_mul (show 1 + b ≤ 2 ^ 32 + 1 by omega) (show 0 + p + 2 * m + m ≤ W + 2 ^ 102 by omega)
    have := Nat.mul_le_mul (show z.most + b ≤ 2 ^ 32 + 4 by omega) lays
    omega
  have w : (2 : ℝ) ^ 128 ≤ W := by exact_mod_cast low
  have c' : (c : ℝ) ≤ 2 * W := by exact_mod_cast hc
  have m' : (m : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hm
  have n' : (n : ℝ) ≤ W := by exact_mod_cast hn
  have t1 := sq_le hW (x := (Counts.all ⟨0 + p + m, m, m, m, m⟩ X : ℕ)) (u := 60) (by exact_mod_cast all) (by positivity) (by norm_num)
  have t3 : (c : ℝ) * X.perCall ≤ 2 * W * (14 * (3 / 2 ^ 256)) := by gcongr
  have t4 : (G.perStep : ℝ) * m * z.δ ≤ 2 ^ 21 * 2 ^ 100 * (1 / 2 ^ 247) := (mul_le_mul_of_nonneg_left δ (by positivity)).trans (by gcongr)
  have t5 : (z.apart : ℝ) * (c : ℝ) ^ 2 ≤ 1 * (2 * 2 * 2 ^ 208 * W) :=
    mul_le_mul (by exact_mod_cast apart) (sq_le hW c' (by positivity) (by norm_num)) (by positivity) (by norm_num)
  have t6 : 2 * (c : ℝ) * z.η ≤ 2 * (2 * W) * (1 / 2 ^ 260) := (mul_le_mul_of_nonneg_left η (by positivity)).trans (by gcongr)
  have t7 : (m : ℝ) * (p + m) ≤ 2 ^ 100 * (2 * W) := by gcongr; exact_mod_cast (by omega : p + m ≤ 2 * W)
  have t8 := sq_le hW (x := (1 + V.Y.first.keys + 3 * z.most * Fintype.card G.Sets) * (((0 + p + m : ℕ) : ℝ) + m + m)) (u := 2 ^ 28) (by exact_mod_cast keys) (by positivity) (by norm_num)
  have t10 := sq_le hW (x := ((1 + b) * (0 + p + 2 * m + m) + m + n + (z.most + b) * (n + m + Fintype.card G.Sets * m) : ℕ)) (u := 2 ^ 34) (by exact_mod_cast units)
    (by positivity) (by norm_num)
  have t11 : ((n + m + Fintype.card G.Sets * m : ℕ) : ℝ) * z.δ ≤ 2 * W * (1 / 2 ^ 247) :=
    (mul_le_mul_of_nonneg_left δ (by positivity)).trans (by gcongr; exact_mod_cast (by omega : n + m + Fintype.card G.Sets * m ≤ 2 * W))
  simp only [Build.error, price, bound, readCost, Opened.cost, calls, dg, fresh, key, mac, k, link, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
  linarith

include hW in
/-- Digests and layers. -/
theorem layers {N q r m : ℕ} {δ : ℝ} (hN : N ≤ 25) (hδ : δ ≤ 1 / 2 ^ 260) (hq : q ≤ W) (hr : r ≤ W) (hm : m ≤ W) : ((r + 2 ^ 16 * m : ℕ) : ℝ) ^ 2 / (2 ^ 512 : ℕ) +
    ((q + r : ℕ) / (2 ^ 256 : ℕ) + (q + r : ℕ) / (2 ^ 384 : ℕ) + ((q + r : ℕ) + (m + r : ℕ)) * (m + r : ℕ) / (2 ^ 512 : ℕ) + (N + 1) * (m + r : ℕ) * δ) ≤ W * (1 / 2 ^ 253) := by
  have a := sq_le hW (x := (r + 2 ^ 16 * m : ℕ)) (u := 2 ^ 17) (by exact_mod_cast (by omega : r + 2 ^ 16 * m ≤ 2 ^ 17 * W)) (by positivity) (by norm_num)
  have b : ((q + r : ℕ) : ℝ) ≤ 2 * W := by exact_mod_cast (by omega : q + r ≤ 2 * W)
  have c : ((m + r : ℕ) : ℝ) ≤ 2 * W := by exact_mod_cast (by omega : m + r ≤ 2 * W)
  have d := mul_le hW (x := (q + r : ℕ) + (m + r : ℕ)) (u := 4) (by linarith) c (by positivity) (by norm_num) (by norm_num)
  have n : (N : ℝ) ≤ 25 := by exact_mod_cast hN
  have e : ((N : ℝ) + 1) * (m + r : ℕ) * δ ≤ (25 + 1) * (2 * W) * (1 / 2 ^ 260) := (mul_le_mul_of_nonneg_left hδ (by positivity)).trans (by gcongr)
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  generalize ((r + 2 ^ 16 * m : ℕ) : ℝ) ^ 2 = x at a ⊢
  generalize (((q + r : ℕ) : ℝ) + (m + r : ℕ)) * (m + r : ℕ) = y at d ⊢
  generalize ((N : ℝ) + 1) * (m + r : ℕ) * δ = z at e ⊢
  generalize ((q + r : ℕ) : ℝ) = u at b ⊢
  norm_num at a d e ⊢; linarith

include low in
/-- The terms of the set-up. -/
theorem setup {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) (A : V.Game Prop) (d e : ℕ) (hK : Fintype.card V.P.K = 2 ^ 256) (hD : Fintype.card V.P.Dg = 2 ^ 512)
    (hI : Fintype.card V.P.Id ≤ 2 ^ 64) (hH : Fintype.card V.P.H ≤ 32) (h : V.O.Worked d e W) :
    V.terms X A d e ≤ overF V.S V.P (fun f => V.O.solvers (above V.T X V.I f (A.at f)) d) + V.O.rest + W * (1 / 2 ^ 254) := by
  obtain ⟨Y, S, P, T, I, beside, O⟩ := V
  rw [add_assoc]
  refine (overF_mono fun f => ?_).trans_eq ((overF_add ..).trans (congrArg _ (overF_const _)))
  have w : (2 : ℝ) ^ 128 ≤ W := by exact_mod_cast low
  cases O with
  | kem K D =>
    obtain ⟨fresh, fail, hd, he⟩ := h
    have a := (Setup.atSize P K (Setup.Setting.unhedged D ((above T X I f (A.at f)).via (Setup.Setting.reorder D))) 0 hK hD hI hH fail (Nat.zero_le _)).le
    have i : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hI
    have j : (e : ℝ) ≤ W := by exact_mod_cast he
    have l : (d : ℝ) ≤ W := by exact_mod_cast hd
    have b : ((e : ℝ) + Fintype.card P.Id) * Fintype.card P.Id ≤ (W + 2 ^ 64) * 2 ^ 64 := by gcongr
    simp only [Origin.terms, Origin.solvers, Origin.rest, Setup.Setting.wiredBound, fresh, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero] at a ⊢
    linarith
  | dealer D =>
    obtain ⟨fresh, hd, he⟩ := h
    have i : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
    have j : (e : ℝ) ≤ W := by exact_mod_cast he
    have a : (d : ℝ) * (e + d) ≤ 2 ^ 64 * (W + 2 ^ 64) := by gcongr
    have b : (d : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := by gcongr
    have hD' : Fintype.card P.Dg = 2 ^ 512 := hD
    simp only [Origin.terms, Origin.solvers, Origin.rest, dealtCost, fresh, hD', Nat.cast_pow, Nat.cast_ofNat]
    linarith

end MoulinTables.Work
