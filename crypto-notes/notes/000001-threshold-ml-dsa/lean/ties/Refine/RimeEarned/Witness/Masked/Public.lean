import Refine.RimeEarned.Witness.Masked.Toy
/-! # The public values of the run at row 5 -/
noncomputable section
namespace Refine.RimeEarned.Masked
open Finset Fips204 Rust RimeCapped Plain
open RimeCapped.Witness (every_of)
set_option maxRecDepth 100000
variable {g : Group}

/-! ## Lists -/
/-- The same string for each of the nine attempts. -/
@[irreducible] def nine {α : Type} (b : List α) : List α := (List.replicate 9 b).flatten
theorem nine_length {α : Type} (b : List α) : (nine b).length = 9 * b.length := by simp [nine]; omega
theorem nine_part {α : Type} {b : List α} {n j : ℕ} (h : b.length = n) (hj : j < 9) : part (nine b) (n * j) n = b := by
  subst h; rw [nine, ← Nat.add_zero (_ * j), part_copies b (by omega) 9 j hj, part_all rfl]
theorem nine_of {α : Type} {f : ℕ → List α} {b : List α} (h : ∀ j < 9, f j = b) : (List.range 9).flatMap f = nine b := by
  rw [List.flatMap_congr (g := fun _ => b) fun j hj => h j (List.mem_range.1 hj), nine, List.flatMap, List.map_const', List.length_range]
theorem nine_zeros (n : ℕ) : nine (zeros n) = zeros (n * 9) := by rw [nine, List.flatten_replicate_replicate, Nat.mul_comm]
theorem flat_Z {l : List ℕ} {f : ℕ → Bytes} {n : ℕ} (h : ∀ a ∈ l, f a = Z n) : l.flatMap f = Z (n * l.length) := by
  rw [List.flatMap_congr (g := fun _ => Z n) h, List.flatMap, List.map_const', Z_copies]
theorem mapM_some {α β : Type} {f : α → Option β} {b : β} : ∀ {l : List α}, (∀ a ∈ l, f a = some b) → l.mapM f = some (l.map fun _ => b)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (.head _), mapM_some fun c hc => h c (.tail _ hc)]; rfl
theorem least_exists {α : Type} (s n : α → ℕ) : ∀ l : List α, l ≠ [] → ∃ y ∈ l, ∀ z ∈ l, ¬ (s z < s y ∨ s z = s y ∧ n z < n y)
  | [], h => absurd rfl h
  | [a], _ => ⟨a, .head _, fun z hz => by rw [List.mem_singleton.1 hz]; omega⟩
  | a :: b :: l, _ => by
    obtain ⟨y, hy, h⟩ := least_exists s n (b :: l) (List.cons_ne_nil _ _)
    by_cases d : s a < s y ∨ s a = s y ∧ n a < n y
    · exact ⟨a, .head _, List.forall_mem_cons.2 ⟨by omega, fun z hz => by have := h z hz; omega⟩⟩
    · exact ⟨y, .tail _ hy, List.forall_mem_cons.2 ⟨d, h⟩⟩
/-- All attempts are in play. -/
def live : List Bool := List.replicate 9 true
theorem live_at : ∀ j < 9, live[j]! = true ∧ (live.take j).count true = j := by decide
theorem all_bits : takeBits 9 [255, 1] = some live := decode_some rfl (by decide +kernel) fun u h e => by
  match u, h with | [a, b, c, d, f, k, l, m, n], _ => revert e a b c d f k l m n; decide +kernel
theorem bits_of {f : ℕ → Bool} (h : ∀ j < 9, f j = true) : bitsToBytes ((List.range 9).map f) = [255, 1] := by
  rw [List.map_congr_left (g := fun _ => true) fun j hj => h j (List.mem_range.1 hj)]; decide +kernel
theorem Fair.bits {ρ : Row} (h : Fair ρ) : bitsLen ρ.K = 2 := by rw [h.K]; rfl
theorem Fair.bit {ρ : Row} (h : Fair ρ) : takeBits ρ.K [255, 1] = some live := h.K ▸ all_bits
theorem Fair.masks {ρ : Row} (h : Fair ρ) : ρ.kind ≠ .fixed ∧ ρ.kind ≠ .groups := by rw [h.kind]; decide
theorem Fair.setLen {ρ : Row} (h : Fair ρ) : ρ.setLen = 8 := if_neg h.masks.1
theorem Fair.tagLen {ρ : Row} (h : Fair ρ) : ρ.tagLen = 32 := if_neg h.masks.1

/-! ## Sums and pads -/
theorem Bare.sums (h : Bare g) : g.sums (nine (coarse g.ρ)) = some (zeros 13824) := by
  have e (j : ℕ) (hj : j < 9) : g.ρ.decA (part (nine (coarse g.ρ)) (g.ρ.lenA * j) g.ρ.lenA) = some (zeros 1536) := by
    rw [nine_part h.lenA hj]; exact h.decA
  rw [Group.sums, h.K, every_of fun j hj => by rw [e j hj]; rfl, Option.map_some,
    nine_of (b := zeros 1536) fun j hj => by simp only [e j hj, Option.getD_some], nine_zeros]
theorem Bare.low_eq (h : Bare g) (l sd) : g.low toy l sd = some (Z 64, zeros 13824) := by
  obtain ⟨a, b, c, d⟩ := h.low
  simp only [Group.low, H_zero (tag := "low") (by simp), h.K, h.nP, Nat.reduceMul, Nat.reduceSub]
  rw [part_Z (by omega), Z_drop, Z_take (by omega), digits_Z a b, digits_Z c (by omega)]
  refine congrArg (fun v => some (_, v)) ?_
  rw [nine_of (b := zeros 1536) fun j hj => by
    rw [part_zeros (by omega), part_zeros (by omega), List.replicate_append_replicate], nine_zeros]
theorem Bare.high_eq (h : Bare g) (l sd) : g.high toy l sd = some (Z 64, 0, zeros 1530) := by
  obtain ⟨a, b⟩ := h.high
  simp only [Group.high, H_zero (tag := "high") (by simp), h.K, h.nR, h.nP, Nat.reduceMul, Nat.reduceDiv]
  rw [part_Z (by omega), show unpacked 4 (Z 6912) = 0 from funext (unpacked_Z _ _), Z_drop, Z_take (by omega),
    digits_Z a (by omega), Option.map_some]
theorem Bare.unpadded (h : Bare g) {S : List ℕ} {T} (hS : S.length = T) (seeds) :
    g.unpadded toy S (Z (128 * T)) seeds (zeros 13824) = .ok (zeros 13824) := by
  rw [Group.unpadded, mapM_ok (b := zeros 13824) fun (l, a) hl => by
    have : a < T := by simpa [hS] using (List.mem_zipIdx' hl).1
    dsimp only
    rw [h.low_eq]; show (need (Z 64 = _) _ >>= _) = _
    rw [need_pos (part_Z (by omega)).symm]; rfl]
  refine congrArg Except.ok (List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range, List.length_replicate], fun e he => ?_⟩)
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
  simp only [nth_zeros, List.map_map, Function.comp_def, List.map_const', List.map_replicate, List.sum_replicate, smul_zero, sub_zero, Int.zero_emod,
    Int.toNat_zero]
theorem Bare.highs (h : Bare g) {S : List ℕ} {T} (hS : S.length = T) (seeds) : g.highs toy S (Z (128 * T)) seeds = .ok (0, 0) := by
  rw [Group.highs, mapM_ok (b := (0, zeros 1530)) fun (l, a) hl => by
    have : a < T := by simpa [hS] using (List.mem_zipIdx' hl).1
    dsimp only
    rw [h.high_eq]; show (need (Z 64 = _) _ >>= _) = _
    rw [need_pos (part_Z (by omega)).symm]; rfl]
  refine congrArg Except.ok (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp only [nth_zeros, List.map_map, Function.comp_def, List.map_const', List.map_replicate, List.sum_replicate, smul_zero, Pi.zero_apply]

/-! ## Places, the index and the pick -/
theorem Bare.gain_eq (h : Bare g) (p : ℕ) : g.gain (zeros 1536) 0 p = 0 := by
  simp only [Group.gain, at_zeros, Pi.zero_apply, Nat.zero_add, h.gain, Nat.zero_min]
theorem Bare.score (h : Bare g) : g.score (zeros 1536) 0 = 0 := sum_eq_zero fun p _ => by rw [h.gain_eq]; simp
theorem places_length : places.length = 170 := by decide +kernel
theorem Bare.places (h : Bare g) (vw seeds j) : g.places toy vw seeds j (zeros 1536) 0 = some places := by
  have k : ∀ p < 1280, num (first keys 5120) (4 * p) 4 = if taken p then 0 else 1 := fun p hp => by
    rw [num, part_first _ (by omega), show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map, keys, show (4 * p + 0) / 4 = p by omega, show (4 * p + 0) % 4 = 0 by omega, show (4 * p + 1) % 4 = 1 by omega,
      show (4 * p + 2) % 4 = 2 by omega, show (4 * p + 3) % 4 = 3 by omega, OfNat.ofNat_ne_zero, one_ne_zero, false_and, if_false]
    cases taken p <;> decide
  have count : ∀ r < 6, #{p ∈ range 1536 | p / 256 = r ∧ taken p} = 34 := by decide +kernel
  unfold Group.places
  rw [h.nP]
  extract_lets n b rank I
  have r (p : ℕ) (hp : 256 ≤ p ∧ p < 1536) : rank p = if taken p then 0 else -1 := by
    simp only [rank, b, n, H_order, Nat.reduceSub, Nat.reduceMul, k (p - 256) (by omega), h.gain_eq, show taken (p - 256) = taken p by
      simp only [taken, show (p - 256) % 256 = p % 256 by omega]]
    cases taken p <;> rfl
  have eI : I = Masked.places := List.filter_congr fun p hp => by
    rw [List.mem_range'_1] at hp
    replace hp : 256 ≤ p ∧ p < 1536 := hp
    have rp := r p hp
    cases c : taken p <;> rw [c] at rp
    · rw [filter_congr (q := fun p' => p' / 256 = p / 256 ∧ taken p') fun p' hp' => and_congr_right fun e => by
        rw [rp, r p' ⟨by omega, mem_range.1 hp'⟩]; cases taken p' <;> simp, count _ (by omega), h.m]; rfl
    · rw [filter_false_of_mem fun p' hp' => not_and.2 fun e => by
        rw [rp, r p' ⟨by omega, mem_range.1 hp'⟩]; cases taken p' <;> simp, h.m]; rfl
  rw [eI, h.score, h.nR, if_pos ⟨Nat.zero_le _, places_length⟩]
theorem Bare.steer (h : Bare g) : g.steer file (zeros 1536) = some 0 := by
  have r (e p : ℕ) : g.rough file (zeros 1536) e p = 0 := by
    simp only [Group.rough, at_zeros, h.image, h.times, zero_at, rot_O, Pi.zero_apply, ZMod.val_zero, Nat.zero_mod, Nat.zero_mul,
      Nat.zero_add, h.rough]
    simp
  have least (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (hp : ∀ e, p e = true) (hf : ∀ e, f e = 0) :
      ((List.range (n + 1)).filter p).argmin f = some 0 := by
    rw [List.filter_eq_self.2 fun e _ => hp e, List.argmin_eq_some_iff]
    refine ⟨List.mem_range.2 (by omega), fun a _ => by rw [hf, hf], fun a _ _ => ?_⟩
    rw [List.range_succ_eq_map, List.idxOf_cons_self]; exact Nat.zero_le _
  unfold Group.steer
  extract_lets score
  have s (e : ℕ) : score e = 0 := by simp only [score, h.off, h.score]
  rw [show 65536 = 65535 + 1 from rfl]
  refine least _ _ _ (fun e => ?_) s
  simp only [decide_eq_true_eq, s, r, sum_const_zero, Nat.zero_le, implies_true, and_self]
/-- All candidates are fit, and one of the ten that are found comes first. -/
theorem Bare.picks (h : Bare g) (mu vw seeds base pads j o I S') : ∃ w, g.picks toy mu vw seeds base pads j o I S' = some ⟨w, value, chal⟩ := by
  rw [Group.picks, H_zero (by simp), number_Z]
  unfold Group.pick
  extract_lets ρ x move w ct found score before
  have e (n : ℕ) : ct n = value := by simp only [ct, ρ, h.hash, shake_eq]
  have f : found = ((List.range 2048).map (·, chal)).take 10 := by
    simp only [found, e, ρ, h.fit, Option.map_some, h.ng, h.nl]
    exact congrArg _ (congrFun List.filterMap_eq_map _)
  have l : found.length = 10 := by rw [f, List.length_take, List.length_map, List.length_range]; rfl
  obtain ⟨y, hy, least⟩ := least_exists score (·.1) found (List.ne_nil_of_length_pos (by omega))
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := (before · = 0 % ρ.nk))).2
    ⟨y, hy, decide_eq_true ((List.countP_eq_zero.2 fun z hz => by simpa only [decide_eq_true_eq] using least z hz).trans (Nat.zero_mod _).symm)⟩)
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take (f ▸ List.mem_of_find?_eq_some hz))
  rw [if_neg (by rw [l, h.ng]; omega), hz, Option.map_some]
  exact ⟨_, congrArg (fun v => some (Challenge.mk _ v chal)) (e n)⟩
end Refine.RimeEarned.Masked
