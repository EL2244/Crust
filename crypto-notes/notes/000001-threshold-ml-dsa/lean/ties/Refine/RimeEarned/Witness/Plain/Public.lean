import Refine.RimeEarned.Witness.Plain.Toy
/-! # The public values of the run -/
noncomputable section
namespace Refine.RimeEarned.Plain
open Finset Fips204 Rust RimeCapped
open RimeCapped.Witness (every_of)
set_option maxRecDepth 100000
variable {g : Group}

/-! ## Steps that pass -/
/-- The steps x end in a value with the property P. -/
def Reaches {α : Type} (x : Except Why α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a
theorem Reaches.bind {α β : Type} {x : Except Why α} {a : α} {f : α → Except Why β} {P} (h : x = .ok a) (k : Reaches (f a) P) :
    Reaches (x >>= f) P := h ▸ k
theorem Reaches.need {β : Type} {p : Prop} {w} {f : Unit → Except Why β} {P} (h : p) (k : Reaches (f ()) P) : Reaches (need p w >>= f) P :=
  .bind (need_pos h) k
theorem Reaches.must {α β : Type} {x : Option α} {a : α} {w} {f : α → Except Why β} {P} (h : x = some a) (k : Reaches (f a) P) :
    Reaches (must w x >>= f) P := .bind (h ▸ rfl) k
theorem Reaches.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Reaches (pure a) P := ⟨a, rfl, h⟩
theorem Reaches.eq {α : Type} {x : Except Why α} {a : α} (h : Reaches x (· = a)) : x = .ok a := by obtain ⟨_, e, rfl⟩ := h; exact e
theorem some_bind {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b} (h : x = some a) (k : f a = b) : x >>= f = b := h ▸ k
theorem mapM_ok {α β : Type} {f : α → Except Why β} {b : β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok b) → l.mapM f = .ok (l.map fun _ => b)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (.head _), mapM_ok fun c hc => h c (.tail _ hc)]; rfl
theorem mapM_runs {α β : Type} {f : α → Except Why β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ r, l.mapM f = .ok r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, e⟩ := h a (.head _)
    obtain ⟨r, er⟩ := mapM_runs (f := f) fun c hc => h c (.tail _ hc)
    exact ⟨b :: r, by rw [List.mapM_cons, e, er]; rfl⟩
theorem decode_some {α : Type} {ok : α → Prop} {enc : α → Bytes} {b : Bytes} {v : α} (hv : ok v) (e : enc v = b)
    (inj : ∀ u, ok u → enc u = b → u = v) : decode ok enc b = some v := by
  have h : ∃ v, ok v ∧ enc v = b := ⟨v, hv, e⟩
  rw [decode, dif_pos h, inj _ h.choose_spec.1 h.choose_spec.2]

/-! ## Lists -/
theorem part_all {α : Type} {b : List α} {n : ℕ} (h : b.length = n) : part b 0 n = b := by simp [part, ← h]
theorem part_after {a b c : Bytes} {m n : ℕ} (ha : a.length = m) (hb : b.length = n) : part (a ++ b ++ c) m n = b := by
  simp [part, ← ha, ← hb]
theorem part_zeros {n a m : ℕ} (h : a + m ≤ n) : part (zeros n) a m = zeros m := by
  rw [part, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
theorem at_zeros (n p : ℕ) : (zeros n)[p]! = 0 := by by_cases h : p < n <;> simp [h]
theorem nth_zeros (n p : ℕ) : nth (zeros n) p = 0 := by rw [nth, at_zeros]; rfl
theorem map_zeros {n : ℕ} {f : ℕ → ℕ} (h : ∀ p < n, f p = 0) : (List.range n).map f = zeros n := by
  rw [List.map_congr_left (g := fun _ => 0) fun p hp => h p (List.mem_range.1 hp), List.map_const', List.length_range]
theorem part_copies {α : Type} (b : List α) {a k : ℕ} (h : a + k ≤ b.length) :
    ∀ n l, l < n → part (List.replicate n b).flatten (b.length * l + a) k = part b a k
  | n + 1, 0, _ => by
    rw [List.replicate_succ, List.flatten_cons, Nat.mul_zero, Nat.zero_add, part, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), part]
  | n + 1, l + 1, hl => by
    rw [List.replicate_succ, List.flatten_cons, part, show b.length * (l + 1) + a = b.length + (b.length * l + a) by ring,
      ← List.drop_drop, List.drop_left]
    exact part_copies b h n l (by omega)
/-- The same string for each of the five attempts. -/
@[irreducible] def five {α : Type} (b : List α) : List α := (List.replicate 5 b).flatten
theorem five_length {α : Type} (b : List α) : (five b).length = 5 * b.length := by simp [five]; omega
theorem five_part {α : Type} {b : List α} {n j : ℕ} (h : b.length = n) (hj : j < 5) : part (five b) (n * j) n = b := by
  subst h; rw [five, ← Nat.add_zero (_ * j), part_copies b (by omega) 5 j hj, part_all rfl]
theorem five_of {α : Type} {f : ℕ → List α} {b : List α} (h : ∀ j < 5, f j = b) : (List.range 5).flatMap f = five b := by
  rw [List.flatMap_congr (g := fun _ => b) fun j hj => h j (List.mem_range.1 hj), five, List.flatMap, List.map_const', List.length_range]
theorem five_zeros (n : ℕ) : five (zeros n) = zeros (n * 5) := by rw [five, List.flatten_replicate_replicate, Nat.mul_comm]
/-- All attempts are in play. -/
def live : List Bool := List.replicate 5 true
theorem live_at : ∀ j < 5, live[j]! = true ∧ (live.take j).count true = j := by decide
theorem all_bits : takeBits 5 [31] = some live := decode_some rfl (by decide +kernel) fun u h e => by
  match u, h with | [a, b, c, d, f], _ => revert e a b c d f; decide +kernel
theorem bits_of {f : ℕ → Bool} (h : ∀ j < 5, f j = true) : bitsToBytes ((List.range 5).map f) = [31] := by
  rw [List.map_congr_left (g := fun _ => true) fun j hj => h j (List.mem_range.1 hj)]; decide +kernel
theorem Fair.bits {ρ : Row} (h : Fair ρ) : bitsLen ρ.K = 1 := by rw [h.K]; rfl
theorem Fair.bit {ρ : Row} (h : Fair ρ) : takeBits ρ.K [31] = some live := h.K ▸ all_bits
theorem Fair.setLen {ρ : Row} (h : Fair ρ) : ρ.setLen = 0 := if_pos h.kind
theorem Fair.tagLen {ρ : Row} (h : Fair ρ) : ρ.tagLen = 0 := if_pos h.kind

/-! ## Sums and pads -/
theorem Bare.sums (h : Bare g) : g.sums (five (coarse g.ρ)) = some (zeros 10240) := by
  have e (j : ℕ) (hj : j < 5) : g.ρ.decA (part (five (coarse g.ρ)) (g.ρ.lenA * j) g.ρ.lenA) = some (zeros 2048) := by
    rw [five_part h.lenA hj]; exact h.decA
  rw [Group.sums, h.K, every_of fun j hj => by rw [e j hj]; rfl, Option.map_some,
    five_of (b := zeros 2048) fun j hj => by simp only [e j hj, Option.getD_some], five_zeros]
theorem Bare.low_eq (h : Bare g) (l sd) : g.low toy l sd = some (Z 64, zeros 10240) := by
  obtain ⟨a, b, c, d⟩ := h.low
  simp only [Group.low, H_zero (tag := "low") (by simp), h.K, h.nP, Nat.reduceMul, Nat.reduceSub]
  rw [part_Z (by omega), Z_drop, Z_take (by omega), digits_Z a b, digits_Z c (by omega)]
  refine congrArg (fun v => some (_, v)) ?_
  rw [five_of (b := zeros 2048) fun j hj => by
    rw [part_zeros (by omega), part_zeros (by omega), List.replicate_append_replicate], five_zeros]
theorem Bare.high_eq (h : Bare g) (l sd) : g.high toy l sd = some (Z 64, 0, zeros 1435) := by
  obtain ⟨a, b⟩ := h.high
  simp only [Group.high, H_zero (tag := "high") (by simp), h.K, h.nR, h.nP, Nat.reduceMul, Nat.reduceDiv]
  rw [part_Z (by omega), show unpacked 4 (Z 5120) = 0 from funext (unpacked_Z _ _), Z_drop, Z_take (by omega),
    digits_Z a (by omega), Option.map_some]
theorem Bare.unpadded (h : Bare g) {S : List ℕ} {T} (hS : S.length = T) (seeds) :
    g.unpadded toy S (Z (128 * T)) seeds (zeros 10240) = .ok (zeros 10240) := by
  rw [Group.unpadded, mapM_ok (b := zeros 10240) fun (l, a) hl => by
    have : a < T := by simpa [hS] using (List.mem_zipIdx' hl).1
    dsimp only
    rw [h.low_eq]; show (need (Z 64 = _) _ >>= _) = _
    rw [need_pos (part_Z (by omega)).symm]; rfl]
  refine congrArg Except.ok (List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range, List.length_replicate], fun e he => ?_⟩)
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
  simp only [nth_zeros, List.map_map, Function.comp_def, List.map_const', List.map_replicate, List.sum_replicate, smul_zero, sub_zero, Int.zero_emod,
    Int.toNat_zero]
theorem Bare.highs (h : Bare g) {S : List ℕ} {T} (hS : S.length = T) (seeds) : g.highs toy S (Z (128 * T)) seeds = .ok (0, 0) := by
  rw [Group.highs, mapM_ok (b := (0, zeros 1435)) fun (l, a) hl => by
    have : a < T := by simpa [hS] using (List.mem_zipIdx' hl).1
    dsimp only
    rw [h.high_eq]; show (need (Z 64 = _) _ >>= _) = _
    rw [need_pos (part_Z (by omega)).symm]; rfl]
  refine congrArg Except.ok (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp only [nth_zeros, List.map_map, Function.comp_def, List.map_const', List.map_replicate, List.sum_replicate, smul_zero, Pi.zero_apply]

/-! ## Places, the index and the pick -/
theorem Bare.gain_eq (h : Bare g) (p : ℕ) : g.gain (zeros 2048) 0 p = 0 := by
  simp only [Group.gain, at_zeros, Pi.zero_apply, Nat.zero_add, h.gain, Nat.zero_min]
theorem Bare.score (h : Bare g) : g.score (zeros 2048) 0 = 0 := sum_eq_zero fun p _ => by rw [h.gain_eq]; simp
theorem places_length : places.length = 287 := by decide +kernel
theorem Bare.places (h : Bare g) (vw seeds j) : g.places toy vw seeds j (zeros 2048) 0 = some places := by
  have k : ∀ p < 1792, num (first keys 7168) (4 * p) 4 = if taken p then 0 else 1 := fun p hp => by
    rw [num, part_first _ (by omega), show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map, keys, show (4 * p + 0) / 4 = p by omega, show (4 * p + 0) % 4 = 0 by omega, show (4 * p + 1) % 4 = 1 by omega,
      show (4 * p + 2) % 4 = 2 by omega, show (4 * p + 3) % 4 = 3 by omega, OfNat.ofNat_ne_zero, one_ne_zero, false_and, if_false]
    cases taken p <;> decide
  have count : ∀ r < 8, #{p ∈ range 2048 | p / 256 = r ∧ taken p} = 41 := by decide +kernel
  unfold Group.places
  rw [h.nP]
  extract_lets n b rank I
  have r (p : ℕ) (hp : 256 ≤ p ∧ p < 2048) : rank p = if taken p then 0 else -1 := by
    simp only [rank, b, n, H_order, Nat.reduceSub, Nat.reduceMul, k (p - 256) (by omega), h.gain_eq, show taken (p - 256) = taken p by
      simp only [taken, show (p - 256) % 256 = p % 256 by omega]]
    cases taken p <;> rfl
  have eI : I = Plain.places := List.filter_congr fun p hp => by
    rw [List.mem_range'_1] at hp
    replace hp : 256 ≤ p ∧ p < 2048 := hp
    have rp := r p hp
    cases c : taken p <;> rw [c] at rp
    · rw [filter_congr (q := fun p' => p' / 256 = p / 256 ∧ taken p') fun p' hp' => and_congr_right fun e => by
        rw [rp, r p' ⟨by omega, mem_range.1 hp'⟩]; cases taken p' <;> simp, count _ (by omega), h.m]; rfl
    · rw [filter_false_of_mem fun p' hp' => not_and.2 fun e => by
        rw [rp, r p' ⟨by omega, mem_range.1 hp'⟩]; cases taken p' <;> simp, h.m]; rfl
  rw [eI, h.score, h.nR, if_pos ⟨Nat.zero_le _, places_length⟩]
theorem Bare.steer (h : Bare g) : g.steer file (zeros 2048) = some 0 := by
  have r (e p : ℕ) : g.rough file (zeros 2048) e p = 0 := by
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
theorem Bare.picks (h : Bare g) (mu vw seeds base pads j o I S') : ∃ w, g.picks toy mu vw seeds base pads j o I S' = some ⟨w, value, chal⟩ := by
  rw [Group.picks]
  unfold Group.pick
  extract_lets ρ x move w ct found score before
  have e (n : ℕ) : ct n = value := by simp only [ct, ρ, h.hash, shake_eq]
  have f : found = [(0, chal)] := by
    simp only [found, e, ρ, h.fit, Option.map_some, h.ng, h.nl]
    rw [show 512 = 511 + 1 from rfl, List.range_succ_eq_map, List.filterMap_cons]; rfl
  rw [f, if_neg (by rw [h.ng]; simp), h.nk, Nat.mod_one, List.find?_cons_of_pos (by simp [before, f]), Option.map_some]
  exact ⟨_, congrArg (fun v => some (Challenge.mk _ v chal)) (e 0)⟩
end Refine.RimeEarned.Plain
