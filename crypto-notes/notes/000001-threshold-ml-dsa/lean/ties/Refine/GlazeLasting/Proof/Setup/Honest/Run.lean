import Refine.GlazeLasting.Statement.SetupRuns
import Refine.GlazeLasting.Proof.Setup.Transfers.Bits
/-! # An honest run passes its check, and the strings match -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Honest
open Classical Rust Finset
open Common (Bytes)
open GlazeJoined (cut)
open Trees (Grown)
open Turns

theorem sum_bits' : ∀ a b c d e f g h : ZMod 2, ∀ k < 8, bit ((∑ i ∈ range 8, 2 ^ i * ([a, b, c, d, e, f, g, h].getD i 0).val) % 256) k =
    [a, b, c, d, e, f, g, h].getD k 0 := by decide +kernel
theorem bytesOf_len (n x) : (bytesOf n x).length = n := by simp [bytesOf]
theorem bits_bytes (n : ℕ) (x : Bits) {j : ℕ} (h : j < 8 * n) : bitsOf (bytesOf n x) j = x j := by
  have hk : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have := sum_bits' (x (8 * (j / 8))) (x (8 * (j / 8) + 1)) (x (8 * (j / 8) + 2)) (x (8 * (j / 8) + 3)) (x (8 * (j / 8) + 4)) (x (8 * (j / 8) + 5))
    (x (8 * (j / 8) + 6)) (x (8 * (j / 8) + 7)) _ hk
  show bit (List.getD (bytesOf n x) (j / 8) 0).val (j % 8) = _
  rw [List.getD_eq_getElem _ _ (by rw [bytesOf_len]; omega)]
  simp only [bytesOf, List.getElem_map, List.getElem_range, sum_range_succ, range_zero, sum_empty] at this ⊢
  refine Eq.trans this ?_
  conv_rhs => rw [← Nat.div_add_mod j 8]
  generalize j % 8 = k at hk
  interval_cases k <;> rfl
theorem bits_low {x : Bits} (h : Low x) : bitsOf (bytesOf 20 x) = x := funext fun j =>
  if c : j < 8 * 20 then bits_bytes 20 x c else by rw [bitsOf_high _ (by rw [bytesOf_len]; omega), h j (by omega)]
theorem bytesOf_congr {n : ℕ} {x y : Bits} (h : ∀ j < 8 * n, x j = y j) : bytesOf n x = bytesOf n y :=
  List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi
    rw [sum_congr rfl fun e he => by rw [h _ (by have := mem_range.1 he; omega)]]
theorem flat_len (F : ℕ → Bytes) (n : ℕ) (h : ∀ k, (F k).length = n) (k : ℕ) : ((List.range k).flatMap F).length = n * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h]; ring
/-- Piece i of pieces of one length. -/
theorem flat_at (F : ℕ → Bytes) (n : ℕ) (h : ∀ k, (F k).length = n) {k i : ℕ} (hi : i < k) : (((List.range k).flatMap F).drop (n * i)).take n = F i := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.drop_left' (flat_len F n h i), List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.take_left' (h _)]; rfl
theorem cut_flat (F : ℕ → Bytes) (n : ℕ) (h : ∀ k, (F k).length = n) {k i : ℕ} (hi : i < k) : (cut n k ((List.range k).flatMap F))[i]! = F i := by
  rw [getElem!_pos _ _ (by simpa [cut] using hi)]; simpa [cut] using flat_at F n h hi
theorem times_add (s t x : Bits) : times (s + t) x = times s x + times t x := by simp [times, add_smul, sum_add_distrib]
theorem times_scale (t : Bits) (c : ZMod 2) (x : Bits) : times (fun e => t e * c) x = times t (c • x) := by
  simp only [times, iter_eq, map_smul, mul_smul]
theorem times_sum (t : Bits) (n : ℕ) (f : ℕ → Bits) : times t (∑ ν ∈ range n, f ν) = ∑ ν ∈ range n, times t (f ν) := by
  simp only [times, iter_eq, map_sum, smul_sum]; rw [sum_comm]
theorem times_congr {s t : Bits} (h : ∀ e < 8, s e = t e) (x : Bits) : times s x = times t x := sum_congr rfl fun e he => by rw [h e (mem_range.1 he)]
theorem low_chi (ρ : Run) (seed ν) (h : ν < 8 * ρ.size) : Low (ρ.chi seed ν) := by
  have : 63 ≤ ρ.size := by rw [Run.size]; split <;> omega
  rw [Run.chi]; split
  · exact low_bits (by simp [Mldsa.read])
  · exact fun j hj => by rw [Pi.single_apply, if_neg (by omega)]

/-- The columns of the holder are those of the chooser, plus digit times choice. -/
def Matches (C : Chooser) (H : Holder) : Prop := H.run = C.run ∧ H.digits.length = 27 ∧ (∀ x ∈ H.digits, x < 256) ∧
  ∀ c < 216, ∀ ν < 8 * C.run.size, H.columns c ν = C.columns c ν + bit H.digits[c / 8]! (c % 8) * C.choices ν

theorem test_answer {C : Chooser} {H : Holder} (h : Matches C H) {n : ℕ} (hn : n ≤ 8 * C.run.size) : let y := C.answer H.seed n
    ∃ s, H.test y.2 n = .ok s ∧ s.length = 64 * n ∧ ∀ ν < n, (cut 32 2 (cut 64 n s)[ν]!)[y.1.choices[ν]!.val]! = (cut 32 n y.1.strings)[ν]! := by
  obtain ⟨run, -, -, cols⟩ := h
  intro y
  have out (ν x) : (C.run.out ν x).length = 32 := by simp [Run.out, Mldsa.read]
  set u := ∑ ν ∈ range (8 * C.run.size), C.choices ν • C.run.chi H.seed ν with hu
  have lu : Low u := Low.sum fun ν hν => (low_chi _ _ _ (mem_range.1 hν)).smul _
  have p0 : bitsOf ((y.2.drop (20 * 0)).take 20) = u := by
    show bitsOf (((bytesOf 20 u ++ _).drop 0).take 20) = u
    rw [List.drop_zero, List.take_left' (bytesOf_len ..), bits_low lu]
  have ps (τ) (hτ : τ < 27) : bitsOf ((y.2.drop (20 * (τ + 1))).take 20) = C.run.weighed C.columns H.seed τ := by
    show bitsOf (((bytesOf 20 u ++ _).drop _).take 20) = _
    rw [show 20 * (τ + 1) = 20 + 20 * τ by ring, ← List.drop_drop, List.drop_left' (bytesOf_len ..), flat_at _ 20 (fun _ => bytesOf_len ..) hτ]
    exact bits_low (Low.sum fun ν hν => (low_chi _ _ _ (mem_range.1 hν)).times _)
  have pass : ∀ τ < 27, H.run.weighed H.columns H.seed τ = bitsOf ((y.2.drop (20 * (τ + 1))).take 20) +
      times (bit H.digits[τ]!) (bitsOf ((y.2.drop (20 * 0)).take 20)) := fun τ hτ => by
    rw [p0, ps τ hτ, run, hu, times_sum, Run.weighed, Run.weighed, ← sum_add_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [← times_scale, ← times_add]
    refine times_congr (fun e he => ?_) _
    rw [Pi.add_apply, cols _ (by omega) ν (mem_range.1 hν), show (8 * τ + e) / 8 = τ by omega, show (8 * τ + e) % 8 = e by omega]
  have each (ν) : (H.run.out ν (H.columns · ν) ++ H.run.out ν fun c => H.columns c ν + bit H.digits[c / 8]! (c % 8)).length = 64 := by simp [run, out]
  refine ⟨_, by rw [Holder.test]; simp only [need, if_pos pass]; rfl, flat_len _ 64 each n, fun ν hν => ?_⟩
  rw [cut_flat _ 64 each hν]
  show (_ : List Bytes)[((List.range n).map fun ν => Fin.ofNat 256 (C.choices ν).val)[ν]!.val]! = (cut 32 n ((List.range n).flatMap _))[ν]!
  rw [cut_flat _ 32 (fun _ => out ..) hν, getElem!_pos (List.map _ _) ν (by simpa using hν), List.getElem_map, List.getElem_range, run]
  have same {x z : Bits} (e : ∀ c < 216, x c = z c) : C.run.out ν x = C.run.out ν z := by rw [Run.out, Run.out, bytesOf_congr (n := 27) e]
  rcases two_cases (C.choices ν) with c | c <;> rw [c]
  · show List.take 32 (List.drop 0 _) = _
    rw [List.drop_zero, List.take_left' (out ..)]
    exact same fun k hk => by rw [cols k hk ν (by omega), c, mul_zero, add_zero]
  · show List.take 32 (List.drop 32 _) = _
    rw [List.drop_left' (out ..), List.take_of_length_le (out ..).le]
    exact same fun k hk => by rw [cols k hk ν (by omega), c, mul_one, add_assoc, add_self2, add_zero]

/-- The places with bit e, turned by the digit. -/
theorem turned_sum (g : ℕ → Bits) {Δ e : ℕ} (hΔ : Δ < 256) (he : e < 8) :
    ∑ y ∈ range 256 with e = 8 ∨ y.testBit e, g (y ^^^ Δ) =
      ∑ x ∈ range 256 with e = 8 ∨ x.testBit e, g x + bit Δ e • ∑ x ∈ range 256 with 8 = 8 ∨ x.testBit 8, g x := by
  have lt (x) (hx : x ∈ range 256) : x ^^^ Δ ∈ range 256 := mem_range.2 (Nat.xor_lt_two_pow (n := 8) (mem_range.1 hx) hΔ)
  have back (x : ℕ) : x ^^^ Δ ^^^ Δ = x := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [sum_filter, sum_filter, sum_filter, smul_sum, ← sum_add_distrib]
  refine sum_bij' (fun y _ => y ^^^ Δ) (fun x _ => x ^^^ Δ) lt lt (fun y _ => back y) (fun x _ => back x) fun y _ => ?_
  have two : g (y ^^^ Δ) + g (y ^^^ Δ) = 0 := funext fun j => add_self2 _
  simp only [Nat.testBit_xor, bit, show e ≠ 8 by omega, false_or, true_or, if_true]
  cases y.testBit e <;> cases Δ.testBit e <;> simp [two]

theorem hold_matches (ρ : Run) (O : Grown) (roots strings seed : Bytes) (p : Picked) :
    let m := O.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 strings).map (cut 32 2)); let s := cut 32 216 p.strings; let Δ := O.digits 8 p.choices
    m.length = 17280 → O.Passes ρ.names 8 m p.choices s → Δ.length = 27 → (∀ x ∈ Δ, x < 256) →
    (∀ τ < 27, ∀ y, 0 < y → y < 256 → ((O.turned ρ.names 8 τ Δ (O.paths ρ.names 8 m p.choices s)).drop (32 * y)).take 32 =
      ((O.leaves ρ.names 8 τ (cut 32 27 roots)[τ]!).drop (32 * (y ^^^ Δ[τ]!))).take 32) →
    ∃ H, ρ.hold O (ρ.grow O roots strings).2 p seed = .ok H ∧ Matches (ρ.grow O roots strings).1 H ∧ H.seed = seed := by
  intro m s Δ lm pass lΔ small turned
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → Bits, g = fun τ x => ρ.G τ x (((O.leaves ρ.names 8 τ (cut 32 27 roots)[τ]!).drop (32 * x)).take 32) := ⟨_, rfl⟩
  obtain ⟨sum, hsum⟩ : ∃ sum : ℕ → ℕ → Bits, sum = fun τ e => ∑ x ∈ range 256 with e = 8 ∨ x.testBit e, g τ x := ⟨_, rfl⟩
  have whole : ρ.grow O roots strings = (⟨ρ, sum 0 8, fun c => sum (c / 8) (c % 8)⟩, m ++ (List.range' 1 26).flatMap fun τ => bytesOf ρ.size (sum τ 8 + sum 0 8)) := by
    simp only [Run.grow, hsum, hg, Run.spread, Nat.xor_zero, m]
  rw [whole, Run.hold]
  simp only [List.take_left' lm, need]
  have pass' : O.Passes ρ.names 8 m p.choices (cut 32 216 p.strings) := pass
  rw [if_pos pass']
  refine ⟨_, rfl, ⟨rfl, lΔ, small, fun c hc ν hν => ?_⟩, rfl⟩
  have τ27 : c / 8 < 27 := by omega
  have e8 : c % 8 < 8 := Nat.mod_lt _ (by decide)
  have d : Δ[c / 8]! < 256 := by rw [getElem!_pos Δ _ (lΔ ▸ τ27)]; exact small _ (List.getElem_mem _)
  have own : ρ.spread (c / 8) (O.turned ρ.names 8 (c / 8) Δ (O.paths ρ.names 8 m p.choices s)) Δ[c / 8]! (c % 8) =
      sum (c / 8) (c % 8) + bit Δ[c / 8]! (c % 8) • sum (c / 8) 8 := by
    rw [hsum]
    refine Eq.trans (sum_congr rfl fun y hy => ?_) (turned_sum (g (c / 8)) d e8)
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have : 0 < y := Nat.pos_of_ne_zero fun q => by subst q; simp at y2; omega
    rw [turned _ τ27 y this (mem_range.1 y1), hg]
  show (ρ.spread _ _ _ _ + _) ν = sum (c / 8) (c % 8) ν + bit Δ[c / 8]! (c % 8) * sum 0 8 ν
  erw [own]
  generalize c / 8 = τ at *
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with q
  · subst q; rw [Pi.zero_apply, mul_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
    rw [← List.drop_drop, List.drop_left' lm, List.range'_eq_map_range, List.flatMap_map, Nat.add_sub_cancel, mul_comm k,
      flat_at _ ρ.size (fun _ => bytesOf_len ..) (show k < 26 by omega), bits_bytes _ _ hν, add_comm 1 k, Pi.add_apply, add_assoc, ← mul_add, ← add_assoc (sum _ 8 ν),
      add_self2, zero_add]
end Refine.GlazeLasting.Setup.Honest
