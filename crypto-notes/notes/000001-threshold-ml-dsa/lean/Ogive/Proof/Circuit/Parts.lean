import Ogive.Proof.Circuit.Wp
import Ogive.Proof.Circuit.Numerals
/-! # Prefix, Mono, Table and Add on plain bits -/
noncomputable section
namespace Ogive.Wires.Point
open Classical Finset Function Common
variable (e : Point) (k : ℕ)

/-- The number that a list of wires holds. -/
def num (x : List Wire) : ℕ := numeral x.length fun j => e.ev (At x j)
theorem prefix_wp (n : ℕ) : e.Wp (Prefix n) k fun p k' => 1 ≤ n → k' = k + n ∧ ∀ j < n + 1, e.ev (At p j) = pre (fun i => e.x (k + i)) j := by
  refine Wp.rand.bind fun a k₁ => (Wp.fold (fun j (p : List Wire) k' => p.length = j + 1 ∧ k' = k + j ∧
    ∀ i < j + 1, e.ev (At p i) = pre (fun i => e.x (k + i)) i) n (fun p j k' => Wp.rand.bind fun b k₂ => (Wp.one _ _).bind fun c k₃ => Wp.ret ?_) _ _ _ _).mono ?_
  · rintro ⟨c, rfl⟩ ⟨b, rfl⟩ - ⟨len, rfl, h⟩
    exact ⟨by simp [len], rfl, e.concat len h (by rw [c, b, h j j.lt_succ_self, pre, pre, prod_range_succ])⟩
  · rintro p k' h ⟨a, rfl⟩ hn
    rw [show 1 + (n - 1) = n by omega] at h
    refine (h le_rfl ⟨rfl, rfl, fun i hi => ?_⟩).2
    interval_cases i
    exacts [rfl, by simpa [pre, At] using a]
theorem ev_table (m : List Wire) (f : ℕ → Bool) : e.ev (Table m f) = ∑ s ∈ range m.length, bit (anf f s) * e.ev (At m s) := by
  rw [Table, ev_sum, List.map_map, sum_filter_range]; rfl
def lowHalf (s : ℕ) : ℕ := (((setBits s).take ((setBits s).length / 2)).map (2 ^ ·)).sum
set_option synthInstance.maxSize 2000 in
theorem subsets : ∀ s < 16, 0 < s → ∀ X < 16, (∀ b ∈ setBits s, setBits s = [b] → 2 ^ b ≤ s ∧ (s &&& X == s) = X.testBit b) ∧ ((setBits s).length ≠ 1 →
    lowHalf s < s ∧ s - lowHalf s < s ∧ (s &&& X == s) = (lowHalf s &&& X == lowHalf s && (s - lowHalf s) &&& X == s - lowHalf s)) := by decide +kernel
theorem mono_wp (x : List Wire) : e.Wp (Mono x) k fun m k' => k' = k ∧ (x.length ≤ 4 → ∀ f, e.ev (Table m f) = bit (f (e.num x))) := by
  have lt : e.num x < 2 ^ x.length := numeral_lt _ _
  refine (Wp.fold (fun s (m : List Wire) k' => k' = k ∧ m.length = s ∧ (x.length ≤ 4 → 0 < s ∧ ∀ i < s, e.ev (At m i) = bit (i &&& e.num x == i)))
    (2 ^ x.length) (fun m s k' => ?_) _ _ _ _).mono fun m k' h => ?_
  · have sub (hs : s < 2 ^ x.length) (h0 : 0 < s) (h4 : x.length ≤ 4) :=
      have : 2 ^ x.length ≤ 16 := Nat.pow_le_pow_right (by norm_num) h4
      subsets s (by omega) h0 (e.num x) (lt.trans_le this)
    split
    · next b hb =>
      refine Wp.ret fun hs ⟨a, len, h⟩ => ⟨a, by simp [len], fun h4 => ⟨s.succ_pos, e.concat len (h h4).2 ?_⟩⟩
      obtain ⟨le, c⟩ := (sub hs (h h4).1 h4).1 b (by simp [hb]) hb
      rw [c, num, testBit_numeral _ ((Nat.pow_lt_pow_iff_right one_lt_two).1 (le.trans_lt hs))]
    · next hb =>
      refine (Wp.one _ _).bind fun c k₂ => Wp.ret fun ⟨c, d⟩ hs ⟨a, len, h⟩ => ⟨d.trans a, by simp [len], fun h4 => ⟨s.succ_pos, e.concat len (h h4).2 ?_⟩⟩
      obtain ⟨u, v, w⟩ := (sub hs (h h4).1 h4).2 fun l => let ⟨b, l⟩ := List.length_eq_one_iff.1 l; hb b l
      rw [c, w, ← bit_mul, ← (h h4).2 _ u, ← (h h4).2 _ v]; rfl
  · have p : 1 + (2 ^ x.length - 1) = 2 ^ x.length := by have := Nat.one_le_two_pow (n := x.length); omega
    rw [p] at h
    obtain ⟨a, len, h⟩ := h le_rfl ⟨rfl, rfl, fun _ => ⟨one_pos, fun i hi => by interval_cases i; simp [At, bit]⟩⟩
    refine ⟨a, fun h4 f => ?_⟩
    rw [ev_table, len, ← anf_sum h4 lt f]
    exact sum_congr rfl fun s hs => by rw [(h h4).2 s (mem_range.1 hs)]
theorem full_adder : ∀ a b c : ZMod 2, (a + b + c).val + 2 * ((a + c) * (b + c) + c).val = a.val + b.val + c.val := by decide
/-- The state of Add before place j. -/
def Carry (x y : List Wire) (out : Bool) (j : ℕ) (s : List Wire × Wire) (k' : ℕ) : Prop := k' = k ∧ s.1.length = j ∧ ∃ c : ZMod 2,
  numeral j (fun i => e.ev (At s.1 i)) + c.val * 2 ^ j = numeral j (fun i => e.ev (At x i)) + numeral j (fun i => e.ev (At y i)) ∧ (j < x.length ∨ out → e.ev s.2 = c)
theorem adder_wp (x y : List Wire) (out : Bool) : e.Wp (Adder x y out) k fun s k' => 1 ≤ x.length → k' = k ∧ s.1.length = x.length ∧
    ∃ c : ZMod 2, e.num s.1 + c.val * 2 ^ x.length = e.num x + numeral x.length (fun j => e.ev (At y j)) ∧ (out → e.ev s.2 = c) := by
  refine (Wp.one _ _).bind fun a k₁ => (Wp.fold (e.Carry k x y out) x.length (fun s j k' => ?_) _ _ _ _).mono ?_
  · have step (c : Wire) (hc : j + 1 < x.length ∨ out → e.ev c = (e.ev (At x j) + e.ev s.2) * (e.ev (At y j) + e.ev s.2) + e.ev s.2) (hj : j < x.length) :
        e.Carry k x y out j s k' → e.Carry k x y out (j + 1) (s.1 ++ [At x j + At y j + s.2], c) k' := by
      rintro ⟨rfl, len, c', sum, h⟩
      refine ⟨rfl, by simp [len], _, ?_, hc⟩
      have f := full_adder (e.ev (At x j)) (e.ev (At y j)) c'
      rw [numeral_succ, numeral_succ, numeral_succ, numeral_congr fun i hi => by rw [at_concat_lt (len ▸ hi)], at_concat len, ev_add, ev_add, h (.inl hj), pow_succ]
      linear_combination (exp := 1) sum + 2 ^ j * f
    dsimp only; split
    · exact Wp.bind (Wp.map (Q := fun c k₂ => e.ev c = (e.ev (At x j) + e.ev s.2) * (e.ev (At y j) + e.ev s.2) + e.ev s.2 ∧ k₂ = k')
        ((Wp.one _ _).mono fun w _ h => ⟨by simp [h.1], h.2⟩)) fun c _ => Wp.ret fun h => h.2 ▸ step c fun _ => h.1
    · next h => exact Wp.ret (step _ fun h' => absurd (h'.imp_left fun _ => by omega) h)
  · rintro s k' h ⟨ha, rfl⟩ hx
    rw [show 1 + (x.length - 1) = x.length by omega] at h
    obtain ⟨b, len, c, sum, h⟩ := h le_rfl ⟨rfl, rfl, e.ev a, by
      have := full_adder (e.ev (At x 0)) (e.ev (At y 0)) 0
      simp only [numeral, sum_range_one, show At [At x 0 + At y 0] 0 = At x 0 + At y 0 from rfl, ev_add, add_zero, ZMod.val_zero, ha] at this ⊢
      omega, fun _ => rfl⟩
    exact ⟨b, len, c, by rwa [num, len], fun o => h (.inr o)⟩
end Ogive.Wires.Point
