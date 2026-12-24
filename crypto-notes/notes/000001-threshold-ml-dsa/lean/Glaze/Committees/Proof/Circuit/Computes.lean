import Glaze.Committees.Proof.Circuit.Check
import Ogive.Proof.Circuit.Computes
/-! # The circuit on plain bits -/
noncomputable section
namespace Glaze.Committees.Pool
open Classical Finset Function Common
open Ogive hiding Form Point
open Ogive.Wires
/-- The normal form gives the function back, on up to five bits. -/
theorem anf_sum {n X : ℕ} (hn : n ≤ 5) (hX : X < 2 ^ n) (f : ℕ → Bool) : ∑ s ∈ range (2 ^ n), bit (anf f s) * bit (s &&& X == s) = bit (f X) := by
  have key : ∀ n ≤ 5, ∀ X < 2 ^ n, ∀ t < 2 ^ n, ∑ s ∈ range (2 ^ n), (if t < s + 1 then bit (t &&& s == t) else 0) * bit (s &&& X == s) = if t = X then 1 else 0 := by
    decide +kernel
  calc _ = ∑ s ∈ range (2 ^ n), ∑ t ∈ range (2 ^ n), (if t < s + 1 then bit (t &&& s == t) else 0) * bit (s &&& X == s) * bit (f t) := by
        refine sum_congr rfl fun s hs => ?_
        rw [anf_eq, sum_mul, ← sum_subset (range_mono (mem_range.1 hs)) fun t _ ht => by rw [if_neg (mt mem_range.2 ht), zero_mul, zero_mul]]
        exact sum_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht)]; ring
    _ = _ := by
        rw [sum_comm, sum_congr rfl fun t ht => by rw [← sum_mul, key n hn X hX t (mem_range.1 ht)]]
        simp [hX]
set_option synthInstance.maxSize 2000 in
theorem subsets : ∀ s < 32, 0 < s → ∀ X < 32, (∀ b ∈ setBits s, setBits s = [b] → 2 ^ b ≤ s ∧ (s &&& X == s) = X.testBit b) ∧ ((setBits s).length ≠ 1 →
    Point.lowHalf s < s ∧ s - Point.lowHalf s < s ∧ (s &&& X == s) = (Point.lowHalf s &&& X == Point.lowHalf s && (s - Point.lowHalf s) &&& X == s - Point.lowHalf s)) := by decide +kernel
theorem mono_wp (e : Point) (k : ℕ) (x : List Wire) : e.Wp (Mono x) k fun m k' => k' = k ∧ (x.length ≤ 5 → ∀ f, e.ev (Table m f) = bit (f (e.num x))) := by
  have lt : e.num x < 2 ^ x.length := numeral_lt _ _
  refine (Point.Wp.fold (fun s (m : List Wire) k' => k' = k ∧ m.length = s ∧ (x.length ≤ 5 → 0 < s ∧ ∀ i < s, e.ev (At m i) = bit (i &&& e.num x == i)))
    (2 ^ x.length) (fun m s k' => ?_) _ _ _ _).mono fun m k' h => ?_
  · have sub (hs : s < 2 ^ x.length) (h0 : 0 < s) (h4 : x.length ≤ 5) :=
      have : 2 ^ x.length ≤ 32 := Nat.pow_le_pow_right (by norm_num) h4
      subsets s (by omega) h0 (e.num x) (lt.trans_le this)
    split
    · next b hb =>
      refine Point.Wp.ret fun hs ⟨a, len, h⟩ => ⟨a, by simp [len], fun h4 => ⟨s.succ_pos, e.concat len (h h4).2 ?_⟩⟩
      obtain ⟨le, c⟩ := (sub hs (h h4).1 h4).1 b (by simp [hb]) hb
      rw [c, Point.num, testBit_numeral _ ((Nat.pow_lt_pow_iff_right one_lt_two).1 (le.trans_lt hs))]
    · next hb =>
      refine (Point.Wp.one _ _).bind fun c k₂ => Point.Wp.ret fun ⟨c, d⟩ hs ⟨a, len, h⟩ => ⟨d.trans a, by simp [len], fun h4 => ⟨s.succ_pos, e.concat len (h h4).2 ?_⟩⟩
      obtain ⟨u, v, w⟩ := (sub hs (h h4).1 h4).2 fun l => let ⟨b, l⟩ := List.length_eq_one_iff.1 l; hb b l
      rw [c, w, ← bit_mul, ← (h h4).2 _ u, ← (h h4).2 _ v]; rfl
  · have p : 1 + (2 ^ x.length - 1) = 2 ^ x.length := by have := Nat.one_le_two_pow (n := x.length); omega
    rw [p] at h
    obtain ⟨a, len, h⟩ := h le_rfl ⟨rfl, rfl, fun _ => ⟨one_pos, fun i hi => by interval_cases i; simp [At, bit]⟩⟩
    refine ⟨a, fun h4 f => ?_⟩
    rw [Point.ev_table, len, ← anf_sum h4 lt f]
    exact sum_congr rfl fun s hs => by rw [(h h4).2 s (mem_range.1 hs)]
open Point in
theorem number_wp (e : Point) (k g nb nc : ℕ) (thr al : List ℕ) : e.Wp (Number g nb nc thr al) k fun w k' =>
    g ≤ 5 → g ≤ nb → 1 ≤ nc → nc < 2 ^ (nb - g) → (∀ i < 2 ^ g, al.getD i 0 < 2 ^ g) → k' = k + g + 80 + nc ∧ w.length = nb ∧
      let X := numeral g fun j => e.x (k + j); let o := e.run (k + g) 80
      e.num w = 2 ^ g * e.run (k + g + 80) nc + if o < 80 ∧ (thr.getD X 0).testBit (79 - o) then X else al.getD X 0 := by
  refine (e.many_wp k g).bind fun idx k₁ => (mono_wp e k₁ idx).bind fun m k₂ => (e.keep_wp k₂ thr m).bind fun keep k₃ => (e.prefix_wp k₃ _).bind fun p k₄ =>
    (Wp.each 0 0 (fun b w _ => let x := e.ev (Table m fun i => (al.getD i 0).testBit b); e.ev w = x + e.ev keep * (e.ev (At idx b) + x))
      (fun b _ => (Wp.one _ _).bind fun _ _ => Wp.ret fun h => ⟨h.2, by simp [h.1]⟩) g k₄).bind fun low k₅ => Wp.ret ?_
  rintro ⟨rfl, len, hlow⟩ hp ⟨rfl, hkeep⟩ ⟨rfl, hm⟩ ⟨rfl, leni, hidx⟩ h5 hg hnc top hal
  obtain ⟨rfl, q⟩ := hp hnc
  simp only [zero_mul, add_zero] at *
  refine ⟨trivial, by simp [len, hg], ?_⟩
  have num_idx : e.num idx = numeral g fun j => e.x (k + j) := by rw [num, leni]; exact numeral_congr hidx
  have tab := hm (leni ▸ h5)
  have keep := hkeep _ tab
  rw [num_idx] at tab keep
  clear num_idx hm hkeep hp
  generalize hX : (numeral g fun j => e.x (k + j)) = X at *
  have lt : X < 2 ^ g := hX ▸ numeral_lt _ _
  generalize e.run (k + g) 80 = o at *
  have pre (j) (hj : j ≤ nc) : e.ev (At p j) = bit (j ≤ e.run (k + g + 80) nc) := (q j (Nat.lt_succ_of_le hj)).trans (e.pre_run _ hj)
  have cle : e.run (k + g + 80) nc ≤ nc := ones_le _
  generalize e.run (k + g + 80) nc = c at *
  rw [num, List.length_append, len, numeral_add, List.length_map, List.length_range, add_comm]
  congr 1
  · refine congrArg _ ((numeral_congr fun b hb => ?_).trans (numeral_bits (n := nb - g) (by omega)))
    rw [At, List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range,
      ev_sum, List.map_map, sum_filter_range, sum_eq_single c]
    · rw [comp, show e.ev _ = 1 from ?_, mul_one]
      split_ifs with h
      · rw [ev_add, pre _ (by omega), pre _ (by omega), bit_step]; simp [bit]
      · rw [pre _ (by omega)]; simp [bit]
    · intro j hj ne
      have := mem_range.1 hj
      rw [comp, show e.ev _ = 0 from ?_, mul_zero]
      split_ifs with h
      · rw [ev_add, pre _ (by omega), pre _ (by omega), bit_step]; simp [bit]; omega
      · rw [pre _ (by omega)]; simp [bit]; omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · refine (numeral_congr fun b hb => ?_).trans (numeral_bits (by split_ifs; exacts [lt, hal X lt]))
    rw [At, List.getD_append _ _ _ _ (len ▸ hb), hlow b hb, tab, keep, hidx b hb, ← testBit_numeral (fun j => e.x (k + j)) hb, hX, pick_bit]
    refine bit_congr ?_
    simp only [decide_eq_true_eq]; split_ifs <;> rfl
theorem masked_wp (e : Point) (k nb : ℕ) (w : List Wire) : e.Wp (Masked nb w) k fun x _ => w.length = nb → 2 ≤ nb → x.e.length = nb ∧
    ((e.num x.e : ℕ) : ZMod (2 ^ nb)) = e.num w + ∑ g, (numeral nb (fun j => e.R g (k + j) e.n) : ZMod (2 ^ nb)) := by
  refine (e.start_wp k nb).bind fun x k₂ => (e.adder_wp k₂ w x.2 false).bind fun y k₃ => Point.Wp.ret ?_
  intro hy hx lw h2
  obtain ⟨rfl, lx, hx⟩ := hx h2
  obtain ⟨-, ly, c, sum, -⟩ := hy (by omega)
  rw [lw, ← lx, ← Point.num, lx, hx] at sum
  refine ⟨ly.trans lw, ?_⟩
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ nb)) sum
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_mod, Nat.cast_sum] using this
variable {ρ : Row} {τ : Test}
/-- Steps 1 to 4 on a row. -/
def first (ρ : Row) (τ : Test) : List Wire × Circuit := (Number ρ.g ρ.bits τ.chain (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias).run ⟨0, []⟩
theorem first_eq : (Number ρ.g ρ.bits τ.chain (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias).run ⟨0, []⟩ = first ρ τ := rfl
theorem masked_number (nb w C) : ((Masked nb w).run C).1.number = w := by rw [Masked, run_bind, run_bind]; rfl
theorem made_eq : (Masked ρ.bits (first ρ τ).1).run (first ρ τ).2 = made ρ τ ∧ (first ρ τ).1 = (outputs ρ τ).number ∧ (first ρ τ).2.size = early ρ τ := by
  have a : (Masked ρ.bits (first ρ τ).1).run (first ρ τ).2 = made ρ τ := by rw [made, run_bind, first_eq]
  exact ⟨a, by rw [outputs, ← a, masked_number], by rw [early, first_eq]⟩
attribute [local irreducible] made first early Number Masked Alias.of
variable (h : Shaped ρ τ) {J : ℕ} (R : Fin 3 → ℕ → Bits J) (n : Fin J)
include h
/-- The point of the values on plain bits. -/
abbrev clear (ρ : Row) (τ : Test) (R : Fin 3 → ℕ → Bits J) (n : Fin J) : Point := ⟨J, R, (((circuit ρ τ).plain R).getD · 0), n, fun _ => True⟩
theorem number_clear : (first ρ τ).2.rands = ρ.g + 80 + τ.chain ∧ (outputs ρ τ).number.length = ρ.bits ∧ (clear ρ τ R n).num (outputs ρ τ).number = drawn ρ τ R n := by
  obtain ⟨g5, shape⟩ := h.cases
  have a := masked_wp (clear ρ τ R n) _ ρ.bits (first ρ τ).1 (first ρ τ).2 rfl
  have b := number_wp (clear ρ τ R n) 0 ρ.g ρ.bits τ.chain (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias ⟨0, []⟩ rfl
  rw [made_eq.1] at a; rw [first_eq, made_eq.2.1] at b
  obtain ⟨k, len, num⟩ := (b (a fun t ht _ => h.ordered.plain R t ht).1).2.2 (fun _ _ => trivial) g5.le (by omega) (by omega)
    (by rcases shape with s | s | s | s <;> rw [g5, s.1, s.2] <;> norm_num) (by rw [g5, table_five.2]; exact fun i hi => (Committees.counts i hi).1)
  simp only [zero_add] at k num
  refine ⟨k, len, ?_⟩
  rw [num, drawn, number, Fin.val_ofNat, Nat.mod_eq_of_lt (numeral_lt _ _)]; rfl
/-- The value e follows the number that the wires of E hold, if the gates of step 5 meet their equations. -/
theorem opened_of {z : ℕ → Bits J} {good : ℕ → Prop} (H : Point.Holds ⟨J, R, z, n, good⟩ (circuit ρ τ)) (hg : ∀ t, early ρ τ ≤ t → good t) :
    opened ρ (fun j => Wire.value R z (At (outputs ρ τ).e j)) n = Point.num ⟨J, R, z, n, good⟩ (outputs ρ τ).number + ∑ g, mask ρ τ (R g) n := by
  obtain ⟨k, len, -⟩ := number_clear h R n
  have a := masked_wp ⟨J, R, z, n, good⟩ _ ρ.bits (first ρ τ).1 (first ρ τ).2 k
  rw [made_eq.1, made_eq.2.1, made_eq.2.2] at a
  obtain ⟨l, v⟩ := (a H).2.2 hg len (by have := h.cases.2; omega)
  rw [Point.num, l] at v
  refine Eq.trans (congrArg Nat.cast (numeral_congr fun j hj => by rw [Wires.ext, dif_pos hj]; rfl)) (v.trans (congrArg _ (sum_congr rfl fun g _ => congrArg _ (numeral_congr fun j hj => ?_))))
  rw [h.form.masks, List.getD_eq_getElem _ _ (by simpa), List.getElem_range', one_mul]
omit h in
theorem computes : Computes := fun _ _ h _ R n => let ⟨_, len, E⟩ := number_clear h R n
  ⟨len ▸ E, E ▸ opened_of h R n (fun t ht _ => h.ordered.plain R t ht) fun _ _ => trivial⟩
end Glaze.Committees.Pool
