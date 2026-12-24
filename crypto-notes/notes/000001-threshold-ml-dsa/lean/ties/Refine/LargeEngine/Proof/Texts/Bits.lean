import Refine.LargeEngine.Statement.Rings
import Refine.SeedEngine.Proof.Wire
/-! # Strings of bits, and what a reader takes from them -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Rust Refine.SeedEngine Classical
open large_engine.base (Ring)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Bits and numbers -/
@[simp] theorem toBits_length (w n : ℕ) : (toBits w n).length = w := by simp [toBits]
@[simp] theorem toBits_zero (n : ℕ) : toBits 0 n = [] := rfl
@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl
theorem ofBits_cons (b : Bool) (l : Bits) : ofBits (b :: l) = b.toNat + 2 * ofBits l := by simp [ofBits, Nat.ofDigits_cons]
theorem ofBits_append (a b : Bits) : ofBits (a ++ b) = ofBits a + 2 ^ a.length * ofBits b := by
  simp [ofBits, Nat.ofDigits_append]
theorem ofBits_lt (l : Bits) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => rw [ofBits_cons, List.length_cons, pow_succ']; cases b <;> simp <;> omega
theorem testBit_ofBits (l : Bits) (i : ℕ) : (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    rw [ofBits_cons]
    cases i with
    | zero => cases b <;> simp [Nat.add_mod]
    | succ i => rw [Nat.testBit_succ, show (b.toNat + 2 * ofBits l) / 2 = ofBits l by cases b <;> simp; omega, ih]; rfl
theorem getD_toBits (w n i : ℕ) : (toBits w n).getD i false = (decide (i < w) && n.testBit i) := by
  by_cases h : i < w <;> simp [toBits, List.getD_eq_getElem?_getD, h]
theorem ofBits_toBits (w n : ℕ) : ofBits (toBits w n) = n % 2 ^ w :=
  Nat.eq_of_testBit_eq fun i => by rw [testBit_ofBits, getD_toBits, Nat.testBit_mod_two_pow]
theorem toBits_congr {w a b : ℕ} (h : ∀ i < w, a.testBit i = b.testBit i) : toBits w a = toBits w b :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem toBits_mod {w k : ℕ} (h : w ≤ k) (n : ℕ) : toBits w (n % 2 ^ k) = toBits w n :=
  toBits_congr fun i hi => by rw [Nat.testBit_mod_two_pow]; simp; omega
theorem toBits_ofBits (l : Bits) : toBits l.length (ofBits l) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [toBits, testBit_ofBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem ofBits_inj {a b : Bits} (h : a.length = b.length) (e : ofBits a = ofBits b) : a = b := by
  rw [← toBits_ofBits a, e, h, toBits_ofBits]
theorem toBits_add (a b n : ℕ) : toBits (a + b) n = toBits a n ++ toBits b (n / 2 ^ a) := by
  simp only [toBits, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp [Nat.testBit_div_two_pow, Nat.add_comm]
theorem ofBits_take (l : Bits) (n : ℕ) : ofBits (l.take n) = ofBits l % 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, testBit_ofBits, testBit_ofBits]
    by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD, h]
theorem ofBits_drop (l : Bits) (n : ℕ) : ofBits (l.drop n) = ofBits l / 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_div_two_pow, testBit_ofBits, testBit_ofBits]
    simp [List.getD_eq_getElem?_getD, Nat.add_comm]
theorem ofBits_eq_zero (l : Bits) : ofBits l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp
  | cons b l ih => rw [ofBits_cons, List.forall_mem_cons, ← ih]; cases b <;> simp
theorem ofBits_zeros (n : ℕ) : ofBits (List.replicate n false) = 0 := (ofBits_eq_zero _).2 fun _ h => (List.mem_replicate.1 h).2
theorem length_flatMap_toBits (w : ℕ) (v : List ℕ) : (v.flatMap (toBits w)).length = v.length * w := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, Nat.add_mul, Nat.add_comm]
theorem ofBits_flatMap {w : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < 2 ^ w) : ofBits (v.flatMap (toBits w)) = Nat.ofDigits (2 ^ w) v := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons, ofBits_append, ofBits_toBits, toBits_length, ih fun x hx => h x (by simp [hx]), Nat.ofDigits_cons,
      Nat.mod_eq_of_lt (h a (by simp))]

/-! ## Bytes -/
@[simp] theorem textBytes_length (l : Bits) : (textBytes l).length = (l.length + 7) / 8 := by simp [textBytes]
@[simp] theorem textOf_length (b : Bytes) : (textOf b).length = 8 * b.length := by simp [textOf]
theorem number_lt_bits (b : Bytes) : number b < 2 ^ (8 * b.length) := by rw [pow_mul]; exact number_lt b
theorem ofBits_textOf (b : Bytes) : ofBits (textOf b) = number b := by
  rw [textOf, ofBits_toBits, Nat.mod_eq_of_lt (number_lt_bits b)]
theorem number_textBytes (l : Bits) : number (textBytes l) = ofBits l := by
  rw [textBytes, number_le, Nat.mod_eq_of_lt]
  rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
  exact (ofBits_lt l).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
theorem textBytes_textOf (b : Bytes) : textBytes (textOf b) = b := by
  rw [textBytes, ofBits_textOf, textOf_length, show (8 * b.length + 7) / 8 = b.length by omega, le_number]
theorem textOf_textBytes (l : Bits) : textOf (textBytes l) = l ++ List.replicate (8 * ((l.length + 7) / 8) - l.length) false := by
  refine ofBits_inj (by simp; omega) ?_
  rw [ofBits_textOf, number_textBytes, ofBits_append, ofBits_zeros]; simp
theorem spent_fill (n : ℕ) : Spent (List.replicate (8 * ((n + 7) / 8) - n) false) :=
  ⟨by simp; omega, fun _ h => (List.mem_replicate.1 h).2⟩
/-- A text with a spent rest is the text of the bytes of what was read. -/
theorem textBytes_of_spent {b : Bytes} {l r : Bits} (h : textOf b = l ++ r) (hr : Spent r) : textBytes l = b := by
  have e := congrArg List.length h
  have e' := congrArg ofBits h
  rw [ofBits_textOf, ofBits_append, (ofBits_eq_zero r).2 hr.2] at e'
  simp only [textOf_length, List.length_append] at e
  have := hr.1
  rw [textBytes, show (l.length + 7) / 8 = b.length by omega, show ofBits l = number b by omega, le_number]
theorem textBytes_flatMap {w : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < 2 ^ w) : textBytes (v.flatMap (toBits w)) = pack w v := by
  rw [textBytes, length_flatMap_toBits, ofBits_flatMap h, pack]
theorem low_lt (ρ : Ring) (bits : ℕ) (x : ℤ) : low ρ bits x < 2 ^ bits := Nat.mod_lt _ (by positivity)
theorem shown_length (ρ : Ring) (bits : ℕ) (g : Grid) (c : ℕ) : (g.shown ρ bits c).length = g.count := by simp [Grid.shown]
theorem text_length (ρ : Ring) (bits : ℕ) (g : Grid) : (g.text ρ bits).length = g.planes * (g.count * bits) := by
  simp [Grid.text, List.length_flatMap, Grid.shown, Function.comp_def]

/-! ## Readers -/
/-- Value i of a run of values with this width. -/
def valueAt (bits : ℕ) (l : Bits) (i : ℕ) : ℕ := ofBits ((l.drop (i * bits)).take bits)
theorem valueAt_lt (bits : ℕ) (l : Bits) (i : ℕ) : valueAt bits l i < 2 ^ bits := by
  rw [valueAt, ofBits_take]; exact Nat.mod_lt _ (by positivity)
theorem takeValues_eq (ρ : Ring) (bits count : ℕ) (l : Bits) : takeValues ρ bits count l =
    if count * bits ≤ l.length ∧ (ρ = .Q → ∀ i < count, valueAt bits l i < q) then
      .ok ((List.range count).map (valueAt bits l), l.drop (count * bits)) else .error .Malformed := by
  unfold takeValues
  refine if_congr (and_congr_right fun _ => imp_congr_right fun _ => ?_) rfl rfl
  simp [valueAt]
theorem flatMap_valueAt {bits count : ℕ} {l : Bits} (h : count * bits ≤ l.length) :
    ((List.range count).map (valueAt bits l)).flatMap (toBits bits) = l.take (count * bits) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at h
    rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega), Nat.succ_mul, List.take_add]
    congr 1
    have e : ((l.drop (n * bits)).take bits).length = bits := by simp; omega
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, valueAt]
    conv_lhs => rw [← e]
    rw [e]
    conv_rhs => rw [← toBits_ofBits ((l.drop (n * bits)).take bits), e]
theorem takeValues_ok {ρ : Ring} {bits count : ℕ} {l r : Bits} {v : List ℕ} (h : takeValues ρ bits count l = .ok (v, r)) :
    v.length = count ∧ (∀ x ∈ v, x < 2 ^ bits) ∧ (ρ = .Q → ∀ x ∈ v, x < q) ∧ l = v.flatMap (toBits bits) ++ r := by
  rw [takeValues_eq] at h
  split at h
  · rename_i c
    obtain ⟨rfl, rfl⟩ : (List.range count).map (valueAt bits l) = v ∧ l.drop (count * bits) = r := by simpa using h
    refine ⟨by simp, ?_, fun e => ?_, by rw [flatMap_valueAt c.1, List.take_append_drop]⟩
    · simpa using fun i _ => valueAt_lt bits l i
    · simpa using c.2 e
  · cases h
theorem takeValues_error {ρ : Ring} {bits count : ℕ} {l : Bits} {e : Abort} (h : takeValues ρ bits count l = .error e) : e = .Malformed := by
  rw [takeValues_eq] at h
  split at h <;> cases h; rfl
theorem valueAt_flatMap {bits : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < 2 ^ bits) (r : Bits) {i : ℕ} (hi : i < v.length) :
    valueAt bits (v.flatMap (toBits bits) ++ r) i = v[i] := by
  induction v generalizing i with
  | nil => simp at hi
  | cons a v ih =>
    cases i with
    | zero =>
      rw [valueAt, List.flatMap_cons, List.append_assoc, zero_mul, List.drop_zero, List.take_left' (toBits_length _ _), ofBits_toBits]
      exact Nat.mod_eq_of_lt (h a (by simp))
    | succ i =>
      have := ih (fun x hx => h x (by simp [hx])) (i := i) (by simpa using hi)
      rw [valueAt, List.flatMap_cons, List.append_assoc, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (toBits_length _ _)]
      exact this
/-- A reader gives back the values that were written. -/
theorem takeValues_written {ρ : Ring} {bits : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < 2 ^ bits) (hq : ρ = .Q → ∀ x ∈ v, x < q) (r : Bits) :
    takeValues ρ bits v.length (v.flatMap (toBits bits) ++ r) = .ok (v, r) := by
  have e : (List.range v.length).map (valueAt bits (v.flatMap (toBits bits) ++ r)) = v :=
    List.ext_getElem (by simp) fun i _ h2 => by simp [valueAt_flatMap h r h2]
  rw [takeValues_eq, if_pos ⟨by simp, fun c i hi => by rw [valueAt_flatMap h r hi]; exact hq c _ (by simp)⟩, e,
    List.drop_left' (length_flatMap_toBits _ _)]

/-- The lists of values of the next planes. -/
def takeLists (ρ : Ring) (bits count : ℕ) (l : Bits) (planes : ℕ) : Except Abort (List (List ℕ) × Bits) :=
  (List.range planes).foldlM (init := ([], l)) fun x _ => (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ bits count x.2
theorem takeGrid_eq (ρ : Ring) (bits planes count : ℕ) (l : Bits) :
    takeGrid ρ bits planes count l = (fun x => (Grid.ofLists count x.1, x.2)) <$> takeLists ρ bits count l planes := rfl
theorem takeLists_zero (ρ : Ring) (bits count : ℕ) (l : Bits) : takeLists ρ bits count l 0 = .ok ([], l) := rfl
theorem takeLists_succ (ρ : Ring) (bits count : ℕ) (l : Bits) (n : ℕ) : takeLists ρ bits count l (n + 1) =
    takeLists ρ bits count l n >>= fun x => (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ bits count x.2 := by
  simp [takeLists, List.range_succ, List.foldlM_append]
theorem takeLists_ok {ρ : Ring} {bits count n : ℕ} {l r : Bits} {v : List (List ℕ)} (h : takeLists ρ bits count l n = .ok (v, r)) :
    v.length = n ∧ (∀ y ∈ v, y.length = count ∧ (∀ x ∈ y, x < 2 ^ bits) ∧ (ρ = .Q → ∀ x ∈ y, x < q)) ∧
      l = v.flatMap (·.flatMap (toBits bits)) ++ r := by
  induction n generalizing v r with
  | zero => cases h; simp
  | succ n ih =>
    rw [takeLists_succ] at h
    cases e : takeLists ρ bits count l n with
    | error _ => rw [e] at h; cases h
    | ok x =>
      rw [e] at h
      cases e' : takeValues ρ bits count x.2 with
      | error _ => simp only [bind, Except.bind, e'] at h; cases h
      | ok y =>
        simp only [bind, Except.bind, e'] at h
        cases h
        obtain ⟨h1, h2, h3⟩ := ih (v := x.1) (r := x.2) e
        obtain ⟨g1, g2, g3, g4⟩ := takeValues_ok (v := y.1) (r := y.2) e'
        refine ⟨by simp [h1], fun z hz => ?_, by rw [h3, g4]; simp⟩
        rcases List.mem_append.1 hz with c | c
        · exact h2 z c
        · rw [List.mem_singleton.1 c]; exact ⟨g1, g2, g3⟩
theorem takeLists_error {ρ : Ring} {bits count n : ℕ} {l : Bits} {e : Abort} (h : takeLists ρ bits count l n = .error e) : e = .Malformed := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [takeLists_succ] at h
    cases c : takeLists ρ bits count l n with
    | error _ => rw [c] at h; cases h; exact ih c
    | ok x =>
      rw [c] at h
      cases c' : takeValues ρ bits count x.2 with
      | error _ => simp only [bind, Except.bind, c'] at h; cases h; exact takeValues_error c'
      | ok y => simp only [bind, Except.bind, c'] at h; cases h
theorem takeGrid_error {ρ : Ring} {bits planes count : ℕ} {l : Bits} {e : Abort} (h : takeGrid ρ bits planes count l = .error e) :
    e = .Malformed := by
  rw [takeGrid_eq] at h
  cases c : takeLists ρ bits count l planes with
  | error _ => rw [c] at h; cases h; exact takeLists_error c
  | ok x => rw [c] at h; cases h
theorem takeLists_written {ρ : Ring} {bits count : ℕ} (f : ℕ → List ℕ) (n : ℕ) (h : ∀ c < n, (f c).length = count ∧
    (∀ x ∈ f c, x < 2 ^ bits) ∧ (ρ = .Q → ∀ x ∈ f c, x < q)) (r : Bits) :
    takeLists ρ bits count ((List.range n).flatMap (fun c => (f c).flatMap (toBits bits)) ++ r) n = .ok ((List.range n).map f, r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := h n (by omega)
    rw [takeLists_succ, List.range_succ, List.flatMap_append, List.append_assoc, ih fun c hc => h c (by omega)]
    simp only [bind, Except.bind, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← h1, takeValues_written h2 h3]
    simp [Functor.map, Except.map]
theorem low_lt_q (bits : ℕ) (x : ℤ) : low .Q bits x < q := by
  have : (0 : ℤ) < (size .Q : ℕ) := by simp [size]
  have := Int.emod_lt_of_pos x this
  have h : size .Q = q := rfl
  exact (Nat.mod_le _ _).trans_lt (by omega)
/-- A reader gives back the low bits of the planes that were written. -/
theorem takeGrid_text (ρ : Ring) (bits : ℕ) (g : Grid) (r : Bits) : takeGrid ρ bits g.planes g.count (g.text ρ bits ++ r) =
    .ok (Grid.ofLists g.count ((List.range g.planes).map (g.shown ρ bits)), r) := by
  rw [takeGrid_eq, Grid.text, takeLists_written (g.shown ρ bits) _ fun c _ => ⟨shown_length .., ?_, ?_⟩]
  · rfl
  · simpa [Grid.shown] using fun i _ => low_lt ρ bits _
  · rintro rfl
    simpa [Grid.shown] using fun i _ => low_lt_q bits _
theorem takeGrid_ok {ρ : Ring} {bits planes count : ℕ} {l r : Bits} {g : Grid} (h : takeGrid ρ bits planes count l = .ok (g, r)) :
    g.planes = planes ∧ g.count = count ∧ l.length = planes * (count * bits) + r.length ∧ r = l.drop (planes * (count * bits)) ∧
      ∀ c i, 0 ≤ g.val c i ∧ g.val c i < 2 ^ bits ∧ (ρ = .Q → g.val c i < q) := by
  rw [takeGrid_eq] at h
  cases c : takeLists ρ bits count l planes with
  | error _ => rw [c] at h; cases h
  | ok x =>
    rw [c] at h
    cases h
    obtain ⟨h1, h2, h3⟩ := takeLists_ok (v := x.1) (r := x.2) c
    have e : (x.1.flatMap (·.flatMap (toBits bits))).length = planes * (count * bits) := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => count * bits) fun y hy => by rw [length_flatMap_toBits, (h2 y hy).1]]
      simp [h1]
    refine ⟨h1, rfl, by rw [h3, List.length_append, e], by rw [h3, List.drop_left' e], fun c i => ?_⟩
    have k : ∀ m, 0 < m → (∀ y ∈ x.1, ∀ a ∈ y, a < m) → (x.1.getD c []).getD i 0 < m := fun m hm hy => by
      by_cases c1 : c < x.1.length
      · rw [List.getD_eq_getElem _ _ c1]
        by_cases c2 : i < x.1[c].length
        · rw [List.getD_eq_getElem _ _ c2]; exact hy _ (List.getElem_mem _) _ (List.getElem_mem _)
        · rwa [List.getD_eq_default _ _ (by omega)]
      · rwa [List.getD_eq_default x.1 _ (by omega)]
    refine ⟨Int.natCast_nonneg _, ?_, fun e => ?_⟩
    · show ((_ : ℕ) : ℤ) < _
      exact_mod_cast k _ (by positivity) fun y hy => (h2 y hy).2.1
    · show ((_ : ℕ) : ℤ) < _
      exact_mod_cast k _ (by norm_num) fun y hy => (h2 y hy).2.2 e

end Refine.LargeEngine.Proof
