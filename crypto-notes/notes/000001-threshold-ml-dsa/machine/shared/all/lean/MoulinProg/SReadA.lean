import MoulinProg.SBase
/-! Packed vectors in a string of bytes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

namespace Rd
theorem has_nil {a : Vec} {o : Nat} : Has a o [] ↔ o ≤ a.size := by simp [has_iff]
theorem has_one {a : Vec} {o x : Nat} : Has a o [x] ↔ o < a.size ∧ rd a o = x := by
  rw [has_iff]
  exact ⟨fun h => ⟨h.1, h.2 0 (by simp)⟩, fun h => ⟨h.1, fun i hi => by
    have : i = 0 := by simpa using hi
    subst this; exact h.2⟩⟩
theorem has_cons {a : Vec} {o x : Nat} {b : Bytes} : Has a o (x :: b) ↔ (o < a.size ∧ rd a o = x) ∧ Has a (o + 1) b := by
  rw [← has_one]; exact Has.append (x := [x])
theorem getD_le {n x i : Nat} (h : i < n) : (Moulin.le n x).getD i 0 = x / 256 ^ i % 256 := by
  simp [Moulin.le, tab, List.getD_eq_getElem?_getD, h]
theorem le_digits {a : Vec} {o x : Nat} : ∀ n, (∀ i, i < n → rd a (o + i) = x / 256 ^ i % 256) → Num.le a.toList o n = x % 256 ^ n
  | 0, _ => by simp [Num.le, Nat.mod_one]
  | n + 1, h => by
    rw [le_step, le_digits n fun i hi => h i (by omega), getD_toList, h n (by omega), Nat.pow_succ, Nat.mod_mul, Nat.mul_comm]
theorem digit_le {a : Vec} {o : Nat} (b : Bnd a 256) {n i : Nat} (h : i < n) : Num.le a.toList o n / 256 ^ i % 256 = rd a (o + i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (1 + m) := ⟨n - i - 1, by omega⟩
  have p : 0 < (256 : Nat) ^ i := Nat.pow_pos (by decide)
  rw [le_split, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt (le_below b), Nat.zero_add, le_split, Nat.pow_one, Nat.add_mul_mod_self_right]
  have := b (o + i)
  simp only [Num.le, getD_toList, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
  omega
theorem has_le {a : Vec} {o n x : Nat} (b : Bnd a 256) (hx : x < 256 ^ n) : Has a o (Moulin.le n x) ↔ o + n ≤ a.size ∧ Num.le a.toList o n = x := by
  rw [has_iff, length_le]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i hi => ?_⟩
  · rw [le_digits n fun i hi => (h i hi).trans (getD_le hi), Nat.mod_eq_of_lt hx]
  · rw [getD_le hi, ← h, digit_le b hi]

def Within (lo hi x : Nat) : Prop := lo ≤ x ∧ x < hi
def SegP (a : Vec) (o n lo hi : Nat) : Prop := ∃ l : List FP, l.length = n ∧ Has a o (encP l) ∧ ∀ x ∈ l, Within lo hi x.val
def SegQ (a : Vec) (o n : Nat) : Prop := ∃ l : List Fq, l.length = n ∧ Has a o (encQ l)
def SegV (a : Vec) (s : Nat) (n : Nat × Nat) (lo hi : Nat) : Prop := ∃ v : E2E.Vec, v.Len n ∧ Has a s (encV v) ∧ ∀ x ∈ v.p, Within lo hi x.val
theorem natP_val {x : Nat} (h : x < 16291530649) : (nat x : FP).val = x := Nat.mod_eq_of_lt h
theorem natQ_val {x : Nat} (h : x < 8380417) : (nat x : Fq).val = x := Nat.mod_eq_of_lt h
theorem encP_one (x : FP) : encP [x] = Moulin.le 5 x.val := rfl
theorem encP_two (x y : FP) (l : List FP) : encP (x :: y :: l) = Moulin.le 9 (x.val + 2 ^ 34 * y.val) ++ encP l := rfl
theorem encQ_cons (x : Fq) (l : List Fq) : encQ (x :: l) = Moulin.le 3 x.val ++ encQ l := rfl
theorem pair_split {a : Vec} (b : Bnd a 256) (o : Nat) : Num.le a.toList o 8 % 2 ^ 34 = Num.le a.toList o 9 % 2 ^ 34 ∧
    Num.le a.toList (o + 1) 8 / 2 ^ 26 = Num.le a.toList o 9 / 2 ^ 34 := by
  have e1 : Num.le a.toList o 9 = _ := le_split (n := 8) (m := 1)
  have e2 : Num.le a.toList o 9 = _ := le_split (n := 1) (m := 8)
  have := le_below (o := o) (n := 1) b
  omega
theorem segP_iff {a : Vec} (b : Bnd a 256) {lo hi : Nat} (hh : hi ≤ 16291530649) : ∀ n o, o + lenP n ≤ a.size →
    (SegP a o n lo hi ↔ (∀ k, k < n / 2 → Within lo hi (Num.le a.toList (o + 9 * k) 8 % 2 ^ 34) ∧
      Within lo hi (Num.le a.toList (o + 9 * k + 1) 8 / 2 ^ 26)) ∧ (n % 2 = 1 → Within lo hi (Num.le a.toList (o + 9 * (n / 2)) 5)))
  | 0, o, h => ⟨fun _ => ⟨fun _ hk => absurd hk (by omega), fun e => absurd e (by omega)⟩, fun _ => ⟨[], rfl, has_nil.2 (by omega), nofun⟩⟩
  | 1, o, h => by
    refine ⟨fun ⟨l, hl, e, r⟩ => ⟨fun _ hk => absurd hk (by omega), fun _ => ?_⟩, fun e => ?_⟩
    · match l, hl with
      | [x], _ =>
        have := valP_lt x
        rw [encP_one] at e
        have e' := ((has_le b (by omega)).1 e).2
        rw [show o + 9 * (1 / 2) = o by omega, e']; exact r x (List.mem_singleton.2 rfl)
    · have w := e.2 rfl
      rw [show o + 9 * (1 / 2) = o by omega] at w
      have lb := le_below (o := o) (n := 5) b
      generalize hX : Num.le a.toList o 5 = X at w lb
      have v := natP_val (Nat.lt_of_lt_of_le w.2 hh)
      refine ⟨[nat X], rfl, ?_, fun x hx => ?_⟩
      · rw [encP_one, v]; exact (has_le b lb).2 ⟨h, hX⟩
      · rw [List.mem_singleton.1 hx, v]; exact w
  | n + 2, o, h => by
    have hl : lenP (n + 2) = 9 + lenP n := by unfold lenP; omega
    have ih := segP_iff b (lo := lo) hh n (o + 9) (by omega)
    have ps := pair_split b o
    have sh : ∀ k, o + 9 * (k + 1) = o + 9 + 9 * k := fun k => by omega
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega, sh]
    refine ⟨fun ⟨l, hl, e, r⟩ => ?_, fun e => ?_⟩
    · match l, hl with
      | x :: y :: l, hl =>
        have hx := valP_lt x; have hy := valP_lt y
        rw [encP_two] at e
        obtain ⟨e1, e2⟩ := Has.append.1 e
        rw [length_le] at e2
        have e' := ((has_le b (by omega)).1 e1).2
        have t := ih.1 ⟨l, by simpa using hl, e2, fun z hz => r z (by simp [hz])⟩
        refine ⟨fun k hk => ?_, t.2⟩
        cases k with
        | zero =>
          have a1 := r x (by simp); have a2 := r y (by simp)
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [ps.1, ps.2, e', show (x.val + 2 ^ 34 * y.val) % 2 ^ 34 = x.val by omega, show (x.val + 2 ^ 34 * y.val) / 2 ^ 34 = y.val by omega]
          exact ⟨a1, a2⟩
        | succ k => rw [sh]; exact t.1 k (by omega)
    · obtain ⟨l, hl, e2, r⟩ := ih.2 ⟨fun k hk => by have := e.1 (k + 1) (by omega); rwa [sh] at this, e.2⟩
      have w := e.1 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at w
      rw [ps.1, ps.2] at w
      have lb := le_below (o := o) (n := 9) b
      generalize hX : Num.le a.toList o 9 = X at w lb
      have v1 := natP_val (Nat.lt_of_lt_of_le w.1.2 hh)
      have v2 := natP_val (Nat.lt_of_lt_of_le w.2.2 hh)
      refine ⟨nat (X % 2 ^ 34) :: nat (X / 2 ^ 34) :: l, by rw [List.length_cons, List.length_cons, hl], ?_, fun z hz => ?_⟩
      · rw [encP_two, v1, v2, Nat.mod_add_div]
        exact Has.append.2 ⟨(has_le b lb).2 ⟨by omega, hX⟩, by rwa [length_le]⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · rw [v1]; exact w.1
        · rcases List.mem_cons.1 hz with rfl | hz
          · rw [v2]; exact w.2
          · exact r z hz
theorem segQ_iff {a : Vec} (b : Bnd a 256) : ∀ n o, o + 3 * n ≤ a.size →
    (SegQ a o n ↔ ∀ k, k < n → Num.le a.toList (o + 3 * k) 3 < 8380417)
  | 0, o, h => ⟨fun _ _ hk => absurd hk (by omega), fun _ => ⟨[], rfl, has_nil.2 (by omega)⟩⟩
  | n + 1, o, h => by
    have ih := segQ_iff b n (o + 3) (by omega)
    have sh : ∀ k, o + 3 * (k + 1) = o + 3 + 3 * k := fun k => by omega
    refine ⟨fun ⟨l, hl, e⟩ k hk => ?_, fun e => ?_⟩
    · match l, hl with
      | x :: l, hl =>
        have hx := valQ_lt x
        rw [encQ_cons] at e
        obtain ⟨e1, e2⟩ := Has.append.1 e
        rw [length_le] at e2
        cases k with
        | zero => rw [Nat.mul_zero, Nat.add_zero, ((has_le b (by omega)).1 e1).2]; exact hx
        | succ k => rw [sh]; exact ih.1 ⟨l, by simpa using hl, e2⟩ k (by omega)
    · obtain ⟨l, hl, e2⟩ := ih.2 fun k hk => by have := e (k + 1) (by omega); rwa [sh] at this
      have w := e 0 (by omega)
      rw [Nat.mul_zero, Nat.add_zero] at w
      have lb := le_below (o := o) (n := 3) b
      generalize hX : Num.le a.toList o 3 = X at w lb
      refine ⟨nat X :: l, by rw [List.length_cons, hl], ?_⟩
      rw [encQ_cons, natQ_val w]
      exact Has.append.2 ⟨(has_le b lb).2 ⟨by omega, hX⟩, by rwa [length_le]⟩
theorem segP_slice {a : Vec} {o n lo hi : Nat} (h : o + lenP n ≤ a.size) : SegP (slice a o (lenP n)) 0 n lo hi ↔ SegP a o n lo hi :=
  exists_congr fun l => and_congr_right fun hl => and_congr_left fun _ => Has.shift h (by rw [length_encP, hl]; omega)
theorem segQ_slice {a : Vec} {o n : Nat} (h : o + 3 * n ≤ a.size) : SegQ (slice a o (3 * n)) 0 n ↔ SegQ a o n :=
  exists_congr fun l => and_congr_right fun hl => Has.shift h (by rw [length_encQ, hl]; omega)
theorem segV_iff {a : Vec} (b : Bnd a 256) {s x y lo hi : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : s + 8 ≤ a.size) :
    SegV a s (x, y) lo hi ↔ Num.le a.toList s 4 = x ∧ Num.le a.toList (s + 4) 4 = y ∧ SegP a (s + 8) x lo hi ∧ SegQ a (s + 8 + lenP x) y := by
  have key : ∀ v : E2E.Vec, v.Len (x, y) → (Has a s (encV v) ↔ Num.le a.toList s 4 = x ∧ Num.le a.toList (s + 4) 4 = y ∧
      Has a (s + 8) (encP v.p) ∧ Has a (s + 8 + lenP x) (encQ v.q)) := fun v hv => by
    rw [encV, body, hv.1, hv.2, Has.append, Has.append, Has.append, has_le b (by omega), has_le b (by omega), List.length_append,
      length_le, length_le, length_encP, hv.1]
    exact ⟨fun ⟨⟨u, v⟩, w⟩ => ⟨u.2, v.2, w⟩, fun ⟨u, v, w⟩ => ⟨⟨⟨by omega, u⟩, by omega, v⟩, w⟩⟩
  refine ⟨fun ⟨v, hv, e, r⟩ => ?_, fun ⟨e1, e2, ⟨u, hp, e3, r⟩, v, hq, e4⟩ => ⟨⟨u, v⟩, ⟨hp, hq⟩, (key _ ⟨hp, hq⟩).2 ⟨e1, e2, e3, e4⟩, r⟩⟩
  obtain ⟨e1, e2, e3, e4⟩ := (key v hv).1 e
  exact ⟨e1, e2, ⟨v.p, hv.1, e3, r⟩, v.q, hv.2, e4⟩
theorem length_encV {v : E2E.Vec} {n : Nat × Nat} (h : v.Len n) : (encV v).length = 8 + lenP n.1 + 3 * n.2 := by
  rw [encV, List.length_append, List.length_append, length_le, length_le, length_body, h.1, h.2]; omega
theorem hasV_of {a : Vec} {s : Nat} {v : E2E.Vec} (h : Has a s (encV v)) : HasV a (s + 8) v := by
  rw [encV, body, Has.append, Has.append (x := encP v.p), List.length_append, length_le, length_le, length_encP] at h
  exact h.2
theorem lenP_le (n : Nat) : lenP n ≤ 6 * n := by unfold lenP; omega
end Rd
open Rd

theorem bor {p s : Prop} {_ : Decidable p} {_ : Decidable s} : bit p ||| bit s = bit (p ∨ s) := by
  by_cases a : p <;> by_cases c : s <;> simp [bit, *]
theorem band {p s : Prop} {_ : Decidable p} {_ : Decidable s} : bit p &&& bit s = bit (p ∧ s) := by
  by_cases a : p <;> by_cases c : s <;> simp [bit, *]
theorem bnot {p : Prop} {_ : Decidable p} : bit p ^^^ 1 = bit (¬ p) := by
  by_cases a : p <;> simp [bit, *]
theorem j_okp.spec (s : Vec) (n lo hi : Nat) (hs : s.size = lenP n) (hn : n < 2 ^ 32) (bs : Bnd s 256) (hh : hi ≤ 16291530649) :
    j_okp.Does O [n, lo, hi] [s] fun r _ => r = bit (SegP s 0 n lo hi) := by
  have hl : lenP n = 9 * (n / 2) + 5 * (n % 2) := rfl
  have sg := segP_iff bs (lo := lo) hh n 0 (by omega)
  simp only [Nat.zero_add] at sg
  vc_start; vc
  vc_for bad = bit (¬ ∀ j, j < k → Within lo hi (Num.le s.toList (9 * j) 8 % 2 ^ 34) ∧ Within lo hi (Num.le s.toList (9 * j + 1) 8 / 2 ^ 26))
  · exact (bit_neg fun h => h nofun).symm
  · vc
    rw [le_slice_zero (Nat.le_refl _)] at h_load64 h_load64_0
    rw [hbad, inv, bor, bor, bor, bor]
    refine bit_congr ?_
    rw [forall_lt_succ', ← h_load64.1, ← h_load64_0.1, ← ha, ← hb]
    unfold Within
    by_cases c : ∀ j, j < k → (lo ≤ Num.le s.toList (9 * j) 8 % 2 ^ 34 ∧ Num.le s.toList (9 * j) 8 % 2 ^ 34 < hi) ∧
      lo ≤ Num.le s.toList (9 * j + 1) 8 / 2 ^ 26 ∧ Num.le s.toList (9 * j + 1) 8 / 2 ^ 26 < hi
    · exact ⟨fun h z => by rcases h with (((h | h) | h) | h) | h; exact h c; all_goals omega, fun h => by
        by_cases z : (lo ≤ a ∧ a < hi) ∧ lo ≤ b ∧ b < hi
        · exact absurd ⟨c, z⟩ h
        · have : ((a < lo ∨ hi ≤ a) ∨ b < lo) ∨ hi ≤ b := by omega
          exact this.imp_left fun u => u.imp_left fun u => u.elim (fun u => .inl (.inr u)) .inr⟩
    · exact ⟨fun _ z => c z.1, fun _ => .inl (.inl (.inl (.inl c)))⟩
  · rw [Nat.pow_one] at inv
    vc
    · have e : Num.le s.toList (9 * (n / 2)) 5 = c := by
        rw [hc, h_load32.1, le_slice_zero (Nat.le_refl _), ho, Nat.pow_one, le_split (n := 4) (m := 1), show ∀ o, Num.le s.toList o 1 = rd s o from fun o => by simp [Num.le, rd_eq]]
      rw [hbad, inv, bor, bor, bnot]
      refine bit_congr ?_
      rw [sg, e]
      unfold Within
      exact ⟨fun h => ⟨Decidable.not_not.1 fun z => h (.inl (.inl z)), fun _ => by omega⟩,
        fun h z => by have := h.2 (by omega); rcases z with (z | z) | z; exact z h.1; omega; omega⟩
    · rw [inv, bnot]
      exact bit_congr (by rw [sg, Decidable.not_not]; exact ⟨fun h => ⟨h, fun _ => by omega⟩, And.left⟩)
theorem j_okq.spec (s : Vec) (n : Nat) (hs : s.size = 3 * n) (hn : n < 2 ^ 32) (b : Bnd s 256) :
    j_okq.Does O [n] [s] fun r _ => r = bit (SegQ s 0 n) := by
  have sg := segQ_iff b n 0 (by omega)
  simp only [Nat.zero_add] at sg
  vc_start; vc
  vc_for bad = bit (¬ ∀ j, j < k → Num.le s.toList (3 * j) 3 < 8380417)
  · exact (bit_neg fun h => h nofun).symm
  · vc
    have e : Num.le s.toList (3 * k) 3 = a := by rw [ha, le_step, le_two, getD_toList]
    rw [hbad, inv, bor]
    refine bit_congr ?_
    rw [forall_lt_succ', e]
    exact ⟨fun h z => h.elim (fun h => h z.1) fun _ => by omega, fun h => (Decidable.em _).elim (fun z => .inr (Nat.le_of_not_lt fun y => h ⟨z, y⟩)) .inl⟩
  · vc
    rw [inv, bnot]
    exact bit_congr (by rw [sg, Decidable.not_not])
theorem okv_run (s : Vec) (o x y lo hi : Nat) (ho : 8 ≤ o ∧ o + lenP x + 3 * y ≤ s.size ∧ s.size < 2 ^ 40) (hx : x < 2 ^ 28) (hy : y < 2 ^ 28)
    (b : Bnd s 256) (hh : hi ≤ 16291530649) :
    j_okv.Does O [o, x, y, lo, hi] [s] fun r _ => r = bit (SegV s (o - 8) (x, y) lo hi) := by
  vc_start
  vc_call (j_lenp.spec O x (by omega))
  subst h_j_lenp
  vc
  vc_call (j_okp.spec O _ x lo hi (size_slice (by omega)) (by omega) b.slice hh)
  vc_call (j_okq.spec O _ y (size_slice (by omega)) (by omega) b.slice)
  vc
  rw [le_slice_zero (Nat.le_refl _)] at h_load32 h_load32_0
  rw [h_j_okp, h_j_okq, h_load32.1, h_load32_0.1, band, band]
  refine bit_congr ?_
  rw [segV_iff b (by omega) (by omega) (by omega), segP_slice (by omega), segQ_slice (by omega), show o - 8 + 4 = o - 4 by omega,
    show o - 8 + 8 = o by omega, and_assoc, and_assoc]
end Threshold.JPf
