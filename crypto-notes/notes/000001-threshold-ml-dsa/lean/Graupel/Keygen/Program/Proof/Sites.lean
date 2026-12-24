import Graupel.Keygen.Program.Statement.Program
/-! # Places: bounds, pairs, and that no two values share a place -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)

def Joins (pairs : List (ℕ × ℕ)) (p a b : ℕ) : Prop :=
  a % 16384 = b % 16384 ∧ (pairs[p]? = some (a / 16384, b / 16384) ∨ pairs[p]? = some (b / 16384, a / 16384))
/-- A pair joins the places a and b, and their product lies at prod a b. -/
def Meets (a b : ℕ) : Prop := ∃ j < 108, Joins pairs j a b ∧ Joins pairs j b a ∧ prod a b = 16384 * (95 + j) + a % 16384
/-- The values that the lines open, and the lines before round n. -/
def total (ls : List Line) : ℕ := (ls.map Line.len).sum
def before (n : ℕ) : List Line := (List.range' 4 (n - 4)).flatMap rounds
/-- Each mask of an opening lies in a ciphertext, serves no other opening, and is no source of a sign. -/
def Once : Prop := ∀ l ∈ order, ∀ i < l.len, ∀ m ∈ l.mask i, m < 16384 * 95 ∧ ¬ Source m ∧
  ∀ l' ∈ order, ∀ i' < l'.len, l'.mask i' = some m → l' = l ∧ i' = i
/-- The counts of each round. No ordered pair stands twice, a ciphertext stands in at most three places of pairs, and at most
2 ^ 21 values are opened. -/
def Counts : Prop := shown.length = 347784 ∧ pairs.length = 108 ∧ pairs.Nodup ∧
  (∀ k, (pairs.countP fun p => p.1 = k) + (pairs.countP fun p => p.2 = k) ≤ 3) ∧
  (List.range' 4 14).map (fun n => ((rounds n).map Line.len).sum) =
    [648975, 143998, 67132, 183581, 122892, 6, 6, 2, 84, 40, 20, 8, 4, 2] ∧ shown.length + (order.map Line.len).sum ≤ 2 ^ 21
section
variable {v v' j j' t t' s s' n n' a : ℕ}
theorem pairs_len : pairs.length = 108 := by decide +kernel
theorem stack_lt (hv : v < 98304) (hj : j < 6) : stack v j < 16384 * 36 := by unfold stack; omega
theorem twin_lt (ht : t < 343680) (hs : s < 2) : twin t s < 16384 * 74 := by unfold twin stack; split_ifs <;> omega
theorem free_lt (hn : n < 347409) : free n < 16384 * 95 := by unfold free; split_ifs <;> omega
theorem stack_inj (hj : j < 6) (hj' : j' < 6) (e : stack v j = stack v' j') : v = v' ∧ j = j' := by
  unfold stack at e; omega
theorem twin_inj (hs : s < 2) (hs' : s' < 2) (e : twin t s = twin t' s') : t = t' ∧ s = s' := by
  unfold twin at e
  split_ifs at e
  · have := stack_inj (by omega) (by omega) e; omega
  · unfold stack at e; omega
  · unfold stack at e; omega
  · omega
theorem free_inj (e : free n = free n') : n = n' := by unfold free at e; split_ifs at e <;> omega
theorem stack_ne_twin (hv : v < 85674) (hj : j < 6) (hs : s < 2) : stack v j ≠ twin t s := fun e => by
  unfold twin at e
  split_ifs at e
  · have := stack_inj hj (by omega) e; omega
  · have := stack_lt (v := v) (by omega) hj; omega
theorem stack_ne_free (hv : v < 98304) (hj : j < 6) : stack v j ≠ free n := fun e => by
  have := stack_lt hv hj; unfold free at e; split_ifs at e <;> omega
theorem twin_ne_free (ht : t < 343680) (hs : s < 2) : twin t s ≠ free n := fun e => by
  unfold twin free stack at e; split_ifs at e <;> omega
theorem meets_of {a b : ℕ} (e : a % 16384 = b % 16384) (m : (a / 16384, b / 16384) ∈ pairs) : Meets a b := by
  have lt := List.idxOf_lt_length_of_mem m
  have g : pairs[pairs.idxOf (a / 16384, b / 16384)]? = some (a / 16384, b / 16384) := by
    rw [List.getElem?_eq_getElem lt, List.getElem_idxOf]
  exact ⟨_, pairs_len ▸ lt, ⟨e, .inl g⟩, ⟨e.symm, .inr g⟩, rfl⟩
theorem row_pairs : ∀ (s : Fin 6) (l g : Fin 3), (6 * s.val + l.val, 6 * s.val + (3 + g.val)) ∈ pairs := by decide +kernel
theorem twin_pairs : ∀ b < 19, (36 + 2 * b, 36 + 2 * b + 1) ∈ pairs := by decide +kernel
theorem square_pairs : ∀ k < 95, k = 50 ∨ k = 51 ∨ 52 ≤ k ∧ k % 2 = 0 ∨ 73 ≤ k → (k, k) ∈ pairs := by decide +kernel
theorem meets_self {a : ℕ} (h : a / 16384 < 95) (k : a / 16384 = 50 ∨ a / 16384 = 51 ∨ 52 ≤ a / 16384 ∧ a / 16384 % 2 = 0 ∨ 73 ≤ a / 16384) :
    Meets a a := meets_of rfl (square_pairs _ h k)
theorem meets_row (hv : v < 98304) (hj : j < 3) (hj' : j' < 3) : Meets (stack v j) (stack v (3 + j')) := by
  refine meets_of (by unfold stack; omega) ?_
  rw [show stack v j / 16384 = 6 * (v / 16384) + j by unfold stack; omega,
    show stack v (3 + j') / 16384 = 6 * (v / 16384) + (3 + j') by unfold stack; omega]
  exact row_pairs ⟨_, by omega⟩ ⟨_, hj⟩ ⟨_, hj'⟩
theorem meets_twin (ht : t < 343680) : Meets (twin t 0) (twin t 1) := by
  unfold twin
  split_ifs
  · rw [show t % 3 + 3 * 0 = t % 3 by omega, show t % 3 + 3 * 1 = 3 + t % 3 by omega]
    exact meets_row (by omega) (by omega) (by omega)
  · refine meets_of (by omega) ?_
    rw [show (16384 * (36 + 2 * ((t - 37890) / 16384) + 0) + (t - 37890) % 16384) / 16384 = 36 + 2 * ((t - 37890) / 16384) by omega,
      show (16384 * (36 + 2 * ((t - 37890) / 16384) + 1) + (t - 37890) % 16384) / 16384 = 36 + 2 * ((t - 37890) / 16384) + 1 by omega]
    exact twin_pairs _ (by omega)
theorem meets_free (hn : n < 347409) : Meets (free n) (free n) :=
  meets_self (by unfold free; split_ifs <;> omega) (by unfold free; split_ifs <;> omega)
theorem meets_source (h : Source a) : Meets a a ∧ a < 16384 * 95 := by
  rcases h with ⟨t, h1, h2, rfl⟩ | ⟨n, h, rfl⟩
  · exact ⟨meets_self (by unfold twin; rw [if_neg (by omega)]; omega) (by unfold twin; rw [if_neg (by omega)]; omega),
      (twin_lt h2 (by omega)).trans (by norm_num)⟩
  · exact ⟨meets_free (by omega), free_lt (by omega)⟩
theorem meets_trit (h : 153728 ≤ t) (ht : t < 159360) : Meets (twin t 1) (twin t 1) :=
  meets_self (by unfold twin; rw [if_neg (by omega)]; omega) (by unfold twin; rw [if_neg (by omega)]; omega)
theorem Meets.lt {a b : ℕ} (h : Meets a b) : prod a b < one := by
  obtain ⟨j, lt, -, -, e⟩ := h; unfold one; omega
theorem mem_shown' {x : ℕ} : x ∈ shown ↔ ∃ a, Source a ∧ x = prod a a := by
  unfold shown
  rw [List.mem_filter, decide_eq_true_eq, List.mem_range'_1]
  refine and_iff_right_of_imp ?_
  rintro ⟨a, h, rfl⟩
  obtain ⟨j, lt, -, -, e⟩ := (meets_source h).1
  omega
theorem source_shown (h : Source a) : shown[shown.idxOf (prod a a)]? = some (prod a a) := by
  have m : prod a a ∈ shown := mem_shown'.2 ⟨a, h, rfl⟩
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m), List.getElem_idxOf]
theorem order_nodup : order.Nodup := by decide +kernel

/-! ## Each mask once -/
/-- The kind of place of a line's masks, and the numbers that they take in it. -/
def kind : Line → ℕ | .links => 0 | .tie .. => 1 | .trits | .thin _ | .lock _ | .mirror => 2 | .cubes | .good | .masked => 4 | _ => 3
def low : Line → ℕ
  | .links => 3 | .tie f _ => f | .trits => 2 * 153728 | .thin s => 2 * (159360 + 61440 * s) | .lock j => 2 * (30464 * j)
  | .mirror => 2 * 152320 | l => l.blind
def step : Line → ℕ | .trits | .thin _ => 2 | _ => 1
def odd : Line → ℕ | .thin _ => 1 | _ => 0
def number (l : Line) (i : ℕ) : ℕ := low l + step l * i + odd l
def site (k x : ℕ) : ℕ := if k = 0 then stack (x / 3) (x % 3) else if k = 1 then longMask x else if k = 2 then twin (x / 2) (x % 2) else free x
def top (k : ℕ) : ℕ := if k ≤ 1 then 256974 else if k = 2 then 2 * 343680 else 347409
theorem mask_site {l : Line} {i m : ℕ} (h : l.mask i = some m) : kind l < 4 ∧ m = site (kind l) (number l i) := by
  cases l <;> simp only [Line.mask, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp -implicitDefEqProofs only [kind, number, low, step, odd, site, reduceIte, Nat.reduceEqDiff, Nat.reduceLT, true_and, Nat.one_mul, Nat.add_zero] <;>
    congr 1 <;> omega
theorem spans : ∀ l ∈ order, kind l < 4 → low l + step l * l.len ≤ top (kind l) ∧ odd l < step l ∧
    (kind l = 3 → 163464 ≤ low l) ∧ (kind l = 2 → odd l = 1 ∨ low l + step l * l.len ≤ 2 * 159360) ∧ (odd l = 1 → low l % 2 = 0) ∧
    step l ≤ 2 := by decide +kernel
theorem apart : ∀ l ∈ order, ∀ l' ∈ order, kind l < 4 → kind l = kind l' → l = l' ∨
    low l + step l * l.len ≤ low l' ∨ low l' + step l' * l'.len ≤ low l := by decide +kernel
theorem site_inj {k k' x x' : ℕ} (hk : k < 4) (hk' : k' < 4) (hx : x < top k) (hx' : x' < top k') (e : site k x = site k' x') :
    k = k' ∧ x = x' := by
  unfold site longMask top at *
  split_ifs at e hx hx' <;> first
    | omega
    | (have := stack_inj (by omega) (by omega) e; omega)
    | (have := twin_inj (by omega) (by omega) e; omega)
    | (have := free_inj e; omega)
    | exact absurd e (stack_ne_twin (by omega) (by omega) (by omega))
    | exact absurd e.symm (stack_ne_twin (by omega) (by omega) (by omega))
    | exact absurd e (stack_ne_free (by omega) (by omega))
    | exact absurd e.symm (stack_ne_free (by omega) (by omega))
    | exact absurd e (twin_ne_free (by omega) (by omega))
    | exact absurd e.symm (twin_ne_free (by omega) (by omega))
theorem number_lt {l : Line} {i : ℕ} (hi : i < l.len) (o : odd l < step l) : low l ≤ number l i ∧ number l i < low l + step l * l.len := by
  have := Nat.mul_le_mul_left (step l) (show i + 1 ≤ l.len from hi)
  unfold number; rw [Nat.mul_succ] at this; omega
theorem once : Once := fun l hl i hi m hm => by
  obtain ⟨k, rfl⟩ := mask_site hm
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spans l hl k
  have b := number_lt hi a2
  refine ⟨?_, ?_, fun l' hl' i' hi' hm' => ?_⟩
  · unfold site longMask top at *
    split_ifs at a1 ⊢ <;> first
      | omega
      | exact (stack_lt (by omega) (by omega)).trans (by norm_num)
      | exact (twin_lt (by omega) (by omega)).trans (by norm_num)
      | exact free_lt (by omega)
  · rintro (⟨t, h1, h2, e⟩ | ⟨n, h, e⟩)
    · have := site_inj (k' := 2) (x' := 2 * t) k (by omega) (by omega) (by unfold top; simp; omega)
        (e.trans (by simp [site]))
      have s : step l = 1 ∨ step l = 2 := by omega
      unfold number at this b
      rcases s with s | s <;> simp only [s] at this b a2 a4 <;> omega
    · have := site_inj (k' := 3) (x' := n) k (by omega) (by omega) (by unfold top; simp; omega) (e.trans (by simp [site]))
      omega
  · obtain ⟨k', e⟩ := mask_site hm'
    obtain ⟨c1, c2, -⟩ := spans l' hl' k'
    have b' := number_lt hi' c2
    obtain ⟨e1, e2⟩ := site_inj k k' (by omega) (by omega) e
    obtain rfl : l = l' := by have := apart l hl l' hl' k e1; rcases this with h | h | h; exacts [h, by omega, by omega]
    unfold number at e2
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left (show 0 < step l by omega) (by omega)).symm⟩

/-! ## Counts -/
theorem square_index : ∀ k < 95, (k = 50 → pairs.idxOf (k, k) = 73) ∧ (52 ≤ k → k ≤ 72 → k % 2 = 0 → pairs.idxOf (k, k) = 49 + k / 2) ∧
    (73 ≤ k → pairs.idxOf (k, k) = 13 + k) := by decide +kernel
theorem shown_iff {x : ℕ} : x ∈ shown ↔ 16384 * 168 + 6782 ≤ x ∧ x < 16384 * 169 ∨ 16384 * 170 ≤ x ∧ x < 16384 * 181 ∨
    16384 * 181 + 10878 ≤ x ∧ x < 16384 * 191 + 4996 := by
  rw [mem_shown']
  constructor
  · rintro ⟨a, ⟨t, h1, h2, e⟩ | ⟨n, h, e⟩, rfl⟩
    · rw [twin, if_neg (by omega)] at e
      have := square_index (a / 16384) (by omega)
      unfold prod; omega
    · have := square_index (a / 16384) (by unfold free at e; split_ifs at e <;> omega)
      unfold free at e; unfold prod; split_ifs at e <;> omega
  · have of (a : ℕ) (h : Source a) (e : 16384 * (95 + pairs.idxOf (a / 16384, a / 16384)) + a % 16384 = x) :
        ∃ a, Source a ∧ x = prod a a := ⟨a, h, e.symm⟩
    have tw (t : ℕ) (h1 : 159360 ≤ t) (h2 : t < 343680) : Source (16384 * (36 + 2 * ((t - 37890) / 16384) + 0) + (t - 37890) % 16384) :=
      .inl ⟨t, h1, h2, by rw [twin, if_neg (by omega)]⟩
    have fr (n : ℕ) (h : n < 163464) : Source (free n) := .inr ⟨n, h, rfl⟩
    rintro (h | h | h)
    · refine of _ (tw (37890 + 16384 * 7 + x % 16384) (by omega) (by omega)) ?_
      have := square_index 50 (by omega)
      rw [show (16384 * (36 + 2 * ((37890 + 16384 * 7 + x % 16384 - 37890) / 16384) + 0) +
        (37890 + 16384 * 7 + x % 16384 - 37890) % 16384) / 16384 = 50 by omega]; omega
    · by_cases c : x < 16384 * 180 + 10878
      · refine of _ (tw (37890 + 16384 * (x / 16384 - 162) + x % 16384) (by omega) (by omega)) ?_
        have := square_index (2 * (x / 16384 - 144)) (by omega)
        rw [show (16384 * (36 + 2 * ((37890 + 16384 * (x / 16384 - 162) + x % 16384 - 37890) / 16384) + 0) +
          (37890 + 16384 * (x / 16384 - 162) + x % 16384 - 37890) % 16384) / 16384 = 2 * (x / 16384 - 144) by omega]; omega
      · refine of _ (fr (x - (16384 * 180 + 10878)) (by omega)) ?_
        have := square_index 72 (by omega)
        have e : free (x - (16384 * 180 + 10878)) = x - 16384 * 108 := by unfold free; rw [if_pos (by omega)]; omega
        rw [e, show (x - 16384 * 108) / 16384 = 72 by omega]; omega
    · refine of _ (fr (x - (16384 * 181 + 10878) + 5506) (by omega)) ?_
      have e : free (x - (16384 * 181 + 10878) + 5506) = x - 16384 * 108 := by unfold free; split_ifs <;> omega
      have := square_index ((x - 16384 * 108) / 16384) (by omega)
      rw [e]; omega
theorem ranges_length {l : List ℕ} {a b c d e f : ℕ} (nd : l.Nodup) (h1 : a + b ≤ c) (h2 : c + d ≤ e)
    (h : ∀ x, x ∈ l ↔ a ≤ x ∧ x < a + b ∨ c ≤ x ∧ x < c + d ∨ e ≤ x ∧ x < e + f) : l.length = b + d + f := by
  have p : l.Perm (List.range' a b ++ List.range' c d ++ List.range' e f) := by
    refine (List.perm_ext_iff_of_nodup nd ?_).2 fun x => by simp only [h, List.mem_append, List.mem_range'_1, or_assoc]
    simp only [List.nodup_append, List.mem_append, List.mem_range'_1]
    exact ⟨⟨List.nodup_range' .., List.nodup_range' .., fun x hx y hy => by omega⟩, List.nodup_range' .., fun x hx y hy => by omega⟩
  simpa [Nat.add_assoc] using p.length_eq
theorem shown_len : shown.length = 347784 :=
  ranges_length (a := 16384 * 168 + 6782) (b := 9602) (c := 16384 * 170) (d := 16384 * 11) (e := 16384 * 181 + 10878) (f := 157958)
    (by unfold shown; exact (List.nodup_range' ..).filter _) (by norm_num) (by norm_num) fun x => by rw [shown_iff]
theorem counts : Counts := by
  refine ⟨shown_len, pairs_len, by decide +kernel, fun k => ?_, by decide +kernel, by rw [shown_len]; decide +kernel⟩
  have few : ∀ k < 95, (pairs.countP fun p => p.1 = k) + (pairs.countP fun p => p.2 = k) ≤ 3 := by decide +kernel
  have all : ∀ p ∈ pairs, p.1 < 95 ∧ p.2 < 95 := by decide +kernel
  by_cases c : k < 95
  · exact few k c
  · rw [List.countP_eq_zero.2 fun p hp => by have := all p hp; simp; omega,
      List.countP_eq_zero.2 fun p hp => by have := all p hp; simp; omega]; omega
end

/-! ## Lines -/
variable {ls ms : List Line} {l : Line} {n : ℕ}
theorem before_succ (hn : 4 ≤ n) : before (n + 1) = before n ++ rounds n := by
  rw [before, before, show n + 1 - 4 = (n - 4) + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show 4 + (n - 4) = n by omega]
theorem before_prefix (hn : n ≤ 18) : before n <+: order := by
  refine ⟨(List.range' (4 + (n - 4)) (14 - (n - 4))).flatMap rounds, ?_⟩
  rw [before, order, ← List.flatMap_append, List.range'_append_1, show n - 4 + (14 - (n - 4)) = 14 by omega]
theorem before_last : before 18 = order := rfl
theorem not_mem_of (hp : ls ++ [l] <+: order) : l ∉ ls := fun m =>
  (List.nodup_append.1 (hp.sublist.nodup order_nodup)).2.2 l m l (List.mem_singleton_self l) rfl
theorem takeWhile_eq (hp : ls ++ [l] <+: order) : order.takeWhile (· ≠ l) = ls := by
  have n := not_mem_of hp
  obtain ⟨t, e⟩ := hp
  rw [← e, List.append_assoc, List.takeWhile_append_of_pos fun x hx => by simpa using fun h : x = l => n (h ▸ hx)]
  simp
theorem start_eq (hp : ls ++ [l] <+: order) : l.start = shown.length + total ls := by rw [Line.start, takeWhile_eq hp, total]
theorem blind_eq (hp : ls ++ [l] <+: order) : l.blind = 163464 + total (ls.filter Line.Squares) := by
  rw [Line.blind, takeWhile_eq hp, total]
theorem start_le (hp : ls <+: order) (hl : l ∈ ls) : l.start + l.len ≤ shown.length + total ls := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hl
  rw [start_eq (ls := x) ((show x ++ [l] <+: x ++ l :: y from ⟨y, by simp⟩).trans hp)]
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
theorem forms_length (V) (ls) : (forms V ls).length = total ls := by
  simp [forms, total, List.length_flatMap]
theorem forms_append (V) (ls ms) : forms V (ls ++ ms) = forms V ls ++ forms V ms := List.flatMap_append
end Graupel.Keygen.Program
