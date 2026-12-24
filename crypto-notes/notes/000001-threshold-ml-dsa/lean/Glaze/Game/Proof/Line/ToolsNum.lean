import Glaze.Game.Proof.Line.Base
/-! # Code for constants, roots and powers -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Nilas (lib)
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' c'' : Cost.Code} {a b k m m' m'' n N : ℕ} {r : Rep α}
open Cost.Leak (held_lt weight_sized ev_one oneCode squared squared_le scaled_le)

abbrev int (b : ℕ) : Rep ℤ := sized b
theorem int_size {z : ℤ} (h : z.natAbs < 2 ^ k) : (code z).size ≤ k + 4 := (size_int z).2.1.trans (Nat.add_le_add_right (Nat.size_le.2 h) 4)
theorem int_held {z : ℤ} (h : z.natAbs < 2 ^ k) : int (k + 4) z (code z) := ⟨rfl, int_size h⟩
theorem int_lt {z : ℤ} (h : int (k + 3) z w) : z.natAbs < 2 ^ k := Nat.size_le.1 (by have := (size_int z).1; have := h.1 ▸ h.2; omega)

/-- A constant. -/
theorem const_made {z : ℤ} (h : z.natAbs < 2 ^ k) : Cost.Made (k + 8) fun c => ∀ E v, Ev E v z (int (k + 4)) c (k + 8) :=
  have s := int_size h
  ⟨quote (code z), fun E v => ⟨_, _, run_quote .., ⟨rfl, s⟩, by omega⟩, (size_quote _).trans_le (by omega)⟩
/-- A constant natural number. -/
theorem nat_made {x : ℕ} (h : x < 2 ^ k) : Cost.Made (k + 1) fun c => ∀ E v, Ev E v x (sized (k + 1)) c (k + 1) :=
  have s : x.size + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
  ⟨.num x, fun E v => ev_num x _ s, s⟩
theorem list_size [Data α] {l : List α} (h : ∀ x ∈ l, (code x).size ≤ k) : many (sized k) l.length l (code l) ∧ (code l).size ≤ l.length * (k + 1) + 1 :=
  have e := many_code (l := l) (r := sized k) fun x hx => ⟨rfl, h x hx⟩
  ⟨e, (code_of_many e).2⟩
/-- A table of constants of any type, read at a place. -/
theorem values_made [Data α] {f : ℕ → α} (h : ∀ i < n, (code (f i)).size ≤ k) : Cost.Made (n * (k + 1) + 20) fun c => ∀ E i, i < n →
    Ev E (num i) (f i) (sized k) c (n * (k + 2 * n.size + 16) + 10) := by
  obtain ⟨e, s⟩ := list_size (l := (List.range n).map f) (k := k) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact h i (List.mem_range.1 hi)
  rw [List.length_map, List.length_range] at e s
  have : Sized (quote (code ((List.range n).map f))) (n * (k + 1) + 1) := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro
  refine ⟨fun E i hi => ?_, ?_⟩
  · have L : Ev E (num i) ((List.range n).map f) (many (sized k) n) (quote (code ((List.range n).map f))) (n * (k + 1) + 1) := ⟨_, _, run_quote .., e, s⟩
    have I : Ev E (num i) i (sized (n.size + 1)) .id 1 := ev_id (sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le_size hi.le)⟩)
    have l : i < ((List.range n).map f).length := by simpa using hi
    have G := (inferInstance : Ev E (num i) (((List.range n).map f)[i]) (sized k) _ _)
    refine (G.as fun _ u => by simpa using u).le ?_
    nlinarith [Nat.mul_le_mul_right (n.size + 7) (show 1 ≤ n by omega)]
  · exact Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)
/-- A table of constants, read at a place. Each read pays for the whole table. -/
theorem consts_made {f : ℕ → ℤ} (h : ∀ i < n, (f i).natAbs < 2 ^ k) : Cost.Made (n * (k + 12) + 100) fun c => ∀ E i, i < n →
    Ev E (num i) (f i) (int (k + 4)) c (n * (k + 2 * n.size + 60) + 100) :=
  have M := values_made (k := k + 4) fun i hi => int_size (h i hi)
  ⟨M.code, fun E i hi => (M.spec E i hi).le (Nat.add_le_add (Nat.mul_le_mul_left n (by omega)) (by omega)),
    Sized.out.trans (Nat.add_le_add (Nat.mul_le_mul_left n (by omega)) (by omega))⟩
/-- A whole table of constants, to be kept and read many times. -/
theorem table_made [Data α] {f : Fin n → α} (h : ∀ i, (code (f i)).size ≤ k) : Cost.Made (n * (k + 1) + n.size + 60) fun c => ∀ E v,
    Ev E v f (table (sized k)) c (n * (k + 4 * n.size + 42) + n.size + 20) := by
  obtain ⟨-, s⟩ := list_size (l := List.ofFn f) (k := k) fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn ..).1 hx; exact h i
  rw [List.length_ofFn] at s
  have : Sized (quote (code f)) (n * (k + 1) + 1) := ⟨(size_quote _).trans_le s⟩
  have : Fixed n := ⟨⟩
  exact ⟨_, fun E v => ((⟨_, _, run_quote _ _ _, ⟨_, code_listed f, fun i => ⟨rfl, h i⟩⟩, s⟩ : Ev E v f (Cost.listed (sized k)) (quote (code f)) _).load (hn := ⟨evFixedUpto⟩)
    fun z => ev_id z.ok).le (by rw [wd_eq]; nlinarith), Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩

/-! ## The root -/
/-- One digit, on the root so far and the remainder. -/
def digit (j x s : ℕ) : ℕ × ℕ := let t := x * 2 ^ (j + 1) + 1 * 2 ^ (j + j); if t ≤ s then (x + 1 * 2 ^ j, s - t) else (x, s)
theorem digit_made : Cost.Made 150 fun c => ∀ E (n j x s : ℕ), j < n → x < 2 ^ n → s < 2 ^ (2 * n) →
    Ev E (.pair (num j) (.pair (num x) (num s))) (digit j x s) (fun y u => u = .pair (num y.1) (num y.2)) c (30 * n + 300) := by
  apply Exists.intro
  refine ⟨fun E n j x s hj hx hs => ?_, ?_⟩
  · have l : j < 2 ^ n := hj.trans n.lt_two_pow_self
    let z := Val.pair (num j) (.pair (num x) (num s))
    have X : Ev E z x (sized (n + 1)) (.comp .fst .snd) 3 := ⟨_, _, rfl, held_lt hx, le_rfl⟩
    have S : Ev E z s (sized (2 * n + 1)) (.comp .snd .snd) 3 := ⟨_, _, rfl, held_lt hs, le_rfl⟩
    have I : Ev E z j (sized (n + 1)) .fst 1 := ⟨_, _, rfl, held_lt l, le_rfl⟩
    have A := X.shl (d := n) (inferInstance : Ev E z (j + 1) (sized _) _ _) (by omega)
    have B := (ev_num 1 2).shl (d := 2 * n) (inferInstance : Ev E z (j + j) (sized _) _ _) (by omega)
    have T := (inferInstance : Ev E z (x * 2 ^ (j + 1) + 1 * 2 ^ (j + j)) (sized _) _ _).mono (r' := sized (2 * n + 3)) (fun _ => sized_le (by omega)) le_rfl
    have last (t : ℕ) (u : Val) (q : sized (2 * n + 3) t u) := 
      have : Has _ t u := ⟨q⟩
      have X := X.inRound (s := u); have S := S.inRound (s := u)
      have D := (ev_num 1 2).shl (d := n) (I.inRound (s := u)) hj.le
      (inferInstance : Ev E (.pair z u) (if t ≤ s then (x + 1 * 2 ^ j, s - t) else (x, s)) (both (sized _) (sized _)) _ _)
    refine ((T.keep fun u q => last _ u q).two (ev_true (p := True) trivial) |>.comp (e' := digit j x s) (c' := .pair (.comp .fst .fst) (.comp .snd .fst)) (m' := 7)
      fun _ ⟨u, _, e, p, _⟩ => ⟨.pair u.fst u.snd, 7, by subst e; rfl, by rw [p.1.1, p.2.1]; rfl, le_rfl⟩).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem digit_spec {j x X : ℕ} (h : x ^ 2 ≤ X) (h' : X < (x + 2 ^ (j + 1)) ^ 2) : let y := digit j x (X - x ^ 2)
    y.2 = X - y.1 ^ 2 ∧ y.1 ^ 2 ≤ X ∧ X < (y.1 + 2 ^ j) ^ 2 := by
  have e : (x + 1 * 2 ^ j) ^ 2 = x ^ 2 + (x * 2 ^ (j + 1) + 1 * 2 ^ (j + j)) := by ring
  have e' : x + 1 * 2 ^ j + 2 ^ j = x + 2 ^ (j + 1) := by ring
  simp only [digit]; split_ifs with g
  · exact ⟨by simp only; omega, by simp only; omega, by simp only; rwa [e']⟩
  · exact ⟨rfl, h, by simp only; rw [← one_mul (2 ^ j)]; omega⟩
theorem root_any : Cost.Made 400 fun c => ∀ E (n x : ℕ) w, sized (2 * n + 1) x w →
    Ev E (.pair (num n) w) x.sqrt (sized (n + 1)) c (n * (40 * n + 1000) + 1000) := by
  apply Exists.intro
  refine ⟨fun E n x w p => ?_, ?_⟩
  · have hx : x < 2 ^ (2 * n) := Cost.Leak.below p
    have small {y : ℕ} (h : y ^ 2 ≤ x) : y < 2 ^ n := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [← pow_mul, mul_comm]; exact h.trans_lt hx)
    have s : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
    have all := Ev.upToBy (E := E) (v := .pair (num n) w) (N := n) (x := ()) (e := x.sqrt) (r := fun _ s => s = .pair (num 0) (num x)) (r' := fun y s => sized (n + 1) y s.fst)
      (m := 33 * n + 420) (c := .comp digit_made.code (.pair (ap .sub (ap .sub (.comp .fst (.comp .fst .fst)) (.num 1)) (.comp .snd .fst)) .snd))
      (fun i s => ∃ y, s = .pair (num y) (num (x - y ^ 2)) ∧ y ^ 2 ≤ x ∧ x < (y + 2 ^ (n - i)) ^ 2)
      (⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ : Ev E _ n _ .fst 1) (⟨_, _, rfl, by rw [p.1]; rfl, le_rfl⟩ : Ev E _ () _ (.pair (.num 0) .snd) 3)
      (fun _ u => ⟨0, by simpa using u, by simp, by rw [zero_add, ← pow_mul, Nat.sub_zero, mul_comm]; exact hx⟩) (fun i hi s h => by
        obtain ⟨y, rfl, h1, h2⟩ := h
        let z := Val.pair (.pair (.pair (num n) w) (num i)) (.pair (num y) (num (x - y ^ 2)))
        have : Ev E z n (sized (n + 1)) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, held_lt n.lt_two_pow_self, le_rfl⟩
        have : Ev E z i (sized (n + 1)) (.comp .snd .fst) 3 := ⟨_, _, rfl, held_lt (hi.trans n.lt_two_pow_self), le_rfl⟩
        have I := (inferInstance : Ev E z (n - 1 - i) (sized _) _ _)
        rw [show n - i = n - 1 - i + 1 by omega] at h2
        refine (I.via (k := 30 * n + 300) (ev_snd (r := fun _ u => u = Val.pair (num y) (num (x - y ^ 2))) (x := ()) rfl) fun u u' g g' => ?_).le (by omega)
        rw [g.1, g', show n - (i + 1) = n - 1 - i by omega]
        obtain ⟨d1, d2, d3⟩ := digit_spec h1 h2
        exact (digit_made.spec E n (n - 1 - i) y (x - y ^ 2) (by omega) (small h1) (by omega)).as fun _ u => ⟨_, by rw [u, d1], d2, d3⟩)
      fun s ⟨y, e, h1, h2⟩ => by
        rw [e, ← (Nat.eq_sqrt' (a := y) (n := x)).2 ⟨h1, by simpa using h2⟩]; exact held_lt (small h1)
    exact (all.comp fun u q => (⟨_, _, rfl, q, le_rfl⟩ : Ev E u x.sqrt (sized (n + 1)) .fst 1)).le (by
      have := Nat.mul_le_mul_left n (show 33 * n + 420 + 2 * n.size + 17 ≤ 40 * n + 1000 by omega); omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The root, digit by digit, on (n, x). -/
theorem root_made : Cost.Made 400 fun c => ∀ E (n x : ℕ) w, n < 2 ^ 20 → sized (2 * n + 1) x w →
    Ev E (.pair (num n) w) x.sqrt (sized (n + 1)) c (n * (40 * n + 1000) + 1000) := ⟨root_any.code, fun E n x w _ => root_any.spec E n x w, Sized.out⟩

/-! ## The power 127 -/
def powers (x i : ℕ) : ℕ := (List.range i).foldl (fun s k => s * squared k x / 2 ^ 640) (2 ^ 640)
theorem powers_succ (x i : ℕ) : powers x (i + 1) = powers x i * squared i x / 2 ^ 640 := by rw [powers, List.range_succ, List.foldl_append]; rfl
theorem powers_zero (x : ℕ) : powers x 0 = 2 ^ 640 := by rw [powers, List.range_zero, List.foldl_nil]
theorem power127_eq (x : ℕ) : power127 x = powers x 7 := by rw [power127, powers]
attribute [local irreducible] powers
theorem powers_le {x : ℕ} (h : x ≤ 2 ^ 640) (i : ℕ) : powers x i ≤ 2 ^ 640 := by
  induction i with
  | zero => exact (powers_zero x).le
  | succ i ih => rw [powers_succ]; exact (scaled_le (squared_le h i)).trans ih
theorem power127_le {x : ℕ} (h : x ≤ 2 ^ 640) : power127 x ≤ 2 ^ 640 := power127_eq x ▸ powers_le h 7
theorem power127_made : Cost.Made 300 fun c => ∀ E (x : ℕ) w, sized 642 x w → x ≤ 2 ^ 640 → Ev E w (power127 x) (sized 642) c 6000000 := by
  apply Exists.intro
  refine ⟨fun E x w p h => ?_, ?_⟩
  · have all := Ev.upTo (E := E) (v := w) (n := 7) (m := 830000) (e := power127 x) (r' := fun y s => sized 642 y s.fst)
      (c := .pair (ap .shr (ap .mul (.comp .fst .snd) (.comp .snd .snd)) (.num 640)) (ap .shr (ap .mul (.comp .snd .snd) (.comp .snd .snd)) (.num 640)))
      (fun i => both Leak.weight Leak.weight (powers x i, squared i x)) (Short.ev_both ev_one ((ev_id p).upto h)) (fun _ u => by rw [powers_zero]; exact u) (fun i hi s g => by
        have : Ev E (.pair (.pair w (num i)) s) (powers x i) (sized 642) (.comp .fst .snd) 3 := ⟨_, _, rfl, weight_sized g.1, le_rfl⟩
        have : Ev E (.pair (.pair w (num i)) s) (squared i x) (sized 642) (.comp .snd .snd) 3 := ⟨_, _, rfl, weight_sized g.2, le_rfl⟩
        exact ((inferInstance : Ev E (.pair (.pair w (num i)) s) (powers x i * squared i x / 2 ^ 640, squared i x * squared i x / 2 ^ 640) (both (sized _) (sized _)) _ _).as
          fun _ u => ⟨⟨by rw [powers_succ]; exact u.1.1, powers_le h _⟩, u.2.1, squared_le h (i + 1)⟩).le (by decide +kernel))
      fun _ u => by rw [power127_eq]; exact weight_sized u.1
    exact (all.comp fun u q => (⟨_, _, rfl, q, le_rfl⟩ : Ev E u (power127 x) (sized 642) .fst 1)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

end Glaze.Game.Line
