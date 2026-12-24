import Rep3.Spec.Sboxes
import Rep3.Circuit.Bytes
import Potluck.Threshold.Lagrange
/-! The identities behind the two S-boxes. -/
namespace Faest.Rep3.Sbox
open Tower

theorem pow_add (x : B8) (a b : Nat) : x ^ a * x ^ b = x ^ (a + b) := (Lean.Grind.Semiring.pow_add ..).symm
theorem pow_one (x : B8) : x ^ 1 = x := by grind
theorem pow_pow (x : B8) (a b : Nat) : (x ^ a) ^ b = x ^ (a * b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, ← pow_add, ← pow_add, ih, pow_one]
theorem pow_256 (x : B8) : x ^ 256 = x := by
  rw [← pow_add x 255 1, pow_one]
  by_cases h : x = 0
  · generalize x ^ 255 = y; grind
  · rw [show x ^ 255 = 1 from Thr.Shamir.fermat h]; grind
theorem pow_mod (x : B8) (a b : Nat) (h : 0 < b ∧ b ≤ a ∧ a % 255 = b % 255 := by decide) : x ^ a = x ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = b + 255 * k := ⟨(a - b) / 255, by omega⟩
  have := h.1; clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, show b + 255 * (k + 1) = b - 1 + 255 * k + 256 by omega, show b + 255 * k = b - 1 + 255 * k + 1 by omega,
      ← pow_add x _ 256, pow_256, ← pow_add x _ 1, pow_one]
theorem conj (x : B8) (a b c : Nat) (h : 0 < c ∧ c ≤ a * b ∧ a * b % 255 = c % 255 := by decide) : (x ^ a) ^ b = x ^ c :=
  (pow_pow ..).trans (pow_mod x _ _ h)

theorem add_pow4 (a b : B8) : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by grind
theorem add_pow16 (a b : B8) : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by simp only [← conj _ 4 4 16, add_pow4]
theorem add_pow64 (a b : B8) : (a + b) ^ 64 = a ^ 64 + b ^ 64 := by simp only [← conj _ 16 4 64, add_pow4, add_pow16]
theorem mul_pow (a b : B8) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := Lean.Grind.CommSemiring.mul_pow ..
theorem pow_comm (x : B8) (a b : Nat) : (x ^ a) ^ b = (x ^ b) ^ a := by rw [pow_pow, pow_pow, Nat.mul_comm]

theorem Y_conj : Y ^ 16 = Y + 1 := by decide +kernel
theorem g_mem : g ^ 4 = g := by decide +kernel
theorem w_mem : w ^ 16 = w := by decide +kernel
theorem zero_mem : (0 : B8) ^ 4 = 0 := by decide +kernel
theorem mem_le {x : B8} (h : x ^ 4 = x) : x ^ 16 = x := by rw [← conj x 4 4 16, h, h]

theorem hi_mem (x : B8) : hi x ^ 16 = hi x := by rw [hi, add_pow16, conj x 16 16 1]; grind
theorem lo_mem (x : B8) : lo x ^ 16 = lo x := by rw [lo, add_pow16, mul_pow, hi_mem, Y_conj, hi]; grind
theorem coord_mem (x : B8) : ∀ i, coord x i ^ 4 = coord x i
  | 0 => (mem' (lo_mem x)).1 | 1 => (mem' (lo_mem x)).2 | 2 => (mem' (hi_mem x)).1 | 3 => (mem' (hi_mem x)).2

theorem sum_coord (x : B8) : (sum fun i => coord x i * basis i) = x := by simp only [sum, coord, basis, lo', lo]; grind

theorem norm_eq (x : B8) : lo x * hi x + (lo x ^ 2 + g * w * hi x ^ 2) = x ^ 17 := by
  have := Y_sq
  rw [← pow_add x 16 1, lo, hi]; generalize x ^ 16 = y; grind
theorem norm'_eq (x : B8) : lo' x * hi' x + (lo' x ^ 2 + g * hi' x ^ 2) = x ^ 5 := by
  have := w_sq
  rw [← pow_add x 4 1, lo', hi']; generalize x ^ 4 = y; grind

theorem form_eq {n : Nat} (add : ∀ a b : B8, (a + b) ^ n = a ^ n + b ^ n) {r : B8} (fix : ∀ i, coord r i ^ n = coord r i)
    {cross : Fin 4 × Fin 4 → B8} (h : ∀ p ∈ pairs, cross p = coord r p.1 * coord r p.2) : form n r cross = r ^ (n + 1) := by
  conv => rhs; rw [← pow_add, pow_one, ← sum_coord r]
  simp only [pairs, List.forall_mem_cons] at h
  simp only [form, pairs, List.foldr, sum, add, mul_pow, fix, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
  clear h add fix
  generalize basis 0 ^ n = a, basis 1 ^ n = b, basis 2 ^ n = c, basis 3 ^ n = d
  grind

structure Powers.Are (p : Powers) (s : State) (r : B8) : Prop where
  r1 : p.r s = r
  r5 : p.r5 s = r ^ 5
  r17 : p.r17 s = r ^ 17
  r21 : p.r21 s = r ^ 21
  r85 : p.r85 s = r ^ 85

theorem Powers.Are.x21 {p : Powers} {s r} (h : p.Are s r) (m) : p.x21 m s = (m + r) ^ 21 := by
  rw [Powers.x21, h.r1, h.r5, h.r17, h.r21, ← pow_add (m + r) 16 5, add_pow16]; grind

theorem Powers.Are.x85 {p : Powers} {s r} (h : p.Are s r) (m) : p.x85 m s = (m + r) ^ 85 := by
  rw [← pow_add (m + r) 64 21, add_pow64, ← h.x21, Powers.x85, Powers.x21, h.r1, h.r5, h.r17, h.r21, h.r85, conj r 5 64 65,
    conj r 21 64 69, conj r 21 16 81]
  grind

theorem inverse_eq (x : B8) : ((x ^ 85) ^ 2 * x ^ 21) ^ 4 = x ^ 254 := by rw [pow_pow, pow_add]; exact conj x _ _ _

/-! ## Costs -/
variable {α β ι : Type}

inductive Shaped : Build α → List (Nat × Subfield × Bool) → Prop where
  | pure {a} : Shaped (.pure a) []
  | gate {g k l} : (∀ n, Shaped (k n) l) → Shaped (.gate g k) ((g.round, g.field, g.masked) :: l)

theorem Shaped.bind {b : Build α} {f : α → Build β} {l m} (h : Shaped b l) (k : ∀ a, Shaped (f a) m) : Shaped (b >>= f) (l ++ m) := by
  induction h with
  | pure => exact k _
  | gate _ ih => exact .gate ih

theorem Shaped.each [DecidableEq ι] {other : ι → α} {f : ι → Build α} {g} (h : ∀ i, Shaped (f i) [g]) :
    ∀ l : List ι, Shaped (Build.each other f l) (.replicate l.length g)
  | [] => .pure
  | i :: l => (h i).bind fun _ => List.append_nil (.replicate l.length g) ▸ (each h l).bind fun _ => .pure

theorem Shaped.run {b : Build α} {l} (h : Shaped b l) (stage i) : shape (b.run stage i).2 = l ∧
    (b.run stage i).2.bits = (l.map fun g => if g.2.2 then 2 * g.2.1.size else g.2.1.size).sum := by
  induction h generalizing i with
  | pure => exact ⟨rfl, rfl⟩
  | gate _ ih => exact ⟨congrArg (_ :: ·) (ih _ _).1, congrArg (_ + ·) (ih _ _).2⟩

theorem shaped_mul (t F) {x y a} : Shaped (mulBytes t F x y a) [(t, F, false)] := .gate (g := ⟨t, F, _, _, _, false, 0⟩) fun _ => .pure
theorem shaped_masked (t F) {o x y a} : Shaped (maskedBytes t o F x y a) [(t, F, true)] := .gate (g := ⟨t, F, _, _, _, true, o⟩) fun _ => .pure
theorem shaped_scale (t) {c x} : Shaped (scale t c x) [(t, .F16, false), (t, .F16, false)] :=
  (shaped_mul t .F16).bind fun _ => (shaped_mul t .F16).bind fun _ => .pure
theorem shaped_scale' (t) {c x} : Shaped (scale' t c x) [(t, .F4, false), (t, .F4, false)] :=
  (shaped_mul t .F4).bind fun _ => (shaped_mul t .F4).bind fun _ => .pure

theorem directCost : DirectCost := fun t x =>
  have h : Shaped (direct t x) _ :=
    (shaped_mul t .F16).bind fun _ => (shaped_mul (t + 1) .F4).bind fun _ => (shaped_scale' (t + 2)).bind fun _ => shaped_scale (t + 3)
  fun stage i => ⟨(h.run stage i).1, (h.run stage i).2.trans rfl⟩

theorem oneRoundCost : OneRoundCost := fun t₀ t x =>
  have p : Shaped (prepare t₀ x.r) _ := (Shaped.each (fun _ => shaped_mul t₀ .F4) pairs).bind fun _ =>
    (shaped_scale (t₀ + 1)).bind fun _ => (shaped_mul (t₀ + 1) .F4).bind fun _ => .pure
  have h : Shaped (oneRound t₀ t x) _ := p.bind fun _ => (Shaped.each (fun _ => shaped_masked t .F4) [0, 1, 2, 3]).bind fun _ => .pure
  fun stage i => ⟨(h.run stage i).1.trans rfl, (h.run stage i).2.trans rfl⟩

end Faest.Rep3.Sbox
