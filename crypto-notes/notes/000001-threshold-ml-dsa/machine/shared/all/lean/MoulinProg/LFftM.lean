import MoulinProg.LFacts
/-! The transforms as sums: the layers of the fast transforms, and the inverse. -/
namespace Threshold.JPf
open MM Lean.Grind

theorem row_ne {c r r' t : Nat} (ht : t < c) (h : r ≠ r') : c * r + t < c * r' ∨ c * r' + c ≤ c * r + t := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_left c (show r + 1 ≤ r' from h); rw [Nat.mul_add] at this; omega
  · have := Nat.mul_le_mul_left c (show r' + 1 ≤ r from h); rw [Nat.mul_add] at this; omega
theorem lf_row_le {c r n : Nat} (h : r < n) : c * r + c ≤ c * n := by
  have := Nat.mul_le_mul_left c (show r + 1 ≤ n from h); rw [Nat.mul_add] at this; omega
theorem row_of {c n z : Nat} (h : z < c * n) : z / c < n ∧ z % c < c ∧ c * (z / c) + z % c = z := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun e => by subst e; simp at h
  exact ⟨Nat.div_lt_of_lt_mul h, Nat.mod_lt _ hc, Nat.div_add_mod z c⟩
theorem lf_row_div {c r t : Nat} (h : t < c) : (c * r + t) / c = r ∧ (c * r + t) % c = t := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
/-- The rows of one butterfly. -/
theorem rows_of {h R r j k : Nat} (e1 : r % h = k) (e2 : r / (R * h) = j) (hh : 0 < h) (hR : 0 < R) : ∃ s, s < R ∧ r = R * h * j + k + h * s := by
  have a := Nat.div_add_mod r (R * h)
  have b := Nat.div_add_mod (r % (R * h)) h
  have c : r % (R * h) % h = r % h := Nat.mod_mul_left_mod r R h
  have d : r % (R * h) < h * R := by rw [Nat.mul_comm h R]; exact Nat.mod_lt _ (Nat.mul_pos hR hh)
  refine ⟨r % (R * h) / h, Nat.div_lt_of_lt_mul d, ?_⟩
  rw [e2] at a; rw [c, e1] at b; omega
theorem row_at {h R j k s : Nat} (hk : k < h) (hs : s < R) :
    (R * h * j + k + h * s) % h = k ∧ (R * h * j + k + h * s) / (R * h) = j ∧ (R * h * j + k + h * s) % (R * h) = k + h * s := by
  have a := @lf_row_le h s R hs
  have b := @lf_row_div (R * h) j (k + h * s) (by rw [Nat.mul_comm R h]; omega)
  rw [← Nat.add_assoc] at b
  refine ⟨?_, b⟩
  rw [show R * h * j + k + h * s = k + h * (R * j + s) by grind, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

section
variable {F : Type} [Lean.Grind.Field F]
theorem pw_mul (a : F) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]
theorem one_pw (n : Nat) : (1 : F) ^ n = 1 := by
  induction n with
  | zero => exact Semiring.pow_zero _
  | succ n ih => rw [Semiring.pow_succ, ih]; grind
theorem mul_pw (a b : F) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih => simp only [Semiring.pow_succ, ih]; grind
theorem cancel {a b c : F} (h : a * c = 1) (h' : b * c = 1) : a = b := by grind
theorem lsum_two (m : Nat) (f : Nat → F) : lsum (List.range (m + m)) f = lsum (List.range m) fun k => f k + f (m + k) := by
  rw [List.range_add, lsum_append, lsum_map, lsum_add]

theorem lsum_three (d : Nat) (g : Nat → F) : lsum (List.range (3 * d)) g = lsum (List.range d) fun j => g (3 * j) + g (3 * j + 1) + g (3 * j + 2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 3 * (d + 1) = 3 * d + 1 + 1 + 1 by omega, lsum_range_succ, lsum_range_succ, lsum_range_succ, ih, lsum_range_succ]
    grind
theorem lsum_blocks (n h : Nat) (g : Nat → F) : lsum (List.range (h * n)) g = lsum (List.range n) fun y => lsum (List.range h) fun m => g (h * y + m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, List.range_add, lsum_append, lsum_map, ih, lsum_range_succ]
theorem lsum_sumTo (n : Nat) (f : Nat → F) : lsum (List.range n) f = Sig.sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum_range_succ, ih]; rfl
theorem neg_pw (k : Nat) : (-1 : F) ^ k = if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => exact Semiring.pow_zero _
  | succ k ih =>
    rw [Semiring.pow_succ, ih]
    by_cases e : k % 2 = 0
    · rw [if_pos e, if_neg (by omega)]; grind
    · rw [if_neg e, if_pos (by omega)]; grind

/-- Point k of the transform of h points on the entries j, j + m, j + 2m, .. -/
def dsub (w : F) (x : Nat → F) (h m j k : Nat) : F := lsum (List.range h) fun u => w ^ (m * (u * k)) * x (j + m * u)
theorem dsub_per {w : F} {h m : Nat} (hw : w ^ (m * h) = 1) (x : Nat → F) (j k s : Nat) : dsub w x h m j (k + h * s) = dsub w x h m j k := by
  refine lsum_congr fun u _ => ?_
  rw [show m * (u * (k + h * s)) = m * (u * k) + m * h * (u * s) by grind, Semiring.pow_add, pw_mul w (m * h), hw, one_pw]; grind
theorem dsub_two (w : F) (x : Nat → F) (h m j k : Nat) :
    dsub w x (2 * h) m j k = dsub w x h (2 * m) j k + w ^ (m * k) * dsub w x h (2 * m) (j + m) k := by
  unfold dsub
  rw [lsum_range_two_mul, ← lsum_mul_left, ← lsum_add]
  refine lsum_congr fun u _ => ?_
  rw [show m * (2 * u * k) = 2 * m * (u * k) by grind, show m * ((2 * u + 1) * k) = m * k + 2 * m * (u * k) by grind,
    show j + m * (2 * u) = j + 2 * m * u by grind, show j + m * (2 * u + 1) = j + m + 2 * m * u by grind, Semiring.pow_add]
  grind
theorem dsub_three (w : F) (x : Nat → F) (h m j k : Nat) :
    dsub w x (3 * h) m j k = dsub w x h (3 * m) j k + w ^ (m * k) * dsub w x h (3 * m) (j + m) k +
      w ^ (2 * (m * k)) * dsub w x h (3 * m) (j + 2 * m) k := by
  unfold dsub
  rw [lsum_three, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add]
  refine lsum_congr fun u _ => ?_
  rw [show m * (3 * u * k) = 3 * m * (u * k) by grind, show m * ((3 * u + 1) * k) = m * k + 3 * m * (u * k) by grind,
    show m * ((3 * u + 2) * k) = 2 * (m * k) + 3 * m * (u * k) by grind, show j + m * (3 * u) = j + 3 * m * u by grind,
    show j + m * (3 * u + 1) = j + m + 3 * m * u by grind, show j + m * (3 * u + 2) = j + 2 * m + 3 * m * u by grind,
    Semiring.pow_add, Semiring.pow_add]
  grind
/-- Row r when transforms of h points stand for m sequences. -/
def dlay (w : F) (x : Nat → F) (h m r : Nat) : F := dsub w x h m (r / h) (r % h)
theorem dlay_at (w : F) (x : Nat → F) {h k : Nat} (m j : Nat) (hk : k < h) : dlay w x h m (h * j + k) = dsub w x h m j k := by
  rw [dlay, (lf_row_div hk).1, (lf_row_div hk).2]
theorem dlay_out (w : F) (x : Nat → F) {h k R s : Nat} (m j : Nat) (hk : k < h) (hs : s < R) :
    dlay w x (R * h) m (R * h * j + k + h * s) = dsub w x (R * h) m j (k + h * s) := by
  rw [dlay, (row_at hk hs).2.1, (row_at hk hs).2.2]
theorem dlay_one (w : F) (x : Nat → F) (n r : Nat) : dlay w x 1 n r = x r := by
  rw [dlay, Nat.mod_one, Nat.div_one]
  show w ^ (n * (0 * 0)) * x (r + n * 0) + 0 = _
  simp only [Nat.mul_zero, Nat.add_zero]; grind
theorem dlay_top (w : F) (x : Nat → F) {n r : Nat} (h : r < n) : dlay w x n 1 r = lsum (List.range n) fun j => w ^ (j * r) * x j := by
  rw [dlay, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, dsub]
  exact lsum_congr fun u _ => by simp only [Nat.one_mul, Nat.zero_add]
theorem dlay_two {w : F} {h m k : Nat} (hw : w ^ (h * m) = -1) (x : Nat → F) (j : Nat) (hk : k < h) :
    dlay w x (2 * h) m (2 * h * j + k + h * 0) = dlay w x h (2 * m) (h * j + k) + w ^ (m * k) * dlay w x h (2 * m) (h * j + k + h * m) ∧
    dlay w x (2 * h) m (2 * h * j + k + h * 1) = dlay w x h (2 * m) (h * j + k) - w ^ (m * k) * dlay w x h (2 * m) (h * j + k + h * m) := by
  have o : w ^ (2 * m * h) = 1 := by rw [show 2 * m * h = h * m * 2 by grind, pw_mul, hw]; grind
  rw [dlay_out w x m j hk (by decide), dlay_out w x m j hk (by decide), show h * j + k + h * m = h * (j + m) + k by grind,
    dlay_at w x _ _ hk, dlay_at w x _ _ hk, dsub_two, dsub_two, dsub_per o, dsub_per o, dsub_per o, dsub_per o,
    show m * (k + h * 0) = m * k by grind, show m * (k + h * 1) = m * k + h * m by grind, Semiring.pow_add, hw]
  exact ⟨rfl, by grind⟩
theorem dlay_three {w : F} {h m k : Nat} (hw : w ^ (h * m) * w ^ (h * m) + w ^ (h * m) + 1 = 0) (x : Nat → F) (j : Nat) (hk : k < h)
    {u a b : F} (hu : u = dlay w x h (3 * m) (h * j + k)) (ha : a = w ^ (m * k) * dlay w x h (3 * m) (h * j + k + h * m))
    (hb : b = w ^ (2 * (m * k)) * dlay w x h (3 * m) (h * j + k + 2 * (h * m))) :
    dlay w x (3 * h) m (3 * h * j + k + h * 0) = u + a + b ∧ dlay w x (3 * h) m (3 * h * j + k + h * 1) = u - b + w ^ (h * m) * (a - b) ∧
    dlay w x (3 * h) m (3 * h * j + k + h * 2) = u - a - w ^ (h * m) * (a - b) := by
  have o : w ^ (3 * m * h) = 1 := by
    rw [show 3 * m * h = h * m + h * m + h * m by grind, Semiring.pow_add, Semiring.pow_add]
    generalize w ^ (h * m) = ω at *; grind
  rw [show h * j + k + h * m = h * (j + m) + k by grind, dlay_at w x _ _ hk] at ha
  rw [show h * j + k + 2 * (h * m) = h * (j + 2 * m) + k by grind, dlay_at w x _ _ hk] at hb
  rw [dlay_at w x _ _ hk] at hu
  rw [dlay_out w x m j hk (by decide), dlay_out w x m j hk (by decide), dlay_out w x m j hk (by decide), dsub_three, dsub_three, dsub_three]
  simp only [dsub_per o]
  rw [show m * (k + h * 0) = m * k by grind, show m * (k + h * 1) = m * k + h * m by grind,
    show m * (k + h * 2) = m * k + (h * m + h * m) by grind, show 2 * (m * k + h * m) = 2 * (m * k) + (h * m + h * m) by grind,
    show 2 * (m * k + (h * m + h * m)) = 2 * (m * k) + (h * m + h * m + (h * m + h * m)) by grind]
  simp only [Semiring.pow_add]
  subst hu ha hb
  generalize w ^ (h * m) = ω at *
  generalize w ^ (2 * (m * k)) = β at *
  generalize w ^ (m * k) = α at *
  exact ⟨rfl, by grind, by grind⟩

/-- The row that flip puts at k. -/
def opp (n k : Nat) : Nat := if k = 0 then 0 else n - k
theorem opp_pow {w : F} {n k : Nat} (hw : w ^ n = 1) (hk : k < n) (j : Nat) : w ^ (j * opp n k) * w ^ (j * k) = 1 := by
  rw [← Semiring.pow_add, ← Nat.mul_add]
  unfold opp; split
  · next h => rw [h, Nat.mul_zero, Semiring.pow_zero]
  · rw [Nat.sub_add_cancel (by omega), Nat.mul_comm, pw_mul, hw, one_pw]
theorem geom (u : F) (n : Nat) : (u - 1) * lsum (List.range n) (fun k => u ^ k) = u ^ n - 1 := by
  induction n with
  | zero => simp only [List.range_zero, lsum_nil, Semiring.pow_zero]; grind
  | succ n ih => rw [lsum_range_succ, Semiring.pow_succ]; grind
attribute [local instance] Semiring.natCast in
theorem lsum_one (n : Nat) : lsum (List.range n) (fun _ => (1 : F)) = (n : F) := by
  induction n with
  | zero => simp only [List.range_zero, lsum_nil]; grind
  | succ n ih => rw [lsum_range_succ, ih, Semiring.natCast_add]; grind
attribute [local instance] Semiring.natCast in
theorem inv_dft {w : F} {n i : Nat} (hw : w ^ n = 1) (inj : ∀ a b, a < n → b < n → w ^ a = w ^ b → a = b) (hi : i < n) (f : Nat → F) :
    lsum (List.range n) (fun k => lsum (List.range n) (fun j => w ^ (j * opp n k) * f j) * (w ^ i) ^ k) = (n : F) * f i := by
  have key : ∀ j, j < n → lsum (List.range n) (fun k => w ^ (j * opp n k) * (w ^ i) ^ k) = if j = i then (n : F) else 0 := by
    intro j hj
    have e1 : w ^ (j * (n - 1)) * w ^ j = 1 := by
      rw [← Semiring.pow_add, show j * (n - 1) + j = n * j by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; grind, pw_mul, hw, one_pw]
    rw [lsum_congr (g := fun k => (w ^ (j * (n - 1)) * w ^ i) ^ k) fun k hk => by
      rw [mul_pw, cancel (opp_pow hw (List.mem_range.1 hk) j) (b := (w ^ (j * (n - 1))) ^ k) (by rw [pw_mul w j k, ← mul_pw, e1, one_pw])]]
    split
    · next h => subst h; rw [e1, ← lsum_one]; exact lsum_congr fun k _ => one_pw k
    · next h =>
      have g := geom (w ^ (j * (n - 1)) * w ^ i) n
      rw [mul_pw, ← pw_mul, ← pw_mul, Nat.mul_comm _ n, Nat.mul_comm i n, pw_mul w n, pw_mul w n i, hw, one_pw, one_pw] at g
      have ne : w ^ (j * (n - 1)) * w ^ i - 1 ≠ 0 := fun z => h (inj j i hj hi (by grind))
      rcases Field.of_mul_eq_zero (g.trans (by grind)) with z | z
      · exact absurd z ne
      · exact z
  rw [lsum_congr (g := fun k => lsum (List.range n) fun j => w ^ (j * opp n k) * (w ^ i) ^ k * f j) fun k _ => by
    rw [← lsum_mul_right]; exact lsum_congr fun j _ => by grind, lsum_comm,
    lsum_congr (g := fun j => (if j = i then (n : F) else 0) * f j) fun j hj => by rw [lsum_mul_right, key j (List.mem_range.1 hj)],
    lsum_single List.nodup_range (List.mem_range.2 hi) fun j _ h => by rw [if_neg h]; grind, if_pos rfl]

open Packed in
theorem had_top (s i j : Nat) : (had (s + 1) i j : F) = (if i / 2 ^ s % 2 = 1 ∧ j / 2 ^ s % 2 = 1 then -1 else 1) * had s i j := by
  induction s generalizing i j with
  | zero => rw [had_succ]; simp only [Nat.pow_zero, Nat.div_one, had, popc]
  | succ s ih =>
    rw [had_succ, ih, had_succ s i j, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show (2 * 2 ^ s : Nat) = 2 ^ (s + 1) by omega]; grind
open Packed in
theorem had_per (s i j a b : Nat) : (had s (i + 2 ^ s * a) (j + 2 ^ s * b) : F) = had s i j := by
  induction s generalizing i j with
  | zero => simp only [had, popc]
  | succ s ih =>
    rw [had_succ, had_succ, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_div_left _ _ (by decide), ih, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
/-- Row r after s layers of the transform of Hadamard. -/
def hlay (x : Nat → F) (s r : Nat) : F := lsum (List.range (2 ^ s)) fun m => Packed.had s r m * x (2 ^ s * (r / 2 ^ s) + m)
theorem hlay_zero (x : Nat → F) (r : Nat) : hlay x 0 r = x r := by
  show (-1 : F) ^ 0 * x (1 * (r / 1) + 0) + 0 = _
  simp only [Nat.div_one, Nat.one_mul, Nat.add_zero]; grind
theorem hlay_step (x : Nat → F) {s b j : Nat} (hj : j < 2 ^ s) :
    hlay x (s + 1) (2 * 2 ^ s * b + j) = hlay x s (2 * 2 ^ s * b + j) + hlay x s (2 * 2 ^ s * b + j + 2 ^ s) ∧
    hlay x (s + 1) (2 * 2 ^ s * b + j + 2 ^ s) = hlay x s (2 * 2 ^ s * b + j) - hlay x s (2 * 2 ^ s * b + j + 2 ^ s) := by
  have a := @lf_row_div (2 ^ (s + 1)) b j (by omega)
  have a' := @lf_row_div (2 ^ (s + 1)) b (j + 2 ^ s) (by omega)
  have c := @lf_row_div (2 ^ s) (2 * b) j hj
  have c' := @lf_row_div (2 ^ s) (2 * b + 1) j hj
  have e0 : 2 ^ (s + 1) * b = 2 * 2 ^ s * b := by grind
  rw [e0] at a a'
  rw [show 2 ^ s * (2 * b) = 2 * 2 ^ s * b by grind] at c
  rw [show 2 ^ s * (2 * b + 1) + j = 2 * 2 ^ s * b + j + 2 ^ s by grind] at c'
  rw [← Nat.add_assoc] at a'
  have p1 : ∀ m, (Packed.had s (2 * 2 ^ s * b + j + 2 ^ s) m : F) = Packed.had s (2 * 2 ^ s * b + j) m := fun m => by
    simpa using had_per (F := F) s (2 * 2 ^ s * b + j) m 1 0
  have p2 : ∀ r m, (Packed.had s r (2 ^ s + m) : F) = Packed.had s r m := fun r m => by
    simpa [Nat.add_comm] using had_per (F := F) s r m 0 1
  have d : ∀ m ∈ List.range (2 ^ s), m / 2 ^ s = 0 ∧ (2 ^ s + m) / 2 ^ s = 1 := fun m hm => by
    have := List.mem_range.1 hm
    exact ⟨Nat.div_eq_of_lt this, by simpa using (@lf_row_div (2 ^ s) 1 m this).1⟩
  simp only [hlay, a.1, a'.1, c.1, c'.1, e0, show (2 ^ (s + 1) : Nat) = 2 ^ s + 2 ^ s by omega, lsum_two, ← lsum_add, ← lsum_sub]
  refine ⟨lsum_congr fun m hm => ?_, lsum_congr fun m hm => ?_⟩ <;>
    simp only [had_top, (d m hm).1, (d m hm).2, c.1, c'.1, p1, p2, show 2 * b % 2 = 0 by omega, show (2 * b + 1) % 2 = 1 by omega,
      show (2 ^ s + 2 ^ s) * b = 2 ^ s * (2 * b) by grind, show 2 ^ s * (2 * b) + (2 ^ s + m) = 2 ^ s * (2 * b + 1) + m by grind] <;> grind
end
end Threshold.JPf
