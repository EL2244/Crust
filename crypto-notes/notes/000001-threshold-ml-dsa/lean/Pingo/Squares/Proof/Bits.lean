import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Conv

/-! # Sums of two squares as bits of one long number

The exhaustive counts are checked on sets of numbers that are held as the bits of one integer, so that the kernel treats
a whole range in one operation. A number `n = 4 N + 1` less the square of `y` is `4 i + 1` for even `y` and `4 i` for odd `y`,
with `i = N - ⌊y²/4⌋`. One table lists the `i = u² + v (v + 1)`, where `4 i + 1` is a sum of two squares, and another the
`i = u² + v²`. The programs are written with recursors and plain operations, which the kernel runs fast. -/
namespace Pingo.Squares.Bits

/-- The bits `v (v + c) - a (a + c)` for `a ≤ v < a + 2^d`. -/
def seeds (c d : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 1) (fun d ih a => Nat.lor (ih a) (Nat.shiftLeft (ih (Nat.add a (Nat.pow 2 d)))
    (Nat.mul (Nat.pow 2 d) (Nat.add (Nat.add (Nat.mul 2 a) (Nat.pow 2 d)) c)))) d
/-- `w` ones. -/
def ones (w : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 w) 1
/-- The low `L` bits. -/
def low (t L : Nat) : Nat := Nat.land t (ones L)
/-- The bits `u² + s - (top - k)²` for `top - k ≤ u < top` and the bits `s` of `S`. -/
def rows (S top k : Nat) : Nat :=
  Nat.rec 0 (fun j ih => Nat.lor S (Nat.shiftLeft ih (Nat.add (Nat.mul 2 (Nat.sub top (Nat.succ j))) 1))) k
/-- The bits `u² + s < M` for `a ≤ u < a + k`. -/
def block (S M a k : Nat) : Nat :=
  low (Nat.shiftLeft (rows (low S (Nat.sub M (Nat.mul a a))) (Nat.add a k) k) (Nat.mul a a)) M
/-- The bits `u² + v (v + c) < M` for `a ≤ u < a + n k`. -/
def part (c M a k n : Nat) : Nat :=
  Nat.rec 0 (fun j ih => Nat.lor ih (block (seeds c 12 0) M (Nat.add a (Nat.mul j k)) k)) n
/-- `f k`, with `k` computed first. -/
def force {α : Type} (k : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun n _ => f n) (Nat.add k 1)
/-- The first `N` with `4 N + 1 ≥ y²`. -/
def base (y : Nat) : Nat := Nat.div (Nat.mul y y) 4
/-- The part of a table that the root `y` may use among `J` tries. -/
def cut (t J y : Nat) : Nat := low t (Nat.sub (base (Nat.add y J)) (base y))
/-- The roots `top - k` to `top - 1` in turn. The state lists the `N` from `base y` on that an earlier root serves. From
`y0` on, all `N` with the root `y` must be listed once `y` has added its own. -/
def sweep (A B J g y0 top k : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun j ih st =>
    force (Nat.sub top (Nat.succ j)) fun y =>
    force (Nat.shiftLeft (Nat.shiftRight y g) g) fun c =>
    (fun s w => and (or (Nat.blt y y0) (Nat.beq (Nat.land s (ones w)) (ones w))) (ih (Nat.shiftRight s w)))
      (cond (Nat.beq (Nat.mod y 2) 0) (Nat.lor st (cut A J c)) (Nat.lor st (cut B J c))) (Nat.div (Nat.succ y) 2)) k
/-- The `c`-th piece of 4,096 bits. -/
def piece (t c : Nat) : Nat := low (Nat.shiftRight t (Nat.shiftLeft c 12)) 4096
/-- One bit of a table, read through its piece. -/
def bit (t i : Nat) : Bool :=
  force (Nat.shiftRight i 12) fun c => Nat.beq (Nat.land (Nat.shiftRight (piece t c) (Nat.land i 4095)) 1) 1
/-- The tables list `m`. -/
def listed (A B m : Nat) : Bool :=
  cond (Nat.beq (Nat.mod m 4) 1) (bit A (Nat.div m 4)) (and (Nat.beq (Nat.mod m 4) 0) (bit B (Nat.div m 4)))
/-- One of the `J` roots from `y` down leaves a listed number. -/
def tries (A B n J : Nat) : Nat → Bool :=
  Nat.rec (fun _ => false) (fun _ ih y =>
    force (Nat.sub n (Nat.mul y y)) fun m => or (listed A B m) (force (Nat.sub y 1) ih)) J
/-- The numbers `4 x (H - x) + 1` for `a ≤ x < a + k`. -/
def radii (A B J H a k : Nat) : Bool :=
  Nat.rec true (fun j ih => force (Nat.add a j) fun x =>
    force (Nat.add (Nat.mul (Nat.mul 4 x) (Nat.sub H x)) 1) fun n => and (force (Nat.sqrt n) (tries A B n J)) ih) k

/-- Each bit of `t` is some `u² + v (v + c)`. -/
def Sound (c t : Nat) : Prop := ∀ i, t.testBit i = true → ∃ u v : Nat, i = u * u + v * (v + c)
/-- `4 N + 1` is a sum of three squares, of which one root lies among the `J` largest. -/
def Good (J N : Nat) : Prop := ∃ y u v : Nat, 4 * N + 1 = y * y + u * u + v * v ∧ 4 * N + 1 < (y + J) * (y + J)
/-- One of the `J` roots from `y` down leaves a sum of two squares. -/
def Hit (n J y : Nat) : Prop := ∃ j < J, ∃ u v : Nat, n - (y - j) * (y - j) = u * u + v * v

theorem force_eq {α : Type} (k : Nat) (f : Nat → α) : force k f = f k := rfl

theorem or_bit {a b i : Nat} (h : (Nat.lor a b).testBit i = true) : a.testBit i = true ∨ b.testBit i = true := by
  have : (a ||| b).testBit i = true := h
  simpa [Nat.testBit_or] using this

theorem shl_bit {a k i : Nat} (h : (Nat.shiftLeft a k).testBit i = true) : ∃ j, i = j + k ∧ a.testBit j = true := by
  have : (a <<< k).testBit i = true := h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨i - k, by omega, this.2⟩

theorem shr_bit {a k i : Nat} (h : (Nat.shiftRight a k).testBit i = true) : a.testBit (k + i) = true := by
  have : (a >>> k).testBit i = true := h
  rwa [Nat.testBit_shiftRight] at this

theorem ones_bit (w i : Nat) : (ones w).testBit i = decide (i < w) := by
  have : ones w = 2 ^ w - 1 := by
    show (1 <<< w) - 1 = _
    rw [Nat.one_shiftLeft]
  rw [this, Nat.testBit_two_pow_sub_one]

theorem low_bit {t L i : Nat} (h : (low t L).testBit i = true) : t.testBit i = true ∧ i < L := by
  have : (t &&& ones L).testBit i = true := h
  simpa [Nat.testBit_and, ones_bit] using this

theorem full_bit {s w i : Nat} (h : Nat.beq (Nat.land s (ones w)) (ones w) = true) (hi : i < w) : s.testBit i = true := by
  have e : low s w = ones w := Nat.eq_of_beq_eq_true h
  have : (low s w).testBit i = true := by rw [e, ones_bit]; simpa
  exact (low_bit this).1

theorem seeds_sound (c d : Nat) : ∀ a i, (seeds c d a).testBit i = true → ∃ v, i + a * (a + c) = v * (v + c) := by
  induction d with
  | zero =>
    intro a i h
    have : (1 : Nat).testBit i = true := h
    have : i = 0 := by
      rcases i with _ | i
      · rfl
      · simp [Nat.testBit_succ] at this
    exact ⟨a, by simp [this]⟩
  | succ d ih =>
    intro a i h
    rcases or_bit (a := seeds c d a) h with h | h
    · exact ih a i h
    · obtain ⟨j, rfl, hj⟩ := shl_bit h
      obtain ⟨v, hv⟩ := ih (a + 2 ^ d) j hj
      refine ⟨v, ?_⟩
      rw [← hv]
      show j + 2 ^ d * (2 * a + 2 ^ d + c) + _ = _
      ring

theorem rows_sound (S top : Nat) : ∀ k ≤ top, ∀ i, (rows S top k).testBit i = true →
    ∃ u s, S.testBit s = true ∧ i + (top - k) * (top - k) = u * u + s := by
  intro k
  induction k with
  | zero => intro _ i h; exact absurd h (by simp [rows])
  | succ k ih =>
    intro hk i h
    rcases or_bit (a := S) (b := Nat.shiftLeft (rows S top k) (2 * (top - (k + 1)) + 1)) h with h | h
    · exact ⟨top - (k + 1), i, h, by ring⟩
    · obtain ⟨j, rfl, hj⟩ := shl_bit h
      obtain ⟨u, s, hs, e⟩ := ih (by omega) j hj
      refine ⟨u, s, hs, ?_⟩
      rw [← e, show top - k = top - (k + 1) + 1 by omega]
      ring

theorem part_sound (c M a k n : Nat) : Sound c (part c M a k n) := by
  induction n with
  | zero => intro i h; exact absurd h (by simp [part])
  | succ n ih =>
    intro i h
    rcases or_bit (a := part c M a k n) (b := block (seeds c 12 0) M (a + n * k) k) h with h | h
    · exact ih i h
    · obtain ⟨j, rfl, hj⟩ := shl_bit (low_bit h).1
      obtain ⟨u, s, hs, e⟩ := rows_sound _ (a + n * k + k) k (by omega) j hj
      obtain ⟨v, hv⟩ := seeds_sound c 12 0 s (low_bit hs).1
      refine ⟨u, v, ?_⟩
      rw [Nat.add_sub_cancel] at e
      rw [← hv]
      simpa using e

theorem Sound.lor {c a b : Nat} (ha : Sound c a) (hb : Sound c b) : Sound c (Nat.lor a b) :=
  fun i h => (or_bit h).elim (ha i) (hb i)

theorem Sound.low {c a : Nat} (ha : Sound c a) (L : Nat) : Sound c (low a L) := fun i h => ha i (low_bit h).1

theorem base_even (a : Nat) : base (2 * a) = a * a := by
  show 2 * a * (2 * a) / 4 = _
  rw [show 2 * a * (2 * a) = 4 * (a * a) by ring]; omega

theorem base_odd (a : Nat) : base (2 * a + 1) = a * a + a := by
  show (2 * a + 1) * (2 * a + 1) / 4 = _
  rw [show (2 * a + 1) * (2 * a + 1) = 4 * (a * a + a) + 1 by ring]; omega

theorem base_succ (y : Nat) : base (y + 1) = base y + (y + 1) / 2 := by
  rcases Nat.even_or_odd' y with ⟨a, rfl | rfl⟩
  · rw [base_even, base_odd]; omega
  · rw [show 2 * a + 1 + 1 = 2 * (a + 1) by ring, base_even, base_odd, show 2 * (a + 1) / 2 = a + 1 by omega]; ring

theorem base_mono {a b : Nat} (h : a ≤ b) : base a ≤ base b :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

theorem base_window {c y : Nat} (h : c ≤ y) (J : Nat) : base (c + J) + base y ≤ base (y + J) + base c := by
  induction J with
  | zero => simp [Nat.add_comm]
  | succ J ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, base_succ, base_succ]
    have : (c + J + 1) / 2 ≤ (y + J + 1) / 2 := Nat.div_le_div_right (by omega)
    omega

theorem lt_sq {N z : Nat} (h : N < base z) : 4 * N + 1 < z * z := by
  have : base z = z * z / 4 := rfl
  omega

theorem cut_lt {t J c y i : Nat} (hc : c ≤ y) (h : (cut t J c).testBit i = true) :
    t.testBit i = true ∧ 4 * (base y + i) + 1 < (y + J) * (y + J) := by
  obtain ⟨h1, h2⟩ := low_bit h
  refine ⟨h1, lt_sq ?_⟩
  have h3 : i < base (c + J) - base c := h2
  have := base_window hc J
  omega

theorem sweep_sound {A B J g y0 top : Nat} (hA : Sound 1 A) (hB : Sound 0 B) : ∀ k ≤ top, ∀ st,
    (∀ i, st.testBit i = true → Good J (base (top - k) + i)) → sweep A B J g y0 top k st = true →
    ∀ N, base y0 ≤ N → base (top - k) ≤ N → N < base top → Good J N := by
  intro k
  induction k with
  | zero => intro _ _ _ _ N _ h1 h2; exact absurd h2 (by simpa using h1)
  | succ k ih =>
    intro hk st hst h N h0 h1 h2
    obtain ⟨y, hy⟩ : ∃ y, y = top - (k + 1) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = (y >>> g) <<< g := ⟨_, rfl⟩
    have hcy : c ≤ y := by
      rw [hc, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; exact Nat.div_mul_le_self _ _
    obtain ⟨s, hs⟩ : ∃ s, s = cond (Nat.beq (y % 2) 0) (Nat.lor st (cut A J c)) (Nat.lor st (cut B J c)) := ⟨_, rfl⟩
    have h' : ((Nat.blt y y0 || Nat.beq (Nat.land s (ones ((y + 1) / 2))) (ones ((y + 1) / 2))) &&
        sweep A B J g y0 top k (Nat.shiftRight s ((y + 1) / 2))) = true := by
      rw [hs, hc, hy]; exact h
    rw [← hy] at hst h1
    have good : ∀ i, s.testBit i = true → Good J (base y + i) := by
      intro i hi
      rw [hs] at hi
      rcases Nat.even_or_odd' y with ⟨a, e | e⟩
      · rw [show Nat.beq (y % 2) 0 = true by rw [Nat.beq_eq]; omega, cond_true] at hi
        rcases or_bit hi with hi | hi
        · exact hst i hi
        · obtain ⟨h3, h4⟩ := cut_lt hcy hi
          obtain ⟨u, v, e'⟩ := hA i h3
          exact ⟨y, 2 * u, 2 * v + 1, by rw [e, base_even, e']; ring, h4⟩
      · rw [show Nat.beq (y % 2) 0 = false by rw [show y % 2 = 1 by omega]; rfl, cond_false] at hi
        rcases or_bit hi with hi | hi
        · exact hst i hi
        · obtain ⟨h3, h4⟩ := cut_lt hcy hi
          obtain ⟨u, v, e'⟩ := hB i h3
          exact ⟨y, 2 * u, 2 * v, by rw [e, base_odd, e']; ring, h4⟩
    rw [Bool.and_eq_true, Bool.or_eq_true] at h'
    have e1 : top - k = y + 1 := by omega
    have hb := base_succ y
    by_cases hN : base (y + 1) ≤ N
    · refine ih (by omega) _ (fun i hi => ?_) h'.2 N h0 (by rw [e1]; exact hN) h2
      have := good _ (shr_bit hi)
      rwa [e1, hb, Nat.add_assoc]
    · rcases h'.1 with h3 | h3
      · have : y + 1 ≤ y0 := by rw [Nat.blt_eq] at h3; exact h3
        exact absurd ((base_mono this).trans h0) hN
      · have := good (N - base y) (full_bit h3 (by omega))
        rwa [Nat.add_sub_cancel' h1] at this

theorem Good.mono {J J' N : Nat} (h : Good J N) (hJ : J ≤ J') : Good J' N := by
  obtain ⟨y, u, v, e, h⟩ := h
  exact ⟨y, u, v, e, h.trans_le (Nat.mul_le_mul (by omega) (by omega))⟩

/-- All `N` with a root in `[a, b)` are served by `J` tries. -/
def Range (J a b : Nat) : Prop := ∀ N, base a ≤ N → N < base b → Good J N

theorem range_of {A B J J' g y0 top k : Nat} (hA : Sound 1 A) (hB : Sound 0 B)
    (h : (Nat.ble J J' && Nat.ble k top && Nat.ble (top - k) y0 && sweep A B J g y0 top k 0) = true) : Range J' y0 top := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro N h5 h6
  exact (sweep_sound hA hB k h2 0 (fun i hi => absurd hi (by simp)) h4 N h5 ((base_mono h3).trans h5) h6).mono h1

theorem Range.trans {J a b c : Nat} (h1 : Range J a b) (h2 : Range J b c) : Range J a c :=
  fun N ha hc => (Nat.lt_or_ge N (base b)).elim (h1 N ha) fun hb => h2 N hb hc

theorem bit_sound {t i : Nat} (h : bit t i = true) : t.testBit i = true := by
  have h1 : (piece t (i >>> 12) >>> (i &&& 4095)) &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  have h2 : (piece t (i >>> 12)).testBit (i &&& 4095) = true := by
    rw [Nat.testBit, Nat.and_comm, h1]; rfl
  have h3 := shr_bit (low_bit h2).1
  have e : Nat.shiftLeft (i >>> 12) 12 + (i &&& 4095) = i := by
    show (i >>> 12) <<< 12 + (i &&& (2 ^ 12 - 1)) = i
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  rwa [e] at h3

theorem listed_sound {A B m : Nat} (hA : Sound 1 A) (hB : Sound 0 B) (h : listed A B m = true) :
    ∃ u v, m = u * u + v * v := by
  have h' : cond (Nat.beq (m % 4) 1) (bit A (m / 4)) (Nat.beq (m % 4) 0 && bit B (m / 4)) = true := h
  cases e : Nat.beq (m % 4) 1
  · rw [e, cond_false, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨u, v, e'⟩ := hB _ (bit_sound h'.2)
    exact ⟨2 * u, 2 * v, by rw [show m = 4 * (m / 4) by omega, e']; ring⟩
  · rw [e, cond_true] at h'
    rw [Nat.beq_eq] at e
    obtain ⟨u, v, e'⟩ := hA _ (bit_sound h')
    exact ⟨2 * u, 2 * v + 1, by rw [show m = 4 * (m / 4) + 1 by omega, e']; ring⟩

theorem tries_sound {A B n : Nat} (hA : Sound 1 A) (hB : Sound 0 B) : ∀ J y, tries A B n J y = true → Hit n J y := by
  intro J
  induction J with
  | zero => intro y h; exact absurd h (by simp [tries])
  | succ J ih =>
    intro y h
    have h' : (listed A B (n - y * y) || tries A B n J (y - 1)) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · obtain ⟨u, v, e⟩ := listed_sound hA hB h'
      exact ⟨0, by omega, u, v, e⟩
    · obtain ⟨j, hj, u, v, e⟩ := ih _ h'
      exact ⟨j + 1, by omega, u, v, by rw [← e, show y - (j + 1) = y - 1 - j by omega]⟩

/-- The numbers `4 x (H - x) + 1` for `a ≤ x < b` are served by `J` tries. -/
def Shell (J H a b : Nat) : Prop := ∀ x, a ≤ x → x < b → Hit (4 * x * (H - x) + 1) J (Nat.sqrt (4 * x * (H - x) + 1))

theorem radii_sound {A B J H a : Nat} (hA : Sound 1 A) (hB : Sound 0 B) : ∀ k, radii A B J H a k = true →
    Shell J H a (a + k) := by
  intro k
  induction k with
  | zero => intro _ x h1 h2; omega
  | succ k ih =>
    intro h x h1 h2
    have h' : (tries A B (4 * (a + k) * (H - (a + k)) + 1) J (Nat.sqrt (4 * (a + k) * (H - (a + k)) + 1)) &&
        radii A B J H a k) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases e : x = a + k
    · rw [e]; exact tries_sound hA hB _ _ h'.1
    · exact ih h'.2 x h1 (by omega)

theorem Shell.trans {J H a b c : Nat} (h1 : Shell J H a b) (h2 : Shell J H b c) : Shell J H a c :=
  fun x ha hc => (Nat.lt_or_ge x b).elim (h1 x ha) fun hb => h2 x hb hc

end Pingo.Squares.Bits
