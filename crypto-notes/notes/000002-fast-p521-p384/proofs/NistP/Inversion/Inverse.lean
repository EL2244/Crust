import NistP.Inversion.PackedGroup
import NistP.Inversion.InverseDefs

/-!
# Modular inversion by blocks of divsteps

The invariant `d x = c f`, `e x = c g` modulo `M` (`Tracks`) under any update that is exact up to a
multiple of `M` and a power of two; sizes of `d` and `e` for the usual forms of the update; the
final sign and reduction; and the whole algorithm.  An earlier machine-checked treatment of this
algorithm is Hvass, Aranha and Spitters, *High-assurance field inversion for curve-based
cryptography* (ePrint 2021/549).
-/
namespace NistP.Inversion

/-- `d x = c f` modulo `M`. -/
def Tracks (M x c f d : Int) : Prop := M ∣ d * x - c * f

theorem odd_dvd_of_dvd_pow_mul {M a : Int} (hM : M % 2 = 1) (k : Nat) (h : M ∣ 2 ^ k * a) :
    M ∣ a := by
  have : IsCoprime M 2 := ⟨1, -(M / 2), by omega⟩
  exact (this.pow_right (n := k)).dvd_of_dvd_mul_left h

/-- STATUS: The invariant under one row of an update, in its most general form: if
`2^N f' = u f + v g`, `2^k d' = a (u d + v e)` and `2^k c' = a 2^N c` modulo an odd `M`, then
`d x = c f` and `e x = c g` give `d' x = c' f'`.  It covers every choice of the multiple of `M`,
division by more or fewer bits than `N` or by none, scaled or negated matrices, and a unit matrix
applied in a first pass. -/
theorem Tracks.update {M x c f g d e u v a c' f' d' : Int} {N k : Nat} (hM : M % 2 = 1)
    (hd : Tracks M x c f d) (he : Tracks M x c g e) (hf : 2 ^ N * f' = u * f + v * g)
    (hd' : M ∣ 2 ^ k * d' - a * (u * d + v * e)) (hc : M ∣ 2 ^ k * c' - a * 2 ^ N * c) :
    Tracks M x c' f' d' := by
  apply odd_dvd_of_dvd_pow_mul hM k
  have := (((hd'.mul_left x).add (hd.mul_left (a * u))).add (he.mul_left (a * v))).sub
    (hc.mul_left f')
  convert this using 1
  linear_combination (-a * c) * hf

/-- At the end `f = ±1` and `c = 1`, so `f d` is the inverse. -/
theorem Tracks.final {M x c f d : Int} (h : Tracks M x c f d) (hc : M ∣ c - 1)
    (hf : f = 1 ∨ f = -1) : M ∣ f * d * x - 1 := by
  have := (h.mul_left f).add (hc.mul_left (f * f))
  rcases hf with rfl | rfl <;> (convert this using 1; ring)

/-! ## Montgomery division -/

theorem montDiv_exact {M w : Int} {k : Nat} (hw : (2 : Int) ^ k ∣ w * M + 1) (a : Int) :
    2 ^ k * montDiv M w k a = a + a * w % 2 ^ k * M := by
  apply Int.mul_ediv_cancel'
  have h1 : (2 : Int) ^ k ∣ a * w - a * w % 2 ^ k := Int.dvd_self_sub_emod
  have := (hw.mul_left a).sub (h1.mul_left M)
  convert this using 1; ring

theorem montDiv_dvd {M w : Int} {k : Nat} (hw : (2 : Int) ^ k ∣ w * M + 1) (a : Int) :
    M ∣ 2 ^ k * montDiv M w k a - a := by
  rw [montDiv_exact hw]; simp

/-- The quotient lies between `a / 2^k` and `a / 2^k + M`. -/
theorem montDiv_bounds {M w : Int} {k : Nat} (hM : 0 < M) (hw : (2 : Int) ^ k ∣ w * M + 1)
    (a : Int) : a ≤ 2 ^ k * montDiv M w k a ∧ 2 ^ k * montDiv M w k a < a + 2 ^ k * M := by
  have hp : (0 : Int) < 2 ^ k := by positivity
  have h0 := Int.emod_nonneg (a * w) hp.ne'
  have h1 := Int.emod_lt_of_pos (a * w) hp
  rw [montDiv_exact hw]
  constructor <;> nlinarith

theorem abs_row_le {u v d e P B : Int} (h : |u| + |v| ≤ P) (hd : |d| ≤ B) (he : |e| ≤ B) :
    |u * d + v * e| ≤ P * B := by
  have := abs_add_le (u * d) (v * e)
  rw [abs_mul, abs_mul] at this
  nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg d]

/-- STATUS: Size of an update: if `|u| + |v| ≤ 2^N`, `|d|, |e| ≤ B`, and `2^(N+j) d'` is
`u d + v e` plus a multiple `t M` with `|t| ≤ 2^(N+j)`, then `|d'| ≤ B / 2^j + M`. For `j = 0` the
bound grows by `M` in each block; for `j > 0` a bound with `B + 2^j M ≤ 2^j B` is kept. -/
theorem update_size {M u v d e t d' B : Int} {N j : Nat} (hM : 0 ≤ M) (h : |u| + |v| ≤ 2 ^ N)
    (hd : |d| ≤ B) (he : |e| ≤ B) (ht : |t| ≤ 2 ^ (N + j))
    (hd' : 2 ^ (N + j) * d' = u * d + v * e + t * M) : 2 ^ j * |d'| ≤ B + 2 ^ j * M := by
  have h1 := abs_row_le h hd he
  have h2 : |t * M| ≤ 2 ^ (N + j) * M := by
    rw [abs_mul, abs_of_nonneg hM]; exact mul_le_mul_of_nonneg_right ht hM
  have h3 : 2 ^ (N + j) * |d'| ≤ 2 ^ N * B + 2 ^ (N + j) * M := by
    have := abs_add_le (u * d + v * e) (t * M)
    rw [← hd', abs_mul, abs_of_pos (by positivity : (0 : Int) < 2 ^ (N + j))] at this
    omega
  have hp : (0 : Int) < 2 ^ N := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [pow_add] at h3; linarith

theorem montDiv_size {M w u v d e B : Int} {N j : Nat} (hM : 0 ≤ M)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1) (h : |u| + |v| ≤ 2 ^ N) (hd : |d| ≤ B) (he : |e| ≤ B) :
    2 ^ j * |montDiv M w (N + j) (u * d + v * e)| ≤ B + 2 ^ j * M := by
  have hp : (0 : Int) < 2 ^ (N + j) := by positivity
  refine update_size hM h hd he ?_ (montDiv_exact hw _)
  rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne')]; exact (Int.emod_lt_of_pos _ hp).le

/-- For `M = 2^n - 1` and `k ≤ n` the Montgomery division needs no product: the low `k` bits are
moved to the top. -/
theorem montDiv_mersenne {n k : Nat} (hk : k ≤ n) (a : Int) :
    montDiv (2 ^ n - 1) 1 k a = a / 2 ^ k + a % 2 ^ k * 2 ^ (n - k) := by
  have hp : (2 : Int) ^ k ≠ 0 := by positivity
  have e : (2 : Int) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
  apply mul_left_cancel₀ hp
  rw [montDiv_exact (by simpa using pow_dvd_pow 2 hk), mul_one, e]
  linear_combination -Int.mul_ediv_add_emod a (2 ^ k)

/-! ## Blocks -/

theorem block_state (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) :
    (block r M w N k s).state = run r s.state N := by
  obtain ⟨h1, h2⟩ := mat_low r s.state ho N
  obtain ⟨a1, a2⟩ := mat_spec r s.state ho N
  have hp : (2 : Int) ^ N ≠ 0 := by positivity
  simp only [block, runMat_eq, h1, h2, Long.state] at *
  rw [← a1, ← a2, Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp]

theorem block_de (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) :
    (block r M w N k s).d =
      montDiv M w k ((mat r s.state N).u * s.d + (mat r s.state N).v * s.e) ∧
    (block r M w N k s).e =
      montDiv M w k ((mat r s.state N).q * s.d + (mat r s.state N).r * s.e) := by
  simp only [block, runMat_eq, (mat_low r s.state ho N).1, and_self]

/-- `b` blocks of `N` steps are `N b` steps. -/
theorem blocks_state (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) (b : Nat) :
    (blocks r M w N k s b).state = run r s.state (N * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have : (blocks r M w N k s b).f % 2 = 1 := by
      have := run_odd r s.state ho (N * b); rwa [← ih] at this
    rw [blocks, block_state _ _ _ _ _ _ this, ih, Nat.mul_succ, run_add]

theorem blocks_odd (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) (b : Nat) :
    (blocks r M w N k s b).f % 2 = 1 := by
  have := run_odd r s.state ho (N * b); rwa [← blocks_state r M w N k s ho] at this

theorem blocks_tracks (r : Rule) {M w x : Int} (N j : Nat) (hM : M % 2 = 1)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1) (s : Long) (ho : s.f % 2 = 1) (b i : Nat)
    (hd : Tracks M x (2 ^ (j * (b + i))) s.f s.d) (he : Tracks M x (2 ^ (j * (b + i))) s.g s.e) :
    Tracks M x (2 ^ (j * i)) (blocks r M w N (N + j) s b).f (blocks r M w N (N + j) s b).d ∧
    Tracks M x (2 ^ (j * i)) (blocks r M w N (N + j) s b).g (blocks r M w N (N + j) s b).e := by
  induction b generalizing i with
  | zero => rw [Nat.zero_add] at hd he; exact ⟨hd, he⟩
  | succ b ih =>
    rw [show b + 1 + i = b + (i + 1) by ring] at hd he
    obtain ⟨h1, h2⟩ := ih (i + 1) hd he
    have ho' := blocks_odd r M w N (N + j) s ho b
    set t := blocks r M w N (N + j) s b
    obtain ⟨a1, a2⟩ := mat_spec (r.drop (N * b)) t.state ho' N
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N (N + j) t ho'
    rw [← block_state _ M w N (N + j) t ho'] at a1 a2
    have hc : M ∣ 2 ^ (N + j) * 2 ^ (j * i) - 1 * 2 ^ N * 2 ^ (j * (i + 1)) := by
      rw [show (2 : Int) ^ (N + j) * 2 ^ (j * i) - 1 * 2 ^ N * 2 ^ (j * (i + 1)) = 0 by ring]; simp
    exact ⟨h1.update hM h2 a1 (by rw [one_mul]; exact e1 ▸ montDiv_dvd hw _) hc,
      h1.update hM h2 a2 (by rw [one_mul]; exact e2 ▸ montDiv_dvd hw _) hc⟩

theorem blocks_zero (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1)
    (hg : s.g = 0) (hd : s.d = 0) (b : Nat) : (blocks r M w N k s b).d = 0 := by
  induction b with
  | zero => exact hd
  | succ b ih =>
    have h0 : (blocks r M w N k s b).state.g = 0 := by
      rw [blocks_state _ _ _ _ _ _ ho]; exact (run_of_g_zero r s.state (Nat.zero_le _) hg).1
    rw [blocks, (block_de _ _ _ _ _ _ (blocks_odd r M w N k s ho b)).1, mat_of_g_zero _ _ h0, ih]
    simp [montDiv]

/-- With division by exactly `2^N`, `|d|` and `|e|` grow by at most `M` in each block. -/
theorem blocks_size (r : Rule) {M w B : Int} (N : Nat) (hM : 0 ≤ M)
    (hw : (2 : Int) ^ N ∣ w * M + 1) (s : Long) (ho : s.f % 2 = 1) (hd : |s.d| ≤ B)
    (he : |s.e| ≤ B) (b : Nat) :
    |(blocks r M w N N s b).d| ≤ B + b * M ∧ |(blocks r M w N N s b).e| ≤ B + b * M := by
  induction b with
  | zero => simpa [blocks] using ⟨hd, he⟩
  | succ b ih =>
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N N _ (blocks_odd r M w N N s ho b)
    obtain ⟨n1, n2⟩ := mat_rowsLe (r.drop (N * b)) (blocks r M w N N s b).state N
    have a1 := montDiv_size (j := 0) hM hw n1 ih.1 ih.2
    have a2 := montDiv_size (j := 0) hM hw n2 ih.1 ih.2
    simp only [pow_zero, one_mul, add_zero] at a1 a2
    rw [blocks, e1, e2]; push_cast; constructor <;> linarith

/-- With division by `2^(N+j)`, a bound `B` with `B + 2^j M ≤ 2^j B` is kept. -/
theorem blocks_size_kept (r : Rule) {M w B : Int} (N j : Nat) (hM : 0 ≤ M)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1) (hB : B + 2 ^ j * M ≤ 2 ^ j * B) (s : Long)
    (ho : s.f % 2 = 1) (hd : |s.d| ≤ B) (he : |s.e| ≤ B) (b : Nat) :
    |(blocks r M w N (N + j) s b).d| ≤ B ∧ |(blocks r M w N (N + j) s b).e| ≤ B := by
  induction b with
  | zero => exact ⟨hd, he⟩
  | succ b ih =>
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N (N + j) _ (blocks_odd r M w N _ s ho b)
    obtain ⟨n1, n2⟩ := mat_rowsLe (r.drop (N * b)) (blocks r M w N (N + j) s b).state N
    have a1 := montDiv_size hM hw n1 ih.1 ih.2
    have a2 := montDiv_size hM hw n2 ih.1 ih.2
    have hp : (0 : Int) < 2 ^ j := by positivity
    rw [blocks, e1, e2]
    exact ⟨le_of_mul_le_mul_left (a1.trans hB) hp, le_of_mul_le_mul_left (a2.trans hB) hp⟩

/-- STATUS: The block algorithm, for every rule, odd `M > 0`, block length `N` and divisor `2^(N+j)`,
with `w = -1/M` modulo `2^(N+j)`: if `N b` steps from `(M, x)` end with `f = ±1`, the result lies in
`[0, M)` and its product with `x` is 1 modulo `M`. -/
theorem inverse_mul (r : Rule) {M w x : Int} (N j b : Nat) (hM : M % 2 = 1) (h0 : 0 < M)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1)
    (hf : (run r (start M x) (N * b)).f = 1 ∨ (run r (start M x) (N * b)).f = -1) :
    0 ≤ inverse r M w N j b x ∧ inverse r M w N j b x < M ∧ M ∣ inverse r M w N j b x * x - 1 := by
  refine ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0, ?_⟩
  set s : Long := ⟨0, M, x, 0, 2 ^ (j * b) % M⟩ with hs
  have h1 := (blocks_tracks r (x := x) N j hM hw s hM b 0 (by simp [Tracks, hs]) (by
    have : M ∣ 2 ^ (j * b) - 2 ^ (j * b) % M := Int.dvd_self_sub_emod
    unfold Tracks; convert this.mul_left (-x) using 1; simp only [hs, add_zero]; ring)).1
  have h2 : (blocks r M w N (N + j) s b).f = (run r (start M x) (N * b)).f :=
    congrArg State.f (blocks_state r M w N (N + j) s hM b)
  have h3 := h1.final (by simp) (h2 ▸ hf)
  have h4 : M ∣ _ - _ % M := Int.dvd_self_sub_emod
    (x := (blocks r M w N (N + j) s b).f * (blocks r M w N (N + j) s b).d)
  have h5 : inverse r M w N j b x =
      (blocks r M w N (N + j) s b).f * (blocks r M w N (N + j) s b).d % M := by
    simp only [inverse, ← hs, h2]; rcases hf with hf | hf <;> simp [hf]
  convert h3.sub (h4.mul_left x) using 1
  rw [h5]; ring

/-- STATUS: The block algorithm returns 0 for `x = 0` and odd `M`. -/
theorem inverse_zero (r : Rule) {M : Int} (w : Int) (N j b : Nat) (hM : M % 2 = 1) :
    inverse r M w N j b 0 = 0 := by
  simp [inverse, blocks_zero r M w N (N + j) ⟨0, M, 0, 0, _⟩ hM rfl rfl b]

/-! ## Other forms of the update and of the end -/

/-- STATUS: For `|u| + |v| ≤ 2^N` and `w = 1/M` modulo `2^N`, the update with sign corrections keeps
`d, e` in `(-2M, M)` and is `(u d + v e) / 2^N` modulo `M`. -/
theorem signedUpdate_spec {M w u v d e : Int} {N : Nat} (hw : (2 : Int) ^ N ∣ w * M - 1)
    (h : |u| + |v| ≤ 2 ^ N) (hd : -2 * M < d ∧ d < M) (he : -2 * M < e ∧ e < M) :
    M ∣ 2 ^ N * signedUpdate M w N u v d e - (u * d + v * e) ∧
    -2 * M < signedUpdate M w N u v d e ∧ signedUpdate M w N u v d e < M := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have hM : 0 < M := by omega
  set m := (if d < 0 then u else 0) + (if e < 0 then v else 0) with hm
  set t := (w * (u * d + v * e) + m) % 2 ^ N with ht
  have t0 : 0 ≤ t := Int.emod_nonneg _ hp.ne'
  have t1 : t < 2 ^ N := Int.emod_lt_of_pos _ hp
  have ex : 2 ^ N * signedUpdate M w N u v d e = u * d + v * e + (m - t) * M := by
    apply Int.mul_ediv_cancel'
    have h1 : (2 : Int) ^ N ∣ w * (u * d + v * e) + m - t := Int.dvd_self_sub_emod
    convert (h1.mul_left M).sub (hw.mul_left (u * d + v * e)) using 1; ring
  have hb : |u * d + v * e + m * M| ≤ 2 ^ N * (M - 1) := by
    have := abs_row_le (d := if d < 0 then d + M else d) (e := if e < 0 then e + M else e)
      (B := M - 1) h (by rw [abs_le]; split_ifs <;> omega) (by rw [abs_le]; split_ifs <;> omega)
    convert this using 2
    rw [hm]; split_ifs <;> ring
  rw [abs_le] at hb
  refine ⟨by rw [ex]; simp, ?_, ?_⟩ <;> apply lt_of_mul_lt_mul_left _ hp.le <;> rw [ex] <;>
    nlinarith

/-- The end of the form with sign corrections. -/
theorem signedFinish_spec {M f d : Int} (hd : -2 * M < d ∧ d < M) (hf : f = 1 ∨ f = -1) :
    signedFinish M f d = f * d % M := by
  have hM : 0 < M := by omega
  have key : ∀ a c : Int, 0 ≤ a → a < M → a = f * d + c * M → a = f * d % M := by
    intro a c h0 h1 h; rw [← Int.add_mul_emod_self_right _ c, ← h, Int.emod_eq_of_lt h0 h1]
  unfold signedFinish
  rcases hf with rfl | rfl <;> simp only [] <;> split_ifs <;>
    first
      | omega
      | exact key _ 0 (by omega) (by omega) (by omega)
      | exact key _ 1 (by omega) (by omega) (by omega)
      | exact key _ (-1) (by omega) (by omega) (by omega)
      | exact key _ 2 (by omega) (by omega) (by omega)

/-- STATUS: The end for `M = 2^n - δ`, `δ > 0`: if `c ≥ 0`, `|d| ≤ c M` and `(2 c + 1) δ < 2^n`, adding
`c M`, one fold and one conditional subtraction give `d mod M`. -/
theorem foldFinish_spec {n : Nat} {δ c d : Int} (hδ : 0 < δ) (hc : (2 * c + 1) * δ < 2 ^ n)
    (hd : |d| ≤ c * (2 ^ n - δ)) (h0 : 0 ≤ c) : foldFinish n δ c d = d % (2 ^ n - δ) := by
  have hp : (0 : Int) < 2 ^ n := by positivity
  rw [abs_le] at hd
  set P : Int := 2 ^ n
  set a := d + c * (P - δ) with ha
  have hM : 0 < P - δ := by nlinarith
  have a0 : 0 ≤ a := by omega
  have l0 := Int.emod_nonneg a hp.ne'
  have l1 := Int.emod_lt_of_pos a hp
  have q0 : 0 ≤ a / P := Int.ediv_nonneg a0 hp.le
  have e := Int.mul_ediv_add_emod a P
  have q1 : a / P * δ ≤ (2 * c - 1) * δ ∨ a / P = 0 := by
    rcases eq_or_lt_of_le h0 with rfl | hc0
    · right; have : a = 0 := by omega
      simp [this]
    · left
      have : a / P < 2 * c := by
        rw [Int.ediv_lt_iff_lt_mul hp]; nlinarith
      exact mul_le_mul_of_nonneg_right (by omega) hδ.le
  have key : ∀ b k : Int, 0 ≤ b → b < P - δ → b = d + k * (P - δ) → b = d % (P - δ) := by
    intro b k h0 h1 h; rw [← Int.add_mul_emod_self_right _ k, ← h, Int.emod_eq_of_lt h0 h1]
  have b0 : 0 ≤ a / P * δ := by positivity
  show (if a % P + a / P * δ < P - δ then a % P + a / P * δ
    else a % P + a / P * δ - (P - δ)) = _
  split_ifs with h
  · exact key _ (c - a / P) (by omega) h (by linear_combination e + ha)
  · refine key _ (c - a / P - 1) (by omega) ?_ (by linear_combination e + ha)
    rcases q1 with q1 | q1
    · nlinarith
    · rw [q1]; nlinarith

-- An instance: the inverse of 7 modulo 101 by four blocks of five steps, dividing by `2^8`.
example : (2 : Int) ^ 8 ∣ 147 * 101 + 1 ∧ inverse halfDelta 101 147 5 3 4 7 = 29 ∧
    29 * 7 % 101 = 1 := by decide

end NistP.Inversion
