import Model.Base
import Model.Kits
set_option exponentiation.threshold 400
namespace MM.Index

/-- Ceiling of a / b. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

theorem le_mul_cdiv (a : Nat) {b : Nat} (hb : 0 < b) : a ≤ b * cdiv a b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

theorem mul_cdiv_le (a b : Nat) : b * cdiv a b ≤ a + b - 1 := by
  unfold cdiv; exact Nat.mul_div_le _ _

theorem cdiv_mono {a a' : Nat} (b : Nat) (h : a ≤ a') : cdiv a b ≤ cdiv a' b :=
  Nat.div_le_div_right (by omega)

theorem cdiv_le_of_le_mul {a b n : Nat} (hb : 0 < b) (h : a ≤ b * n) : cdiv a b ≤ n := by
  unfold cdiv
  have : (a + b - 1) / b < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb, Nat.add_mul, Nat.mul_comm n b]; omega
  omega

theorem div_lt_cdiv {u a b : Nat} (hb : 0 < b) (h : u < a) : u / b < cdiv a b := by
  rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm]
  have := le_mul_cdiv a hb; omega

theorem divmod_div {D r : Nat} (x : Nat) (hr : r < D) : (D * x + r) / D = x := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; rfl

theorem divmod_mod {D r : Nat} (x : Nat) (hr : r < D) : (D * x + r) % D = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem divmod_inj {D x y r s : Nat} (hr : r < D) (hs : s < D) (h : D * x + r = D * y + s) : x = y ∧ r = s := by
  have h1 := divmod_div x hr; have h2 := divmod_div y hs
  have h3 := divmod_mod x hr; have h4 := divmod_mod y hs
  rw [h] at h1 h3; omega

theorem divmod_lt {D x r B : Nat} (hr : r < D) (hx : x < B) : D * x + r < D * B := by
  have : D * (x + 1) ≤ D * B := Nat.mul_le_mul_left D hx
  rw [Nat.mul_add] at this; omega

theorem div_lt_of_lt_mul' {D p B : Nat} (h : p < D * B) : p / D < B :=
  Nat.div_lt_of_lt_mul h

def spread (D n e p : Nat) : Nat := D * (n * (p / D) + e) + p % D

theorem spread_div {D : Nat} (hD : 0 < D) (n e p : Nat) : spread D n e p / D = n * (p / D) + e :=
  divmod_div _ (Nat.mod_lt _ hD)

theorem spread_mod {D : Nat} (hD : 0 < D) (n e p : Nat) : spread D n e p % D = p % D :=
  divmod_mod _ (Nat.mod_lt _ hD)

theorem spread_inj {D n e e' p p' : Nat} (hD : 0 < D) (he : e < n) (he' : e' < n)
    (h : spread D n e p = spread D n e' p') : e = e' ∧ p = p' := by
  have h1 := divmod_inj (Nat.mod_lt p hD) (Nat.mod_lt p' hD) h
  have h2 := divmod_inj he he' h1.1
  have h3 := Nat.div_add_mod p D; have h4 := Nat.div_add_mod p' D
  refine ⟨h2.2, ?_⟩
  rw [h2.1, h1.2] at h3; omega

theorem spread_lt {D n e p B : Nat} (hD : 0 < D) (he : e < n) (hp : p < D * B) :
    spread D n e p < D * (n * B) :=
  divmod_lt (Nat.mod_lt _ hD) (divmod_lt he (div_lt_of_lt_mul' hp))

theorem spread_onto {D n B j : Nat} (hD : 0 < D) (hn : 0 < n) (hj : j < D * (n * B)) :
    j / D % n < n ∧ D * (j / D / n) + j % D < D * B ∧ spread D n (j / D % n) (D * (j / D / n) + j % D) = j := by
  have hm := Nat.mod_lt j hD
  refine ⟨Nat.mod_lt _ hn, divmod_lt hm (div_lt_of_lt_mul' (div_lt_of_lt_mul' hj)), ?_⟩
  unfold spread
  rw [divmod_div _ hm, divmod_mod _ hm, Nat.div_add_mod, Nat.div_add_mod]

/-- What the task of a batch fixes, with its tests: κ ≥ 1, 2f̄ + 1 ≤ m and 2f + 1 ≤ w ≤ m. K = 4k. -/
structure Task where
  m : Nat
  f : Nat
  κ : Nat
  k : Nat
  w : Nat
  hf : 1 ≤ f
  hκ : 1 ≤ κ
  hm : 2 * (f + κ - 1) + 1 ≤ m
  hw : 2 * f + 1 ≤ w
  hwm : w ≤ m
  hk : k = 8

/-- The first fold has 972 pieces. -/
def m1 (_ : Nat) : Nat := 972
def m2 (M : Nat) : Nat := cdiv M (m1 M)
theorem m1_pos (M : Nat) : 0 < m1 M := by unfold m1; omega
theorem le_m1_m2 (M : Nat) : M ≤ m1 M * m2 M := le_mul_cdiv M (m1_pos M)

namespace Task
variable (T : Task)
def K : Nat := 4 * T.k
def fb : Nat := T.f + T.κ - 1
def c : Nat := cdiv 256 T.κ
def G : Nat := cdiv (nKit T.K) T.κ
def wd : Nat := T.m - T.f
def b : Nat := 15 * T.c * T.K
def R : Nat := 5600 * T.c + 356 * T.G
def Ka : Nat := max 4 (T.K / 4)
def Kc : Nat := T.K + T.Ka
def nmx : Nat := T.c * cdiv (15 * T.K) T.wd
def nun : Nat := cdiv (15 * T.c * T.Kc + 246 * T.G) T.wd
/-- zr₃, ..., zr₁₁: openings under zero masks. -/
def zr : Nat → Nat
  | 3 => T.R | 4 => 3 * T.b + 356 * T.G | 5 => 159 * T.G | 6 => 187 * T.G | 7 => 830 * T.G
  | 8 => 66 * T.G | 9 => 30 * T.G | 10 => 14 * T.G | 11 => 2 * T.G | _ => 0
/-- st_n = zr₃ + ⋯ + zr_{n−1}. -/
def st : Nat → Nat
  | 0 => 0
  | n + 1 => st n + T.zr n
def nzr : Nat := cdiv (T.st 12) T.wd
def M : Nat := max (99043 + 23200 * T.c + 5058 * T.G) 320760
def M1 : Nat := m1 T.M
def M2 : Nat := m2 T.M
/-- The segments of the first list of the check: relations, products of each. -/
def seg : List (Nat × Nat) :=
  [(2 * T.R, 1), (T.b, 9), (T.b, 4), (T.b + 356 * T.G, 1), (T.b, 10), (T.b + 346 * T.G, 1), (64 * T.G, 8), (766 * T.G, 1), (28 * T.G, 64),
    (82 * T.G, 1), (2 * T.G, 0), (246 * T.G, 2)]
/-- Counts of the three deals. -/
def n0 : Nat := T.wd * T.nmx + T.R + (3 * T.b + 1642 * T.G) + 3 * 12
def n1 : Nat := T.wd * T.κ * T.nun + 3840 + 648 * T.K + nExt T.K T.w + 12 * (4 + (2 * T.M1 - 2) + 2 + 2 * T.M2 + 1)
def n2 : Nat := 3840 * T.Kc + 2 * 32

def crd (v g : Nat) : Nat × Nat := (T.c * (15 * v + g / 256) + g % 256 % T.c, g % 256 / T.c)
def mx (p : Nat) : Nat := T.wd * (T.c * (p / T.c / T.wd) + p % T.c) + p / T.c % T.wd
def un (n h : Nat) : Nat := T.wd * (T.κ * (n / T.wd) + h) + n % T.wd
/-- The source of run e of sharing p: 9 runs for the first seven polynomials of a nonce, 14 for the others. -/
def src (e p : Nat) : Nat :=
  T.c * (175 * (p / T.c / 15) + if p / T.c % 15 < 7 then 9 * (p / T.c % 15) + e else 63 + 14 * (p / T.c % 15 - 7) + e) + p % T.c
/-- The runs of sharing p, its number in its part, the size of the part, and the sharing of number u in this part. -/
def first (p : Nat) : Prop := p / T.c % 15 < 7
instance (p : Nat) : Decidable (T.first p) := inferInstanceAs (Decidable (_ < _))
def nrun (p : Nat) : Nat := if T.first p then 9 else 14
def uOf (p : Nat) : Nat := if T.first p then 7 * (p / T.c / 15) + p / T.c % 15 else 8 * (p / T.c / 15) + (p / T.c % 15 - 7)
def nu (p : Nat) : Nat := if T.first p then 224 else 256
def mate (p u : Nat) : Nat := T.c * (if T.first p then 15 * (u / 7) + u % 7 else 15 * (u / 8) + 7 + u % 8) + p % T.c

theorem mx_eq (p : Nat) : T.mx p = spread T.wd T.c (p % T.c) (p / T.c) := rfl
theorem κ_pos : 0 < T.κ := by have := T.hκ; omega
theorem wd_pos : 0 < T.wd := by have := T.hm; have := T.hκ; unfold wd; omega
theorem cover : 256 ≤ T.κ * T.c := le_mul_cdiv 256 T.κ_pos
theorem c_pos : 0 < T.c := by
  have := T.cover
  rcases Nat.eq_zero_or_pos T.c with h | h
  · rw [h] at this; omega
  · exact h
theorem K_eq : T.K = 32 := by have := T.hk; unfold K; omega
theorem M1_eq : T.M1 = 972 := rfl
theorem c11_pos : 0 < 15 * T.c := by have := T.c_pos; omega
theorem b_eq : T.b = 480 * T.c := by unfold b; rw [T.K_eq]; omega
theorem b_eqc : T.b = T.c * (15 * T.K) := by unfold b; grind
theorem coverT : nKit T.K ≤ T.κ * T.G := le_mul_cdiv _ T.κ_pos
theorem coverG : T.K ≤ T.κ * T.G := Nat.le_trans (by rw [T.K_eq]; decide) T.coverT

theorem crd_slot_lt (v g : Nat) : (T.crd v g).2 < T.κ := by
  show g % 256 / T.c < T.κ
  rw [Nat.div_lt_iff_lt_mul T.c_pos]; have := T.cover; omega

theorem crd_layout (v g : Nat) :
    (T.crd v g).1 / T.c = 15 * v + g / 256 ∧ T.c * (T.crd v g).2 + (T.crd v g).1 % T.c = g % 256 := by
  have h := Nat.mod_lt (g % 256) T.c_pos
  refine ⟨divmod_div _ h, ?_⟩
  show T.c * (g % 256 / T.c) + (T.c * (15 * v + g / 256) + g % 256 % T.c) % T.c = g % 256
  rw [divmod_mod _ h, Nat.div_add_mod]

theorem crd_block {g : Nat} (v : Nat) (hg : g < 3840) :
    (T.crd v g).1 = 15 * T.c * v + (T.crd 0 g).1 ∧ (T.crd 0 g).1 < 15 * T.c ∧ (T.crd v g).2 = (T.crd 0 g).2 := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [crd]; grind
  · have := divmod_lt (D := T.c) (x := 15 * 0 + g / 256) (B := 15) (Nat.mod_lt (g % 256) T.c_pos) (by omega)
    simp only [crd]; omega

theorem crd_div {g : Nat} (v : Nat) (hg : g < 3840) :
    (T.crd v g).1 / (15 * T.c) = v ∧ (T.crd v g).1 % (15 * T.c) = (T.crd 0 g).1 := by
  obtain ⟨h1, h2, _⟩ := T.crd_block v hg
  rw [h1]; exact ⟨divmod_div _ h2, divmod_mod _ h2⟩

theorem crd_lt {v g n : Nat} (hv : v < n) (hg : g < 3840) : (T.crd v g).1 < 15 * T.c * n := by
  obtain ⟨h1, h2, _⟩ := T.crd_block v hg
  rw [h1]; exact divmod_lt h2 hv

theorem crd_inj {v v' g g' : Nat} (hg : g < 3840) (hg' : g' < 3840) (h : T.crd v g = T.crd v' g') :
    v = v' ∧ g = g' := by
  have a := T.crd_layout v g; have a' := T.crd_layout v' g'
  rw [h] at a; omega

theorem mx_dealing {u r : Nat} (hr : r < T.c) :
    T.mx (T.c * u + r) / T.wd = T.c * (u / T.wd) + r ∧ T.mx (T.c * u + r) % T.wd = u % T.wd := by
  rw [mx_eq, spread_div T.wd_pos, spread_mod T.wd_pos, divmod_div u hr, divmod_mod u hr]; exact ⟨rfl, rfl⟩

theorem mx_inj {p p' : Nat} (h : T.mx p = T.mx p') : p = p' := by
  have := spread_inj T.wd_pos (Nat.mod_lt p T.c_pos) (Nat.mod_lt p' T.c_pos) h
  have h3 := Nat.div_add_mod p T.c; have h4 := Nat.div_add_mod p' T.c
  rw [this.1, this.2] at h3; omega

theorem mx_lt {p : Nat} (hp : p < T.b) : T.mx p < T.wd * T.nmx := by
  rw [T.b_eqc] at hp
  have h1 : p / T.c < 15 * T.K := div_lt_of_lt_mul' hp
  exact spread_lt T.wd_pos (Nat.mod_lt p T.c_pos) (Nat.lt_of_lt_of_le h1 (le_mul_cdiv _ T.wd_pos))

theorem un_inj {n n' h h' : Nat} (hh : h < T.κ) (hh' : h' < T.κ) (e : T.un n h = T.un n' h') : h = h' ∧ n = n' :=
  spread_inj T.wd_pos hh hh' e

theorem un_lt {n h : Nat} (hn : n < T.wd * T.nun) (hh : h < T.κ) : T.un n h < T.wd * T.κ * T.nun := by
  rw [Nat.mul_assoc]; exact spread_lt T.wd_pos hh hn

theorem unit_lt {p : Nat} (hp : p < T.b) : p / T.c < 480 := by
  apply div_lt_of_lt_mul'; rw [T.b_eq] at hp; omega
theorem src_lt {e p : Nat} (he : e < T.nrun p) (hp : p < T.b) : T.src e p < 5600 * T.c := by
  have := T.unit_lt hp
  rw [Nat.mul_comm 5600]
  refine divmod_lt (Nat.mod_lt _ T.c_pos) ?_
  by_cases h : T.first p <;> simp only [nrun, h, if_true, if_false] at he <;> unfold first at h <;> split <;> omega
theorem src_inj {e e' p p' : Nat} (he : e < T.nrun p) (he' : e' < T.nrun p') (h : T.src e p = T.src e' p') : e = e' ∧ p = p' := by
  have h1 := divmod_inj (Nat.mod_lt p T.c_pos) (Nat.mod_lt p' T.c_pos) h
  have h3 := Nat.div_add_mod p T.c; have h4 := Nat.div_add_mod p' T.c
  have k : e = e' ∧ p / T.c = p' / T.c := by
    have a := h1.1
    have he : e < if p / T.c % 15 < 7 then 9 else 14 := he
    have he' : e' < if p' / T.c % 15 < 7 then 9 else 14 := he'
    have d := Nat.div_add_mod (p / T.c) 15; have d' := Nat.div_add_mod (p' / T.c) 15
    have l := Nat.mod_lt (p / T.c) (show 0 < 15 by omega); have l' := Nat.mod_lt (p' / T.c) (show 0 < 15 by omega)
    generalize p / T.c % 15 = x at *; generalize p' / T.c % 15 = y at *
    generalize p / T.c / 15 = v at *; generalize p' / T.c / 15 = v' at *
    have z : v = v' := by
      by_cases c : x < 7 <;> by_cases c' : y < 7 <;> simp only [c, c', if_true, if_false] at he he' a <;> omega
    subst z
    have z : x = y ∧ e = e' := by
      by_cases c : x < 7 <;> by_cases c' : y < 7 <;> simp only [c, c', if_true, if_false] at he he' a <;> omega
    omega
  rw [k.2, h1.2] at h3; exact ⟨k.1, by omega⟩
theorem mate_lt {p u : Nat} (hu : u < T.nu p) : T.mate p u < T.b ∧ T.mate p u % T.c = p % T.c ∧
    T.mate p u / T.c = if T.first p then 15 * (u / 7) + u % 7 else 15 * (u / 8) + 7 + u % 8 := by
  have hr := Nat.mod_lt p T.c_pos
  refine ⟨?_, divmod_mod _ hr, divmod_div _ hr⟩
  rw [T.b_eq, Nat.mul_comm 480]
  refine divmod_lt hr ?_
  unfold nu at hu; split <;> simp only [*, if_true, if_false] at hu <;> omega

/-- Values that round n opens by PackedReveal (the fields Give of specs/moulin-majority-bytes.md, section 7.6). -/
def cnt : Nat → Nat
  | 3 => T.R | 4 => T.zr 4 | 5 => T.b + 159 * T.G | 6 => T.b + 187 * T.G | 7 => 830 * T.G
  | 8 => 66 * T.G | 9 => 30 * T.G | 10 => 14 * T.G | 11 => 248 * T.G | _ => 0

structure Live (live : Nat → Nat) : Prop where
  lt : ∀ i, i < T.K → live i < T.Kc
  inj : ∀ i i', i < T.K → i' < T.K → live i = live i' → i = i'

/-- The unpacking masks of the nonce relations (round 6) and of round 11. -/
def n6 (live : Nat → Nat) (j : Nat) : Nat := 15 * T.c * live (j / (15 * T.c)) + j % (15 * T.c)
def n11 (j : Nat) : Nat := 15 * T.c * T.Kc + j - 2 * T.G
/-- j' is j − b in rounds 5 and 6 and j elsewhere. -/
def zj (n j : Nat) : Nat := if n = 5 ∨ n = 6 then j - T.b else j

/-- The mask number of value j of round n, as in the table of specs/moulin-majority-bytes.md, section 7.3. -/
def maskNo (live : Nat → Nat) (n j : Nat) : Nat :=
  if n = 5 ∧ j < T.b then T.mx j
  else if n = 6 ∧ j < T.b then T.wd * T.nmx + T.n6 live j
  else if n = 11 ∧ 2 * T.G ≤ j then T.wd * T.nmx + T.n11 j
  else T.wd * (T.nmx + T.nun) + T.st n + T.zj n j

def IsZero (n j : Nat) : Prop := ¬ (n = 5 ∧ j < T.b) ∧ ¬ (n = 6 ∧ j < T.b) ∧ ¬ (n = 11 ∧ 2 * T.G ≤ j)

theorem cnt_cases {n j : Nat} (h : j < T.cnt n) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
  unfold cnt at h; split at h <;> omega

theorem zj_lt {n j : Nat} (h : j < T.cnt n) (hz : T.IsZero n j) : T.zj n j < T.zr n := by
  obtain ⟨h5, h6, h11⟩ := hz
  rcases T.cnt_cases h with e | e | e | e | e | e | e | e | e <;> subst e <;>
    simp only [cnt, zr, zj] at * <;> simp at * <;> omega

theorem st_mono {n n' : Nat} (h : n < n') : T.st n + T.zr n ≤ T.st n' := by
  induction n' with
  | zero => omega
  | succ x ih =>
    by_cases e : n = x
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [st]; omega

theorem att_lt {j : Nat} (hj : j < T.b) : j / (15 * T.c) < T.K := div_lt_of_lt_mul' hj

theorem n6_lt {live : Nat → Nat} (hl : T.Live live) {j : Nat} (hj : j < T.b) : T.n6 live j < 15 * T.c * T.Kc :=
  divmod_lt (Nat.mod_lt _ T.c11_pos) (hl.lt _ (T.att_lt hj))

theorem n6_inj {live : Nat → Nat} (hl : T.Live live) {j j' : Nat} (hj : j < T.b) (hj' : j' < T.b)
    (h : T.n6 live j = T.n6 live j') : j = j' := by
  have h1 := divmod_inj (Nat.mod_lt j T.c11_pos) (Nat.mod_lt j' T.c11_pos) h
  have h2 := hl.inj _ _ (T.att_lt hj) (T.att_lt hj') h1.1
  have h3 := Nat.div_add_mod j (15 * T.c); have h4 := Nat.div_add_mod j' (15 * T.c)
  rw [h2, h1.2] at h3; omega

theorem nun_cover : 15 * T.c * T.Kc + 246 * T.G ≤ T.wd * T.nun := le_mul_cdiv _ T.wd_pos
theorem nzr_cover : T.st 12 ≤ T.wd * T.nzr := le_mul_cdiv _ T.wd_pos

theorem maskNo_kind {live : Nat → Nat} (hl : T.Live live) {n j : Nat} (h : j < T.cnt n) :
    (n = 5 ∧ j < T.b → T.maskNo live n j < T.wd * T.nmx) ∧
    ((n = 6 ∧ j < T.b) ∨ (n = 11 ∧ 2 * T.G ≤ j) →
      T.wd * T.nmx ≤ T.maskNo live n j ∧ T.maskNo live n j < T.wd * (T.nmx + T.nun)) ∧
    (T.IsZero n j → T.wd * (T.nmx + T.nun) ≤ T.maskNo live n j ∧
      T.maskNo live n j < T.wd * (T.nmx + T.nun + T.nzr)) := by
  have c1 := T.nun_cover
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · simp only [maskNo, a, and_self, if_true]; exact T.mx_lt a.2
  · rcases a with a | a
    · have := T.n6_lt hl a.2
      have e : T.maskNo live n j = T.wd * T.nmx + T.n6 live j := by simp [maskNo, a.1, a.2]
      rw [e, Nat.mul_add]; omega
    · have e : T.maskNo live n j = T.wd * T.nmx + T.n11 j := by simp [maskNo, a.1, a.2]
      obtain ⟨a1, a2⟩ := a; subst a1
      simp only [cnt] at h
      rw [e, Nat.mul_add]; unfold n11; omega
  · have e : T.maskNo live n j = T.wd * (T.nmx + T.nun) + T.st n + T.zj n j := by
      simp only [maskNo, a.1, a.2.1, a.2.2, if_false]
    have h1 := T.zj_lt h a
    have h2 : T.st n + T.zr n ≤ T.st 12 := T.st_mono (by have := T.cnt_cases h; omega)
    have h3 := T.nzr_cover
    rw [e, Nat.mul_add T.wd (T.nmx + T.nun)]; omega

theorem maskNo_inj {live : Nat → Nat} (hl : T.Live live) {n j n' j' : Nat} (h : j < T.cnt n) (h' : j' < T.cnt n')
    (e : T.maskNo live n j = T.maskNo live n' j') : n = n' ∧ j = j' := by
  obtain ⟨k1, k2, k3⟩ := T.maskNo_kind hl h
  obtain ⟨k1', k2', k3'⟩ := T.maskNo_kind hl h'
  have hm : T.wd * T.nmx ≤ T.wd * (T.nmx + T.nun) := Nat.mul_le_mul_left _ (by omega)
  by_cases a : n = 5 ∧ j < T.b
  · by_cases a' : n' = 5 ∧ j' < T.b
    · simp only [maskNo, a, a', and_self, if_true] at e
      exact ⟨by omega, T.mx_inj e⟩
    · have := k1 a
      by_cases u' : (n' = 6 ∧ j' < T.b) ∨ (n' = 11 ∧ 2 * T.G ≤ j')
      · have := k2' u'; omega
      · have := k3' ⟨a', fun x => u' (Or.inl x), fun x => u' (Or.inr x)⟩; omega
  · by_cases u : (n = 6 ∧ j < T.b) ∨ (n = 11 ∧ 2 * T.G ≤ j)
    · have hu := k2 u
      by_cases a' : n' = 5 ∧ j' < T.b
      · have := k1' a'; omega
      · by_cases u' : (n' = 6 ∧ j' < T.b) ∨ (n' = 11 ∧ 2 * T.G ≤ j')
        · rcases u with u | u <;> rcases u' with u' | u'
          · have e1 : T.maskNo live n j = T.wd * T.nmx + T.n6 live j := by simp [maskNo, u.1, u.2]
            have e2 : T.maskNo live n' j' = T.wd * T.nmx + T.n6 live j' := by simp [maskNo, u'.1, u'.2]
            exact ⟨by omega, T.n6_inj hl u.2 u'.2 (by omega)⟩
          · have e1 : T.maskNo live n j = T.wd * T.nmx + T.n6 live j := by simp [maskNo, u.1, u.2]
            have e2 : T.maskNo live n' j' = T.wd * T.nmx + T.n11 j' := by simp [maskNo, u'.1, u'.2]
            have := T.n6_lt hl u.2; unfold n11 at e2; omega
          · have e1 : T.maskNo live n j = T.wd * T.nmx + T.n11 j := by simp [maskNo, u.1, u.2]
            have e2 : T.maskNo live n' j' = T.wd * T.nmx + T.n6 live j' := by simp [maskNo, u'.1, u'.2]
            have := T.n6_lt hl u'.2; unfold n11 at e1; omega
          · have e1 : T.maskNo live n j = T.wd * T.nmx + T.n11 j := by simp [maskNo, u.1, u.2]
            have e2 : T.maskNo live n' j' = T.wd * T.nmx + T.n11 j' := by simp [maskNo, u'.1, u'.2]
            unfold n11 at e1 e2; omega
        · have := k3' ⟨a', fun x => u' (Or.inl x), fun x => u' (Or.inr x)⟩; omega
    · have z : T.IsZero n j := ⟨a, fun x => u (Or.inl x), fun x => u (Or.inr x)⟩
      have hz := k3 z
      by_cases a' : n' = 5 ∧ j' < T.b
      · have := k1' a'; omega
      · by_cases u' : (n' = 6 ∧ j' < T.b) ∨ (n' = 11 ∧ 2 * T.G ≤ j')
        · have := k2' u'; omega
        · have z' : T.IsZero n' j' := ⟨a', fun x => u' (Or.inl x), fun x => u' (Or.inr x)⟩
          have e1 : T.maskNo live n j = T.wd * (T.nmx + T.nun) + T.st n + T.zj n j := by
            simp only [maskNo, z.1, z.2.1, z.2.2, if_false]
          have e2 : T.maskNo live n' j' = T.wd * (T.nmx + T.nun) + T.st n' + T.zj n' j' := by
            simp only [maskNo, z'.1, z'.2.1, z'.2.2, if_false]
          have l1 := T.zj_lt h z; have l2 := T.zj_lt h' z'
          have hn : n = n' := by
            rcases Nat.lt_trichotomy n n' with x | x | x
            · have := T.st_mono x; omega
            · exact x
            · have := T.st_mono x; omega
          subst hn
          refine ⟨rfl, ?_⟩
          have e3 : T.zj n j = T.zj n j' := by omega
          unfold zj at e3; obtain ⟨z1, z2, _⟩ := z; obtain ⟨z1', z2', _⟩ := z'
          split at e3 <;> omega

theorem maskNo_lt {live : Nat → Nat} (hl : T.Live live) {n j : Nat} (h : j < T.cnt n) :
    T.maskNo live n j < T.wd * (T.nmx + T.nun + T.nzr) := by
  obtain ⟨k1, k2, k3⟩ := T.maskNo_kind hl h
  have m1 : T.wd * T.nmx ≤ T.wd * (T.nmx + T.nun + T.nzr) := Nat.mul_le_mul_left _ (by omega)
  have m2 : T.wd * (T.nmx + T.nun) ≤ T.wd * (T.nmx + T.nun + T.nzr) := Nat.mul_le_mul_left _ (by omega)
  by_cases a : n = 5 ∧ j < T.b
  · have := k1 a; omega
  · by_cases u : (n = 6 ∧ j < T.b) ∨ (n = 11 ∧ 2 * T.G ≤ j)
    · have := k2 u; omega
    · exact (k3 ⟨a, fun x => u (Or.inl x), fun x => u (Or.inr x)⟩).2

theorem xhat_match (live : Nat → Nat) (i : Nat) {g : Nat} (hg : g < 3840) :
    T.un (T.n6 live (T.crd i g).1) (T.crd i g).2 = T.un (T.crd (live i) g).1 (T.crd (live i) g).2 := by
  obtain ⟨d1, d2⟩ := T.crd_div i hg
  obtain ⟨b1, _, b3⟩ := T.crd_block (live i) hg
  unfold n6; rw [d1, d2, b1, b3]; rfl

theorem xhat_inj {v v' g g' : Nat} (hg : g < 3840) (hg' : g' < 3840)
    (e : T.un (T.crd v g).1 (T.crd v g).2 = T.un (T.crd v' g').1 (T.crd v' g').2) : v = v' ∧ g = g' := by
  have := T.un_inj (T.crd_slot_lt v g) (T.crd_slot_lt v' g') e
  exact T.crd_inj hg hg' (Prod.ext this.2 this.1)

theorem xhat_lt {v g : Nat} (hv : v < T.Kc) (hg : g < 3840) :
    T.un (T.crd v g).1 (T.crd v g).2 < T.wd * T.κ * T.nun := by
  have := T.crd_lt hv hg; have := T.nun_cover
  exact T.un_lt (by omega) (T.crd_slot_lt v g)

def unp (live : Nat → Nat) (n j : Nat) : Nat := if n = 6 then T.n6 live j else T.n11 j
def IsUnp (n j : Nat) : Prop := (n = 6 ∧ j < T.b) ∨ (n = 11 ∧ 2 * T.G ≤ j ∧ j < 248 * T.G)

theorem audited_apart {live : Nat → Nat} {v g n j h : Nat} (hv : v < T.Kc) (hg : g < 3840)
    (haud : ∀ i, i < T.K → live i ≠ v) (u : T.IsUnp n j) (hh : h < T.κ) :
    T.un (T.crd v g).1 (T.crd v g).2 ≠ T.un (T.unp live n j) h := by
  intro e
  obtain ⟨_, e2⟩ := T.un_inj (T.crd_slot_lt v g) hh e
  unfold unp at e2
  rcases u with ⟨a, b⟩ | ⟨a, b, c⟩ <;> subst a <;> simp at e2
  · have d := (T.crd_div v hg).1
    rw [e2] at d; unfold n6 at d
    rw [divmod_div _ (Nat.mod_lt j T.c11_pos)] at d
    exact haud _ (T.att_lt b) d
  · have := T.crd_lt hv hg; unfold n11 at e2; omega

def IsMasked (n j : Nat) : Prop := 4 ≤ n ∧ n ≤ 10 ∧ j < T.cnt n ∧ T.IsZero n j
/-- Its number among the masks of products. -/
def pmNo (n j : Nat) : Nat := T.st n - T.R + T.zj n j

theorem st_vals : T.st 4 = T.R ∧ T.st 5 = T.R + (3 * T.b + 356 * T.G) ∧ T.st 6 = T.st 5 + 159 * T.G ∧
    T.st 7 = T.st 6 + 187 * T.G ∧ T.st 8 = T.st 7 + 830 * T.G ∧ T.st 9 = T.st 8 + 66 * T.G ∧
    T.st 10 = T.st 9 + 30 * T.G ∧ T.st 11 = T.st 10 + 14 * T.G ∧ T.st 12 = T.st 11 + 2 * T.G := by
  simp [st, zr]

theorem pm_count : T.st 11 - T.R = 3 * T.b + 1642 * T.G := by have := T.st_vals; omega

theorem pm_consecutive {n : Nat} (h4 : 4 ≤ n) : T.st (n + 1) - T.R = T.st n - T.R + T.zr n := by
  have : T.st 3 + T.zr 3 ≤ T.st n := T.st_mono (by omega)
  simp only [st, zr] at *; omega

theorem pmNo_lt {n j : Nat} (h : T.IsMasked n j) :
    T.st n - T.R ≤ T.pmNo n j ∧ T.pmNo n j < T.st (n + 1) - T.R ∧ T.pmNo n j < 3 * T.b + 1642 * T.G := by
  obtain ⟨h4, h10, hj, hz⟩ := h
  have l := T.zj_lt hj hz
  have c := T.pm_consecutive h4
  have m : T.st n + T.zr n ≤ T.st 11 := T.st_mono (by omega)
  have p := T.pm_count
  have : T.st 3 + T.zr 3 ≤ T.st n := T.st_mono (by omega)
  have r : T.st 3 + T.zr 3 = T.R := by simp [st, zr]
  unfold pmNo; omega

theorem pmNo_inj {n j n' j' : Nat} (h : T.IsMasked n j) (h' : T.IsMasked n' j') (e : T.pmNo n j = T.pmNo n' j') :
    n = n' ∧ j = j' := by
  obtain ⟨a1, a2, _⟩ := T.pmNo_lt h; obtain ⟨b1, b2, _⟩ := T.pmNo_lt h'
  have hn : n = n' := by
    rcases Nat.lt_trichotomy n n' with x | x | x
    · have := T.st_mono x; simp only [st] at a2; omega
    · exact x
    · have := T.st_mono x; simp only [st] at b2; omega
  subst hn
  refine ⟨rfl, ?_⟩
  obtain ⟨_, _, _, z1, z2, _⟩ := h; obtain ⟨_, _, _, z1', z2', _⟩ := h'
  unfold pmNo zj at e; split at e <;> omega

inductive Use0 | mix (p : Nat) | src (n : Nat) | pm (t : Nat) | ext (e : Nat)
def Use0.ok (T : Task) : Use0 → Prop
  | .mix p => p < T.b | .src n => n < T.R | .pm t => t < 3 * T.b + 1642 * T.G | .ext e => e < 36
def place0 : Use0 → Nat
  | .mix p => T.mx p
  | .src n => T.wd * T.nmx + n
  | .pm t => T.wd * T.nmx + T.R + t
  | .ext e => T.wd * T.nmx + T.R + (3 * T.b + 1642 * T.G) + e

/-- Relations of items 0 to 6 of specs/moulin-majority-bytes.md, section 7.4, group by group. -/
def items : List Nat := [2 * T.R, 3 * T.b, 356 * T.G, T.b, 159 * T.G, T.b, 187 * T.G, 830 * T.G, 66 * T.G, 30 * T.G,
  14 * T.G, 248 * T.G]
/-- n₁ of specs/moulin-majority-bytes.md, section 7.5, the count of relations in the list of section 7.4. -/
def nrel : Nat := T.items.sum
def n4 : Nat := 2 * T.R + T.zr 4
def retS : Nat := 2 * T.R + T.cnt 4 + T.cnt 5 + (T.cnt 6 - T.b) + T.cnt 7 + T.cnt 8 + T.cnt 9 + T.cnt 10
def combS : Nat := T.n0 - 12 + T.retS
def combW : Nat := T.n1 - 12 + T.κ * T.b
def combq : Nat := T.n2 - 64
def relPath : Nat := T.nrel + 648 * T.K + T.κ + (2 * T.M1 - 2) + 2 * T.M2

end Task

def ex : Task := ⟨5, 1, 2, 8, 3, by decide, by decide, by decide, by decide, by decide, rfl⟩

def P : Nat := 16291530649
namespace Task
variable (T : Task)

theorem sizes (hm : T.m ≤ 128) :
    T.κ ≤ 63 ∧ T.wd ≤ 127 ∧ 5 ≤ T.c ∧ T.c ≤ 256 ∧ T.G ≤ 80 ∧ T.K = 32 ∧ T.Kc = 40 ∧ T.b ≤ 122880 ∧
    T.κ * T.c ≤ 318 ∧ T.κ * T.G ≤ 142 := by
  have := T.hm; have := T.hf; have := T.hκ
  have hK := T.K_eq
  have hc : T.c ≤ 256 := cdiv_le_of_le_mul T.κ_pos (by omega)
  have hT : nKit T.K = 80 := by rw [hK]; rfl
  have hG : T.G ≤ 80 := cdiv_le_of_le_mul T.κ_pos (by omega)
  have h1 : T.κ * T.c ≤ 256 + T.κ - 1 := mul_cdiv_le _ _
  have h2 : T.κ * T.G ≤ nKit T.K + T.κ - 1 := mul_cdiv_le _ _
  have h5 : 5 ≤ T.c := by
    have := T.cover
    apply Nat.le_of_not_lt; intro h
    have : T.κ * T.c ≤ 63 * 4 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hb := T.b_eq
  refine ⟨by omega, by unfold wd; omega, h5, hc, hG, hK, by unfold Kc Ka; omega, by omega, by omega, by omega⟩

theorem M_le (hm : T.m ≤ 128) : 320760 ≤ T.M ∧ T.M ≤ 6442883 := by
  obtain ⟨_, _, h5, hc, hG, _⟩ := T.sizes hm
  exact ⟨Nat.le_max_right _ _, Nat.max_le.2 ⟨by omega, by omega⟩⟩

theorem M2_le (hm : T.m ≤ 128) : 330 ≤ T.M2 ∧ T.M2 ≤ 6629 := by
  have h := T.M_le hm
  have a := cdiv_mono 972 h.1
  have b := cdiv_mono 972 h.2
  have e : cdiv 320760 972 = 330 ∧ cdiv 6442883 972 = 6629 := by decide
  unfold M2 m2 m1; omega

theorem pad_le : ∀ d, d ≤ 127 → d * cdiv (15 * 32) d ≤ 595 := by decide +kernel

theorem n0_le (hm : T.m ≤ 128) : T.n0 ≤ 2114436 := by
  obtain ⟨_, hwd, _, hc, hG, hK, _, hb, _⟩ := T.sizes hm
  have h1 : T.wd * cdiv (15 * T.K) T.wd ≤ 595 := by rw [hK]; exact pad_le T.wd hwd
  have h2 : T.wd * T.nmx ≤ 256 * 595 := by
    have : T.wd * T.nmx = T.c * (T.wd * cdiv (15 * T.K) T.wd) := by unfold nmx; grind
    rw [this]; exact Nat.mul_le_mul hc h1
  simp only [n0, R]; omega

theorem largest_counts (hm : T.m ≤ 128) :
    T.combS ≤ 5700000 ∧ T.combW ≤ 800000 ∧ T.combq ≤ 153600 ∧ T.relPath ≤ 3800000 := by
  obtain ⟨hκ, hwd, h5, hc, hG, hK, hKc, hb, hκc, hκG⟩ := T.sizes hm
  have hM := T.M2_le hm
  have p1 := T.M1_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := T.n0_le hm
    simp only [combS, retS, cnt, zr, R]; omega
  · have h1 : T.wd * T.nun ≤ 15 * T.c * T.Kc + 246 * T.G + T.wd - 1 := mul_cdiv_le _ _
    have h2 : T.wd * T.κ * T.nun ≤ T.κ * (15 * T.c * T.Kc + 246 * T.G + 126) := by
      have : T.wd * T.κ * T.nun = T.κ * (T.wd * T.nun) := by grind
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : T.κ * (15 * T.c * T.Kc + 246 * T.G + 126) = 15 * (T.κ * T.c * T.Kc) + 246 * (T.κ * T.G) + 126 * T.κ := by grind
    have h4 : T.κ * T.c * T.Kc ≤ 318 * 40 := Nat.mul_le_mul hκc (by omega)
    have h6 : T.κ * T.b = 15 * (T.κ * T.c * T.K) := by unfold b; grind
    have h7 : T.κ * T.c * T.K ≤ 318 * 32 := Nat.mul_le_mul hκc (by omega)
    have h8 : nExt T.K T.w ≤ 192850 := nExt_le (Nat.le_trans T.hwm hm)
    simp only [combW, n1]; omega
  · simp only [combq, n2]; omega
  · simp only [relPath, nrel, items, R, List.sum_cons, List.sum_nil]; omega
end Task

/-- The slots are the points sl₀ = 0 and sl_h = 128 + h for 1 ≤ h < κ. -/
def sl (h : Nat) : Nat := if h = 0 then 0 else 128 + h

/-- rank(j, ι) = (j − ι) mod m'. -/
def rank (m' j ι : Nat) : Nat := (j + (m' - ι % m')) % m'
/-- The n positions from position ι on, cyclically, on a side of m' places. -/
def run (m' ι n : Nat) : List Nat := (List.range n).map fun t => (ι + t) % m'

theorem mod_cases {m' a : Nat} (h : a < 2 * m') : (a < m' ∧ a % m' = a) ∨ (m' ≤ a ∧ a % m' = a - m') := by
  by_cases c : a < m'
  · exact Or.inl ⟨c, Nat.mod_eq_of_lt c⟩
  · right; refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem rank_pos {m' t : Nat} (ι : Nat) (ht : t < m') : rank m' ((ι + t) % m') ι = t := by
  have h0 : 0 < m' := by omega
  have hι := Nat.mod_lt ι h0
  have e : (ι + t) % m' = (ι % m' + t) % m' := by simp
  unfold rank; rw [e]
  generalize ι % m' = a at *
  rcases mod_cases (m' := m') (a := a + t) (by omega) with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [y]
  · rcases mod_cases (m' := m') (a := a + t + (m' - a)) (by omega) with ⟨u, v⟩ | ⟨u, v⟩ <;> omega
  · rcases mod_cases (m' := m') (a := a + t - m' + (m' - a)) (by omega) with ⟨u, v⟩ | ⟨u, v⟩ <;> omega

theorem pos_rank {m' j : Nat} (ι : Nat) (hj : j < m') : (ι + rank m' j ι) % m' = j := by
  have h0 : 0 < m' := by omega
  have hι := Nat.mod_lt ι h0
  have e : (ι + rank m' j ι) % m' = (ι % m' + rank m' j ι) % m' := by simp
  rw [e]; unfold rank
  generalize ι % m' = a at *
  rcases mod_cases (m' := m') (a := j + (m' - a)) (by omega) with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [y]
  · rcases mod_cases (m' := m') (a := a + (j + (m' - a))) (by omega) with ⟨u, v⟩ | ⟨u, v⟩ <;> omega
  · rcases mod_cases (m' := m') (a := a + (j + (m' - a) - m')) (by omega) with ⟨u, v⟩ | ⟨u, v⟩ <;> omega

theorem mem_run {m' n j : Nat} (ι : Nat) (hn : n ≤ m') : j ∈ run m' ι n ↔ j < m' ∧ rank m' j ι < n := by
  simp only [run, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Nat.mod_lt _ (by omega), by rw [rank_pos ι (by omega)]; exact ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, pos_rank ι h1⟩

theorem run_length (m' ι n : Nat) : (run m' ι n).length = n := by simp [run]

theorem run_nodup {m' n : Nat} (ι : Nat) (hn : n ≤ m') : (run m' ι n).Nodup := by
  apply nodup_map_of_injOn _ List.nodup_range
  intro a ha b hb e
  have h1 := rank_pos (m' := m') ι (t := a) (by have := List.mem_range.mp ha; omega)
  have h2 := rank_pos (m' := m') ι (t := b) (by have := List.mem_range.mp hb; omega)
  rw [e] at h1; omega

theorem mem_run_tail {m' n j : Nat} (ι : Nat) (hn : n ≤ m') :
    j ∈ (run m' ι n).tail ↔ j < m' ∧ rank m' j ι < n ∧ rank m' j ι ≠ 0 := by
  cases n with
  | zero => simp [run]
  | succ n =>
    simp only [run, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map, List.mem_map, List.mem_range,
      Function.comp]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have := rank_pos (m' := m') ι (t := t + 1) (by omega)
      exact ⟨Nat.mod_lt _ (by omega), by simp only [Nat.succ_eq_add_one] at *; omega,
        by simp only [Nat.succ_eq_add_one] at *; omega⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨rank m' j ι - 1, by omega, ?_⟩
      have e : (rank m' j ι - 1).succ = rank m' j ι := by omega
      rw [e]; exact pos_rank ι h1

def corrected (m' op ι i : Nat) : List Nat :=
  if m' ≤ i then run m' ι op else if i ∈ run m' ι op then (run m' ι op).filter (· ≠ i) else (run m' ι op).tail
def fixing (m' op ι i : Nat) : List Nat := (List.range m').filter fun j => j ∉ corrected m' op ι i ∧ j ≠ i

theorem mem_corrected {m' op : Nat} (ι i j : Nat) (hop : op ≤ m') :
    j ∈ corrected m' op ι i ↔
      j < m' ∧ rank m' j ι < op ∧ j ≠ i ∧ ¬ (i < m' ∧ op ≤ rank m' i ι ∧ rank m' j ι = 0) := by
  unfold corrected
  split
  · rw [mem_run ι hop]; omega
  · split
    · next h1 h2 =>
      rw [mem_run ι hop] at h2
      simp only [List.mem_filter, mem_run ι hop, decide_eq_true_eq]; omega
    · next h1 h2 =>
      rw [mem_run ι hop] at h2
      rw [mem_run_tail ι hop]
      constructor
      · rintro ⟨a, b, c⟩; refine ⟨a, b, fun e => ?_, by omega⟩; subst e; omega
      · rintro ⟨a, b, c, d⟩; omega

theorem corrected_nodup {m' op : Nat} (ι i : Nat) (hop : op ≤ m') : (corrected m' op ι i).Nodup := by
  unfold corrected
  split
  · exact run_nodup ι hop
  · split
    · exact (run_nodup ι hop).filter _
    · exact (run_nodup ι hop).sublist (List.tail_sublist _)

theorem corrected_length {m' op : Nat} (ι i : Nat) (hop : op ≤ m') :
    (corrected m' op ι i).length = if m' ≤ i then op else op - 1 := by
  unfold corrected
  split
  · exact run_length _ _ _
  · split
    · next h1 h2 =>
      have := length_filter_ne (run_nodup ι hop) h2
      rw [run_length] at this; omega
    · simp [run_length]

theorem length_filter_compl {n : Nat} {l : List Nat} (hl : l.Nodup) (hs : ∀ j ∈ l, j < n) :
    ((List.range n).filter fun j => j ∉ l).length + l.length = n := by
  have h1 := (List.filter_append_perm (fun j => decide (j ∉ l)) (List.range n)).length_eq
  rw [List.length_append] at h1
  have p : ((List.range n).filter fun j => !decide (j ∉ l)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hl]
    intro a; simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, h⟩; simpa using h
    · intro h; exact ⟨hs a h, by simpa using h⟩
  rw [p.length_eq, List.length_range] at h1; omega

theorem fixing_length {m' dg : Nat} (ι i : Nat) (h : dg + 2 ≤ m') : (fixing m' (m' - dg - 1) ι i).length = dg + 1 := by
  have hop : m' - dg - 1 ≤ m' := by omega
  have hl := corrected_length ι i hop
  have hn := corrected_nodup ι i hop
  have hni : i ∉ corrected m' (m' - dg - 1) ι i := by rw [mem_corrected ι i i hop]; omega
  have hs : ∀ j ∈ corrected m' (m' - dg - 1) ι i, j < m' := fun j hj => ((mem_corrected ι i j hop).1 hj).1
  by_cases c : m' ≤ i
  · have := length_filter_compl hn hs
    have e : fixing m' (m' - dg - 1) ι i = (List.range m').filter fun j => j ∉ corrected m' (m' - dg - 1) ι i := by
      apply List.filter_congr; intro j hj; have := List.mem_range.mp hj
      have : j ≠ i := by omega
      simp [this]
    rw [e]; simp only [c, if_true] at hl; omega
  · have := length_filter_compl (n := m') (l := i :: corrected m' (m' - dg - 1) ι i) (List.nodup_cons.2 ⟨hni, hn⟩)
      (by intro j hj; rcases List.mem_cons.1 hj with e | e; omega; exact hs j e)
    have e : fixing m' (m' - dg - 1) ι i = (List.range m').filter fun j => j ∉ i :: corrected m' (m' - dg - 1) ι i := by
      apply List.filter_congr; intro j _; simp [and_comm]
    rw [e]; simp only [c, if_false, List.length_cons] at *; omega

theorem fixing_nodup (m' op ι i : Nat) : (fixing m' op ι i).Nodup := List.nodup_range.filter _

theorem corrected_in_open {m' op : Nat} {ι i j : Nat} (hop : op ≤ m') (h : j ∈ corrected m' op ι i) : j ∈ run m' ι op := by
  rw [mem_corrected ι i j hop] at h; rw [mem_run ι hop]; omega

theorem Task.open_sets (T : Task) (ι : Nat) :
    T.fb + 2 ≤ T.m ∧ T.f + 2 ≤ T.w ∧ (T.f - 1) + 2 ≤ T.w ∧ 2 * T.fb < T.m ∧
    (run T.m ι T.f).Nodup ∧ T.κ + (run T.m ι T.f).length = T.fb + 1 ∧
    (run T.w ι T.f).Nodup ∧ 1 + (run T.w ι T.f).length = T.f + 1 ∧
    (∀ j, j ∈ run T.m ι T.f ↔ j < T.m ∧ rank T.m j ι < T.f) ∧ (∀ j, j ∈ run T.w ι T.f ↔ j < T.w ∧ rank T.w j ι < T.f) := by
  have := T.hf; have := T.hκ; have := T.hm; have := T.hw
  unfold Task.fb
  refine ⟨by omega, by omega, by omega, by omega, run_nodup ι (by omega), by rw [run_length]; omega,
    run_nodup ι (by omega), by rw [run_length]; omega, fun j => mem_run ι (by omega), fun j => mem_run ι (by omega)⟩

end MM.Index
