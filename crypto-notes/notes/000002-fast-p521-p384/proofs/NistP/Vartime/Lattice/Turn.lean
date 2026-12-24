import NistP.Vartime.Lattice.Pieces
/-! # A round of the lattice reduction, from its words -/
namespace NistP.Vartime.Lattice
open Isa

/-- What a run of steps returns, on words. -/
def StepsRel (x y limit r0 r1 : W) : Prop := ∀ lim, 1 ≤ lim → lim ≤ 31 → limit.toNat = 2 * lim → 2 ^ 63 ≤ max (x.toNat : ℤ) y.toNat →
  ∃ z, Stage x.toNat y.toNat lim z ∧ r0 = pack z.u1 z.u2 ∧ r1 = pack z.w1 z.w2

/-- The windows on the two numbers, and the places above `2 ^ l`. -/
def HeadIs (l : ℕ) (A B : ℤ) (x x1 y y1 down : W) : Prop := 2 ^ l ≤ B →
  ∃ T, Top (max A B) (T - 1) ∧ A / 2 ^ (T - 127) = join x x1 ∧ B / 2 ^ (T - 127) = join y y1 ∧ down.toNat + l = T

def lo128 (r x x1 y y1 : W) : W := wideLo (low32 r * x + high32 r * y) (low32 r) (high32 r) (x1 >>> 1) (y1 >>> 1)
def hi128 (r x x1 y y1 : W) : W := wideHi (low32 r * x + high32 r * y) (low32 r) (high32 r) (x1 >>> 1) (y1 >>> 1)
def sign (r x x1 y y1 : W) : W := (hi128 r x x1 y y1).sshiftRight 63

/-- Between the two runs: the first rows with their signs, the shift and the words for the second run. -/
def MidIs (r0 r1 x x1 y y1 f00 f01 f10 f11 up x2 y2 : W) : Prop :=
  let s0 := sign r0 x x1 y y1
  let s1 := sign r1 x x1 y y1
  f00 = (low32 r0 ^^^ s0) - s0 ∧ f01 = (high32 r0 ^^^ s0) - s0 ∧ f10 = (low32 r1 ^^^ s1) - s1 ∧ f11 = (high32 r1 ^^^ s1) - s1 ∧
  up = lz ((hi128 r0 x x1 y y1 ^^^ s0) ||| (hi128 r1 x x1 y y1 ^^^ s1) ||| 1) ∧
  x2 = win (hi128 r0 x x1 y y1 ^^^ s0) (lo128 r0 x x1 y y1 ^^^ s0) up ∧ y2 = win (hi128 r1 x x1 y y1 ^^^ s1) (lo128 r1 x x1 y y1 ^^^ s1) up

/-- `(x, y) = ±(|p| (a, s) - |q| (b, t))` with `x ≥ 0`, if `x` fits `w` words; `y` modulo `h` words. -/
def RowIs (w h : ℕ) (p q : W) (a b s t x y : ℤ) : Prop := ∀ P Q : ℤ, p = .ofInt 64 P → q = .ofInt 64 Q → |P| < 2 ^ 63 → |Q| < 2 ^ 63 →
  |(|P| * a - |Q| * b)| < 2 ^ (64 * w) → x = |(|P| * a - |Q| * b)| ∧ y ≡ sg (|P| * a - |Q| * b) * (|P| * s - |Q| * t) [ZMOD 2 ^ (64 * h)]

/-- The state after `r` rounds; the cofactors are held modulo `h` words. -/
def Holds (n e : ℤ) (bits l h r : ℕ) (a b s t : ℤ) : Prop := ∃ s' t', Basis n e l a s' b t' ∧ s ≡ s' [ZMOD 2 ^ (64 * h)] ∧
  t ≡ t' [ZMOD 2 ^ (64 * h)] ∧ (Large n e l ∨ Progress bits l r a b) ∧ (r = 0 ∨ b < 2 ^ l ∨ 2 ^ 27 * b ≤ n)

theorem lz_or_one {v : W} (h : v ≠ 0) : lz (v ||| 1) = lz v := by
  obtain ⟨⟨a, b⟩, c⟩ := top_lz h
  have : Top (v ||| 1).toNat (63 - (lz v).toNat) := by
    rw [BitVec.toNat_or]
    generalize 63 - (lz v).toNat = k at *
    rw [← pow_succ'] at b
    refine ⟨a.trans (by exact_mod_cast Nat.left_le_or), ?_⟩
    rw [← pow_succ']
    exact_mod_cast Nat.or_lt_two_pow (x := v.toNat) (y := 1) (by exact_mod_cast b) (Nat.one_lt_two_pow (by omega))
  have := lz_top this
  exact BitVec.eq_of_toNat_eq (by omega)

theorem win_div {hi lo up : W} {τ : ℤ} (e : (lo.toNat : ℤ) + 2 ^ 64 * hi.toNat = τ) (h : up.toNat ≤ 63) (lt : τ < 2 * 2 ^ (127 - up.toNat)) :
    ((win hi lo up).toNat : ℤ) = τ / 2 ^ (64 - up.toNat) := by
  rw [win_nat hi lo h]
  generalize up.toNat = u at *
  have p : (2 : ℤ) ^ 64 = 2 ^ u * 2 ^ (64 - u) := by rw [← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega)
  have q : 2 * (2 : ℤ) ^ (127 - u) = 2 ^ 64 * 2 ^ (64 - u) := by rw [← pow_succ', ← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega)
  have m0 : (0 : ℤ) < 2 ^ (64 - u) := by positivity
  have : (hi.toNat : ℤ) < 2 ^ (64 - u) := by nlinarith [Int.natCast_nonneg lo.toNat]
  rw [Nat.mod_eq_of_lt (by exact_mod_cast this), ← e, p, mul_right_comm, Int.add_mul_ediv_right _ _ m0.ne']
  push_cast; ring

theorem combine {P Q : ℤ} (h : P * Q ≤ 0) (a b s t : ℤ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |(|P| * a - |Q| * b)| = σ * (P * a + Q * b) ∧
    sg (|P| * a - |Q| * b) * (|P| * s - |Q| * t) = σ * (P * s + Q * t) := by
  unfold sg
  rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]
    split <;> rename_i k
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg k]; ring, by ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg (not_lt.1 k)]; ring, by ring⟩
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]
    split <;> rename_i k
    · exact ⟨1, .inl rfl, by rw [abs_of_neg k]; ring, by ring⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonneg (not_lt.1 k)]; ring, by ring⟩

variable {n e A s B t : ℤ} {bits l : ℕ}

/-- The matrix of a round. -/
theorem matrix_words (o : Order n bits l) (b : Basis n e l A s B t) (hB : 2 ^ l ≤ B) {x x1 y y1 down r0 r1 f00 f01 f10 f11 up x2 y2 k0 k1 : W}
    (head : HeadIs l A B x x1 y y1 down) (st : StepsRel x y (limitOf down) r0 r1) (mid : MidIs r0 r1 x x1 y y1 f00 f01 f10 f11 up x2 y2)
    (go : (up - 1).ult down → StepsRel x2 y2 (limitOf (down - up + 1)) k0 k1) (skip : ¬ (up - 1).ult down → k0 = 1 ∧ k1 = 0x100000000) :
    ∃ T P0 Q0 P1 Q1, Top (max A B) (T - 1) ∧ Next n A s B t (2 ^ (T - 127)) (2 ^ l) (T - l) P0 Q0 P1 Q1 ∧
      low32 k0 * f00 + high32 k0 * f10 = .ofInt 64 P0 ∧ low32 k0 * f01 + high32 k0 * f11 = .ofInt 64 Q0 ∧
      low32 k1 * f00 + high32 k1 * f10 = .ofInt 64 P1 ∧ low32 k1 * f01 + high32 k1 * f11 = .ofInt 64 Q1 := by
  obtain ⟨T, top, eX, eY, eT⟩ := head hB
  obtain ⟨⟨t1, t2⟩, h, big⟩ := b.top127 o hB top
  rw [eX, eY] at h big
  rw [join_div, join_div] at big
  rw [show T - l = down.toNat by omega] at h
  obtain ⟨z, hz, rfl, rfl⟩ := st (min down.toNat 31) (by omega) (by omega) (limitOf_nat _) big
  rw [← join_div x x1, ← join_div y y1] at hz
  have out := h.first b.shape hz
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h.tops b.shape hz
  have eL := out.eL
  have eG := out.eG
  have Lm := out.Lm
  have Gy := out.Gy
  rw [join_div, join_div] at eL eG Lm
  rw [join_div] at Gy
  have xl : (x.toNat : ℤ) < 2 ^ 64 := by exact_mod_cast x.isLt
  have yl : (y.toNat : ℤ) < 2 ^ 64 := by exact_mod_cast y.isLt
  obtain ⟨s0, m0⟩ := sign128 (wide_row (x1 := x1) (y1 := y1) out.u1 out.u2 eL out.L0 (Lm.trans_lt (max_lt xl yl))) (abs_lt.2 ⟨by unfold St.tL at a1; linarith, a2⟩)
  obtain ⟨s1, m1⟩ := sign128 (wide_row (x1 := x1) (y1 := y1) out.w1 out.w2 eG out.G0 (Gy.trans_lt yl)) a3
  obtain ⟨u1, u2⟩ := unpack out.u1 out.u2
  obtain ⟨w1, w2⟩ := unpack out.w1 out.w2
  simp only [MidIs, sign, lo128, hi128, u1, u2, w1, w2, s0, s1, turned_ofInt] at mid
  change _ = mag (z.tL _ _) at m0
  change _ = mag (z.tG _ _) at m1
  obtain ⟨rfl, rfl, rfl, rfl, eu, rfl, rfl⟩ := mid
  generalize wideHi _ _ _ _ _ ^^^ _ = h0 at m0 eu go
  generalize wideLo _ _ _ _ _ ^^^ _ = l0 at m0 go
  generalize wideHi _ _ _ _ _ ^^^ _ = h1 at m1 eu go
  generalize wideLo _ _ _ _ _ ^^^ _ = l1 at m1 go
  have nz : h0 ||| h1 ≠ 0 := fun c => by
    obtain rfl : h0 = 0 := (BitVec.or_eq_zero_iff.1 c).1
    have := l0.isLt
    rw [mag, if_neg (by linarith)] at m0
    simp at m0; omega
  rw [lz_or_one nz] at eu
  have u63 := (or_top nz).2
  have tp := three_top (j := 64) (A := mag (z.tL (join x x1) (join y y1))) (B := mag (z.tG (join x x1) (join y y1))) (ra := l0.toNat) (rb := l1.toNat)
    nz (by linarith) (by linarith) (by omega) (by exact_mod_cast l0.isLt) (by omega) (by exact_mod_cast l1.isLt)
  rw [← eu] at tp u63
  rw [show 63 - up.toNat + 64 = 127 - up.toNat by omega] at tp
  obtain ⟨⟨c1, c2⟩, ⟨-, -, -, -, c3⟩, c4, -⟩ := h.second b.shape hz tp (by omega)
  have e0 := win_div m0 u63 ((le_max_left ..).trans_lt tp.2)
  have e1 := win_div m1 u63 ((le_max_right ..).trans_lt tp.2)
  have dl := down.isLt
  have cond : (up - 1).ult down = true ↔ up.toNat ≤ down.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]; simp; omega
  obtain ⟨p0, q0, p1, q1, sec, ⟨b1, b2, b3, b4⟩, rfl, rfl⟩ : ∃ p0 q0 p1 q1, Second (mag (z.tL (join x x1) (join y y1))) (mag (z.tG (join x x1) (join y y1)))
      up.toNat down.toNat p0 q0 p1 q1 ∧ (|p0| < 2 ^ 31 ∧ |q0| < 2 ^ 31 ∧ |p1| < 2 ^ 31 ∧ |q1| < 2 ^ 31) ∧ k0 = pack p0 q0 ∧ k1 = pack p1 q1 := by
    by_cases c : (up - 1).ult down
    · have ud := cond.1 c
      have e : (down - up + 1).toNat = down.toNat + 1 - up.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_sub]; simp; omega
      obtain ⟨z2, s2, rfl, rfl⟩ := go c (min (down.toNat + 1 - up.toNat) 31) (by omega) (by omega) (by rw [limitOf_nat, e]) (by rw [e0, e1]; exact c3)
      rw [e0, e1] at s2
      obtain ⟨-, ⟨x0, x1, y0, y1, -⟩, -, nV, nW⟩ := h.second b.shape hz tp (by omega)
      have o2 := s2.out (by have := h.c0; positivity) (by omega) (by omega) x0 x1 y0 y1 nV nW
        (by simpa using out.shape.signs (.inl rfl) (mag_near (z.tG _ _)).2.2.2.1)
      exact ⟨_, _, _, _, .inr ⟨ud, z2, s2, rfl, rfl, rfl, rfl⟩, ⟨o2.u1, o2.u2, o2.w1, o2.w2⟩, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := skip c
      exact ⟨1, 0, 0, 1, .inl ⟨by have := mt cond.2 c; omega, rfl, rfl, rfl, rfl⟩, by norm_num, pack10, pack01⟩
  refine ⟨T, _, _, _, _, top, by rw [show T - l = down.toNat by omega]; exact h.next b.shape hz tp (by omega) sec, ?_⟩
  change sg (z.u1 * _ + z.u2 * _) = 1 at c4
  simp only [(unpack b1 b2).1, (unpack b1 b2).2, (unpack b3 b4).1, (unpack b3 b4).2, c4, one_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, St.tG,
    and_self]

theorem Holds.start (o : Order n bits l) (h0 : 0 ≤ e) (h1 : e < n) (h : ℕ) : Holds n e bits l h 0 n e 0 1 :=
  ⟨0, 1, (Basis.start o h0 h1).1, .refl _, .refl _, .inr (Basis.start o h0 h1).2, .inl rfl⟩

theorem Holds.stay {h r : ℕ} (k : Holds n e bits l h r A B s t) (hB : B < 2 ^ l) : Holds n e bits l h (r + 1) A B s t :=
  let ⟨s', t', a, b, c, _⟩ := k; ⟨s', t', a, b, c, .inr (.inl hB), .inr (.inl hB)⟩

/-- One round. -/
theorem Holds.turn (o : Order n bits l) {w h r : ℕ} (hw : bits ≤ 64 * w) (k : Holds n e bits l h r A B s t) (hB : 2 ^ l ≤ B)
    {x x1 y y1 down r0 r1 f00 f01 f10 f11 up x2 y2 k0 k1 : W} {A' s' B' t' : ℤ}
    (head : HeadIs l A B x x1 y y1 down) (st : StepsRel x y (limitOf down) r0 r1) (mid : MidIs r0 r1 x x1 y y1 f00 f01 f10 f11 up x2 y2)
    (go : (up - 1).ult down → StepsRel x2 y2 (limitOf (down - up + 1)) k0 k1) (skip : ¬ (up - 1).ult down → k0 = 1 ∧ k1 = 0x100000000)
    (row0 : RowIs w h (low32 k0 * f00 + high32 k0 * f10) (low32 k0 * f01 + high32 k0 * f11) A B s t A' s')
    (row1 : RowIs w h (low32 k1 * f00 + high32 k1 * f10) (low32 k1 * f01 + high32 k1 * f11) A B s t B' t') :
    Holds n e bits l h (r + 1) A' B' s' t' := by
  obtain ⟨u, v, b, hs, ht, p, -⟩ := k
  obtain ⟨T, P0, Q0, P1, Q1, top, nx, e1, e2, e3, e4⟩ := matrix_words o b hB head st mid go skip
  obtain ⟨σ, hσ, a1, a2⟩ := combine nx.o0 A B u v
  obtain ⟨ρ, hρ, b1, b2⟩ := combine nx.o1 A B u v
  obtain ⟨b', p'⟩ := b.next o hB top nx hσ hρ (a1 ▸ abs_nonneg _) (b1 ▸ abs_nonneg _)
  have big : n < 2 ^ (64 * w) := o.lt.trans_le (pow_le_pow_right₀ (by norm_num) hw)
  obtain ⟨rfl, c1⟩ := row0 _ _ e1 e2 nx.b.1 nx.b.2.1 (by rw [a1]; exact b'.An.trans_lt big)
  obtain ⟨rfl, c2⟩ := row1 _ _ e3 e4 nx.b.2.2.1 nx.b.2.2.2 (by rw [b1]; exact b'.Bn.trans big)
  rw [a1, b1]
  exact ⟨_, _, b', a2 ▸ c1.trans (((hs.mul_left _).sub (ht.mul_left _)).mul_left _), b2 ▸ c2.trans (((hs.mul_left _).sub (ht.mul_left _)).mul_left _),
    p.elim .inl (p' r), .inr (.inr (b.cut o hB top nx hρ b'))⟩

end NistP.Vartime.Lattice
