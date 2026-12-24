import NistP.Small.Aeneas.Extra.Numbers
/-! # shorten ends without a panic: its first numbers do not grow -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp
set_option exponentiation.threshold 700

abbrev Two (T : Type) := Std.Array T 2#usize
/-- The first number of a pair -/
def front (x : Two Nine) : ℕ := num (x.val[0]'(by simp)).val

theorem carried_on (a : U64) (x p : Nine) (up : U128) {i : Usize} (hi : i.val < 9) (inv : num (p.val.take i.val) + 2 ^ (64 * i.val) * (up.val / 2 ^ 64) = a.val * num (x.val.take i.val))
    {v : U128} (hv : v.val = up.val / 2 ^ 64 + a.val * (x.val[i.val]'(by simpa)).val) :
    num ((p.val.set i.val (UScalar.cast .U64 v)).take (i.val + 1)) + 2 ^ (64 * (i.val + 1)) * (v.val / 2 ^ 64) = a.val * num (x.val.take (i.val + 1)) := by
  rw [num_set_take _ (by simpa), num_take_succ _ (by simpa), UScalar.cast_val_eq, Nat.mul_add a.val, ← inv, Nat.mul_succ, pow_add, show 2 ^ UScalarTy.U64.numBits = 2 ^ 64 from rfl]
  have := Nat.div_add_mod v.val (2 ^ 64)
  generalize 2 ^ (64 * i.val) = t at *
  calc _ = num (p.val.take i.val) + t * (2 ^ 64 * (v.val / 2 ^ 64) + v.val % 2 ^ 64) := by ring
    _ = _ := by rw [this, hv]; ring

@[step] theorem combine_spec (a : U64) (x : Nine) (b : U64) (y : Nine) :
    curve.public.combine a x b y ⦃ r => (num r.val : ℤ) = (a.val * num x.val - b.val * num y.val : ℤ) % 2 ^ 576 ⦄ := by
  unfold curve.public.combine curve.public.combine_loop
  have bound (u : U128) (a w : U64) : u.val / 2 ^ 64 + a.val * w.val < 2 ^ 128 := by
    have h1 : u.val < 2 ^ 128 := u.hBounds
    have h2 : a.val < 2 ^ 64 := a.hBounds
    have h3 : w.val < 2 ^ 64 := w.hBounds
    have : a.val * w.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine spec_bind (Pₘ := fun r => num r.1.val = a.val * num x.val % 2 ^ 576 ∧ num r.2.val = b.val * num y.val % 2 ^ 576) ?_ fun ⟨p, m⟩ ⟨hp, hm⟩ => ?_
  · apply range_loop (fun i (s : Nine × Nine × U128 × U128) => num (s.1.val.take i) + 2 ^ (64 * i) * (s.2.2.1.val / 2 ^ 64) = a.val * num (x.val.take i) ∧
      num (s.2.1.val.take i) + 2 ^ (64 * i) * (s.2.2.2.val / 2 ^ 64) = b.val * num (y.val.take i)) (by simp) (by simp [num_nil])
    · rintro i r ⟨p, m, up, down⟩ _ hi e ⟨i1, i2⟩
      have hi : i.val < 9 := hi
      simp only [curve.public.combine_loop.body, e, bind_tc_ok, lift]
      have b1 := bound up a (x.val[i.val]'(by simpa))
      have b2 := bound down b (y.val[i.val]'(by simpa))
      have c (w : U64) : (UScalar.cast .U128 w).val = w.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (w.hBounds.trans (by decide))
      step as ⟨u1, h1⟩; step as ⟨w1, e1⟩
      step as ⟨q1, g1⟩
      rw [c, c, e1] at g1; rw [Nat.shiftRight_eq_div_pow] at h1
      step as ⟨v1, k1⟩
      step as ⟨u2, h2⟩; step as ⟨w2, e2⟩
      step as ⟨q2, g2⟩
      rw [c, c, e2] at g2; rw [Nat.shiftRight_eq_div_pow] at h2
      step as ⟨v2, k2⟩
      step as ⟨p', hp⟩; step as ⟨m', hm⟩
      exact ⟨_, rfl, by simpa only [hp, Array.set_val_eq] using carried_on a x p up hi i1 (v := v1) (by rw [k1, h1, g1]; try rfl),
        by simpa only [hm, Array.set_val_eq] using carried_on b y m down hi i2 (v := v2) (by rw [k2, h2, g2]; try rfl)⟩
    · rintro r ⟨p, m, up, down⟩ e ⟨i1, i2⟩
      simp only [curve.public.combine_loop.body, e, bind_tc_ok, spec_ok]
      have l (z : Nine) : z.val.take (9#usize).val = z.val := List.take_of_length_le (by simp)
      simp only [l] at i1 i2
      have := num_nine p; have := num_nine m
      exact ⟨_, rfl, by rw [← i1]; simp at *; omega, by rw [← i2]; simp at *; omega⟩
  refine spec_bind (sub_spec p m) fun ⟨z, c⟩ ⟨_, e⟩ => (spec_ok _).2 ?_
  have := num_nine z
  simp only [hp, hm] at e
  show (num z.val : ℤ) = _
  generalize hA : a.val * num x.val = A at *
  generalize hB : b.val * num y.val = B at *
  rw [show (a.val * num x.val : ℤ) = A by exact_mod_cast hA, show (b.val * num y.val : ℤ) = B by exact_mod_cast hB]
  omega

@[step] theorem shift_left_spec (x : Nine) (k : Usize) : curve.public.shift_left x k ⦃ r => num r.val = num x.val * 2 ^ k.val % 2 ^ 576 ⦄ := by
  unfold curve.public.shift_left curve.public.shift_left_loop
  apply loop.spec_decr_nat (fun s => s.2.val) (fun s => num s.1.val * 2 ^ s.2.val % 2 ^ 576 = num x.val * 2 ^ k.val % 2 ^ 576)
  · rintro ⟨z, j⟩ inv
    simp only [curve.public.shift_left_loop.body]
    split <;> rename_i c
    · have c : 0 < j.val := by scalar_tac
      step as ⟨s, hs⟩
      have hs : s.val = min j.val 63 := by scalar_tac
      step as ⟨p, hp⟩; step as ⟨u, hu⟩; step as ⟨i, hi⟩
      refine ⟨?_, by show i.val < j.val; omega⟩
      have lt : 2 ^ s.val < 2 ^ 64 := Nat.pow_lt_pow_right one_lt_two (by omega)
      have hp : p.val = 2 ^ s.val := by rw [hp, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; simpa using lt
      have hu : num u.val = 2 ^ s.val * num z.val % 2 ^ 576 := by zify; rw [hu, hp]; simp
      show num u.val * 2 ^ i.val % _ = _
      rw [← inv, hu, Nat.mod_mul_mod, show j.val = s.val + i.val by omega, pow_add]; congr 1; ring
    · have c : j.val = 0 := by scalar_tac
      simp only [c, pow_zero, mul_one, Nat.mod_eq_of_lt (num_nine z)] at inv
      exact (spec_ok _).2 inv
  · rfl

/-- s a₀ − t b₀ is a₀, −b₀, or small with small factors. -/
def Near (a₀ b₀ s t : ℕ) : Prop := s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s ≤ 2 ^ 31 ∧ t ≤ 2 ^ 31 ∧ |(s * a₀ - t * b₀ : ℤ)| ≤ 2 ^ 62

theorem quotients_spec (a₀ b₀ least : U64) (le : b₀.val ≤ a₀.val) (lt : a₀.val < 2 ^ 63) (hl : 2 ^ 32 ≤ least.val) : curve.public.quotients a₀ b₀ least ⦃ r =>
    ∃ s₀ s₁ t₀ t₁ : U64, r.val.map (·.val) = [[s₀, s₁], [t₀, t₁]] ∧ Near a₀.val b₀.val s₀.val t₀.val ∧ Near a₀.val b₀.val s₁.val t₁.val ∧
      (b₀.val < least.val → s₀.val = 1 ∧ t₀.val = 0 ∧ s₁.val = 0 ∧ t₁.val = 1) ⦄ := by
  unfold curve.public.quotients curve.public.quotients_loop
  refine spec_bind (Pₘ := fun r => ∃ s₀ s₁ t₀ t₁ : U64, r.1.val = [s₀, s₁] ∧ r.2.val = [t₀, t₁] ∧ Near a₀.val b₀.val s₀.val t₀.val ∧ Near a₀.val b₀.val s₁.val t₁.val ∧
      (b₀.val < least.val → s₀.val = 1 ∧ t₀.val = 0 ∧ s₁.val = 0 ∧ t₁.val = 1)) ?_ fun ⟨s, t⟩ ⟨s₀, s₁, t₀, t₁, e1, e2, h⟩ => (spec_ok _).2 ⟨s₀, s₁, t₀, t₁, by simp [Array.make, ← e1, ← e2], h⟩
  apply loop.spec_decr_nat (fun x => x.2.1.val) (fun x => ∃ (s₀ s₁ t₀ t₁ : U64) (ε : ℤ), x.2.2.1.val = [s₀, s₁] ∧ x.2.2.2.val = [t₀, t₁] ∧ Near a₀.val b₀.val s₀.val t₀.val ∧ Near a₀.val b₀.val s₁.val t₁.val ∧
      (b₀.val < least.val → x.2.1 = b₀ ∧ s₀.val = 1 ∧ t₀.val = 0 ∧ s₁.val = 0 ∧ t₁.val = 1) ∧ x.2.1.val ≤ x.1.val ∧ x.1.val < 2 ^ 63 ∧ (ε = 1 ∨ ε = -1) ∧
      s₁.val * x.1.val + s₀.val * x.2.1.val = b₀.val ∧ t₁.val * x.1.val + t₀.val * x.2.1.val = a₀.val ∧
      (x.1.val : ℤ) = ε * (s₀.val * a₀.val - t₀.val * b₀.val) ∧ (x.2.1.val : ℤ) = -ε * (s₁.val * a₀.val - t₁.val * b₀.val))
  · rintro ⟨a, b, s, t⟩ ⟨s₀, s₁, t₀, t₁, ε, es, et, n0, n1, same, ba, alt, hε, ib, ia, za, zb⟩
    simp only at es et same ba alt ib ia za zb
    simp only [curve.public.quotients_loop.body]
    split <;> rename_i c
    · have lb : least.val ≤ b.val := by scalar_tac
      step as ⟨q, hq⟩
      have dm := Nat.div_add_mod a.val b.val
      have ml := Nat.mod_lt a.val (show 0 < b.val by omega)
      have q1 : 1 ≤ q.val := hq ▸ Nat.div_pos ba (by omega)
      rw [← hq, mul_comm] at dm
      have small {x₀ x₁ c : ℕ} (e : x₁ * a.val + x₀ * b.val = c) (hc : c < 2 ^ 63) : (x₀ + q.val * x₁) * b.val + x₁ * (a.val % b.val) = c ∧ x₀ + q.val * x₁ ≤ 2 ^ 31 := by
        have e' : (x₀ + q.val * x₁) * b.val + x₁ * (a.val % b.val) = c := by
          rw [← e]; generalize a.val % b.val = z at dm; rw [← dm]; ring
        exact ⟨e', by by_contra z; have := Nat.mul_le_mul (Nat.le_of_not_le z) (hl.trans lb); omega⟩
      obtain ⟨jb, kb⟩ := small ib (by omega)
      obtain ⟨ja, ka⟩ := small ia lt
      step as ⟨i, hi⟩; step as ⟨b', hb⟩
      step as ⟨x1, h1⟩; step as ⟨x0, h0⟩
      simp only [es, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0; subst h1 h0
      step as ⟨m1, g1⟩; step as ⟨y1, k1⟩
      step as ⟨z1, h1⟩; step as ⟨z0, h0⟩
      simp only [et, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0; subst h1 h0
      step as ⟨m2, g2⟩; step as ⟨y2, k2⟩
      have hb : b'.val = a.val % b.val := by omega
      have qb : b.val ≤ q.val * b.val := Nat.le_mul_of_pos_left _ q1
      have zb' : (b'.val : ℤ) = ε * (y1.val * a₀.val - y2.val * b₀.val) := by
        have : (b'.val : ℤ) = a.val - q.val * b.val := by rw [hb]; omega
        rw [this, za, zb, k1, g1, k2, g2]; push_cast; ring
      refine ⟨⟨x1, y1, z1, y2, -ε, rfl, rfl, n1, .inr (.inr ⟨by omega, by omega, ?_⟩), fun l => by have := (same l).1; subst this; omega, by show b'.val ≤ b.val; omega, by show b.val < _; omega, by omega,
        by show y1.val * b.val + x1.val * b'.val = _; rw [k1, g1, hb, jb], by show y2.val * b.val + z1.val * b'.val = _; rw [k2, g2, hb, ja], zb, by rw [neg_neg]; exact zb'⟩, by show b'.val < b.val; omega⟩
      rcases hε with rfl | rfl <;> rw [abs_le] <;> constructor <;> omega
    · exact (spec_ok _).2 ⟨s₀, s₁, t₀, t₁, es, et, n0, n1, fun l => (same l).2⟩
  · exact ⟨1#u64, 0#u64, 0#u64, 1#u64, 1, rfl, rfl, .inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, le, lt, .inl rfl, by simp, by simp, by simp, by simp⟩

theorem upright_spec (s : U64) (x : Two Nine) (t : U64) (y : Two Nine) (h : |(s.val * front x - t.val * front y : ℤ)| < 2 ^ 575) :
    curve.public.upright s x t y ⦃ r => (front r : ℤ) = |(s.val * front x - t.val * front y : ℤ)| ⦄ := by
  unfold curve.public.upright
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨u, hu⟩; step as ⟨c, _⟩; step as ⟨d, _⟩; step as ⟨v, _⟩; step as ⟨n, hn⟩
  simp only [front, ← ha, ← hb] at h ⊢
  generalize (s.val * num a.val - t.val * num b.val : ℤ) = A at *
  have := abs_lt.1 h
  split <;> rename_i q <;> simp only [hn, decide_eq_true_eq] at q
  · step as ⟨u', e⟩; step as ⟨v', _⟩
    show (num u'.val : ℤ) = _
    rw [e, Half.sub, abs_of_nonpos (by omega)]; omega
  · refine (spec_ok _).2 ?_
    show (num u.val : ℤ) = _
    rw [abs_of_nonneg (by omega)]; omega

theorem spread {K a b e f s t : ℤ} (p : 0 < K) (e0 : 0 ≤ e) (e1 : e < K) (f0 : 0 ≤ f) (f1 : f < K) (s0 : 0 ≤ s) (s1 : s ≤ 2 ^ 31) (t0 : 0 ≤ t) (t1 : t ≤ 2 ^ 31) (h : |s * a - t * b| ≤ 2 ^ 62) :
    |s * (K * a + e) - t * (K * b + f)| < K * 2 ^ 63 := by
  obtain ⟨l1, l2⟩ := abs_le.1 h
  have a1 := mul_nonneg s0 e0; have a2 := mul_nonneg t0 f0
  have a3 := mul_le_mul s1 e1.le e0 (by norm_num); have a4 := mul_le_mul t1 f1.le f0 (by norm_num)
  have a5 := mul_le_mul_of_nonneg_left l1 p.le; have a6 := mul_le_mul_of_nonneg_left l2 p.le
  rw [show s * (K * a + e) - t * (K * b + f) = K * (s * a - t * b) + (s * e - t * f) by ring, abs_lt]
  constructor <;> linarith

theorem near_bound {x y k s t : ℕ} (le : y ≤ x) (lt : x < 2 ^ (k + 63)) (n : Near (x / 2 ^ k) (y / 2 ^ k) s t) : |(s * x - t * y : ℤ)| < 2 ^ (k + 63) := by
  rcases n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, ht, h⟩
  · simpa using (by exact_mod_cast lt : (x : ℤ) < 2 ^ (k + 63))
  · simpa using (by exact_mod_cast le.trans_lt lt : (y : ℤ) < 2 ^ (k + 63))
  have p := Nat.two_pow_pos k
  have ex := Nat.div_add_mod x (2 ^ k); have ey := Nat.div_add_mod y (2 ^ k)
  have mx := Nat.mod_lt x p; have my := Nat.mod_lt y p
  rw [pow_add]
  zify at ex ey mx my hs ht p
  have nx : (0 : ℤ) ≤ x % 2 ^ k := Int.emod_nonneg _ p.ne'
  have ny : (0 : ℤ) ≤ y % 2 ^ k := Int.emod_nonneg _ p.ne'
  push_cast at h
  have := spread p nx mx ny my (Int.natCast_nonneg s) hs (Int.natCast_nonneg t) ht h
  rwa [ex, ey] at this

theorem turn_spec (x y : Two Nine) (h : Usize) {B} (hB : B ≤ 574) (h63 : 63 ≤ h.val) (lt : front x < 2 ^ B) (le : front y ≤ front x) (long : h.val < (front y).size) :
    curve.public.turn x y h ⦃ r => front (r.val[0]'(by simp)) < 2 ^ B ∧ front (r.val[1]'(by simp)) ≤ front (r.val[0]'(by simp)) ⦄ := by
  unfold curve.public.turn
  have s1 := Nat.size_le_size le
  have s2 := Nat.size_le.2 lt
  step as ⟨a, ha⟩
  have fa : num a.val = front x := by rw [ha]; rfl
  step as ⟨i, hi⟩; rw [fa] at hi
  step as ⟨k, hk⟩; step as ⟨ta, hta⟩; step as ⟨b, hb⟩
  have fb : num b.val = front y := by rw [hb]; rfl
  step as ⟨tb, htb⟩; step as ⟨k2, hk2⟩
  simp only [lift, bind_tc_ok]
  generalize e1 : core.num.Usize.saturating_sub h k2 = d
  have e1 : d.val = h.val - k2.val := by
    rw [← e1]; show (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.hBounds; simp at this ⊢; omega)]; simp
  have : d.val < 600 := by omega
  step as ⟨m, hm⟩
  have : m.val < 64 := by omega
  step as ⟨least, hl⟩
  have lp : 2 ^ m.val < 2 ^ 64 := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hl : least.val = 2 ^ m.val := by rw [hl, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; simpa using lp
  have xk : front x < 2 ^ (k.val + 63) := Nat.size_le.1 (by omega)
  have top : front x / 2 ^ k.val < 2 ^ 63 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have dl : front y / 2 ^ k.val ≤ front x / 2 ^ k.val := Nat.div_le_div_right le
  rw [fa, Nat.mod_eq_of_lt (by omega)] at hta
  rw [fb, Nat.mod_eq_of_lt (by omega)] at htb
  have kb : (2 : ℤ) ^ (k.val + 63) ≤ 2 ^ B := pow_le_pow_right₀ (by decide) (by omega)
  have bb : (2 : ℤ) ^ B < 2 ^ 575 := pow_lt_pow_right₀ (by decide) (by omega)
  refine spec_bind (Pₘ := fun x' => front x' ≤ front x ∧ (¬ tb.val < least.val → x' = x)) ?_ fun x' ⟨l', same⟩ => ?_
  · split <;> rename_i c; swap
    · exact (spec_ok _).2 ⟨le_rfl, fun _ => rfl⟩
    have c : tb.val < least.val := by scalar_tac
    have ys : (front y).size ≤ k.val + m.val := Nat.size_le.2 (by rw [pow_add, mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by rw [← htb, ← hl]; exact c))
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; rw [fb] at h4
    have : i4.val ≤ i3.val := by omega
    step as ⟨j, hj⟩; step as ⟨w, hw⟩
    have yj : front y * 2 ^ j.val ≤ front x := by
      have := Nat.lt_size_self (front y)
      calc _ ≤ 2 ^ (front y).size * 2 ^ j.val := Nat.mul_le_mul_right _ this.le
        _ = 2 ^ (k.val + 62) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := Nat.lt_size.1 (by omega)
    rw [fb, Nat.mod_eq_of_lt (yj.trans_lt (fa ▸ num_nine a))] at hw
    refine spec_bind (sub_spec a w) fun ⟨z, _⟩ ⟨q1, q2⟩ => ?_
    step as ⟨a5, _⟩; step as ⟨a6, _⟩; step as ⟨a7, _⟩
    refine spec_bind (sub_spec a5 a7) fun ⟨z', _⟩ _ => (spec_ok _).2 ⟨?_, fun n => absurd c n⟩
    show num z.val ≤ _
    rw [fa, hw, if_neg (by omega)] at q1
    rw [fa, q1] at q2; simp only at q2; omega
  refine spec_bind (quotients_spec ta tb least (by omega) (by omega) (hl ▸ Nat.pow_le_pow_right two_pos (by omega))) fun q ⟨s₀, s₁, t₀, t₁, e, n0, n1, id⟩ => ?_
  have fits (s t : ℕ) (n : Near ta.val tb.val s t) (o : tb.val < least.val → s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1) : |(s * front x' - t * front y : ℤ)| < 2 ^ B := by
    by_cases c : tb.val < least.val
    · rcases o c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using (by exact_mod_cast l'.trans_lt lt : (front x' : ℤ) < 2 ^ B)
      · simpa using (by exact_mod_cast le.trans_lt lt : (front y : ℤ) < 2 ^ B)
    · rw [same c]; exact (near_bound le xk (hta ▸ htb ▸ n)).trans_le kb
  have f0 := fits _ _ n0 fun c => .inl ⟨(id c).1, (id c).2.1⟩
  have f1 := fits _ _ n1 fun c => .inr (id c).2.2
  step as ⟨s', hs⟩; step as ⟨t', ht⟩
  replace e : s'.val = [s₀, s₁] ∧ t'.val = [t₀, t₁] := by
    have a := congrArg (·[0]?) e; have b := congrArg (·[1]?) e
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)] at a b
    exact ⟨hs ▸ Option.some.inj a, ht ▸ Option.some.inj b⟩
  step as ⟨u, hu⟩; step as ⟨v, hv⟩
  simp only [e.1, e.2, List.getElem_cons_zero] at hu hv; subst hu hv
  refine spec_bind (upright_spec _ x' _ y (f0.trans bb)) fun x2 g0 => ?_
  step as ⟨u', hu⟩; step as ⟨v', hv⟩
  simp only [e.1, e.2, List.getElem_cons_succ, List.getElem_cons_zero] at hu hv; subst hu hv
  refine spec_bind (upright_spec _ x' _ y (f1.trans bb)) fun y2 g1 => ?_
  rw [← g0] at f0; rw [← g1] at f1
  have f0 : front x2 < 2 ^ B := by exact_mod_cast f0
  have f1 : front y2 < 2 ^ B := by exact_mod_cast f1
  step as ⟨p, hp⟩; step as ⟨r, hr⟩; step as ⟨o, ho⟩
  rw [show num p.val = front x2 by rw [hp]; rfl, show num r.val = front y2 by rw [hr]; rfl] at ho
  split <;> rename_i c <;> simp only [ho, decide_eq_true_eq] at c
  · exact (spec_ok _).2 ⟨f1, c.le⟩
  · exact (spec_ok _).2 ⟨f0, Nat.le_of_not_lt c⟩

theorem shorten_spec (n k : Nine) (h : Usize) (hn : num n.val < 2 ^ 574) (hk : num k.val ≤ num n.val) (h63 : 63 ≤ h.val) : curve.public.shorten n k h ⦃ _ => True ⦄ := by
  unfold curve.public.shorten curve.public.shorten_loop
  refine spec_bind (power_num _ (by decide)) fun one _ => spec_bind (Pₘ := fun _ => True) ?_ fun y _ => by step*
  apply loop.spec_decr_nat (fun s => (400 - s.2.2.val).toNat) (fun s => front s.1 < 2 ^ 574 ∧ front s.2.1 ≤ front s.1)
  · rintro ⟨x, y, t⟩ ⟨lt, le⟩
    simp only [curve.public.shorten_loop.body]
    step as ⟨a, ha⟩; step as ⟨i, hi⟩
    rw [show num a.val = front y by rw [ha]; rfl] at hi
    split; swap; · exact (spec_ok _).2 trivial
    split; swap; · exact (spec_ok _).2 trivial
    refine spec_bind (turn_spec x y h le_rfl h63 lt le (by scalar_tac)) fun r ⟨a, b⟩ => ?_
    step as ⟨x1, e1⟩; step as ⟨y1, e2⟩; step as ⟨t1, e3⟩
    exact ⟨e1 ▸ a, e1 ▸ e2 ▸ b, by scalar_tac⟩
  · exact ⟨hn, hk⟩

end NistP.Small.Aeneas
