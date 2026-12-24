import Model.Lighter.TeHB
import Model.Lighter.TeDef
import Model.Lighter.TeThCert
import Model.Smooth.ThetaNum
/-! From the check to the bounds. -/
namespace Lighter.TeH
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Num
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec avg_eq avg_congr avg_le avg_add avg_mul_left avg_mul_right avg_const avg_comm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

structure Law (E : (Int → ℝ) → ℝ) (A : List Nat) (QR : Int → ℝ) (Den : ℝ) : Prop where
  add : ∀ F G, E (fun w => F w + G w) = E F + E G
  smul : ∀ c F, E (fun w => c * F w) = c * E F
  const : ∀ c, E (fun _ => c) = c
  mono : ∀ F G, (∀ w, -150994944 ≤ w → F w ≤ G w) → E F ≤ E G
  cdf : ∀ y, E (fun w => cr f0 (y - w)) * Den = mixR (fun a => QR (y + (𝐒 * (15 - a) : Nat))) A 0

theorem cr0_nonneg (k : Int) : 0 ≤ cr f0 k := by
  unfold cr f0; split
  · rw [Ring.intCast_one]; grind
  · rw [Ring.intCast_zero]; grind
theorem cr0_one {k : Int} (h : 0 ≤ k) : cr f0 k = 1 := by unfold cr f0; rw [if_pos h, Ring.intCast_one]
theorem cell_le {S Ha Hb Hc A B C u v w Er er E e e2 : ℝ} (hS : 0 < S) (h1 : 1 ≤ Er) (h2 : 0 ≤ er) (h3 : er ≤ 1)
    (a : Ha * S ≤ A) (b : Hb * S ≤ B) (c : Hc * S ≤ C) (A0 : 0 ≤ A) (v0 : 0 ≤ v) (w0 : 0 ≤ w)
    (hu : B - A ≤ u) (hv : C - B ≤ v) (hw : S - C ≤ w) (hE : Er * S ≤ E) (he : er * S ≤ e) (he2 : er * er * S ≤ e2) :
    (er * er + ((Er - 1) * Ha + ((1 - er) * Hb + (er - er * er) * Hc))) * (S * S) ≤ A * E + u * S + v * e + w * e2 := by
  have s0 := Std.le_of_lt hS
  have q := mul_nonneg' h2 (show 0 ≤ 1 - er by grind)
  have a' := mul_le_left (mul_nonneg' (show 0 ≤ Er - 1 by grind) s0) a
  have b' := mul_le_left (mul_nonneg' (show 0 ≤ 1 - er by grind) s0) b
  have c' := mul_le_left (mul_nonneg' q s0) c
  have d1 := mul_le_left A0 hE
  have d2 := mul_le_right s0 hu
  have d3 := mul_le_right (mul_nonneg' h2 s0) hv
  have d4 := mul_le_left v0 he
  have d5 := mul_le_right (mul_nonneg' (mul_nonneg' h2 h2) s0) hw
  have d6 := mul_le_left w0 he2
  grind
theorem step_le {y Ia Ib Ic : ℝ} (hy : 0 ≤ y) (m : Int) (hm : -1 ≤ m) (a0 : 0 ≤ Ia) (b0 : 0 ≤ Ib) (c0 : 0 ≤ Ic)
    (a : m ≤ -1 → Ia = 1) (b : m ≤ 0 → Ib = 1) (c : m ≤ 1 → Ic = 1) :
    exp (-((m : ℝ) * y)) ≤ exp (-y) * exp (-y) + ((exp y - 1) * Ia + ((1 - exp (-y)) * Ib + (exp (-y) - exp (-y) * exp (-y)) * Ic)) := by
  have e1 : 1 ≤ exp y := by have := add_one_le_exp y; grind
  have e2 : exp (-y) ≤ 1 := by have := exp_le_exp (show -y ≤ 0 by grind); rwa [exp_zero] at this
  have e3 := exp_pos (-y)
  have p1 := mul_nonneg' (show 0 ≤ exp y - 1 by grind) a0
  have p2 := mul_nonneg' (show 0 ≤ 1 - exp (-y) by grind) b0
  have p3 := mul_nonneg' (mul_nonneg' (Std.le_of_lt e3) (show 0 ≤ 1 - exp (-y) by grind)) c0
  by_cases k1 : m = -1
  · rw [a (by omega), b (by omega), c (by omega), k1, Ring.intCast_neg, Ring.intCast_one, show -(-1 * y) = y by grind]; grind
  by_cases k2 : m = 0
  · rw [b (by omega), c (by omega), k2, Ring.intCast_zero, show -(0 * y) = 0 by grind, exp_zero]; grind
  by_cases k3 : m = 1
  · rw [c (by omega), k3, Ring.intCast_one, show -(1 * y) = -y by grind]; grind
  have t : (0 : ℝ) ≤ ((m - 1 - 1 : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [Ring.intCast_sub, Ring.intCast_sub, Ring.intCast_one] at t
  have u := mul_nonneg' t hy
  have v := exp_le_exp (show -((m : ℝ) * y) ≤ -y + -y by grind)
  rw [exp_add] at v
  grind

/-- The bound on one interval. -/
theorem point {x : ℝ} (hx : 0 ≤ x) (i h k : Nat) (φ w : Int) (hw : -150994944 ≤ w) (h1 : ((h * k : Nat) : Int) ≤ φ % 134217728)
    (h2 : φ % 134217728 ≤ (h * k : Nat) + h) {y : ℝ} (hy : y = (i : ℝ) * (((𝐠 : Nat) : ℝ) * x)) :
    exp ((i : ℝ) * ((rr φ w : Int) : ℝ) * x) ≤ (exp ((h : ℝ) * x) ^ i) ^ (k + 1) * (exp (-y) * exp (-y) +
      ((exp y - 1) * cr f0 (-134217728 - (h * k : Nat) - w) + ((1 - exp (-y)) * cr f0 (0 - (h * k : Nat) - w)
        + (exp (-y) - exp (-y) * exp (-y)) * cr f0 (134217728 - (h * k : Nat) - w)))) := by
  obtain ⟨m, hm⟩ : ∃ m : Int, m = -(-(φ % 134217728 + w) / 134217728) := ⟨_, rfl⟩
  have e : rr φ w = φ % 134217728 - ((𝐠 : Nat) : Int) * m := by unfold rr; omega
  have i0 := Noise.cast_nonneg (K := ℝ) i
  have y0 : 0 ≤ y := hy ▸ mul_nonneg' i0 (mul_nonneg' (Noise.cast_nonneg _) hx)
  have s := step_le y0 m (by omega) (cr0_nonneg (-134217728 - (h * k : Nat) - w)) (cr0_nonneg (0 - (h * k : Nat) - w))
    (cr0_nonneg (134217728 - (h * k : Nat) - w)) (fun _ => cr0_one (by omega)) (fun _ => cr0_one (by omega)) (fun _ => cr0_one (by omega))
  have t : (0 : ℝ) ≤ (((h * k : Nat) + h - φ % 134217728 : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [Ring.intCast_sub, Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_natCast, Noise.cast_mul] at t
  have u := mul_nonneg' (mul_nonneg' i0 hx) t
  rw [e, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_natCast, ← exp_nat_mul, ← exp_nat_mul]
  generalize ((φ % 134217728 : Int) : ℝ) = f at *
  rw [show (i : ℝ) * (f - ((𝐠 : Nat) : ℝ) * (m : ℝ)) * x = (i : ℝ) * f * x + -((m : ℝ) * y) by rw [hy]; grind, exp_add]
  refine Noise.mul_le_mul4 (Std.le_of_lt (exp_pos _)) (exp_le_exp ?_) (Std.le_of_lt (exp_pos _)) s
  rw [Noise.cast_add, Noise.cast_one]; grind

theorem pw_eq (R : Row) (h : 0 < (lp R).num.toNat) (y : ℝ) :
    R.pw y = exp (y * ((((lp R).den : Nat) : ℝ) / (((lp R).num.toNat : Nat) : ℝ))) := by
  have e : R.Lp = (((lp R).num.toNat : Nat) : Rat) / (((lp R).den : Nat) : Rat) := by
    have a : (((lp R).num.toNat : Nat) : Int) = (lp R).num := by omega
    have b := Rat.mkRat_eq_div (lp R).num (lp R).den
    rw [Rat.mkRat_self] at b
    rw [← Rat.intCast_natCast, a]; exact b
  have a := Noise.cast_pos (K := ℝ) h
  have b := Noise.cast_pos (K := ℝ) (Nat.pos_of_ne_zero (lp R).den_nz)
  unfold Row.pw
  rw [e, Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast]
  congr 1
  generalize (((lp R).num.toNat : Nat) : ℝ) = A at *
  generalize (((lp R).den : Nat) : ℝ) = B at *
  have : A ≠ 0 := by grind
  have : B ≠ 0 := by grind
  grind

variable {E : (Int → ℝ) → ℝ} {A : List Nat} {QR : Int → ℝ} {Den N h : Nat} {Q : Nat → Nat}
theorem table (hL : Law E A QR (Den : ℝ)) (hA : A.length ≤ 15) (hQ : ∀ b : Nat, QR (260046848 - b) ≤ ((Q b : Nat) : ℝ)) (hD : 0 < Den)
    (hN : N * h = 𝐒) {H : List Nat} (hH : H = ((mixL N (tabN (fun j => Q (h * j)) (63 * N) 0) A 0).take (48 * N)).map fun x => x * 2 ^ 64 / Den + 1)
    {j : Nat} (hj : j < 48 * N) (hl : j < H.length) (y : Int) (hy : y = 134217728 - (h * j : Nat)) :
    E (fun w => cr f0 (y - w)) * SS ≤ ((H.getD j 0 : Nat) : ℝ) := by
  have m := mixL_ge N j (tabN (fun j => Q (h * j)) (63 * N) 0) (fun a => QR (y + (𝐒 * (15 - a) : Nat))) A 0 fun a ha => by
    have a15 : N * a ≤ N * 15 := Nat.mul_le_mul_left N (by omega)
    have e : h * (0 + (N * a + j)) = 𝐒 * a + h * j := by rw [Nat.zero_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm h N, hN]
    rw [tabN_getD _ _ _ _ (by omega), e, show y + ((𝐒 * (15 - a) : Nat) : Int) = 260046848 - ((𝐒 * a + h * j : Nat) : Int) by omega]
    exact hQ _
  rw [← hL.cdf] at m
  generalize mixL N (tabN (fun j => Q (h * j)) (63 * N) 0) A 0 = H0 at *
  have g : H.getD j 0 = H0.getD j 0 * 2 ^ 64 / Den + 1 := by
    rw [← take_getD H0 hj]
    subst hH
    rw [List.length_map] at hl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  have d := Noise.le_div_succ_mul_cast (K := ℝ) (H0.getD j 0 * 2 ^ 64) hD
  rw [← g, Noise.cast_mul] at d
  have p := Noise.cast_pos (K := ℝ) hD
  have q := mul_le_right (Std.le_of_lt SS_pos) m
  unfold SS at *
  apply Noise.le_of_mul_le p
  grind

theorem finish {M V val t : ℝ} (M0 : 0 ≤ M) (h1 : V * (SS * SS) ≤ val) (h2 : 1 * M * SS * val ≤ t * ((2 ^ 152 : Nat) : ℝ)) :
    M * V ≤ t / ((2 ^ 40 : Nat) : ℝ) := by
  have e : SS * SS * SS = ((2 ^ 152 : Nat) : ℝ) * ((2 ^ 40 : Nat) : ℝ) := by
    unfold SS; rw [← Noise.cast_mul, ← Noise.cast_mul, ← Noise.cast_mul]
  have p := SS_pos
  have a := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 152)
  have b := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 40)
  have c := mul_le_left (mul_nonneg' M0 (Std.le_of_lt p)) h1
  generalize ((2 ^ 152 : Nat) : ℝ) = X at *
  generalize ((2 ^ 40 : Nat) : ℝ) = Y at *
  have n : Y ≠ 0 := by grind
  apply Noise.le_of_mul_le (mul_pos' a b)
  rw [show X * Y * (t / Y) = t * X by grind, ← e]
  grind

theorem one_cell (hL : Law E A QR (Den : ℝ)) {x : ℝ} (hx : 0 ≤ x) {mu1 E1 e1 : Nat} (m1 : exp ((h : ℝ) * x) * SS ≤ mu1)
    (m2 : exp (((𝐠 : Nat) : ℝ) * x) * SS ≤ E1) (m3 : exp (-(((𝐠 : Nat) : ℝ) * x)) * SS ≤ e1) {θ : List Nat} {q : List Quad} {i k : Nat}
    (hc : cells mu1 E1 e1 θ q i = true) (hk : k < q.length) {a b c : Nat}
    (hq : q.getD k (0, 0, 0, 0) = (a, (b - a) * 2 ^ 64, c - b, 2 ^ 64 - c))
    (ha : E (fun w => cr f0 (-134217728 - (h * k : Nat) - w)) * SS ≤ a) (hb : E (fun w => cr f0 (0 - (h * k : Nat) - w)) * SS ≤ b)
    (hc' : E (fun w => cr f0 (134217728 - (h * k : Nat) - w)) * SS ≤ c) (φ : Int) (h1 : ((h * k : Nat) : Int) ≤ φ % 134217728)
    (h2 : φ % 134217728 ≤ (h * k : Nat) + h) :
    E (fun w => exp ((i : ℝ) * ((rr φ w : Int) : ℝ) * x)) ≤ ofRat (thOf θ i) := by
  unfold cells at hc
  simp only [force_eq] at hc
  obtain ⟨y, hy⟩ : ∃ y, y = (i : ℝ) * (((𝐠 : Nat) : ℝ) * x) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ mul_nonneg' (Noise.cast_nonneg _) (mul_nonneg' (Noise.cast_nonneg _) hx)
  have one : (1 : ℝ) * SS ≤ ((2 ^ 64 : Nat) : ℝ) := by unfold SS; grind
  have u1 := upow_ge (Std.le_of_lt (exp_pos _)) m1 i _ 1 (by grind) one
  have u2 := upow_ge (Std.le_of_lt (exp_pos _)) m2 i _ 1 (by grind) one
  have u3 := upow_ge (Std.le_of_lt (exp_pos _)) m3 i _ 1 (by grind) one
  rw [Semiring.one_mul] at u1 u2 u3
  rw [← exp_nat_mul, ← hy] at u2
  rw [← exp_nat_mul, show (i : ℝ) * -(((𝐠 : Nat) : ℝ) * x) = -y by rw [hy]; grind] at u3
  have er := Std.le_of_lt (exp_pos (-y))
  have u4 := mul_up er er u3 u3
  have M0 := pow_nonneg' (Std.le_of_lt (exp_pos ((h : ℝ) * x))) i
  have l := loopK_spec M0 u1 q _ 1 (by grind) one hc k hk
  rw [hq, Noise.cast_mul] at l
  have v := cell_le SS_pos (show 1 ≤ exp y by have := add_one_le_exp y; grind) er
    (by have := exp_le_exp (show -y ≤ 0 by grind); rwa [exp_zero] at this) ha hb hc' (Noise.cast_nonneg a) (Noise.cast_nonneg (c - b))
    (Noise.cast_nonneg (2 ^ 64 - c)) (sub_le_cast b a) (sub_le_cast c b) (sub_le_cast (2 ^ 64) c) u2 u3 u4
  refine Std.le_trans (hL.mono _ _ fun w hw => point hx i h k φ w hw h1 h2 hy) ?_
  rw [hL.smul, hL.add, hL.const, hL.add, hL.smul, hL.add, hL.smul, hL.smul]
  have t : ofRat (thOf θ i) = ((θ.getD i 0 : Nat) : ℝ) / ((2 ^ 40 : Nat) : ℝ) := by
    unfold thOf; rw [Real.ofRat_div, Real.ofRat_natCast, ← Real.ofRat_natCast (2 ^ 40)]; rfl
  rw [t]
  refine finish (pow_nonneg' M0 _) (Std.le_trans v (Std.le_of_eq ?_)) l
  unfold val SS
  simp only [Noise.cast_add, Noise.cast_mul]

theorem of_chk {R : Row} (hL : Law E R.A QR (Den : ℝ)) (hA : R.A.length ≤ 15) (hQ : ∀ b : Nat, QR (260046848 - b) ≤ ((Q b : Nat) : ℝ))
    (hD : 0 < Den) {θ : List Nat} {i0 n : Nat} (hc : chk R N h Q Den θ i0 n = true) (i : Nat) (h1 : i0 ≤ i) (h2 : i < i0 + n) (φ : Int) :
    E (fun w => R.pw (((8 * i : Nat) : ℝ) * ((rr φ w : Int) : ℝ))) ≤ ofRat (thOf θ (8 * i)) := by
  unfold chk at hc
  rw [force_eq, force_eq] at hc
  cases s : (Nat.beq (N * h) 𝐒 && Nat.blt (𝐠 * (lp R).den) (lp R).num.toNat) with
  | false => rw [s] at hc; exact absurd hc (by simp)
  | true =>
    rw [s, cond_true, withL_eq, withL_eq, withL_eq] at hc
    rw [Bool.and_eq_true] at s
    have hN := Nat.eq_of_beq_eq_true s.1
    have hg : 𝐠 * (lp R).den < (lp R).num.toNat := by simpa [Nat.blt_eq] using s.2
    have ha : 0 < (lp R).num.toNat := by omega
    simp only [pw_eq R ha]
    obtain ⟨H, hH⟩ : ∃ H, H = ((mixL N (tabN (fun j => Q (h * j)) (63 * N) 0) R.A 0).take (48 * N)).map fun x => x * 2 ^ 64 / Den + 1 := ⟨_, rfl⟩
    rw [← hH] at hc
    obtain ⟨q, c1, c2, c3, c4, c5⟩ := withQ_spec _ _ _ _ hc
    simp only [force_eq, Bool.and_eq_true] at c2
    have ql := Nat.eq_of_beq_eq_true c2.1
    rw [List.length_drop] at c5
    generalize (lp R).den = b at *
    generalize (lp R).num.toNat = a at *
    have N0 : 0 < N := Nat.pos_of_ne_zero fun e => by rw [e] at hN; omega
    have h0 : 0 < h := Nat.pos_of_ne_zero fun e => by rw [e] at hN; omega
    have hle : h ≤ 𝐠 := by have := Nat.le_mul_of_pos_left h N0; omega
    have hb : h * b < a * 2 ^ 20 := by have := Nat.mul_le_mul_right b hle; omega
    have ap := Noise.cast_pos (K := ℝ) ha
    have an : (a : ℝ) ≠ 0 := by grind
    have x0 : (0 : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
      rw [Field.div_eq_mul_inv]; exact mul_nonneg' (Noise.cast_nonneg _) (Noise.inv_nonneg' (Std.le_of_lt ap))
    have dv : ∀ u : Nat, ((u * b : Nat) : ℝ) / (a : ℝ) = (u : ℝ) * ((b : ℝ) / (a : ℝ)) := fun u => by rw [Noise.cast_mul]; grind
    have m1 := (enc_pos isExp (S := 2 ^ 64) (k := 20) (Nat.two_pow_pos _) ha hb).2
    have m2 := (enc_pos isExp (S := 2 ^ 64) (k := 20) (a := 𝐠 * b) (Nat.two_pow_pos _) ha (by omega)).2
    have m3 := (enc_neg isExp (S := 2 ^ 64) (k := 20) (a := 𝐠 * b) (Nat.two_pow_pos _) ha (by omega)).2
    rw [dv, CommSemiring.mul_comm] at m1 m2 m3
    obtain ⟨f, hf⟩ : ∃ f : Nat, (f : Int) = φ % 134217728 := ⟨(φ % 134217728).toNat, by omega⟩
    have d1 := Nat.div_add_mod f h
    have d2 := Nat.mod_lt f h0
    have e16 : h * (16 * N) = 𝐠 := by rw [Nat.mul_left_comm, Nat.mul_comm h N, hN]
    have e32 : h * (32 * N) = 268435456 := by rw [Nat.mul_left_comm, Nat.mul_comm h N, hN]
    have hk : f / h < 16 * N := Nat.div_lt_of_lt_mul (by omega)
    generalize f / h = k at *
    have ta := table hL hA hQ hD hN hH (j := 32 * N + k) (by omega) (by omega) (-134217728 - (h * k : Nat)) (by rw [Nat.mul_add, e32]; omega)
    have tb := table hL hA hQ hD hN hH (j := 16 * N + k) (by omega) (by omega) (0 - (h * k : Nat)) (by rw [Nat.mul_add, e16]; omega)
    have tc := table hL hA hQ hD hN hH (j := k) (by omega) (by omega) (134217728 - (h * k : Nat)) rfl
    have cq := c1 k (by omega)
    rw [drop_getD, drop_getD, take_getD H hk] at cq
    exact one_cell hL x0 m1 m2 m3 (allN_spec _ _ _ c2.2 i h1 h2) (by omega) cq ta tb tc φ (by omega) (by omega)

theorem thOf_eq (θ : List Nat) (i : Nat) : ofRat (thOf θ i) = ((θ.getD i 0 : Nat) : ℝ) * ((2 ^ 40 : Nat) : ℝ)⁻¹ := by
  unfold thOf; rw [Real.ofRat_div, Real.ofRat_natCast, ← Real.ofRat_natCast (2 ^ 40), Field.div_eq_mul_inv]; rfl
theorem amgm {u v w t s : ℝ} (hu : 0 < u) (ht : 0 < t) (hs : t * s = 1) (h : w * w = u * v) : w ≤ t / 2 * u + s / 2 * v := by
  have a := sq_nonneg' (t * u - w)
  apply Noise.le_of_mul_le (mul_pos' ht hu)
  have e : t * u * (t / 2 * u + s / 2 * v) = (t * u * (t * u) + (t * s) * (u * v)) / 2 := by grind
  rw [e, hs, ← h]; grind
theorem mid_num {a b c z fa fb : ℝ} (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) (h : a * b ≤ c * c) (h1 : fa ≤ a * z) (h2 : fb ≤ b * z) :
    c * a⁻¹ / 2 * fa + a * c⁻¹ / 2 * fb ≤ c * z := by
  have an : a ≠ 0 := by grind
  have cn : c ≠ 0 := by grind
  have ia := Noise.inv_pos' ha
  have ic := Noise.inv_pos' hc
  have p1 := mul_le_left (Std.le_of_lt (mul_pos' hc ia)) h1
  have p2 := mul_le_left (Std.le_of_lt (mul_pos' ha ic)) h2
  have p3 := mul_le_right (Std.le_of_lt (mul_pos' ic hz)) h
  have e1 : c * a⁻¹ * (a * z) = c * z := by grind
  have e2 : c * c * (c⁻¹ * z) = c * z := by grind
  grind
theorem mid_step {R : Row} (hL : Law E R.A QR (Den : ℝ)) {θ : List Nat} {d X : Nat} (hd : 0 < d) (hm : mid θ d X = true) (hX : X % (2 * d) = 0) (φ : Int)
    (H : ∀ i, i ≤ X → i % (2 * d) = 0 → E (fun w => R.pw ((i : ℝ) * ((rr φ w : Int) : ℝ))) ≤ ofRat (thOf θ i))
    (hv : ∀ i, i ≤ X → i % d = 0 → i % (2 * d) = 0 ∨ (i % (2 * d) = d ∧ d ≤ i ∧ i + d ≤ X ∧ (i - d) % (2 * d) = 0 ∧ (i + d) % (2 * d) = 0))
    (i : Nat) (hi : i ≤ X) (h0 : i % d = 0) : E (fun w => R.pw ((i : ℝ) * ((rr φ w : Int) : ℝ))) ≤ ofRat (thOf θ i) := by
  rcases hv i hi h0 with c | ⟨c1, c2, c3, c4, c5⟩
  · exact H i hi c
  have k := allN_spec _ _ _ hm i (Nat.zero_le _) (by omega)
  simp only [c1, Nat.beq_refl, cond_true, Bool.and_eq_true] at k
  have ka := Noise.cast_pos (K := ℝ) (show 0 < θ.getD (i - d) 0 by simpa [Nat.blt_eq] using k.1.1)
  have kc := Noise.cast_pos (K := ℝ) (show 0 < θ.getD i 0 by simpa [Nat.blt_eq] using k.1.2)
  have kb := of_ble k.2
  rw [Noise.cast_mul, Noise.cast_mul] at kb
  have a := H (i - d) (by omega) c4
  have b := H (i + d) c3 c5
  rw [thOf_eq] at a b ⊢
  refine Std.le_trans ?_ (mid_num ka kc (Noise.inv_pos' (Noise.cast_pos (Nat.two_pow_pos 40))) kb a b)
  rw [← hL.smul, ← hL.smul, ← hL.add]
  refine hL.mono _ _ fun w _ => ?_
  have an : ((θ.getD (i - d) 0 : Nat) : ℝ) ≠ 0 := by grind
  have cn : ((θ.getD i 0 : Nat) : ℝ) ≠ 0 := by grind
  refine amgm (exp_pos _) (mul_pos' kc (Noise.inv_pos' ka)) (by grind) ?_
  unfold Row.pw
  rw [← exp_add, ← exp_add, Noise.cast_sub c2, Noise.cast_add]
  congr 1
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind
theorem of_full {R : Row} (hL : Law E R.A QR (Den : ℝ)) (hA : R.A.length ≤ 15) (hQ : ∀ b : Nat, QR (260046848 - b) ≤ ((Q b : Nat) : ℝ))
    (hD : 0 < Den) {θ : List Nat} {n : Nat} (hc : full R N h Q Den θ n = true) (i : Nat) (hi : i ≤ 8 * n) (φ : Int) :
    E (fun w => R.pw ((i : ℝ) * ((rr φ w : Int) : ℝ))) ≤ ofRat (thOf θ i) := by
  unfold full at hc
  simp only [Bool.and_eq_true] at hc
  refine mid_step hL (d := 1) (by decide) hc.2.2.2 (by omega) φ ?_ (fun _ _ _ => by omega) i hi (by omega)
  refine mid_step hL (d := 2) (by decide) hc.2.2.1 (by omega) φ ?_ (fun _ _ _ => by omega)
  refine mid_step hL (d := 4) (by decide) hc.2.1 (by omega) φ ?_ (fun _ _ _ => by omega)
  intro j hj h8
  have := of_chk hL hA hQ hD hc.1 (j / 8) (Nat.zero_le _) (by omega) φ
  rwa [show 8 * (j / 8) = j by omega] at this
end Lighter.TeH
