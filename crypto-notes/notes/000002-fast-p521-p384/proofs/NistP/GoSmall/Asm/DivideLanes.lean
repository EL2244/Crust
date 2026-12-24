import NistP.GoSmall.Asm.DivideWords
/-! # The update of the inversion with IFMA, lane by lane -/
namespace NistP.GoSmall.Asm.Divide
open Isa NistP.Inversion
open NistP.Cert.Inv.Neon (c1 c2 c1_toNat c2_toNat upW chained_sat pad)
set_option exponentiation.threshold 600

/-- Limb k of a in two's complement, times 16; limb 11 is the sign. -/
def limbOf (a : Int) (k : Nat) : W := word (16 * if k < 11 then a / 2 ^ (48 * k) % 2 ^ 48 else a / 2 ^ 528)
def digit (a : Int) (k : Nat) : Int := a / 2 ^ (48 * k) % 2 ^ 48

def lo (a b : W) : W := Op.eval .mul52lo a b 0
def hi (a b : W) : W := Op.eval .mul52hi a b 0
/-- The low 52 bits are 16 times α. -/
def Low (a : W) (α : Int) : Prop := ((a.toNat % 2 ^ 52 : Nat) : Int) = 16 * α

theorem low_limb {a : Int} (h : |a| < 2 ^ 527) {k} (hk : k < 12) : Low (limbOf a k) (digit a k) := by
  have := word_toNat (16 * if k < 11 then a / 2 ^ (48 * k) % 2 ^ 48 else a / 2 ^ 528)
  rw [abs_lt] at h
  unfold Low limbOf digit
  split at this
  · rw [if_pos ‹_›]; omega
  · rw [if_neg ‹_›, show k = 11 by omega]; omega

theorem halves {a u : W} {α U : Int} (h : Low a α) (hu : (u.toNat : Int) = U) (lt : U < 2 ^ 50) : lo a u = word (16 * (U * α % 2 ^ 48)) ∧ hi a u = word (U * α / 2 ^ 48) ∧
    0 ≤ U * α / 2 ^ 48 ∧ U * α / 2 ^ 48 < 2 ^ 50 := by
  have e : ((a.toNat % 2 ^ 52 * (u.toNat % 2 ^ 52) : Nat) : Int) = 16 * (U * α) := by
    rw [Nat.mod_eq_of_lt (a := u.toNat) (by omega), Nat.cast_mul, h, hu]; ring
  have b : U * α < 2 ^ 98 := by unfold Low at h; nlinarith [show 0 ≤ α by omega, show α < 2 ^ 48 by omega, show 0 ≤ U by omega]
  simp only [lo, hi, Op.eval, Nat.shiftRight_eq_div_pow]
  generalize a.toNat % 2 ^ 52 * (u.toNat % 2 ^ 52) = z at e
  generalize U * α = y at *
  refine ⟨?_, ?_, by omega, by omega⟩ <;> apply BitVec.eq_of_toNat_eq
  · have := word_toNat (16 * (y % 2 ^ 48)); rw [BitVec.toNat_ofNat]; omega
  · have := word_toNat (y / 2 ^ 48); rw [BitVec.toNat_ofNat]; omega
theorem lo_eq {a : W} {α : Int} (h : Low a α) (u : W) : lo a u = word (16 * (u.toNat * α % 2 ^ 48)) := by
  have e : ((a.toNat % 2 ^ 52 * (u.toNat % 2 ^ 52) : Nat) : Int) = 16 * (u.toNat * α - 2 ^ 52 * ((u.toNat / 2 ^ 52 : Nat) * α)) := by
    rw [Nat.cast_mul, h, show ((u.toNat % 2 ^ 52 : Nat) : Int) = u.toNat - 2 ^ 52 * (u.toNat / 2 ^ 52 : Nat) by omega]; ring
  simp only [lo, Op.eval]
  generalize a.toNat % 2 ^ 52 * (u.toNat % 2 ^ 52) = z at e
  generalize u.toNat * α = y, (u.toNat / 2 ^ 52 : Nat) * α = w at *
  apply BitVec.eq_of_toNat_eq
  have := word_toNat (16 * (y % 2 ^ 48)); rw [BitVec.toNat_ofNat]; omega
theorem lo_comm (a b : W) : lo a b = lo b a := by simp only [lo, Op.eval, Nat.mul_comm]
theorem hi_comm (a b : W) : hi a b = hi b a := by simp only [hi, Op.eval, Nat.mul_comm]

theorem up4 (a : Int) : upW (word a) 4 60 = word (16 * a) := by
  have := word_toNat a; have := word_toNat (16 * a)
  apply BitVec.eq_of_toNat_eq
  rw [upW, c2_toNat _ _ _ _ (by omega)]; simp; omega

theorem limb_spec (F : Calls) {u v j a' b' m m' : W} {U V J c α β μ α' β' μ' : Int} (hu : (u.toNat : Int) = U ∧ U < 2 ^ 50) (hv : (v.toNat : Int) = V ∧ V < 2 ^ 50)
    (hj : (j.toNat : Int) = J ∧ J < 2 ^ 50) (hc : |c| ≤ 64) (ha : 0 ≤ α ∧ α < 2 ^ 48) (hb : 0 ≤ β ∧ β < 2 ^ 48) (hm : Low m μ) (la : Low a' α') (lb : Low b' β') (lm : Low m' μ') :
    ∃ ω c', limb.eval F [u, v, j, word c, word (16 * α), word (16 * β), m, a', b', m'] = [word (16 * ω), word c'] ∧ (0 ≤ ω ∧ ω < 2 ^ 48) ∧ |c'| ≤ 64 ∧
      ω + 2 ^ 48 * c' = U * α' % 2 ^ 48 + V * β' % 2 ^ 48 + J * μ' % 2 ^ 48 + (U * α / 2 ^ 48 + V * β / 2 ^ 48 + J * μ / 2 ^ 48 + c) - α - β := by
  have e (c a b : W) : limb.eval F [u, v, j, c, a, b, m, a', b', m'] =
      let s := 0 - (b + a) + lo a' u + lo b' v + lo j m' + upW (hi a u + hi b v + hi j m + c) 4 60
      [c1 s 0 52, sar s 52] := by kernel_rfl
  have low {z : Int} (h : 0 ≤ z ∧ z < 2 ^ 48) : Low (word (16 * z)) z := by have := word_toNat (16 * z); unfold Low; omega
  obtain ⟨-, h1, b1⟩ := halves (low ha) hu.1 hu.2
  obtain ⟨-, h2, b2⟩ := halves (low hb) hv.1 hv.2
  obtain ⟨-, h3, b3⟩ := halves hm hj.1 hj.2
  rw [e, lo_comm j, hi_comm j, h1, h2, h3, (halves la hu.1 hu.2).1, (halves lb hv.1 hv.2).1, (halves lm hj.1 hj.2).1, ← word_zero]
  simp only [word_add, word_sub, up4]
  rw [abs_le] at hc
  clear h1 h2 h3
  generalize U * α / 2 ^ 48 = h1, V * β / 2 ^ 48 = h2, J * μ / 2 ^ 48 = h3, U * α' = l1, V * β' = l2, J * μ' = l3 at *
  generalize hs : l1 % 2 ^ 48 + l2 % 2 ^ 48 + l3 % 2 ^ 48 + (h1 + h2 + h3 + c) - α - β = s
  rw [show 0 - (16 * β + 16 * α) + 16 * (l1 % 2 ^ 48) + 16 * (l2 % 2 ^ 48) + 16 * (l3 % 2 ^ 48) + 16 * (h1 + h2 + h3 + c) = 16 * s by omega, sar_word (by omega) (by omega)]
  refine ⟨s % 2 ^ 48, s / 2 ^ 48, congrArg₂ _ (BitVec.eq_of_toNat_eq ?_) (congrArg (fun z => [word z]) (by omega)), by omega, by rw [abs_le]; omega, by omega⟩
  have := word_toNat (16 * s); have := word_toNat (16 * (s % 2 ^ 48))
  rw [c1_toNat _ _ (by omega)]; omega

theorem mod_succ (a : Int) (k : Nat) : a % 2 ^ (48 * (k + 1)) = a % 2 ^ (48 * k) + 2 ^ (48 * k) * digit a k := by
  have p : (0 : Int) < 2 ^ (48 * k) := by positivity
  have h1 := Int.emod_add_mul_ediv a (2 ^ (48 * k))
  have h2 := Int.emod_add_mul_ediv (a / 2 ^ (48 * k)) (2 ^ 48)
  have b1 := Int.emod_lt_of_pos a p; have b0 := Int.emod_nonneg a p.ne'
  rw [Nat.mul_succ, pow_add, digit]
  refine ((Int.ediv_emod_unique (by positivity)).2 ⟨(?_ : _ = a), ?_, ?_⟩ : a / _ = a / 2 ^ (48 * k) / 2 ^ 48 ∧ _).2
  · linear_combination h1 + 2 ^ (48 * k) * h2
  · exact add_nonneg b0 (mul_nonneg p.le (Int.emod_nonneg _ (by positivity)))
  · nlinarith [Int.emod_lt_of_pos (a / 2 ^ (48 * k)) (show (0 : Int) < 2 ^ 48 by positivity)]

theorem digit_lt (a : Int) (k : Nat) : 0 ≤ digit a k ∧ digit a k < 2 ^ 48 := by unfold digit; omega

/-- The words of a lane of the update. -/
def laneIn (a b m : Int) : List W := (List.range 12).flatMap fun k => [limbOf a k, limbOf b k, limbOf m k]

/-- What has been summed before limb k is written. -/
def sofar (U V J a b m : Int) (k : Nat) : Int :=
  (U - 2 ^ 48) * (a % 2 ^ (48 * k)) + (V - 2 ^ 48) * (b % 2 ^ (48 * k)) + J * (m % 2 ^ (48 * k)) +
    2 ^ (48 * k) * (U * digit a k % 2 ^ 48 + V * digit b k % 2 ^ 48 + J * digit m k % 2 ^ 48)

theorem next_digit {U V J a b m n ω c c' : Int} {k : Nat} (hn : 2 ^ 48 * n = (U - 2 ^ 48) * a + (V - 2 ^ 48) * b + J * m) (hω : 0 ≤ ω ∧ ω < 2 ^ 48)
    (h : 2 ^ 48 * (n % 2 ^ (48 * k) + 2 ^ (48 * k) * c) = sofar U V J a b m k)
    (e : ω + 2 ^ 48 * c' = U * digit a (k + 1) % 2 ^ 48 + V * digit b (k + 1) % 2 ^ 48 + J * digit m (k + 1) % 2 ^ 48 +
      (U * digit a k / 2 ^ 48 + V * digit b k / 2 ^ 48 + J * digit m k / 2 ^ 48 + c) - digit a k - digit b k) :
    ω = digit n k ∧ 2 ^ 48 * (n % 2 ^ (48 * (k + 1)) + 2 ^ (48 * (k + 1)) * c') = sofar U V J a b m (k + 1) := by
  have s (x : Int) := Int.emod_add_mul_ediv x (2 ^ 48)
  have p : (2 : Int) ^ (48 * (k + 1)) = 2 ^ (48 * k) * 2 ^ 48 := by rw [Nat.mul_succ, pow_add]
  have key : 2 ^ 48 * (n % 2 ^ (48 * k) + 2 ^ (48 * k) * ω + 2 ^ (48 * (k + 1)) * c') = sofar U V J a b m (k + 1) := by
    simp only [sofar, mod_succ] at h ⊢
    rw [p]
    linear_combination h + 2 ^ (48 * k) * 2 ^ 48 * e + 2 ^ (48 * k) * (s (U * digit a k) + s (V * digit b k) + s (J * digit m k))
  have q (x : Int) := Int.emod_add_mul_ediv x (2 ^ (48 * (k + 1 + 1)))
  have d : (2 : Int) ^ 48 ∣ ω - digit n k := by
    have z : (2 : Int) ^ (48 * k) * 2 ^ 48 ≠ 0 := by positivity
    have qa := q a; have qb := q b; have qm := q m; have qn := Int.emod_add_mul_ediv n (2 ^ (48 * (k + 1)))
    rw [mod_succ, Nat.mul_succ 48 (k + 1), pow_add] at qa qb qm
    rw [mod_succ] at qn
    simp only [sofar] at key
    generalize a / _ = A at qa; generalize b / _ = B at qb; generalize m / _ = M at qm; generalize n / _ = N at qn
    rw [p] at *
    refine ⟨N - c' - ((U - 2 ^ 48) * A + (V - 2 ^ 48) * B + J * M) + digit a (k + 1) + digit b (k + 1) -
      (U * digit a (k + 1) / 2 ^ 48 + V * digit b (k + 1) / 2 ^ 48 + J * digit m (k + 1) / 2 ^ 48), mul_left_cancel₀ z ?_⟩
    linear_combination key - 2 ^ 48 * qn - hn + (U - 2 ^ 48) * qa + (V - 2 ^ 48) * qb + J * qm +
      2 ^ (48 * k) * 2 ^ 48 * (s (U * digit a (k + 1)) + s (V * digit b (k + 1)) + s (J * digit m (k + 1)))
  have := digit_lt n k
  obtain rfl : ω = digit n k := by omega
  exact ⟨rfl, by rw [mod_succ n, key]⟩

def chain (F : Calls) (u v j : W) (x : Nat → W) : Nat → W → List W
  | 0, _ => []
  | n + 1, c => let r := F.fn 13 [u, v, j, c, x 0, x 1, x 2, x 3, x 4, x 5]; r.getD 0 0 :: chain F u v j (fun i => x (i + 3)) n (r.getD 1 0)

theorem chain_spec {F : Calls} (hF : ∀ x, F.fn 13 x = limb.eval F x) {u v j : W} {U V J a b m n : Int} (hu : (u.toNat : Int) = U ∧ U < 2 ^ 50) (hv : (v.toNat : Int) = V ∧ V < 2 ^ 50)
    (hj : (j.toNat : Int) = J ∧ J < 2 ^ 50) (ha : |a| < 2 ^ 527) (hb : |b| < 2 ^ 527) (hm : |m| < 2 ^ 527) (hn : 2 ^ 48 * n = (U - 2 ^ 48) * a + (V - 2 ^ 48) * b + J * m) :
    ∀ t k c x, k + t = 11 → |c| ≤ 64 → 2 ^ 48 * (n % 2 ^ (48 * k) + 2 ^ (48 * k) * c) = sofar U V J a b m k →
      (∀ i, k + i < 12 → x (3 * i) = limbOf a (k + i) ∧ x (3 * i + 1) = limbOf b (k + i) ∧ x (3 * i + 2) = limbOf m (k + i)) →
      chain F u v j x t (word c) = (List.range' k t).map (limbOf n)
  | 0, _, _, _, _, _, _, _ => rfl
  | t + 1, k, c, x, hk, hc, h, hx => by
    obtain ⟨a0, b0, m0⟩ := hx 0 (by omega)
    obtain ⟨a1, b1, m1⟩ := hx 1 (by omega)
    obtain ⟨ω, c', e, r, bc, s⟩ := limb_spec F hu hv hj hc (digit_lt a k) (digit_lt b k) (low_limb hm (show k < 12 by omega))
      (low_limb ha (show k + 1 < 12 by omega)) (low_limb hb (show k + 1 < 12 by omega)) (low_limb hm (show k + 1 < 12 by omega))
    obtain ⟨rfl, h'⟩ := next_digit hn r h s
    have l (z : Int) : limbOf z k = word (16 * digit z k) := by rw [limbOf, if_pos (by omega)]; rfl
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.reduceAdd] at a0 b0 m0 a1 b1 m1
    rw [chain, hF, a0, b0, m0, a1, b1, m1, l a, l b, e, List.range'_succ, List.map_cons, l n]
    exact congrArg _ (chain_spec hF hu hv hj ha hb hm hn t (k + 1) c' _ (by omega) bc h' fun i hi => by
      have := hx (i + 1) (by omega); rwa [show k + (i + 1) = k + 1 + i by omega] at this)

/-- One lane, with the carry out of the lowest limbs. -/
theorem lane_spec {F : Calls} (hF : ∀ x, F.fn 13 x = limb.eval F x) (hG : ∀ x, F.fn 14 x = fill.eval F x) {u v j : W} {U V J a b m n : Int}
    (hu : (u.toNat : Int) = U ∧ U < 2 ^ 50) (hv : (v.toNat : Int) = V ∧ V < 2 ^ 50) (hj : (j.toNat : Int) = J ∧ J < 2 ^ 50) (ha : |a| < 2 ^ 527) (hb : |b| < 2 ^ 527)
    (hm : |m| < 2 ^ 527) (hn : 2 ^ 48 * n = (U - 2 ^ 48) * a + (V - 2 ^ 48) * b + J * m) (bn : |n| < 2 ^ 527) :
    lane.eval F ([u, v, j, word ((U * digit a 0 % 2 ^ 48 + V * digit b 0 % 2 ^ 48 + 2 ^ 48 - 1) / 2 ^ 48)] ++ laneIn a b m) = (List.range 12).map (limbOf n) := by
  have e (c : W) (x : List W) : lane.eval F ([u, v, j, c] ++ x) = chain F u v j (x.getD · 0) 11 c ++ [(F.fn 14 [(chain F u v j (x.getD · 0) 11 c).getD 10 0]).getD 0 0] := by kernel_rfl
  have d0 (z : Int) : digit z 0 = z % 2 ^ 48 := by simp [digit]
  have z : (2 : Int) ^ 48 ∣ U * digit a 0 % 2 ^ 48 + V * digit b 0 % 2 ^ 48 + J * digit m 0 % 2 ^ 48 := by
    have s (x : Int) := Int.emod_add_mul_ediv x (2 ^ 48)
    simp only [d0]
    exact ⟨n + a + b - U * (a / 2 ^ 48) - V * (b / 2 ^ 48) - J * (m / 2 ^ 48) - U * (a % 2 ^ 48) / 2 ^ 48 - V * (b % 2 ^ 48) / 2 ^ 48 - J * (m % 2 ^ 48) / 2 ^ 48, by
      linear_combination s (U * (a % 2 ^ 48)) + s (V * (b % 2 ^ 48)) + s (J * (m % 2 ^ 48)) - hn + U * s a + V * s b + J * s m⟩
  rw [e, chain_spec hF hu hv hj ha hb hm hn 11 0 _ _ rfl (by rw [abs_le]; omega) (by simp only [sofar, Nat.mul_zero, pow_zero, Int.emod_one]; omega)
    fun i hi => by rw [Nat.zero_add] at hi ⊢; interval_cases i <;> exact ⟨rfl, rfl, rfl⟩, hG]
  have f (w : W) : fill.eval F [w] = [upW (sar (upW w 12 52) 63) 4 60] := by kernel_rfl
  have : upW (limbOf n 10) 12 52 = word (2 ^ 16 * digit n 10) := by
    have := word_toNat (limbOf n 10).toNat; have a := word_toNat (16 * digit n 10); have b := word_toNat (2 ^ 16 * digit n 10); have := digit_lt n 10
    apply BitVec.eq_of_toNat_eq
    rw [upW, c2_toNat _ _ _ _ (by omega), show limbOf n 10 = word (16 * digit n 10) from rfl, show (0 : W).toNat = 0 from rfl]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at a b
    omega
  have top : sar (word (2 ^ 16 * digit n 10)) 63 = word (n / 2 ^ 528) := by
    rw [abs_lt] at bn
    unfold digit
    by_cases c : 0 ≤ n
    · rw [sar_63_nonneg (by omega) (by omega)]; congr 1; omega
    · rw [sar_63_high (by omega) (by omega)]; congr 1; omega
  rw [show ((List.range' 0 11).map (limbOf n)).getD 10 0 = limbOf n 10 from rfl, f, this, top, up4]; rfl

theorem begin_spec (F : Calls) {a b u v i : W} {α β U V : Int} (hu : (u.toNat : Int) = U ∧ U < 2 ^ 50) (hv : (v.toNat : Int) = V ∧ V < 2 ^ 50) (la : Low a α) (lb : Low b β) :
    begin.eval F [a, b, u, v, i] = [word ((U * α + V * β) * i.toNat % 2 ^ 48), word ((U * α % 2 ^ 48 + V * β % 2 ^ 48 + 2 ^ 48 - 1) / 2 ^ 48)] := by
  have e : begin.eval F [a, b, u, v, i] = [c1 (lo (lo a u + lo b v) i) 4 60, c1 (lo a u + lo b v + word (2 ^ 52 - 1)) 52 12] := by kernel_rfl
  rw [e, (halves la hu.1 hu.2).1, (halves lb hv.1 hv.2).1, word_add, word_add]
  have w := word_toNat (16 * (U * α % 2 ^ 48) + 16 * (V * β % 2 ^ 48))
  rw [lo_eq (α := (U * α + V * β) % 2 ^ 48) (by unfold Low; omega), show (i.toNat : Int) * ((U * α + V * β) % 2 ^ 48) % 2 ^ 48 = (U * α + V * β) * i.toNat % 2 ^ 48 by
    rw [mul_comm, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]]
  generalize (U * α + V * β) * i.toNat = z, U * α = x, V * β = y
  rw [c1_word (by omega) (by omega) rfl, c1_word (by omega) (by omega) rfl]
  congr 1; swap; congr 1
  all_goals congr 1; omega

end NistP.GoSmall.Asm.Divide
