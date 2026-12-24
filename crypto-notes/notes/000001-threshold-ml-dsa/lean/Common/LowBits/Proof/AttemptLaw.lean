import Common.LowBits.Proof.Chance
import Common.Regularity.Proof.CellsPieces
import Common.Regularity.Proof.Ring
/-! # One attempt under a fixed hash function, as a function of the nonce -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity Regularity.Ring
open scoped BigOperators
variable {n : ℕ}

theorem ev_elt_scale {x : Fq} (hx : x ^ 256 = -1) (c : Fin 256 → ℤ) (v : Vec n Fq) (j : Fin n) :
    ev x (elt (scale c v) j) = ev x (fun k => (c k : Fq)) * ev x (elt v j) := by
  have : elt (scale c v) j = fun k => ringMul (fun k => (c k : Fq)) v j k := by
    funext k; simp only [elt, scale, divNat_pair, modNat_pair]
  rw [this, ev_ringMul hx]
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 5 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine ext_ev fun j i => ?_
  simp only [ev_elt_app (rt_pow i), ev_elt_scale (rt_pow i), mul_sum, mul_left_comm]
theorem scale_add {S : Type} [CommRing S] (c : Fin 256 → ℤ) (v w : Vec n S) :
    scale c (v + w) = scale c v + scale c w := by
  funext k; simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]

variable (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes)
/-- The commitment hash at the high bits `a`. -/
def ctAt (a : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode a))
/-- The challenge at the high bits `a`. -/
def cAt (a : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (ctAt H mu a))
/-- `c s₁`, `c s₂` and `c t₀`. -/
def e1 (a : Vec 6 (ZMod 16)) : Vec 5 Fq := scale (cAt H mu a) (modq s.1)
def e2 (a : Vec 6 (ZMod 16)) : Vec 6 Fq := scale (cAt H mu a) (modq s.2)
def e0 (a : Vec 6 (ZMod 16)) : Vec 6 Fq := scale (cAt H mu a) (modq (low (image A s)))
/-- The signature that the nonce `y` gives if it passes. -/
def sigOf (y : Vec 5 Fq) : Sig :=
  let a := highBits (A.app y)
  ⟨ctAt H mu a, y + e1 H s mu a, makeHint (-e0 H A s mu a) (A.app y - e2 H s mu a + e0 H A s mu a)⟩
/-- The signer's tests. -/
def Passes (y : Vec 5 Fq) : Prop :=
  let a := highBits (A.app y)
  size (centred (y + e1 H s mu a)) < 524288 - 196 ∧ size (lowBits (A.app y - e2 H s mu a)) < 261888 - 196 ∧
    size (centred (e0 H A s mu a)) < 261888 ∧ weight (sigOf H A s mu y).h ≤ 55
def outcome (y : Vec 5 Fq) : Option Sig := if Passes H A s mu y then some (sigOf H A s mu y) else none

theorem attemptLaw_eq : attemptLaw H A s mu =
    (boxInt 5 (-524287) 1048575).bind fun y => PMF.pure (outcome H A s mu (modq y)) := by
  simp only [attemptLaw, run, Stock.attempt, challengeOf, still, bind, pure, sample, Prog.bind, fixed]
  refine congrArg _ (funext fun y => congrArg _ ?_)
  by_cases h : Passes H A s mu (modq y)
  · rw [outcome, if_pos h]
    simp only [Passes, sigOf, e0, e1, e2, cAt, ctAt] at h ⊢
    rw [if_pos h]
  · rw [outcome, if_neg h]
    simp only [Passes, sigOf, e0, e1, e2, cAt, ctAt] at h
    rw [if_neg h]

/-- The range of the nonce. -/
def nonce : Finset (Vec 5 Fq) := Fintype.piFinset fun _ => span (-524287) 1048576

/-- A mean over vectors of indices is a mean over the vectors of their images. -/
theorem expect_pi {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {φ : α → β} (hφ : Function.Injective φ)
    {S : Finset β} (hS : ∀ x, x ∈ S ↔ ∃ a, φ a = x) (F : (ι → β) → ℝ) :
    𝔼 v : ι → α, F (fun i => φ (v i)) = 𝔼 y ∈ Fintype.piFinset fun _ => S, F y := by
  refine expect_nbij (fun v i => φ (v i)) (fun v _ => ?_) (fun _ _ => rfl) (fun v _ v' _ h => ?_) fun y hy => ?_
  · exact Fintype.mem_piFinset.2 fun i => (hS _).2 ⟨_, rfl⟩
  · exact funext fun i => hφ (congrFun h i)
  · choose v hv using fun i => (hS _).1 (Fintype.mem_piFinset.1 hy i)
    exact ⟨v, by simp, funext hv⟩

/-- The indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_range (p : Prop) : 0 ≤ ind p ∧ ind p ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_mono {p p' : Prop} (h : p → p') : ind p ≤ ind p' := by
  unfold ind; split_ifs with a b <;> simp_all

theorem chance_attempt (E : Option Sig → Prop) :
    chance (attemptLaw H A s mu) E = 𝔼 y ∈ nonce, ind (E (outcome H A s mu y)) := by
  have e : boxInt 5 (-524287) 1048575 =
      (unif (Vec 5 (Fin (1048575 + 1)))).map fun v i => (-524287 : ℤ) + (v i).val := rfl
  rw [attemptLaw_eq, e, PMF.bind_map, chance_unif_bind]
  simp only [Function.comp, chance_pure]
  refine expect_pi (φ := fun j : Fin (1048575 + 1) => ((-524287 + j.val : ℤ) : Fq)) (fun i j h => ?_) (fun x => ?_)
    fun y => ind (E (outcome H A s mu y))
  · exact Fin.ext (span_injOn (-524287) (n := 1048576) (by norm_num [q]) (mem_range.2 i.2) (mem_range.2 j.2) h)
  · simp only [span, mem_image, mem_range]
    exact ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j, j.2, e⟩⟩

/-- UseHint returns the high bits of a value that passes the test on low bits. -/
theorem useHint_hint {r : Fq} {e : ℤ} (hr : |lo r| < 261888 - 196) (he : |e| ≤ 200704) :
    useHint (hint (-e) (r + e)) (r + e) = hi r := by
  obtain ⟨l0, l1⟩ := abs_lt.1 hr
  obtain ⟨f0, f1⟩ := abs_le.1 he
  rw [hint, add_neg_cancel_right]
  by_cases c : hi (r + e) = hi r
  · rw [decide_eq_false (not_not.2 c)]; exact c
  · have u : useHint true (r + e) = if 0 < lo (r + e) then hi (r + e) + 1 else hi (r + e) - 1 := by
      simp only [useHint_form, hi, lo, if_true, Bool.false_eq_true, if_false]
    rw [decide_eq_true c, u]
    obtain ⟨h, h0, h1, hh, hv, m0, m1⟩ := parts (r + e)
    obtain ⟨g, g0, g1, gg, gv, -⟩ := parts r
    have hc : (((r + (e : Fq)).val : ℤ) : Fq) = ((((r.val : ℕ) : ℤ) + e : ℤ) : Fq) := by simp
    obtain ⟨k, hk⟩ := dvd_of_cast hc
    have ne : h ≠ g := fun x => c (by rw [hh, gg, x])
    have r0 : ((r + (e : Fq)).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (r + (e : Fq))
    have r1 : ((r.val : ℕ) : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
    have hk' : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rw [hh, gg]
    split_ifs with p
    · rw [← Int.cast_one, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
      rcases hk' with rfl | rfl | rfl <;> omega
    · rw [← Int.cast_one, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
      rcases hk' with rfl | rfl | rfl <;> omega

variable {H A s mu}
theorem Passes.low {y : Vec 5 Fq} (h : Passes H A s mu y) (k) :
    |lo ((A.app y - e2 H s mu (highBits (A.app y))) k)| < 261888 - 196 := by
  have := (size_lt_iff (by norm_num)).1 h.2.1 k
  rw [lowBits_apply] at this
  rw [Int.abs_eq_natAbs]
  omega

/-- The row of a signature shows the low bits of `w - c s₂` beside `c t₀`. -/
theorem Passes.row {y : Vec 5 Fq} (h : Passes H A s mu y) (k) :
    (rowOf H A s (sigOf H A s mu y)).u k - scale (rowOf H A s (sigOf H A s mu y)).c (Common.low (image A s)) k =
      lo ((A.app y - e2 H s mu (highBits (A.app y))) k) := by
  have hl := h.low k
  set a := highBits (A.app y) with ha
  set r := A.app y - e2 H s mu a with hr
  have he : e0 H A s mu a k = ((scale (cAt H mu a) (Common.low (image A s)) k : ℤ) : Fq) := by
    rw [e0, scale_modq]; rfl
  have hb : |scale (cAt H mu a) (Common.low (image A s)) k| ≤ 200704 := abs_scale_low _ _ k
  have hv : A.app (y + e1 H s mu a) - scale (cAt H mu a) (scaleUp (high (image A s))) = r + e0 H A s mu a := by
    have t := congrArg (scale (cAt H mu a)) (scaleUp_add_low (image A s))
    rw [scale_add] at t
    nth_rewrite 3 [image] at t
    rw [scale_add, ← app_scale] at t
    rw [app_add, hr, e0, e1, e2]
    linear_combination -t
  have hc : (rowOf H A s (sigOf H A s mu y)).c = cAt H mu a := by
    simp only [rowOf, Row.of, sigOf, cAt, ha]
  have hu : (rowOf H A s (sigOf H A s mu y)).u k = ((r + e0 H A s mu a) k - 523776 *
      (useHint (hint (-e0 H A s mu a k) ((r + e0 H A s mu a) k)) ((r + e0 H A s mu a) k)).val : Fq).valMinAbs := by
    rw [← hv]
    simp only [rowOf, Row.of, centred, sigOf, makeHint_apply, Pi.neg_apply]
    rw [← ha, ← hr, ← hv]
    rfl
  rw [hu, hc, Pi.add_apply, he, useHint_hint hl hb]
  obtain ⟨l0, l1⟩ := abs_lt.1 hl
  obtain ⟨f0, f1⟩ := abs_le.1 hb
  rw [centred_of (m := lo (r k) + scale (cAt H mu a) (Common.low (image A s)) k) _ (by omega) (by omega)]
  · ring
  · push_cast
    linear_combination hi_lo (r k)

theorem sound : Sound := by
  intro H A s mu σ _ hσ k
  rw [attemptLaw_eq, PMF.mem_support_bind_iff] at hσ
  obtain ⟨y, -, hy⟩ := hσ
  rw [PMF.mem_support_pure_iff, outcome] at hy
  split_ifs at hy with h
  obtain rfl := Option.some.inj hy
  rw [h.row k]
  have := h.low k
  omega
end Common.LowBits
