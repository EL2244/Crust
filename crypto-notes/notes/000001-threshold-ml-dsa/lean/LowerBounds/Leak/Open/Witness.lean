import LowerBounds.Leak.Open.Main
import LowerBounds.Leak.Witness.Fair
import Common.Tools.Mean
/-! # The premises can be met, and two conditions of the model are needed

A matrix of full column rank exists, so the counts speak of a key. If both nonces are uniform modulo `q`, commitment and
response are uniform under each key. On one coefficient, a signer that answers each nonce on a challenge that it picks in
secret shows short responses that are free of the key. -/
noncomputable section
namespace LowerBounds.Leak.Open.Witness
open Classical Finset Common
open scoped ENNReal
attribute [local irreducible] LowerBounds.Leak.Ball

/-- The matrix with the identity in its first five rows. -/
def tall : Mat := fun i j k => if i.val = j.val ∧ k = 0 then 1 else 0

theorem tall_app (v : Vec 5 Fq) (j : Fin 5) (k : Fin 256) :
    tall.app v (finProdFinEquiv (j.castSucc, k)) = v (finProdFinEquiv (j, k)) := by
  have e1 : (finProdFinEquiv (j.castSucc, k) : Fin (6 * 256)).divNat = j.castSucc :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j.castSucc, k))
  have e2 : (finProdFinEquiv (j.castSucc, k) : Fin (6 * 256)).modNat = k :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j.castSucc, k))
  simp only [Mat.app, e1, e2]
  rw [sum_eq_single j]
  · rw [ringMul, sum_eq_single k]
    · simp [tall]
    · intro e _ he
      have : k - e ≠ 0 := fun h => he (sub_eq_zero.1 h).symm
      simp [tall, this]
    · simp
  · intro j' _ hj
    have : j.val ≠ j'.val := fun h => hj (Fin.ext h.symm)
    simp [ringMul, tall, this]
  · simp

theorem tall_injective : Function.Injective tall.app := fun v w h => funext fun i => by
  obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := 5) (n := 256)).surjective i
  rw [← tall_app v, ← tall_app w, h]

/-- **Witness.** Under the matrix `tall`, an observer of `2^30` sessions at the widths 124,000 and 24,500 finds each key of
size at most 128, but for the chance 1/15. -/
theorem observer (s : Pair) (h1 : size s.1 ≤ 128) (h2 : size s.2 ≤ 128) :
    ((gaussian 124000 24500 (pure 0)).run ballLaw (2 ^ 30) ()).toOuterMeasure
      {L | recover tall (image tall s) (view tall s Prod.fst Prod.snd L) ≠ s} ≤ 1 / 15 :=
  key65 _ _ _ _ _ s (by norm_num) (Or.inl ⟨le_rfl, le_rfl⟩) (by norm_num) tall_injective (h1.trans (by norm_num)) h2

/-- The vector with 49 in its first place. -/
def spike : Vec 6 ℤ := Pi.single 0 49

/-- One value `y + c s` under the key 0, the nonce `spike` and the challenge `1 + X + ⋯ + X^48` has the rounded mean 1 in its
first place. -/
theorem average_spike : average 49 [(Leak.Witness.first, spike + scale Leak.Witness.first 0)] 0 = 1 := by
  have h : scale (conj Leak.Witness.first) spike 0 = 49 := by
    have e0 : (finProdFinEquiv ((0 : Fin 6), (0 : Fin 256)) : Fin (6 * 256)) = 0 := rfl
    have e1 : (0 : Fin (6 * 256)).divNat = 0 := rfl
    have e2 : (0 : Fin (6 * 256)).modNat = 0 := rfl
    rw [scale, ringMul, e1, e2, sum_eq_single 0]
    · simp [e0, spike, conj, Leak.Witness.first]
    · intro e _ he
      have : (finProdFinEquiv ((0 : Fin 6), e) : Fin (6 * 256)) ≠ 0 := fun x =>
        he (Prod.mk.inj (finProdFinEquiv.injective (x.trans e0.symm))).2
      simp [spike, Pi.single_eq_of_ne this]
    · simp
  simp [average, Common.scale_zero, h]

/-- **Control: the hidden part hides.** After one session under the key 0, with the hidden second nonce `spike` and the challenge
`1 + X + ⋯ + X^48`, the attack misses the key, for each matrix and each part of the attacker. -/
theorem one_session (A : Mat) (o : Pair) :
    recover A (image A 0) (view A 0 (fun _ => (0, spike)) (fun _ => o) [((), Leak.Witness.first)]) ≠ 0 := fun h => by
  have h1 : size spike ≤ 49 := size_le_iff.2 fun i => by
    by_cases hi : i = 0
    · simp [hi, spike]
    · simp [spike, Pi.single_eq_of_ne hi]
  have h2 := look_eq A 0 (0, spike) o (S := 0) Leak.Witness.first_mem (size_zero.le) h1 (by norm_num)
  have h3 := congrFun (congrArg Prod.snd h) 0
  simp only [recover, view, List.map_cons, List.map_nil, h2] at h3
  have h4 : (1 : ℤ) = 0 := by
    rw [← average_spike]
    simpa only [Prod.snd_zero, Pi.zero_apply] using h3
  exact one_ne_zero h4

/-- **Control: nonces that wrap.** If both nonces are uniform modulo `q`, the pair of commitment and response is uniform for
each matrix, challenge and key. -/
theorem wrapped (A : Mat) (c : Poly) (s1 : Vec 5 ℤ) :
    (unif (Vec 5 Fq × Vec 6 Fq)).map (fun y => (A.app y.1 + y.2, y.1 + scale c (modq s1))) = unif (Vec 6 Fq × Vec 5 Fq) :=
  unif_map_equiv ⟨fun y => (A.app y.1 + y.2, y.1 + scale c (modq s1)),
    fun m => (m.2 - scale c (modq s1), m.1 - A.app (m.2 - scale c (modq s1))), fun _ => by simp, fun _ => by simp⟩

/-- A fair sign. -/
def sign : PMF ℤ := (unif Bool).map fun b => if b then 1 else -1

/-- The challenges 1 and -1 are both offered for the nonce `y`. The signer with the key `s` picks one, and shows it with the
response. -/
def picked (s y : ℤ) : ℤ × ℤ := let c := -(y * s); (c, y + c * s)

/-- **Control: a secret pick among challenges.** On one coefficient, the key is a sign and the nonce is a fair sign, drawn
apart from the key. Each nonce is answered over the integers. The view is the same under both keys, and the challenge
that it shows is a fair sign. So a challenge that a rule picks from nonce and key can hide the key. -/
theorem picked_hides : sign.map (picked 1) = sign.map (picked (-1)) ∧
    (sign.map (picked (-1))).map Prod.fst = sign := by
  constructor
  · rw [sign, PMF.map_comp, PMF.map_comp]
    conv_rhs => rw [← unif_map_equiv (Equiv.boolNot), PMF.map_comp]
    congr 1
    funext b
    cases b <;> simp [picked]
  · rw [PMF.map_comp, show Prod.fst ∘ picked (-1) = id from funext fun y => by simp [picked], PMF.map_id]

end LowerBounds.Leak.Open.Witness
