import Pingo.Seeds.Proof.Sharing

/-! # Keys and parts as affine forms in the streams of honest groups -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds Lock

variable {W F : Type} {T f : ℕ} [Field F] {π : Places T F}

lemma point_add (p p' : Sets T f → F) (j : Fin T) : π.point (p + p') j = π.point p j + π.point p' j := by
  simp only [Places.point, Pi.add_apply, mul_add, sum_add_distrib]

lemma point_smul (c : F) (p : Sets T f → F) (j : Fin T) : π.point (c • p) j = c * π.point p j := by
  simp only [Places.point, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

lemma point_zero (j : Fin T) : π.point (0 : Sets T f → F) j = 0 := by simp [Places.point]

lemma without_add (i : Fin T) (p p' : Sets T f → F) : without i (p + p') = without i p + without i p' := by
  funext U
  simp only [without, Pi.add_apply]
  split_ifs <;> simp

lemma without_smul (i : Fin T) (c : F) (p : Sets T f → F) : without i (c • p) = c • without i p := by
  funext U
  simp only [without, Pi.smul_apply]
  split_ifs <;> simp

lemma without_zero (i : Fin T) : without i (0 : Sets T f → F) = 0 := by
  funext U
  simp [without]

lemma value_add (p p' : Sets T f → F) : value (p + p') = value p + value p' := by simp [value, sum_add_distrib]

lemma value_smul (c : F) (p : Sets T f → F) : value (c • p) = c * value p := by simp [value, mul_sum]

lemma pads_smul (A : Finset (Fin T)) (c : F) (m : Fin T → Fin T → F) (j : Fin T) : pads A (c • m) j = c * pads A m j := by
  simp only [pads, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun l _ => by split_ifs <;> simp

lemma pads_zero {Γ : Type} [AddCommGroup Γ] (A : Finset (Fin T)) (j : Fin T) : pads A (0 : Fin T → Fin T → Γ) j = 0 := by
  simp [pads]

lemma part_add (i : Fin T) (k k' b b' : Sets T f → F) (m m' : Fin T → Fin T → F) (j : Fin T) (d : F) :
    part π i (k + k') (b + b') (m + m') j d = part π i k b m j d + part π i k' b' m' j d := by
  simp only [part, without_add, point_add, pads_add]
  ring

lemma part_smul (c : F) (i : Fin T) (k b : Sets T f → F) (m : Fin T → Fin T → F) (j : Fin T) (d : F) :
    part π i (c • k) (c • b) (c • m) j d = c * part π i k b m j d := by
  simp only [part, without_smul, point_smul, pads_smul]
  ring

lemma mixSets_add (C : Finset (Fin T)) (k a b : Sets T f → F) : mixSets C k (a + b) = mixSets C k a + mixSets C 0 b := by
  funext U
  simp only [mixSets, Pi.add_apply]
  split_ifs <;> simp

lemma mixSets_smul (C : Finset (Fin T)) (c : F) (a : Sets T f → F) : mixSets C 0 (c • a) = c • mixSets C 0 a := by
  funext U
  simp only [mixSets, Pi.smul_apply]
  split_ifs <;> simp

lemma mixPairs_add {Γ : Type} [AddCommGroup Γ] (C : Finset (Fin T)) (k a b : Fin T → Fin T → Γ) :
    mixPairs C k (a + b) = mixPairs C k a + mixPairs C 0 b := by
  funext j l
  simp only [mixPairs, Pi.add_apply]
  split_ifs <;> simp

lemma mixPairs_smul (C : Finset (Fin T)) (c : F) (a : Fin T → Fin T → F) : mixPairs C 0 (c • a) = c • mixPairs C 0 a := by
  funext j l
  simp only [mixPairs, Pi.smul_apply]
  split_ifs <;> simp

/-- The scene with all known pieces and pads set to zero. -/
def blank (s : Scene π f) : Scene π f := { s with key := 0, blind := 0, pad := 0 }

variable (s : Scene π f) (w : W)

lemma secret_add (t e : Cell W T f → F) : s.secret (t + e) w = s.secret t w + (blank s).secret e w := by
  rw [Scene.secret, Scene.keys, show (fun U => (t + e) (w, .inl U)) = (fun U => t (w, .inl U)) + fun U => e (w, .inl U) from rfl,
    mixSets_add, without_add, value_add]
  rfl

lemma blinds_add (t e : Cell W T f → F) : s.blinds (t + e) w = s.blinds t w + (blank s).blinds e w :=
  mixSets_add _ _ _ _

lemma sends_add (t e : Cell W T f → F) (j : Fin T) : s.sends (t + e) w j = s.sends t w j + (blank s).sends e w j := by
  rw [Scene.sends, show s.keys (t + e) w = s.keys t w + (blank s).keys e w from mixSets_add _ _ _ _, blinds_add,
    show s.pairs (t + e) w = s.pairs t w + (blank s).pairs e w from mixPairs_add _ _ _ _, part_add]
  rfl

/-- The linear part of the key. -/
def keyL : (Cell W T f → F) →ₗ[F] F where
  toFun e := (blank s).secret e w
  map_add' := secret_add (blank s) w
  map_smul' c e := by
    rw [Scene.secret, show (blank s).keys (c • e) w = c • (blank s).keys e w from mixSets_smul _ _ _, without_smul, value_smul]
    rfl

/-- The linear part of the part of signer `j`. -/
def partL (j : Fin T) : (Cell W T f → F) →ₗ[F] F where
  toFun e := (blank s).sends e w j
  map_add' t e := sends_add (blank s) w t e j
  map_smul' c e := by
    rw [Scene.sends, show (blank s).keys (c • e) w = c • (blank s).keys e w from mixSets_smul _ _ _,
      show (blank s).blinds (c • e) w = c • (blank s).blinds e w from mixSets_smul _ _ _,
      show (blank s).pairs (c • e) w = c • (blank s).pairs e w from mixPairs_smul _ _ _, part_smul]
    rfl

lemma secret_eq (t : Cell W T f → F) : s.secret t w = s.secret 0 w + keyL s w t := by
  conv_lhs => rw [← zero_add t, secret_add]
  rfl

lemma sends_eq (t : Cell W T f → F) (j : Fin T) : s.sends t w j = s.sends 0 w j + partL s w j t := by
  conv_lhs => rw [← zero_add t, sends_add]
  rfl

lemma keyL_apply (e : Cell W T f → F) :
    keyL s w e = ∑ U, if Hidden s.corrupt U ∧ s.keeper ∉ U.1 then e (w, .inl U) else 0 := by
  change ∑ U : Sets T f, without s.keeper ((blank s).keys e w) U = _
  refine sum_congr rfl fun U _ => ?_
  simp only [without, Scene.keys, mixSets, blank, Pi.zero_apply]
  by_cases a : Hidden s.corrupt U <;> by_cases b : s.keeper ∈ U.1 <;> simp [a, b]

lemma keyL_corrupt (h : s.keeper ∈ s.corrupt) (e : Cell W T f → F) : keyL s w e = 0 := by
  rw [keyL_apply]
  exact sum_eq_zero fun U _ => if_neg fun c => c.2 (c.1 h)

lemma secret_corrupt (h : s.keeper ∈ s.corrupt) (t : Cell W T f → F) : s.secret t w = value (without s.keeper s.key) :=
  congrArg value (without_congr fun _ hU => if_neg (not_hidden h hU))

lemma blindL_apply (e : Cell W T f → F) :
    value ((blank s).blinds e w) = ∑ U, if Hidden s.corrupt U then e (w, .inr (.inl U)) else 0 := rfl

/-- The linear parts of the honest parts sum to those of `ξ + λ Δ`. -/
lemma sum_partL (hT : 2 * f + 1 ≤ T) (e : Cell W T f → F) :
    ∑ j ∈ s.corruptᶜ, partL s w j e = keyL s w e + value ((blank s).blinds e w) * s.delta := by
  have h := closing W F T f π (blank s) e w hT
  have z : (blank s).term = 0 := by simp [Scene.term, blank, part, without_zero, point_zero, pads_zero]
  rw [z, zero_add] at h
  exact h

/-- On a vector with no key or blind in it, a part reads pads alone. -/
lemma partL_pads (j : Fin T) {e : Cell W T f → F} (hk : ∀ U, e (w, .inl U) = 0) (hb : ∀ U, e (w, .inr (.inl U)) = 0) :
    partL s w j e = pads univ (mixPairs s.corrupt 0 fun a b => e (w, .inr (.inr (a, b)))) j := by
  have a : (blank s).keys e w = 0 := funext fun U => by simp [Scene.keys, mixSets, blank, hk]
  have b : (blank s).blinds e w = 0 := funext fun U => by simp [Scene.blinds, mixSets, blank, hb]
  change part π _ _ _ _ j _ = _
  rw [a, b, part, without_zero, point_zero, zero_mul, add_zero, mul_zero, zero_add]
  rfl

lemma partL_single_other {w' : W} {a b j : Fin T} (h : w' = w → a ≠ j ∧ b ≠ j) :
    partL s w j (Pi.single ((w', .inr (.inr (a, b))) : Cell W T f) 1) = 0 := by
  rw [partL_pads s w j (fun U => Pi.single_eq_of_ne (by simp) _) fun U => Pi.single_eq_of_ne (by simp) _]
  have e : ∀ x y : Fin T, x = j ∨ y = j → (Pi.single ((w', .inr (.inr (a, b))) : Cell W T f) (1 : F) : Cell W T f → F)
      (w, .inr (.inr (x, y))) = 0 := fun x y c => Pi.single_eq_of_ne (by
    intro q
    simp only [Prod.mk.injEq, Sum.inr.injEq] at q
    obtain ⟨rfl, rfl, rfl⟩ := q
    exact c.elim (h rfl).1 (h rfl).2) _
  refine sum_eq_zero fun l _ => ?_
  simp [mixPairs, e j l (.inl rfl), e l j (.inr rfl)]

lemma partL_single_self {a b j : Fin T} (hab : a < b) (ha : a ∉ s.corrupt) (hb : b ∉ s.corrupt) (h : a = j ∨ b = j) :
    partL s w j (Pi.single ((w, .inr (.inr (a, b))) : Cell W T f) 1) ≠ 0 := by
  rw [partL_pads s w j (fun U => Pi.single_eq_of_ne (by simp) _) fun U => Pi.single_eq_of_ne (by simp) _, pads]
  rcases h with rfl | rfl
  · rw [sum_eq_single b]
    · simp [hab, mixPairs, ha, hb]
    · intro l _ hl
      have : ¬ (l = a ∧ a = b) := fun c => hab.ne c.2
      simp [mixPairs, Pi.single_apply, hl, this]
    · simp
  · rw [sum_eq_single a]
    · simp [hab, hab.not_gt, mixPairs, ha, hb]
    · intro l _ hl
      have : ¬ (b = a ∧ l = b) := fun c => hab.ne' c.1
      simp [mixPairs, Pi.single_apply, hl, this]
    · simp

end Pingo.Seeds.Proof
