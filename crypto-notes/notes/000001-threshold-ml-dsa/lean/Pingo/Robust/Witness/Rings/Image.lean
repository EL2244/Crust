import Pingo.Robust.Proof.Rings.Blinds
import Pingo.Robust.Witness.Owner.Ties
import LargeTables.Proof.Rings.Check

/-! # The test of the image: the Galois ring with its places, the numbers of the design, and what fails without a condition -/
noncomputable section
namespace Pingo.Robust.Witness.Rings
open Finset Function Classical Common Seeds Module Proof.Owner Proof.Rings Witness.Owner
open scoped Polynomial ENNReal

/-! ## The ring and its places -/

/-- A Galois ring of degree `w` over the integers modulo `2¹⁰`: a finite local ring of this characteristic, whose reduction modulo 2 is the field with `2 ^ w` elements. -/
structure Galois (w : ℕ) where
  R : Type
  [ring : CommRing R] [isLocal : IsLocalRing R] [fin : Fintype R] [char : CharP R (2 ^ 10)]
  card : Fintype.card R = (2 ^ 10) ^ w
  red : R →+* GaloisField 2 w
  onto : Surjective red
  ker : ∀ y, red y = 0 → ((2 : ℕ) : R) ∣ y
attribute [instance] Galois.ring Galois.isLocal Galois.fin Galois.char

lemma two_nilpotent (A : Type) [CommRing A] [CharP A (2 ^ 10)] : IsNilpotent ((2 : ℕ) : A) :=
  ⟨10, by rw [← Nat.cast_pow, CharP.cast_eq_zero]⟩

lemma exists_over {A K : Type} [CommRing A] [Fintype A] [CharP A (2 ^ 10)] [Field K] [Finite K] (red : A →+* K) (onto : Surjective red)
    (ker : ∀ y, red y = 0 → ((2 : ℕ) : A) ∣ y) (w : ℕ) [Algebra K (GaloisField 2 w)] {v : ℕ} (hv : Fintype.card A = (2 ^ 10) ^ v)
    (hw : v * finrank K (GaloisField 2 w) = w) : ∃ (G : Galois w) (φ : A →+* G.R), Injective φ := by
  obtain ⟨g, red', hm, hd, onto', ker'⟩ := LargeTables.Proof.exists_step red onto ker (GaloisField 2 w)
  let b := (AdjoinRoot.powerBasis' hm).basis
  have pos : 0 < (AdjoinRoot.powerBasis' hm).dim := by rw [AdjoinRoot.powerBasis'_dim, hd]; exact finrank_pos
  have inj : Injective (algebraMap A (AdjoinRoot g)) := LeftInverse.injective (g := fun y => b.repr y ⟨0, pos⟩)
    (SeedEngine.Witness.repr_algebraMap b (by simp [b, PowerBasis.basis_eq_pow]))
  have : CharP (AdjoinRoot g) (2 ^ 10) := charP_of_injective_algebraMap inj _
  have := LargeTables.Proof.local_of_red red' onto' ker' (two_nilpotent _)
  have : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  exact ⟨⟨AdjoinRoot g, by rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hd, hv,
    ← pow_mul, hw], red', onto', ker'⟩, _, inj⟩

lemma exists_galois (w : ℕ) (hw : w ≠ 0) : Nonempty (Galois w) :=
  let ⟨G, _⟩ := exists_over (A := ZMod (2 ^ 10)) (ZMod.castHom (dvd_pow_self 2 (by norm_num)) (ZMod 2)) (ZMod.castHom_surjective _)
    (fun y h => by
      rw [← ZMod.natCast_zmod_val y] at h ⊢
      exact Nat.cast_dvd_cast ((ZMod.natCast_eq_zero_iff _ _).1 (by rwa [map_natCast] at h))) w (v := 1) (by simp)
    (by rw [GaloisField.finrank 2 hw, one_mul])
  ⟨G⟩

lemma Galois.residues {w : ℕ} (G : Galois w) (hw : w ≠ 0) : Nat.card (IsLocalRing.ResidueField G.R) = 2 ^ w :=
  (SeedEngine.Witness.residues_of_onto G.red G.onto).trans (GaloisField.card 2 w hw)

lemma Galois.perResidue_eq (G : Galois 130) : perResidue G.R = 1 / 2 ^ 130 := by rw [perResidue, G.residues (by norm_num)]; norm_num

/-- A local ring has places for fewer parties than its residue field has elements. -/
lemma exists_spots (R : Type) [CommRing R] [IsLocalRing R] {n : ℕ} (h : n < Nat.card (IsLocalRing.ResidueField R)) : Nonempty (Spots n R) := by
  have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (IsLocalRing.ResidueField R)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ (IsLocalRing.ResidueField R)ˣ) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_units, ← Nat.card_eq_fintype_card]; omega)
  choose up hup using IsLocalRing.residue_surjective (R := R)
  refine ⟨fun j => ((IsLocalRing.residue_ne_zero_iff_isUnit (up (e j))).1 (by rw [hup]; exact Units.ne_zero _)).unit, fun i j ne => ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, IsUnit.unit_spec, IsUnit.unit_spec, hup, hup, sub_ne_zero]
  exact fun c => ne (e.injective (Units.ext c))

/-- **The ring of the design exists, with its places.** A Galois ring of degree 130 holds one of degree 5, which has 31 places, and their images are places of the large ring.
Its residue field has `2¹³⁰` elements. -/
theorem galois_places : ∃ (G₅ : Galois 5) (G : Galois 130) (φ : G₅.R →+* G.R) (π₅ : Spots 31 G₅.R) (π : Spots 31 G.R),
    Injective φ ∧ (∀ j, (π.x j : G.R) = φ (π₅.x j)) ∧ perResidue G.R = 1 / 2 ^ 130 := by
  obtain ⟨G₅⟩ := exists_galois 5 (by norm_num)
  obtain ⟨ι⟩ := SeedEngine.Witness.exists_embedding 2 5 130 (by norm_num)
  let := ι.toAlgebra
  have : IsScalarTower (ZMod 2) (GaloisField 2 5) (GaloisField 2 130) := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  obtain ⟨G, φ, h⟩ := exists_over G₅.red G₅.onto G₅.ker 130 G₅.card (by
    simpa only [GaloisField.finrank 2 (by norm_num : 5 ≠ 0), GaloisField.finrank 2 (by norm_num : 130 ≠ 0)] using
      finrank_mul_finrank (ZMod 2) (GaloisField 2 5) (GaloisField 2 130))
  obtain ⟨π⟩ := exists_spots G₅.R (n := 31) (by rw [G₅.residues (by norm_num)]; norm_num)
  exact ⟨G₅, G, φ, π, ⟨fun j => Units.map φ (π.x j), fun i j ne => by simpa using (π.apart i j ne).map φ⟩, h, fun _ => rfl, G.perResidue_eq⟩

/-- **Places for 25 parties** exist in each such ring and in the field with `q⁸` elements, whose residue field is the field itself. -/
theorem places (G : Galois 130) : Nonempty (Spots 25 G.R) ∧ (∃ π : Spots 25 Ext, ∀ j, (π.x j : Ext) = parties.x j) ∧ perResidue Ext = 1 / q ^ 8 := by
  refine ⟨exists_spots _ (by rw [G.residues (by norm_num)]; norm_num),
    ⟨⟨fun j => .mk0 _ (parties.ne j), fun i j ne => (sub_ne_zero.2 fun e => ne (parties.inj e)).isUnit⟩, fun _ => rfl⟩, ?_⟩
  rw [perResidue, ← one_div]
  congr 1
  exact_mod_cast (SeedEngine.Witness.residues_of_onto (RingHom.id Ext) surjective_id).trans (GaloisField.card q 8 (by norm_num))

/-- **The extension is needed.** The integers modulo `2¹⁰` have no two places. -/
theorem no_places (n : ℕ) (π : Spots n (ZMod (2 ^ 10))) : n ≤ 1 := by
  by_contra h
  let φ : ZMod (2 ^ 10) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by norm_num)) _
  have one : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  have := ((π.apart ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)).map φ).ne_zero
  rw [map_sub, one _ ((π.x _).isUnit.map φ).ne_zero, one _ ((π.x _).isUnit.map φ).ne_zero] at this
  exact this (sub_self _)

/-! ## The games and their numbers -/
variable {W V R ι : Type} [CommRing R] [Fintype ι] {n d N : ℕ}

/-- The equation of `RingBlinds` at any units `x` as places. -/
def BlindsAt [Fintype R] (x : Fin n → Rˣ) (C : Finset (Fin n)) (p : Fin n) (known : Sets n d → R) : Prop :=
  let at' (t : Sets n d → R) : R[X] := ∑ U, .C (if p ∈ U.1 then 0 else t U) * ∏ u ∈ U.1, (1 - .C ((x u)⁻¹ : Rˣ).val * .X)
  (unif (Sets n d → R)).map (fun t (k : Fin (d + 1)) => (at' fun U => if C ⊆ U.1 then t U else known U).coeff k) =
    given (unif (Fin (d + 1) → R)) fun a => ∀ j ∈ C, ∑ k, a k * (x j : R) ^ k.val = (at' known).eval (x j : R)

/-- The game of `RingSound` at any places `x`, won if the value is false and `K` places pass. The claim has `K = d + 1`. -/
def game (x : Fin n → R) (Δ Γ : W → R[X]) (K : ℕ) (A : Prog (W × R) (fun _ => R) (W × R × (Fin d → R))) : Prog (W × R) (fun _ => R) Prop := do
  let (w, g, a) ← A; let χ ← call (w, g)
  pure ((Δ w).eval 0 ≠ 0 ∧ K ≤ #{j | ∑ k, a k * x j ^ (k.val + 1) = χ * (Δ w).eval (x j) + (Γ w).eval (x j) - g})

/-- The game of `Imaged`, where party `i` is tested on the sketches `read ψ i`. The claim has one list for all parties. -/
def images {Ψ : Type} (gap : V → Fin N → ι → R) (cover : V → Fin N → R) (sketch : V → Fin N → Fin N → R) (sent : V → (ι → R) → Fin N → R)
    (read : Ψ → Fin N → Fin N → Fin N → R) (A : Prog (V ⊕ V × Fin N × R × R) (Two (fun _ => ι → R) fun _ => R) (V × Ψ × (Fin N → R))) :
    Prog (V ⊕ V × Fin N × R × R) (Two (fun _ => ι → R) fun _ => R) Prop := do
  let (v, ψ, g) ← A; let ω ← call (R := Two (fun _ => ι → R) fun _ => R) (.inl v)
  let ϑ ← each N fun i => call (R := Two (fun _ => ι → R) fun _ => R) (.inr (v, i, g i, sent v ω i + pads univ (read ψ i) i))
  pure ((∀ i, ∑ t, ω t * gap v i t + pads univ (read ψ i + sketch v) i + ϑ i * (cover v i - g i) = 0) ∧ ∑ i, gap v i ≠ 0)
/-- Its two random oracles. -/
def weights (V R ι : Type) [CommRing R] [Fintype R] [Fintype ι] (N : ℕ) : Env (V ⊕ V × Fin N × R × R) (Two (fun _ => ι → R) fun _ => R) :=
  .random fun | .inl _ => unif _ | .inr _ => unif R

theorem blinds_at {w : ℕ} (G : Galois w) (π : Spots n G.R) (C : Finset (Fin n)) (p : Fin n) (known : Sets n d → G.R) (hp : p ∉ C) (hC : #C ≤ d)
    (hn : d + 2 ≤ n) : BlindsAt π.x C p known := ringBlinds n d _ π C p known hp hC hn
/-- **Lemma B over the Galois ring**, for 25 parties at degree 16 with at most eight corrupt. -/
theorem blinds_galois (G : Galois 130) (π : Spots 25 G.R) (C : Finset (Fin 25)) (hC : #C ≤ 8) (p : Fin 25) (hp : p ∉ C) (known : Sets 25 16 → G.R) :
    BlindsAt π.x C p known :=
  blinds_at G π C p known hp (by omega) (by norm_num)

/-- **Soundness over the Galois ring.** Seventeen of 25 places pass on a false value with chance at most `(k + 1) 2⁻¹³⁰` after `k` calls. -/
theorem sound_galois (G : Galois 130) (π : Spots 25 G.R) (Δ Γ : W → G.R[X]) (low : ∀ w, (Δ w).degree ≤ 16 ∧ (Γ w).degree ≤ 16) (A) (k : ℕ)
    (h : Law.Calls (fun _ => true) A k) : (Env.random fun _ => unif G.R).Pr (game (d := 16) (fun j => π.x j) Δ Γ 17 A) ≤ (k + 1) * (1 / 2 ^ 130) :=
  G.perResidue_eq ▸ ringSound 25 16 W _ π Δ Γ A k low h

/-- **The contributions of 25 parties**: `(k + 26) 2⁻¹³⁰` over the Galois ring, which is at most `k 2⁻¹²⁸` from nine calls on. -/
theorem imaged_galois (G : Galois 130) (gap : V → Fin 25 → ι → G.R) (cover sketch sent A) (k : ℕ) (h : Law.Calls (fun _ => true) A k) :
    (weights V G.R ι 25).Pr (images gap cover sketch sent (fun ψ _ => ψ) A) ≤ (k + 26) / 2 ^ 130 ∧ (9 ≤ k → (k + 26 : ℝ) / 2 ^ 130 ≤ k / 2 ^ 128) := by
  refine ⟨(imaged V _ ι 25 gap cover sketch sent A k h).trans_eq (by rw [G.perResidue_eq]; push_cast; ring), fun hk => ?_⟩
  have : (9 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The same over the field with `q⁸` elements**: `(k + 26)/q⁸`. -/
theorem imaged_ext (gap : V → Fin 25 → ι → Ext) (cover sketch sent A) (k : ℕ) (h : Law.Calls (fun _ => true) A k) :
    (weights V Ext ι 25).Pr (images gap cover sketch sent (fun ψ _ => ψ) A) ≤ (k + 26) / q ^ 8 := by
  obtain ⟨G⟩ := exists_galois 130 (by norm_num)
  exact (imaged V _ ι 25 gap cover sketch sent A k h).trans_eq (by rw [(places G).2.2]; push_cast; ring)

/-- **True contributions exist** for any pair masks `M`, covers and masks of sketches. Their gaps sum to zero, and all values are zero on the true sketches. -/
theorem true_images (π : Spots N R) (M : Fin N → Fin N → ι → R) (r : Fin N → Fin N → R) (cover : Fin N → R) : ∑ i, -pads univ M i = 0 ∧ ∀ (ω : ι → R) (ϑ : R) i,
    ∑ t, ω t * (-pads univ M i) t + pads univ ((fun j l => ∑ t, ω t * M j l t - r j l) + r) i + ϑ * (cover i - cover i) = 0 :=
  ⟨by simp [Seeds.Proof.sum_pads], fun ω ϑ i => (ringTrue N 0 R ι π).2.2 M r ω _ ϑ i⟩

/-- **Only the sum is bound.** Two false contributions that cancel pass for all weights, with a sketch that is chosen after the weights. -/
theorem false_pair_passes (u ω : ι → R) (r : Fin 2 → Fin 2 → R) (c ϑ : Fin 2 → R) (i : Fin 2) :
    ∑ t, ω t * (![u, -u] i) t + pads univ ((fun j l => -∑ t, ω t * u t - r j l) + r) i + ϑ i * (c i - c i) = 0 := by
  fin_cases i <;> simp [pads, Fin.sum_univ_two]

/-! ## False values that pass with no call -/

/-- A uniform element is no unit with chance one over the size of the residue field. -/
lemma mean_nonunit [IsLocalRing R] [Fintype R] : mean (unif R) (fun a => ind (¬ IsUnit a)) = .ofReal (perResidue R) := by
  have : Fintype (IsLocalRing.ResidueField R) := .ofSurjective _ IsLocalRing.residue_surjective
  have e : (unif R).map (IsLocalRing.residue R) = given (unif _) fun _ => True := eq_given_of_shift (fun _ _ => trivial) fun x y _ _ => by
    obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (y - x)
    conv_rhs => rw [← unif_map_equiv (Equiv.addRight c)]
    simp only [PMF.map_comp, comp_def, Equiv.coe_addRight, map_add, hc]
  simp only [← IsLocalRing.residue_ne_zero_iff_isUnit, not_not]
  rw [← mean_map (unif R) (IsLocalRing.residue R) fun b => ind (b = 0), e, mean_ind_eq, ofReal_perResidue, Nat.card_eq_fintype_card]
  simp [given, ENNReal.mul_inv_cancel]

lemma Galois.top_mul {w : ℕ} (G : Galois w) (a : G.R) : a * 2 ^ 9 = 0 ↔ ¬ IsUnit a := by
  have z (k : ℕ) : (2 : G.R) ^ k = 0 ↔ 2 ^ 10 ∣ 2 ^ k := by rw [← CharP.cast_eq_zero_iff G.R]; simp
  refine ⟨fun h u => absurd ((z 9).1 (u.mul_right_eq_zero.1 h)) (by norm_num), fun h => ?_⟩
  obtain ⟨b, rfl⟩ := (LargeTables.Proof.small_of_red G.red G.onto G.ker (two_nilpotent _) a).1 h
  linear_combination b * (z 10).2 dvd_rfl

lemma Galois.top_ne {w : ℕ} (G : Galois w) : (2 : G.R) ^ 9 ≠ 0 := fun h => (G.top_mul 1).1 (by rw [h, mul_zero]) isUnit_one

/-- **The bound of `RingSound` is reached, and the size of the ring is not the bound.** An owner with the false value `2⁹` passes at all places with chance `2⁻¹³⁰` and no call,
in a ring of `2¹³⁰⁰` elements. -/
theorem sound_reached (G : Galois 130) (x : Fin 25 → G.R) :
    (Env.random fun _ => unif G.R).Pr (game (d := 16) x (fun _ : Unit => .C (2 ^ 9)) 0 17 (pure ((), 0, 0))) = 1 / 2 ^ 130 ∧ Fintype.card G.R = 2 ^ 1300 := by
  refine ⟨?_, by rw [G.card, ← pow_mul]⟩
  rw [Env.pr_eq_mean, ← G.perResidue_eq, ← ENNReal.toReal_ofReal (r := perResidue G.R) (inv_nonneg.2 (Nat.cast_nonneg _)), ← mean_nonunit]
  refine congrArg _ ((mean_pure _ _).trans ((mean_lawWith_call_seq ..).trans ?_))
  refine (congrArg (mean · _) (ro_none _ rfl)).trans ((mean_map ..).trans ?_)
  refine mean_congr _ fun χ _ => (mean_pure _ _).trans (ind_congr ?_)
  rw [← G.top_mul]
  by_cases e : χ * 2 ^ 9 = 0 <;> simp [e, eq_comm (a := (0 : G.R)), G.top_ne]

/-- **The event of `Imaged` can occur.** A party whose contribution is off by `2⁹` in one place passes with chance `2⁻¹³⁰` and no call. -/
theorem false_image_passes (G : Galois 130) (a : Fin N) (s : ι) :
    (weights Unit G.R ι N).Pr (images (fun _ => Pi.single a (Pi.single s (2 ^ 9))) 0 0 0 (fun ψ _ => ψ) (pure ((), 0, 0))) = 1 / 2 ^ 130 := by
  rw [Env.pr_eq_mean, ← G.perResidue_eq, ← ENNReal.toReal_ofReal (r := perResidue G.R) (inv_nonneg.2 (Nat.cast_nonneg _)), ← mean_nonunit]
  refine congrArg _ ((mean_pure _ _).trans ((mean_lawWith_call_seq ..).trans ?_))
  refine (congrArg (mean · _) (ro_none _ rfl)).trans ((mean_map ..).trans ?_)
  rw [show mean (unif G.R) (fun a => ind (¬ IsUnit a)) = mean (unif (ι → G.R)) fun ω => ind (¬ IsUnit (ω s)) by
    rw [unif_eq_pi, mean_pi_last _ s]; simp only [update_self, mean_const]]
  refine mean_congr _ fun ω _ => (mean_lawWith_seq ..).trans ((mean_congr _ fun ϑ _ => ?_).trans (mean_const _ _))
  refine (mean_pure _ _).trans (ind_congr ?_)
  rw [← G.top_mul]
  simp [Pi.single_apply, ite_apply, Seeds.Proof.pads_zero, G.top_ne]

/-! ## Controls -/

/-- **Control: places whose differences are no units do not bind the owner.** If `c ≠ 0` kills `1 - x` for each place `x`, the false value `c (1 - X)` passes everywhere with no call. -/
theorem close_places_pass [Fintype R] (x : Fin n → R) {c : R} (hc : c ≠ 0) (h : ∀ j, c * (1 - x j) = 0) :
    (Polynomial.C c * (1 - .X) : R[X]).degree ≤ 1 ∧
    (Env.random fun _ => unif R).Pr (game (d := d) x (fun _ : Unit => .C c * (1 - .X)) 0 n (pure ((), 0, 0))) = 1 := by
  refine ⟨by compute_degree, pr_one fun r hr => ?_⟩
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hy
  obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  simp [hc, h]

/-- **Modulo 4** the places 1 and 3 are distinct units. Both pass on the false value 2 at degree 1 with certainty, where `RingSound` has the bound 1/2. -/
theorem four_passes : let x : Fin 2 → ZMod 4 := ![1, 3]
    Injective x ∧ (∀ j, IsUnit (x j)) ∧ (∃ _ : IsLocalRing (ZMod 4), perResidue (ZMod 4) = 1 / 2) ∧
    (Env.random fun _ => unif (ZMod 4)).Pr (game (d := 1) x (fun _ : Unit => .C 2 * (1 - .X)) 0 2 (pure ((), 0, 0))) = 1 := by
  have := vanishes_four.1
  refine ⟨by decide, by simp only [isUnit_iff_exists_inv]; decide, ⟨this, ?_⟩, (close_places_pass _ (by decide) (by decide)).2⟩
  rw [perResidue, show Nat.card (IsLocalRing.ResidueField (ZMod 4)) = _ from
    SeedEngine.Witness.residues_of_onto (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) (by decide)]
  simp

/-- The odd numbers 1 to 49 as units of a Galois ring. -/
def odd {w : ℕ} (G : Galois w) (j : Fin 25) : G.Rˣ :=
  ((Commute.all _ (j.val : G.R)).isNilpotent_mul_right (two_nilpotent G.R)).isUnit_add_one.unit

lemma odd_injective {w : ℕ} (G : Galois w) : Injective (odd G) := fun i j e => by
  have : ((2 * i.val + 1 : ℕ) : G.R) = (2 * j.val + 1 : ℕ) := by simpa [odd] using congrArg Units.val e
  have := CharP.natCast_injOn_Iio G.R (2 ^ 10) (by simp; omega) (by simp; omega) this
  omega

/-- **Numbers do not serve as places in the Galois ring.** The odd numbers 1 to 49 are distinct units, and all 25 pass on the false value `2⁹` with certainty. -/
theorem odd_places_pass (G : Galois 130) : Injective (odd G) ∧
    (Env.random fun _ => unif G.R).Pr (game (d := 16) (fun j => odd G j) (fun _ : Unit => .C (2 ^ 9) * (1 - .X)) 0 25 (pure ((), 0, 0))) = 1 := by
  refine ⟨odd_injective G, (close_places_pass _ G.top_ne fun j => ?_).2⟩
  have : (2 : G.R) ^ 10 = 0 := by exact_mod_cast CharP.cast_eq_zero G.R (2 ^ 10)
  simp only [odd, IsUnit.unit_spec]
  linear_combination (-j.val : G.R) * this

/-- **Control: Lemma B fails at places whose differences are no units.** If all places are 1 in a quotient of the ring, the coefficients of a value sum to zero there, so they are not
uniform, also with no corrupt place. -/
theorem close_places_show [Fintype R] {K : Type} [CommRing K] [Nontrivial K] (red : R →+* K) (x : Fin n → Rˣ) (h : ∀ j, red (x j) = 1) (p : Fin n)
    (known : Sets n (d + 1) → R) : ¬ BlindsAt x ∅ p known := by
  intro e
  simp only [BlindsAt, empty_subset, if_true] at e
  have m := congrArg (Pi.single 0 1 ∈ ·.support) e
  obtain ⟨t, -, ht⟩ := (PMF.mem_support_map_iff _ _ _).1 (m.mpr (by simp [given]))
  have low : (∑ U : Sets n (d + 1), .C (if p ∈ U.1 then 0 else t U) * ∏ u ∈ U.1, (1 - .C ((x u)⁻¹ : Rˣ).val * .X) : R[X]).natDegree ≤ d + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun U _ => (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    exact (sum_le_card_nsmul _ _ 1 fun u _ => by compute_degree).trans (by simp [U.2])
  have := congrArg red (sum_coeff low 1)
  simp only [one_pow, mul_one] at this
  rw [ht, Fintype.sum_pi_single', map_one] at this
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod, map_sum, map_mul, map_prod] at this
  refine one_ne_zero (this.trans (sum_eq_zero fun U _ => ?_))
  obtain ⟨u, hu⟩ := card_pos.1 ((Nat.succ_pos d).trans_eq U.2.symm)
  have := congrArg red (x u).inv_mul
  rw [map_mul, h, mul_one, map_one] at this
  rw [prod_eq_zero hu (by simp [this]), mul_zero]

/-- **At the odd numbers in the Galois ring**, with 25 places and degree 16. -/
theorem odd_places_show (G : Galois 130) (p : Fin 25) (known : Sets 25 16 → G.R) : ¬ BlindsAt (odd G) ∅ p known :=
  close_places_show G.red _ (fun j => by simp [odd, map_ofNat, CharTwo.two_eq_zero]) p known

/-- **Control: `d` places do not bind the owner**, over any ring. Each false value passes at `d` places after one call. -/
theorem few_spots_pass [Fintype R] (π : Spots n R) (Δ Γ : W → R[X]) (w : W) (hw : (Δ w).eval 0 ≠ 0) (hn : d ≤ n) :
    ∃ A, Law.Calls (fun _ => true) A 1 ∧ (Env.random fun _ => unif R).Pr (game (d := d) (fun j => π.x j) Δ Γ d A) = 1 := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := d) (by simpa using hn)
  have (y : Fin n → R) : ∃ a : Fin d → R, ∀ j ∈ J, ∑ k, a k * (π.x j : R) ^ (k.val + 1) = y j := by
    let g := SeedEngine.Interp.through (fun j => (π.x j : R)) J fun j => y j * ((π.x j)⁻¹ : Rˣ)
    refine ⟨fun k => g.coeff k, fun j hj => ?_⟩
    have e := SeedEngine.Interp.eval_through_node (fun j => (π.x j : R)) J (fun i _ l _ => π.apart i l) (fun j => y j * ((π.x j)⁻¹ : Rˣ)) hj
    rw [Polynomial.eval_eq_sum_range' (n := d) ((SeedEngine.Interp.natDegree_through ..).trans_lt
      (by have := card_pos.2 ⟨j, hj⟩; omega)), sum_range] at e
    simp only [pow_succ, ← mul_assoc, ← sum_mul]
    rw [e, Units.inv_mul_cancel_right]
  choose a ha using fun χ => this fun j => χ * (Δ w).eval (π.x j : R) + (Γ w).eval (π.x j : R) - 0
  refine ⟨call (w, 0) >>= fun χ => pure (w, 0, a χ), ⟨le_rfl, fun _ => trivial⟩, pr_one fun r hr => ?_⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, hx', hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  exact ⟨hw, hJ.ge.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, Witness.Owner.again hx' hy ▸ ha _ j hj⟩)⟩

/-- **Control: each pair needs one sketch.** If each party is tested on a list of sketches of its own, a false contribution passes with certainty after one call. -/
theorem two_sketches_pass [Fintype R] {a b : Fin N} (h : a < b) {c : ι → R} (hc : c ≠ 0) :
    ∃ A, Law.Calls (fun _ => true) A 1 ∧ (weights Unit R ι N).Pr (images (fun _ => Pi.single a c) 0 0 0 id A) = 1 := by
  refine ⟨call (R := Two (fun _ => ι → R) fun _ => R) (.inl ()) >>= fun ω =>
    pure ((), Pi.single a (Pi.single a (Pi.single b (-∑ t, ω t * c t))), 0), ⟨le_rfl, fun _ => trivial⟩, pr_one fun r hr => ?_⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, hx', hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨fun i => ?_, by simpa using hc⟩
  rw [Witness.Owner.again hx' hy]
  by_cases p : i = a
  · subst p
    simp only [id, Pi.single_eq_same, Pi.zero_apply, add_zero, sub_self, mul_zero, pads]
    rw [sum_eq_single b (fun l _ hl => by split_ifs with u v <;> simp [hl, Pi.single_apply, ite_apply, h.ne]) (by simp)]
    simp [h]
  · simp [p, Seeds.Proof.pads_zero]

end Pingo.Robust.Witness.Rings
