import Pingo.Seeds.Witness.Lock

/-! # The keys of locks: the blind and the pads are needed

If the blind is known, or if the parts travel with no pads, a false check gives the key of an honest keeper to a program that knows the
check value or its points, as the programs of `Statement.Lock` do. -/
noncomputable section
namespace Pingo.Seeds.Witness
open Finset Function Classical Common Pingo Pingo.Seeds Lock

variable {W F : Type} {T f : ℕ} [Field F] {π : Places T F}

/-- The streams when the pieces of the blind are the fixed values `β`. -/
def fixedBlind (β : Sets T f → F) (t : Cell W T f → F) : Cell W T f → F
  | (_, .inr (.inl U)) => β U
  | c => t c

/-- **Control: a known blind lets a false score pass.** For each scene with an honest keeper and `Δ ≠ 0`, the sum of the honest parts less the
term and the blind times `Δ` is the key, while the simulator rejects this guess, as it does each guess here. -/
theorem known_blind_opens [Fintype F] (hT : 2 * f + 1 ≤ T) (streams : PMF (Cell Unit T f → F)) (β : Sets T f → F) (s : Scene π f)
    (hi : s.keeper ∉ s.corrupt) (h0 : s.delta ≠ 0) :
    let g : F → F := (· - s.term - value (mixSets s.corrupt s.blind β) * s.delta)
    (realOn π f (streams.map (fixedBlind β))).law (opener s g) = .pure true ∧ (simulated Unit π f).law (opener s g) = .pure false := by
  refine ⟨opener_real hT _ _ _ fun t ht => ?_, opener_sim hi h0 _⟩
  obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
  have e : s.blinds (fixedBlind β t) () = mixSets s.corrupt s.blind β := rfl
  rw [e]; ring

lemma point_one (U : Sets T f) (x : F) (j : Fin T) (hj : j ∉ U.1) : π.point (Pi.single U x) j = π.phi U.1 (π.x j) * x := by
  rw [Proof.point_eq, sum_eq_single U (fun V _ h => by simp [Pi.single_eq_of_ne h]) (by simp), Pi.single_eq_same]

lemma mix_single {U : Sets T f} (p : Sets T f → F) : mixSets U.1 0 p = Pi.single U (p U) := funext fun V => by
  by_cases h : V = U
  · subst h; simp [mixSets, Hidden]
  · have : ¬ Hidden U.1 V := fun a => h (Subtype.ext (eq_of_subset_of_card_le a (by rw [U.2, V.2])).symm)
    simp [mixSets, this, Pi.single_eq_of_ne h]

/-- **Control: with no pads two parts give the key.** Let the `f` signers of `U` be corrupt, known pieces zero and all pads zero. Then the parts of two
honest signers with unlike points of the check value, and these two points, give the key of an honest keeper. -/
theorem no_pads_open (U : Sets T f) (i j l : Fin T) (hi : i ∉ U.1) (hj : j ∉ U.1) (hl : l ∉ U.1) (p : Sets T f → F)
    (ne : π.point p j ≠ π.point p l) (t : Cell W T f → F) (w : W) (h0 : ∀ a b, t (w, .inr (.inr (a, b))) = 0) :
    let s := bare π U.1 U.2.le i p
    let y (k : Fin T) := s.sends t w k / (π.weight k * π.phi U.1 (π.x k))
    s.secret t w = (y j * π.point p l - y l * π.point p j) / (π.point p l - π.point p j) := by
  intro s y
  have keys : without i (s.keys t w) = Pi.single U (t (w, .inl U)) := by
    rw [show s.keys t w = _ from mix_single _]
    funext V
    by_cases h : V = U
    · subst h; simp [without, hi]
    · simp [without, Pi.single_eq_of_ne h]
  have pairs : s.pairs t w = 0 := by funext a b; simp [Scene.pairs, mixPairs, h0, s, bare]
  have part' (k : Fin T) (hk : k ∉ U.1) : y k = t (w, .inl U) + t (w, .inr (.inl U)) * π.point p k := by
    have a : π.phi U.1 (π.x k) ≠ 0 :=
      prod_ne_zero_iff.2 fun u hu => div_ne_zero (sub_ne_zero.2 fun e => hk (π.inj e ▸ hu)) (π.ne u)
    have b : π.weight k ≠ 0 :=
      prod_ne_zero_iff.2 fun u hu => div_ne_zero (π.ne u) (sub_ne_zero.2 fun e => (mem_erase.1 hu).1 (π.inj e))
    have c : s.sends t w k = π.weight k * (π.phi U.1 (π.x k) * t (w, .inl U) +
        π.phi U.1 (π.x k) * t (w, .inr (.inl U)) * π.point p k) := by
      rw [Scene.sends, part, show s.keeper = i from rfl, keys, pairs, Proof.pads_zero, add_zero,
        show s.blinds t w = _ from mix_single _, point_one U _ k hk, point_one U _ k hk]; rfl
    simp only [y, c]; field_simp
  have d : π.point p l - π.point p j ≠ 0 := sub_ne_zero.2 ne.symm
  rw [part' j hj, part' l hl, Scene.secret, show s.keeper = i from rfl, keys, value, sum_pi_single', if_pos (mem_univ _)]
  field_simp; ring

/-- **The premises of `no_pads_open` are met** with 17 signers, eight of them corrupt, for each check value. -/
theorem no_pads_met (π : Places 17 F) (Δ : F) : ∃ (U : Sets 17 8) (i j l : Fin 17) (p : Sets 17 8 → F),
    i ∉ U.1 ∧ j ∉ U.1 ∧ l ∉ U.1 ∧ value p = Δ ∧ π.point p j ≠ π.point p l := by
  let V : Sets 17 8 := ⟨Ici 9, by simp⟩
  let V' : Sets 17 8 := ⟨Icc 8 15, by simp⟩
  have sum (k : Fin 17) : π.point (Pi.single V 1 + Pi.single V' (Δ - 1)) k = π.phi V.1 (π.x k) + π.phi V'.1 (π.x k) * (Δ - 1) := by
    simp [Proof.point_eq, mul_add, sum_add_distrib, Pi.single_apply]
  have zero (A : Finset (Fin 17)) (k) (h : k ∈ A) : π.phi A (π.x k) = 0 := prod_eq_zero h (by simp)
  refine ⟨⟨Iio 8, by simp⟩, 10, 8, 9, Pi.single V 1 + Pi.single V' (Δ - 1), by simp, by simp, by simp,
    by simp [value, sum_add_distrib], ?_⟩
  rw [sum, sum, zero V'.1 8 (by simp [V']), zero V'.1 9 (by simp [V']), zero V.1 9 (by simp [V]), zero_mul, add_zero, add_zero]
  exact prod_ne_zero_iff.2 fun u hu => div_ne_zero (sub_ne_zero.2 fun e => by simp [V, π.inj e] at hu) (π.ne u)

end Pingo.Seeds.Witness
