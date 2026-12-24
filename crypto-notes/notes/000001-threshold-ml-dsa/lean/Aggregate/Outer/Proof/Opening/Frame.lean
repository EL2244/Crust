import Aggregate.Outer.Proof.Fold.Samples
import Aggregate.Outer.Statement.Opening
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

variable {S : Type} {R : S → Prop} {κ : ℚ}

namespace OpFrame

theorem chance_eq {Ω : Type} [Fintype Ω] (B : Set Ω) :
    chance B = (B.ncard : ℚ) / Fintype.card Ω := rfl

theorem chance_prod_mem {A B : Type} [Fintype A] [Fintype B] (U : Set A) (V : Set B) :
    chance {d : A × B | d.1 ∈ U ∧ d.2 ∈ V} = chance U * chance V := by
  have h : {d : A × B | d.1 ∈ U ∧ d.2 ∈ V} = U ×ˢ V := by ext d; simp
  rw [chance_eq, chance_eq, chance_eq, h, Set.ncard_prod, Fintype.card_prod]
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm

theorem ncard_eq_sum {Ω : Type} [Fintype Ω] (P : Set Ω) :
    (P.ncard : ℚ) = ∑ ω, if ω ∈ P then (1 : ℚ) else 0 := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

theorem chance_le_of_injOn {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {A : Set Ω} {B : Set Ω'}
    (φ : Ω → Ω') (hmap : Set.MapsTo φ A B) (hφ : Set.InjOn φ A)
    (hcard : Fintype.card Ω = Fintype.card Ω') : chance A ≤ chance B := by
  rw [chance_eq, chance_eq, hcard]
  gcongr
  exact Set.ncard_le_ncard_of_injOn φ hmap hφ (Set.toFinite B)

end OpFrame

open Aggregate.Iop.OpFrame

theorem Pr_uniform_eq_chance {C : Type} [Fintype C] [Nonempty C] (B : Set C) :
    Pr (PMF.uniformOfFintype C) B = ENNReal.ofReal (chance B : ℚ) := by
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply]
  have hpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [chance_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

theorem doomed_draw_of {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} (B : Set C)
    (hB : chance B ≤ κ) (h : ∀ c, c ∉ B → Doomed (ENNReal.ofReal κ) R (k c)) :
    Doomed (ENNReal.ofReal κ) R (draw C k) := by
  unfold draw
  refine doomed_chal_of_bad B ?_ h
  rw [Pr_uniform_eq_chance]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hB)

theorem OpFrame.eighths_le (e : ℕ) : eighths e ≤ 256 := by
  unfold eighths
  rcases e with _ | _ | _ | _ | _ | _ | _ | _ | e <;> simp

theorem chance_passes {gv : ℕ} (hg : gv % 64 ≤ 56) :
    chance {w : Fin (2 ^ 64) | passes gv w} = pass gv := by
  set g := gv % 64 with hgdef
  set T := eighths (gv / 64) with hT
  have hT256 : T ≤ 256 := eighths_le _
  have hsplit : (2 : ℕ) ^ 64 = 2 ^ g * (256 * 2 ^ (56 - g)) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have hG : 0 < 2 ^ g := by positivity
  let φ : Fin (2 ^ (56 - g)) × Fin T → Fin (2 ^ 64) := fun p =>
    ⟨2 ^ g * (256 * p.1 + p.2), by
      rw [hsplit]
      apply Nat.mul_lt_mul_of_pos_left _ hG
      have h1 := p.1.2
      have h2 : (p.2 : ℕ) < 256 := lt_of_lt_of_le p.2.2 hT256
      nlinarith⟩
  have hinj : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : 2 ^ g * (256 * (a : ℕ) + b) = 2 ^ g * (256 * a' + b') := congrArg Fin.val h
    have h2 : 256 * (a : ℕ) + b = 256 * a' + b' := Nat.eq_of_mul_eq_mul_left hG h1
    have hb : (b : ℕ) < 256 := lt_of_lt_of_le b.2 hT256
    have hb' : (b' : ℕ) < 256 := lt_of_lt_of_le b'.2 hT256
    have ha : (a : ℕ) = a' := by omega
    have hbb : (b : ℕ) = b' := by omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hbb)
  have hrange : {w : Fin (2 ^ 64) | passes gv w} = Set.range φ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range, passes]
    constructor
    · rintro ⟨h0, h1⟩
      rw [← hgdef] at h0 h1
      have hw : (w : ℕ) = 2 ^ g * ((w : ℕ) / 2 ^ g) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
      set v := (w : ℕ) / 2 ^ g with hv
      have hvlt : v < 256 * 2 ^ (56 - g) := by
        have h2 : 2 ^ g * v < 2 ^ g * (256 * 2 ^ (56 - g)) := by
          rw [← hw, ← hsplit]; exact w.2
        exact Nat.lt_of_mul_lt_mul_left h2
      refine ⟨(⟨v / 256, by omega⟩, ⟨v % 256, by rw [hT]; exact h1⟩), ?_⟩
      apply Fin.ext
      simp only [φ]
      rw [hw]
      congr 1
      omega
    · rintro ⟨⟨a, b⟩, rfl⟩
      simp only [φ, ← hgdef]
      have hb : (b : ℕ) < 256 := lt_of_lt_of_le b.2 hT256
      refine ⟨Nat.mul_mod_right _ _, ?_⟩
      rw [Nat.mul_div_cancel_left _ hG]
      rw [show (256 * (a : ℕ) + b) % 256 = b by omega, ← hT]
      exact b.2
  have hcard : Set.ncard {w : Fin (2 ^ 64) | passes gv w} = 2 ^ (56 - g) * T := by
    rw [hrange, Set.ncard_range_of_injective hinj]
    simp
  rw [chance_eq, hcard, Fintype.card_fin, pass, ← hT, ← hgdef, hsplit]
  push_cast
  rw [show (256 : ℚ) = 2 ^ 8 by norm_num]
  field_simp
  ring

theorem doomed_ground_of {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {gv : ℕ}
    (hg : gv % 64 ≤ 56) (B : Set C) {x : ℚ} (hB : chance B ≤ x) (hx : x * pass gv ≤ κ)
    (h : ∀ c, c ∉ B → Doomed (ENNReal.ofReal κ) R (k c)) :
    Doomed (ENNReal.ofReal κ) R (ground gv C k) := by
  unfold ground
  refine doomed_draw_of
    {c : Fin (2 ^ 64) × C | c.1 ∈ {w : Fin (2 ^ 64) | passes gv w} ∧ c.2 ∈ B} ?_ ?_
  · rw [chance_prod_mem, chance_passes hg]
    have hp : 0 ≤ pass gv := by unfold pass; positivity
    calc pass gv * chance B ≤ pass gv * x := mul_le_mul_of_nonneg_left hB hp
      _ = x * pass gv := mul_comm _ _
      _ ≤ κ := hx
  · rintro ⟨w, c⟩ hc
    rw [doomed_check]
    intro hw
    exact h c fun hcB => hc ⟨hw, hcB⟩

theorem powG_small : powG 1 % 64 ≤ 56 ∧ powG 2 % 64 ≤ 56 ∧ powG 4 % 64 ≤ 56 := by
  decide +kernel

theorem chance_fst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (U : Set A) :
    chance {d : A × B | d.1 ∈ U} = chance U := by
  have h : {d : A × B | d.1 ∈ U} = {d : A × B | d.1 ∈ U ∧ d.2 ∈ (Set.univ : Set B)} := by
    ext d; simp
  rw [h, chance_prod_mem, chance_eq (Set.univ : Set B), Set.ncard_univ, Nat.card_eq_fintype_card]
  have : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_self this, mul_one]

theorem chance_snd_le {A B : Type} [Fintype A] [Fintype B] (V : A → Set B) {y : ℚ} (hy : 0 ≤ y)
    (hV : ∀ a, chance (V a) ≤ y) : chance {d : A × B | d.2 ∈ V d.1} ≤ y := by
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [chance_eq, Fintype.card_prod, Fintype.card_eq_zero (α := B), mul_zero, Nat.cast_zero,
      div_zero]
    exact hy
  have hBpos : (0 : ℚ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hcount : (({d : A × B | d.2 ∈ V d.1} : Set (A × B)).ncard : ℚ) = ∑ a, ((V a).ncard : ℚ) := by
    rw [ncard_eq_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => by rw [ncard_eq_sum]; rfl
  rw [chance_eq, hcount, Fintype.card_prod]
  have hsum : ∑ a, ((V a).ncard : ℚ) ≤ ∑ _a : A, y * Fintype.card B := by
    refine Finset.sum_le_sum fun a _ => ?_
    have := hV a
    rw [chance_eq, div_le_iff₀ hBpos] at this
    exact this
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rcases isEmpty_or_nonempty A with hA | hA
  · simp; exact hy
  have hApos : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem OpFrame.chance_fst_le {A B : Type} [Fintype A] [Fintype B] (U : B → Set A) {y : ℚ} (hy : 0 ≤ y)
    (hU : ∀ b, chance (U b) ≤ y) : chance {d : A × B | d.1 ∈ U d.2} ≤ y := by
  have hset : {d : A × B | d.1 ∈ U d.2} = Prod.swap '' {d : B × A | d.2 ∈ U d.1} := by
    ext ⟨a, b⟩; simp
  have h := chance_snd_le (A := B) (B := A) U hy hU
  rw [hset, chance_eq, Set.ncard_image_of_injective _ Prod.swap_injective, Fintype.card_prod,
    mul_comm]
  rw [chance_eq, Fintype.card_prod] at h
  exact h

theorem chance_fst_or_snd_le {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (U : Set A)
    (V : A → Set B) {x y : ℚ} (hU : chance U ≤ x) (hy : 0 ≤ y) (hV : ∀ a, a ∉ U → chance (V a) ≤ y) :
    chance {d : A × B | d.1 ∈ U ∨ d.2 ∈ V d.1} ≤ x + y := by
  let V' : A → Set B := fun a => if a ∈ U then ∅ else V a
  have hsub : {d : A × B | d.1 ∈ U ∨ d.2 ∈ V d.1} ⊆
      {d : A × B | d.1 ∈ U} ∪ {d : A × B | d.2 ∈ V' d.1} := by
    rintro ⟨a, b⟩ h
    by_cases ha : a ∈ U
    · exact Or.inl ha
    · refine Or.inr ?_
      simp only [Set.mem_ofPred_eq, V', if_neg ha]
      simpa [ha] using h
  have hV' : ∀ a, chance (V' a) ≤ y := by
    intro a
    by_cases ha : a ∈ U
    · simp only [V', if_pos ha, chance_eq, Set.ncard_empty, Nat.cast_zero, zero_div]; exact hy
    · simp only [V', if_neg ha]; exact hV a ha
  calc chance {d : A × B | d.1 ∈ U ∨ d.2 ∈ V d.1}
      ≤ chance ({d : A × B | d.1 ∈ U} ∪ {d : A × B | d.2 ∈ V' d.1}) := chance_mono hsub
    _ ≤ chance {d : A × B | d.1 ∈ U} + chance {d : A × B | d.2 ∈ V' d.1} := chance_union_le _ _
    _ ≤ x + y := add_le_add (by rw [chance_fst]; exact hU) (chance_snd_le V' hy hV')

theorem chance_rows {N t a : ℕ} (hN : 0 < N) (U : Set (Fin N)) (hU : U.ncard ≤ a) :
    chance {x : Fin t → Fin N | ∀ h, x h ∈ U} ≤ ((a : ℚ) / N) ^ t := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h := chance_forall_mem (nz := t) U Finset.univ
  simp only [Finset.mem_univ, true_implies, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  apply pow_le_pow_left₀ (chance_nonneg _)
  rw [chance_eq, Fintype.card_fin]
  gcongr

variable {E : Type} [Field E] [Fintype E]

theorem chance_affine {m : ℕ} (g₀ : E) (g : Fin m → E) (h : g₀ ≠ 0 ∨ ∃ i, g i ≠ 0) :
    chance {η : Fin m → E | g₀ + ∑ i, η i * g i = 0} ≤ 1 / (Fintype.card E : ℚ) := by
  by_cases hg : ∃ i, g i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hg
    have hz := chance_forall_mem (nz := m) ({0} : Set E) {i₀}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at hz
    have h0 : chance ({0} : Set E) = 1 / Fintype.card E := by
      rw [chance_eq, Set.ncard_singleton]; simp
    calc chance {η : Fin m → E | g₀ + ∑ i, η i * g i = 0}
        ≤ chance {η : Fin m → E | η i₀ ∈ ({0} : Set E)} := by
          refine chance_le_of_injOn (fun η => Function.update η i₀ 0) ?_ ?_ rfl
          · intro η _; simp
          · intro η hη η' hη' heq
            have hoff : ∀ i, i ≠ i₀ → η i = η' i := fun i hi => by
              have := congrFun heq i
              simpa [Function.update_of_ne hi] using this
            have e1 : g₀ + ∑ i, η i * g i = 0 := hη
            have e2 : g₀ + ∑ i, η' i * g i = 0 := hη'
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at e1 e2
            have hs : ∑ i ∈ Finset.univ.erase i₀, η i * g i = ∑ i ∈ Finset.univ.erase i₀, η' i * g i :=
              Finset.sum_congr rfl fun i hi => by rw [hoff i (Finset.ne_of_mem_erase hi)]
            have : η i₀ * g i₀ = η' i₀ * g i₀ := by rw [hs] at e1; linear_combination e1 - e2
            funext i
            by_cases hi : i = i₀
            · subst hi; exact mul_right_cancel₀ hi₀ this
            · exact hoff i hi
      _ = 1 / (Fintype.card E : ℚ) := by rw [hz, h0]
  · push Not at hg
    have hg₀ : g₀ ≠ 0 := h.resolve_right (by push Not; exact hg)
    have : {η : Fin m → E | g₀ + ∑ i, η i * g i = 0} = ∅ := by
      ext η; simp [hg, hg₀]
    rw [this, chance_eq, Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity

theorem chance_affine_two {m m' : ℕ} (g₀ : E) (g : Fin m → E) (g' : Fin m' → E)
    (h : g₀ ≠ 0 ∨ (∃ i, g i ≠ 0) ∨ ∃ i, g' i ≠ 0) :
    chance {d : (Fin m → E) × (Fin m' → E) | g₀ + ∑ i, d.1 i * g i + ∑ i, d.2 i * g' i = 0} ≤
      1 / (Fintype.card E : ℚ) := by
  have hq : (0 : ℚ) ≤ 1 / (Fintype.card E : ℚ) := by positivity
  by_cases hg : ∃ i, g i ≠ 0
  ·
    let U : (Fin m' → E) → Set (Fin m → E) :=
      fun b => {a | (g₀ + ∑ i, b i * g' i) + ∑ i, a i * g i = 0}
    have hset : {d : (Fin m → E) × (Fin m' → E) | g₀ + ∑ i, d.1 i * g i + ∑ i, d.2 i * g' i = 0} =
        {d : (Fin m → E) × (Fin m' → E) | d.1 ∈ U d.2} := by
      ext d
      show g₀ + ∑ i, d.1 i * g i + ∑ i, d.2 i * g' i = 0 ↔
        (g₀ + ∑ i, d.2 i * g' i) + ∑ i, d.1 i * g i = 0
      constructor <;> intro hh <;> linear_combination hh
    rw [hset]
    exact chance_fst_le U hq fun b => chance_affine _ g (Or.inr hg)
  · have hg' : ∀ i, g i = 0 := fun i => by
      by_contra hi; exact hg ⟨i, hi⟩
    let V : (Fin m → E) → Set (Fin m' → E) :=
      fun a => {b | (g₀ + ∑ i, a i * g i) + ∑ i, b i * g' i = 0}
    have hset : {d : (Fin m → E) × (Fin m' → E) | g₀ + ∑ i, d.1 i * g i + ∑ i, d.2 i * g' i = 0} =
        {d : (Fin m → E) × (Fin m' → E) | d.2 ∈ V d.1} := rfl
    rw [hset]
    refine chance_snd_le V hq fun a => chance_affine _ g' ?_
    rcases h with h | h | h
    · left; simpa [hg'] using h
    · exact absurd h hg
    · right; exact h

theorem chance_two_roots (p : E[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ 2) :
    chance {r : E | p.eval r = 0} ≤ 2 / (Fintype.card E : ℚ) := by
  rw [chance_eq]
  have hsub : {r : E | p.eval r = 0} ⊆ (p.roots.toFinset : Set E) := by
    intro r hr
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hr
  have h1 : ({r : E | p.eval r = 0} : Set E).ncard ≤ 2 := by
    calc ({r : E | p.eval r = 0} : Set E).ncard ≤ (p.roots.toFinset : Set E).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = p.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ 2 := hd
  gcongr
  exact_mod_cast h1

theorem chance_pairs (U : Set (E × E)) {a : ℕ} (hU : U.ncard ≤ a) :
    chance U ≤ (a : ℚ) / (Fintype.card E : ℚ) ^ 2 := by
  rw [chance_eq, Fintype.card_prod]
  push_cast
  rw [sq]
  gcongr

end Aggregate.Iop
