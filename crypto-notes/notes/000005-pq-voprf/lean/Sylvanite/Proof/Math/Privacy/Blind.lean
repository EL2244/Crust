import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Privacy.Embed
import Sylvanite.Proof.Math.Privacy.Proj

/-!
# The cosets on which Blind samples β

`full` describes β by all its blocks. `tagged` describes the β whose block b holds h_b times the
slots of block 0, by block 0 and e' = t⁻¹ (β_b - h~_b β_0).
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Params

variable (P : Params)

/-- One vector of ring elements for each ciphertext. -/
abbrev Vec (ι : Type) := Fin P.G → ι → P.Rz

/-- Positions of the integer coefficients of a `Vec`. -/
abbrev Idx (ι : Type) := Fin P.G × ι × Fin P.N

/-- The integer coefficients of a `Vec`. -/
noncomputable def coeffs (ι : Type) : Vec P ι ≃+ (Idx P ι → ℤ) := coordPi (Fin P.G) (coordV ι P.N)

theorem slots_add' (a b : Vec P (Fin P.m)) : P.slots (a + b) = P.slots a + P.slots b :=
  funext (P.slots_add a b)

/-- The slot values, as an additive map. -/
noncomputable def slotsHom : Vec P (Fin P.m) →+ (P.Slot → P.F) :=
  AddMonoidHom.mk' P.slots (slots_add' P)

/-- t' in R. -/
noncomputable def tz' : P.Rz := P.incl P.t'

variable {P}

theorem coeffs_apply {ι : Type} (a : Vec P ι) (x : Idx P ι) :
    coeffs P ι a x = Neg.coeff (a x.1 x.2.1) x.2.2 := rfl

theorem sqNorm_coeffs {ι : Type} [Fintype ι] (a : Vec P ι) :
    sqNorm (coeffs P ι a) = ∑ g, (Neg.nsqV (a g) : ℝ) := by
  simp only [← sqNorm_coordV, sqNorm]
  rw [Fintype.sum_prod_type]; rfl

theorem coeffs_symm_single {ι : Type} [DecidableEq ι] (g : Fin P.G) (c : ι) (i : Fin P.N) :
    (coeffs P ι).symm (Pi.single (g, c, i) 1) =
      Pi.single g (Pi.single c (Neg.x ℤ P.N ^ (i : ℕ))) := by
  rw [AddEquiv.symm_apply_eq]
  funext ⟨g', c', i'⟩
  rw [coeffs_apply]
  by_cases hg : g' = g
  · subst hg
    by_cases hc : c' = c
    · subst hc; simp [Privacy.coeff_x_pow, Pi.single_apply]
    · simp [hc]
  · simp [hg]

attribute [irreducible] coeffs

theorem tz_mul_tz' : P.tz * tz' P = (P.p : P.Rz) := by
  rw [tz, tz', ← map_mul, P.htt, map_natCast]

theorem p_pos : 0 < P.p := (Fact.out : P.p.Prime).pos

theorem slots_surj : Function.Surjective P.slots := fun μ =>
  ⟨fun g i => Neg.ofSlots P.hN fun k => P.short (μ (P.slotPos.symm ((g, i), k))), by
    funext j; simp [slots, Neg.slot_ofSlots, P.pi_short]⟩

theorem slots_tz (a : Vec P (Fin P.m)) : P.slots (fun g i => P.tz * a g i) = 0 :=
  funext (P.slots_tz_mul a)

theorem exists_of_slots_eq_zero {a : Vec P (Fin P.m)} (h : P.slots a = 0) (g i) :
    ∃ b, a g i = P.tz * b := by
  have : ∀ k, ∃ b, Neg.slot P.hN (a g i) k = P.t * b := fun k => by
    have := congrFun h (P.slotPos.symm ((g, i), k))
    simp only [slots, Equiv.apply_symm_apply] at this
    exact (P.hker _).1 this
  choose b hb using this
  refine ⟨Neg.ofSlots P.hN b, ?_⟩
  rw [← Neg.ofSlots_slot P.hN (a g i), funext hb]
  simp only [Neg.ofSlots, map_mul, Finset.mul_sum, tz, incl]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (P)

/-- Multiplication of every entry by c. -/
noncomputable def mulV (ι : Type) (c : P.Rz) : Vec P ι →+ Vec P ι :=
  AddMonoidHom.mk' (fun a g i => c * a g i) fun a b => by funext g i; simp [mul_add]

@[simp] theorem mulV_apply {ι : Type} (c : P.Rz) (a : Vec P ι) (g i) :
    mulV P ι c a g i = c * a g i := rfl

theorem mulV_mulV {ι : Type} {c c' : P.Rz} (hc : c * c' = P.p) (a : Vec P ι) :
    mulV P ι c (mulV P ι c' a) = P.p • a := by
  funext g i; simp [← mul_assoc, hc]

/-- The slot values of every block. -/
noncomputable def slotsB : Vec P P.Col →+ (P.Blk → P.Slot → P.F) :=
  AddMonoidHom.mk' (fun β b => P.slots fun g i => β g (b, i)) fun a b =>
    funext fun k => slots_add' P (fun g i => a g (k, i)) fun g i => b g (k, i)

theorem slotsB_apply (β : Vec P P.Col) (b) : slotsB P β b = P.slots fun g i => β g (b, i) := rfl

/-- β = t a for a in ℤ^D plus a coset, with π β the slot values of every block. -/
noncomputable def full : Coset (Vec P P.Col) (P.Blk → P.Slot → P.F) (Idx P P.Col) where
  T := (mulV P _ P.tz).comp (coeffs P _).symm.toAddMonoidHom
  T' := (coeffs P _).toAddMonoidHom.comp (mulV P _ (tz' P))
  p := P.p
  p_pos := p_pos
  T'_T n := by simp [mulV_mulV P ((mul_comm _ _).trans tz_mul_tz'), -nsmul_eq_mul]
  T_T' β := by simp [mulV_mulV P tz_mul_tz']
  π := slotsB P
  surj μ := by
    choose a ha using fun b => slots_surj (μ b)
    exact ⟨fun g c => a c.1 g c.2, funext ha⟩
  ker β := by
    constructor
    · intro h
      choose a ha using fun g (c : P.Col) =>
        exists_of_slots_eq_zero (a := fun g i => β g (c.1, i)) (congrFun h c.1) g c.2
      exact ⟨coeffs P _ a, by funext g c; simp [← ha]⟩
    · rintro ⟨n, rfl⟩
      funext b; exact slots_tz fun g i => (coeffs P _).symm n g (b, i)

/-- The ideal law of β for slot values μ: width s, centre drawn from `ctr`. -/
noncomputable def idealβ (s : ℝ) (ctr : PMF (Idx P P.Col → ℝ)) (μ : P.Blk → P.Slot → P.F) :
    PMF (Vec P P.Col) := ctr.bind fun δ => (full P).gauss s δ μ

variable {P} (h : Fin P.e → P.F)

/-- The lift h~_b in R. -/
noncomputable def hz (b : Fin P.e) : P.Rz := P.incl (P.short (h b))

/-- Block 0 and e'. -/
abbrev TagB (P : Params) := Vec P (Fin P.m) × Vec P (Fin P.e × Fin P.m)

/-- β from block 0 and e': β_b = h~_b β_0 + t e'_b. -/
noncomputable def blocks : TagB P →+ Vec P P.Col :=
  AddMonoidHom.mk'
    (fun x g c => Fin.cases (x.1 g c.2) (fun b => hz h b * x.1 g c.2 + P.tz * x.2 g (b, c.2)) c.1)
    fun a b => by
      funext g ⟨k, i⟩
      refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · simp; ring

@[simp] theorem blocks_zero (x : TagB P) (g i) : blocks h x g (0, i) = x.1 g i := rfl
@[simp] theorem blocks_succ (x : TagB P) (g b i) :
    blocks h x g (Fin.succ b, i) = hz h b * x.1 g i + P.tz * x.2 g (b, i) := rfl

/-- t a, described by block 0 and e'. -/
noncomputable def tagT : Vec P P.Col →+ TagB P :=
  AddMonoidHom.mk'
    (fun a => (fun g i => P.tz * a g (0, i),
      fun g c => a g (c.1.succ, c.2) - hz h c.1 * a g (0, c.2)))
    fun a b => by
      ext g c : 3
      · simp [mul_add]
      · simp; ring

theorem blocks_tagT (a : Vec P P.Col) : blocks h (tagT h a) = mulV P _ P.tz a := by
  funext g ⟨k, i⟩
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [tagT]
  · simp [tagT]; ring

noncomputable def tagged : Coset (TagB P) (P.Slot → P.F) (Idx P P.Col) where
  T := (tagT h).comp (coeffs P _).symm.toAddMonoidHom
  T' := (full P).T'.comp (blocks h)
  p := P.p
  p_pos := p_pos
  T'_T n := by
    have := (full P).T'_T n
    simpa [blocks_tagT, full] using this
  T_T' β := by
    have e : ∀ x : P.Rz, P.tz * (tz' P * x) = P.p * x := fun x => by rw [← mul_assoc, tz_mul_tz']
    ext g c : 3
    · simp [full, tagT, e]
    · have := e (β.2 g c)
      simp [full, tagT]
      rw [← this]; ring
  π := (slotsHom P).comp (AddMonoidHom.fst _ _)
  surj μ := by
    obtain ⟨a, ha⟩ := slots_surj μ
    exact ⟨(a, 0), ha⟩
  ker β := by
    constructor
    · intro hβ
      choose a ha using exists_of_slots_eq_zero (a := β.1) hβ
      refine ⟨coeffs P _ fun g c =>
        Fin.cases (a g c.2) (fun b => β.2 g (b, c.2) + hz h b * a g c.2) c.1, ?_⟩
      ext g c : 3
      · simp [tagT, ha]
      · simp [tagT]
    · rintro ⟨n, rfl⟩
      exact slots_tz fun g i => (coeffs P _).symm n g (0, i)

theorem full_π_blocks (x : TagB P) :
    (full P).π (blocks h x) = fun b j => P.mult h b * P.slots x.1 j := by
  funext b j
  refine Fin.cases ?_ (fun b => ?_) b
  · simp [full, mult, slotsB_apply]
  · have := congrFun (slots_add' P (fun g i => hz h b * x.1 g i) fun g i => P.tz * x.2 g (b, i)) j
    rw [slots_tz, add_zero, hz, P.slots_incl_mul, P.pi_short] at this
    exact this

/-- On slot values h_b μ, the two descriptions give the same law of β. -/
theorem tagged_gauss {s : ℝ} (hs : 0 < s) (δ : Idx P P.Col → ℝ) (μ : P.Slot → P.F) :
    ((tagged h).gauss s δ μ).map (blocks h) =
      (full P).gauss s δ fun b j => P.mult h b * μ j := by
  obtain ⟨x, rfl⟩ := (tagged h).surj μ
  rw [(tagged h).gauss_eq_map hs δ rfl, (full P).gauss_eq_map hs δ
    (μ := fun b j => P.mult h b * (tagged h).π x j) (full_π_blocks h x),
    PMF.map_comp]
  congr 1
  funext n
  simp [tagged, blocks_tagT, full]

/-- A ring matrix applied to each ciphertext's vector, on integer coefficients. -/
noncomputable def diagMap {ι κ : Type} [Fintype ι] (M : Matrix κ ι P.Rz) :
    (Idx P ι → ℤ) →+ (Idx P κ → ℤ) :=
  AddMonoidHom.mk' (fun n => coeffs P κ fun g => M *ᵥ (coeffs P ι).symm n g) fun a b => by
    rw [← map_add]; congr 1; funext g; simp [mulVec_add]

theorem bounded_diagMap {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι P.Rz) {s2 Φ : ℝ} (h0 : 0 ≤ s2)
    (hop : ∀ a, (Neg.nsqV (M *ᵥ a) : ℝ) ≤ s2 * Neg.nsqV a)
    (hF : ∑ i, ∑ j, (Neg.nsq (M i j) : ℝ) ≤ Φ) : Bounded (diagMap M) s2 (P.G * P.N * Φ) where
  nonneg := h0
  op n := by
    obtain ⟨a, rfl⟩ := (coeffs P ι).surjective n
    simp only [diagMap, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply, sqNorm_coeffs,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => hop _
  frob := by
    have e : ∀ x : Idx P ι, sqNorm (diagMap M (Pi.single x 1)) =
        Neg.nsqV (M *ᵥ Pi.single x.2.1 (Neg.x ℤ P.N ^ (x.2.2 : ℕ))) := by
      rintro ⟨g, c, i⟩
      simp only [diagMap, AddMonoidHom.mk'_apply, coeffs_symm_single, sqNorm_coeffs]
      rw [Finset.sum_eq_single g]
      · simp
      · intro g' _ hg; simp [hg, Neg.nsqV]
      · simp
    have e2 := congrArg (Int.cast : ℤ → ℝ) (sum_basis_nsqV M)
    push_cast at e2
    simp only [e]
    rw [Fintype.sum_prod_type]
    simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    gcongr

end Sylvanite.Privacy
