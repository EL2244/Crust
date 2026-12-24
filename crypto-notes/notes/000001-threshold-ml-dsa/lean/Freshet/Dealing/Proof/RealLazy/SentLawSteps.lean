import Freshet.Dealing.Proof.RealLazy.SentLawTools
import Freshet.Dealing.Proof.RealLazy.SentLawScores
/-! # The bijections of an honest deal, as steps between means

For fixed hidden values: commitments give uniform digests and bodies; pads give uniform listed openings; the coefficients
of the sharings give uniform holdings at the corrupt parties; and the masks give uniform mask points there, with uniform
values at 0 and at the slots after any shift that depends on these points. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-- **Commitments** give uniform digests and bodies. -/
theorem step_commit (A : Mat) (y : Lot G → G.Bits × Op)
    (Φ : (Lot G → Dig) → (Lot G → RangeKeys.Cover G.toSetting) → ℝ≥0∞) :
    mean (each G.Λ fun _ => unif (Dig × RangeKeys.Cover G.toSetting)) (fun o => Φ (fun b => (o b).1) (bodiesOf A y o)) =
      mean (unif (Lot G → Dig)) fun cm => mean (unif (Lot G → RangeKeys.Cover G.toSetting)) fun bod => Φ cm bod := by
  have bij : Bijective fun o : Lot G → Dig × RangeKeys.Cover G.toSetting => (fun b => (o b).1, bodiesOf A y o) := by
    refine ⟨fun o o' e => funext fun b => Prod.ext (congrFun (congrArg Prod.fst e) b)
      (add_left_cancel (congrFun (congrArg Prod.snd e) b)), fun p => ?_⟩
    refine ⟨fun b => (p.1 b, p.2 b - RangeKeys.content (G := G.toSetting) A b (G.shape b (y b).1)), Prod.ext rfl ?_⟩
    funext b; simp [bodiesOf]
  have h := mean_bij bij fun p => Φ p.1 p.2
  rw [mean_unif_prod] at h
  rw [← unif_pi]; exact h
/-- **Pads** give uniform listed openings. -/
theorem step_list (y : Lot G → G.Bits × Op) (Φ : (Lot G → Op) → ℝ≥0∞) :
    mean (each G.Λ fun b => if b.val < G.ks then PMF.pure 0 else unif Op) (fun pl => Φ (listedOf y pl)) =
      mean (unif (Lot G → Op)) fun l0 => Φ fun a => if a.val < G.ks then 0 else l0 a := by
  rw [each_ite (fun b : Lot G => b.val < G.ks),
    ← mean_bij (Equiv.addLeft fun b => (y b).2).bijective fun l0 : Lot G → Op => Φ fun a => if a.val < G.ks then 0 else l0 a]
  congr 1; funext v; congr 1; funext a
  by_cases h : a.val < G.ks <;> simp [listedOf, h]

/-- The mask points of the corrupt parties. -/
def maskC (mF : Fin G.reps → Fq × (Fin G.f → Fq)) (mE : Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq)) (c : G.C) :
    (Fin G.reps → Fq) × (Fin G.repsE → Fq) := (fun r => poly (mF r).1 (mF r).2 c.1, fun r => packedAt (mE r) c.1)
set_option synthInstance.maxSize 2000 in
/-- **Masks** give uniform points at the corrupt parties, and uniform values at 0 and at the slots after a shift that
these points fix. -/
theorem step_mask (hG : G.Valid)
    (s : (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) → (Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))
    (Φ : (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) → (Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq) → ℝ≥0∞) :
    mean (unif (Fin G.reps → Fq × (Fin G.f → Fq))) (fun mF =>
      mean (unif (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq))) fun mE =>
        Φ (maskC mF mE) (fun r => (mF r).1 + (s (maskC mF mE)).1 r, fun r u => (mE r).1 u + (s (maskC mF mE)).2 r u)) =
      mean (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq))) fun mk =>
        mean (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))) fun u0 => Φ mk u0 := by
  have b1 : Bijective fun p : (Fin G.reps → Fq × (Fin G.f → Fq)) × (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq)) =>
      (maskC p.1 p.2, ((fun r => (p.1 r).1, fun r => (p.2 r).1) : (Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))) := by
    constructor
    · rintro ⟨mF, mE⟩ ⟨mF', mE'⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
      · have h0 : (mF r).1 = (mF' r).1 := congrFun e2 r
        refine Prod.ext h0 ((poly_corrupt_bijective hG (mF r).1).1 (funext fun c => ?_))
        have := congrFun (congrArg Prod.fst (congrFun e1 c)) r
        simp only [maskC] at this
        rw [← h0] at this; exact this
      · have h0 : (mE r).1 = (mE' r).1 := congrFun e3 r
        refine Prod.ext h0 ((packedMask_bijective hG (mE r).1).1 (funext fun c => ?_))
        have := congrFun (congrArg Prod.snd (congrFun e1 c)) r
        simp only [maskC] at this
        show packedAt (mE r) c.1 = packedAt ((mE r).1, (mE' r).2) c.1
        rw [h0]; exact this
    · rintro ⟨mk, z⟩
      choose cF hF using fun r => (poly_corrupt_bijective hG (z.1 r)).2 fun c => (mk c).1 r
      choose cE hE using fun r => (packedMask_bijective hG (z.2 r)).2 fun c => (mk c).2 r
      refine ⟨(fun r => (z.1 r, cF r), fun r => (z.2 r, cE r)), Prod.ext (funext fun c => ?_) rfl⟩
      exact Prod.ext (funext fun r => congrFun (hF r) c) (funext fun r => congrFun (hE r) c)
  have h1 := mean_bij b1 fun p => Φ p.1 (p.2 + s p.1)
  rw [mean_unif_prod, mean_unif_prod] at h1
  refine Eq.trans h1 ?_
  congr 1; funext mk
  exact mean_bij (Equiv.addRight (s mk)).bijective (Φ mk)

/-- What a corrupt party holds from an honest dealer, as the lazy game draws it. -/
abbrev Parts (G : Setting) := (Lot G → Op) × (Lot G → Op) × Op × (Fin G.V → Fin 4 → G.F) × (Lot G → Share G)
def toHold (y : Parts G) : Holding G :=
  ⟨y.1, fun a => if a.val < G.ks then y.2.1 a else 0, y.2.2.1, y.2.2.2.1, y.2.2.2.2, []⟩
/-- The parts of a corrupt party's holding, from the hidden values and the coefficients. -/
def partsOf (σ : Lot G → Op) (m : Op) (r0 : Fin G.V → Fin 4 → G.F) (y : Lot G → G.Bits × Op)
    (x1 x2 : Lot G → Fin G.f → Op) (x3 : Lot G → Fin G.f → Share G) (x4 : Fin G.f → Op)
    (x5 : Fin G.V → Fin 4 → Fin G.f → G.F) (c : G.C) : Parts G :=
  (fun a => poly (σ a) (x1 a) c.1, fun a => poly (y a).2 (x2 a) c.1, poly m x4 c.1,
    fun v k => Locks.evalRow (f := G.f) (Fin.cons (r0 v k) (x5 v k)) (G.x c.1),
    fun a => Packed.share (modq (G.shape a (y a).1).1) (x3 a) c.1)
theorem evalRow_zero (r : Row G) : Locks.evalRow r 0 = r 0 := by
  simp [Locks.evalRow, Fin.sum_univ_succ]
theorem packed_bijective (hG : G.Valid) (v : Vec 5 Fq) :
    Bijective fun (ex : Fin G.f → Share G) (c : G.C) => Packed.share v ex c.1 := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨packed_injective hG v, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hG.2.2.1]
theorem rowCoef_bijective (hG : G.Valid) (r0 : G.F) :
    Bijective fun (x : Fin G.f → G.F) (c : G.C) => Locks.evalRow (f := G.f) (Fin.cons r0 x) (G.x c.1) := by
  constructor
  · intro x x' e
    have := (row_bijective hG).1 (a₁ := Fin.cons r0 x) (a₂ := Fin.cons r0 x')
      (Prod.ext (by simp only [evalRow_zero, Fin.cons_zero]) e)
    exact (Fin.cons_injective2 this).2
  · intro u
    obtain ⟨h0, hc⟩ := evalRow_rowThrough hG r0 u
    rw [evalRow_zero] at h0
    refine ⟨Fin.tail (rowThrough r0 u), funext fun c => ?_⟩
    show Locks.evalRow (Fin.cons r0 (Fin.tail (rowThrough r0 u))) _ = _
    conv_lhs => enter [1, 1]; rw [← h0]
    rw [Fin.cons_self_tail]; exact hc c
set_option synthInstance.maxSize 4000 in
/-- **Coefficients** give uniform holdings at the corrupt parties. -/
theorem step_held (hG : G.Valid) (σ : Lot G → Op) (m : Op) (r0 : Fin G.V → Fin 4 → G.F) (y : Lot G → G.Bits × Op)
    (Φ : (G.C → Parts G) → ℝ≥0∞) :
    mean (unif (Lot G → Fin G.f → Op)) (fun x1 => mean (unif (Lot G → Fin G.f → Op)) fun x2 =>
      mean (unif (Lot G → Fin G.f → Share G)) fun x3 => mean (unif (Fin G.f → Op)) fun x4 =>
        mean (unif (Fin G.V → Fin 4 → Fin G.f → G.F)) fun x5 => Φ (partsOf σ m r0 y x1 x2 x3 x4 x5)) =
      mean (unif (G.C → Parts G)) Φ := by
  have bij : Bijective fun x : (Lot G → Fin G.f → Op) × (Lot G → Fin G.f → Op) × (Lot G → Fin G.f → Share G) ×
      (Fin G.f → Op) × (Fin G.V → Fin 4 → Fin G.f → G.F) => partsOf σ m r0 y x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    constructor
    · rintro ⟨x1, x2, x3, x4, x5⟩ ⟨x1', x2', x3', x4', x5'⟩ e
      have e' := fun c => congrFun e c
      simp only [partsOf, Prod.mk.injEq] at e'
      simp only [Prod.mk.injEq]
      exact ⟨funext fun a => (poly_corrupt_bijective hG (σ a)).1 (funext fun c => congrFun (e' c).1 a),
        funext fun a => (poly_corrupt_bijective hG (y a).2).1 (funext fun c => congrFun (e' c).2.1 a),
        funext fun a => (packed_bijective hG _).1 (funext fun c => congrFun (e' c).2.2.2.2 a),
        (poly_corrupt_bijective hG m).1 (funext fun c => (e' c).2.2.1),
        funext fun v => funext fun k => (rowCoef_bijective hG (r0 v k)).1
          (funext fun c => congrFun (congrFun (e' c).2.2.2.1 v) k)⟩
    · intro Y
      choose x1 h1 using fun a => (poly_corrupt_bijective hG (σ a)).2 fun c => (Y c).1 a
      choose x2 h2 using fun a => (poly_corrupt_bijective hG (y a).2).2 fun c => (Y c).2.1 a
      choose x3 h3 using fun a => (packed_bijective hG (modq (G.shape a (y a).1).1)).2 fun c => (Y c).2.2.2.2 a
      obtain ⟨x4, h4⟩ := (poly_corrupt_bijective hG m).2 fun c => (Y c).2.2.1
      choose x5 h5 using fun v k => (rowCoef_bijective hG (r0 v k)).2 fun c => (Y c).2.2.2.1 v k
      refine ⟨(x1, x2, x3, x4, x5), funext fun c => ?_⟩
      exact Prod.ext (funext fun a => congrFun (h1 a) c) (Prod.ext (funext fun a => congrFun (h2 a) c)
        (Prod.ext (congrFun h4 c) (Prod.ext (funext fun v => funext fun k => congrFun (h5 v k) c)
          (funext fun a => congrFun (h3 a) c))))
  have h := mean_bij bij Φ
  simp only [mean_unif_prod] at h
  exact h
end Freshet.Dealing.RealLazy
