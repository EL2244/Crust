import Nunatak.Engine.Proof.Laws.PsiProof
import Nunatak.Engine.Proof.Tools.All
/-! # The next value is uniform, from the uniform view

The honest signer's next half, given what came before it, is a coordinate of a uniform view that the conditioning does not
read, so it stays uniform on its shape. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Indep
variable {A B : Type}

theorem mean_ite_eq (p : PMF A) (y : A) (c : ℝ≥0∞) : mean p (fun a => if a = y then c else 0) = p y * c := by
  unfold mean
  rw [tsum_eq_single y fun a ha => by simp [ha]]
  simp

/-- Conditioning a pair of independent draws on its first part leaves the law of the second. -/
theorem given_fst_indep (μA : PMF A) (μB : PMF B) (y : A) (hy : μA y ≠ 0) :
    (given (μA.bind fun a => μB.map (a, ·)) fun z => z.1 = y).map Prod.snd = μB := by
  set μ := μA.bind fun a => μB.map (a, ·) with hμ
  have hfst : μ.map Prod.fst = μA := by
    rw [hμ, PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure μA]
    congr 1; funext a
    rw [PMF.map_comp]; exact PMF.map_const _ _
  have hE : μ.toOuterMeasure {z | z.1 = y} = μA y := by
    rw [show {z : A × B | z.1 = y} = Prod.fst ⁻¹' {y} from rfl, ← PMF.toOuterMeasure_map_apply, hfst,
      PMF.toOuterMeasure_apply_singleton]
  refine ext_mean fun φ => ?_
  have key := mul_mean_given μ (fun z => z.1 = y) (fun z => φ z.2)
  rw [hE] at key
  have rhs : mean μ (fun z => if z.1 = y then φ z.2 else 0) = μA y * mean μB φ := by
    rw [hμ, mean_bind]
    have : ∀ a, mean (μB.map (a, ·)) (fun z => if z.1 = y then φ z.2 else 0) = if a = y then mean μB φ else 0 := by
      intro a
      rw [mean_map]
      by_cases h : a = y
      · simp only [h, if_true]
      · simp only [h, if_false]; unfold mean; simp
    simp only [this]
    exact mean_ite_eq μA y _
  rw [rhs] at key
  rw [mean_map]
  exact (ENNReal.mul_right_inj hy (PMF.apply_ne_top _ _)).1 key
end Indep

variable {F : Field₂} {M : EtaMac}

namespace Setting
variable (S : Setting F M)

/-- The view before half `o` is one value exactly when the hidden values give the view of `Cons`. -/
theorem cons_iff {t : List (Opening .commit)} {o : ℕ} {U : Tags M} {h : (s : Side) → Halves s} {m : List (Opening .commit)}
    {ω₀ : Hidden M} (h₀ : S.Cons t o U h m ω₀) (ω : Hidden M) :
    S.Cons t o U h m ω ↔ (S.tags ω, S.viewDealt ω, fun o' : Fin o => S.half ω t o') =
      (U, h, fun o' : Fin o => S.half ω₀ t o') := by
  obtain ⟨-, -, hm⟩ := h₀
  rw [← hm, Cons, sent_eq_ofFn, sent_eq_ofFn, List.ofFn_inj]
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
  · intro e
    obtain ⟨h1, e2⟩ := Prod.mk.inj e
    obtain ⟨h2, h3⟩ := Prod.mk.inj e2
    exact ⟨h1, h2, h3⟩

/-- The halves with one opening set apart. -/
def splitAt (i : Fin S.total) : (Tags M × ((s : Side) → Halves s) × ({j : Fin S.total // j ≠ i} → Opening .commit)) ×
    Opening .commit ≃ Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit) where
  toFun p := (p.1.1, p.1.2.1, fun j => if hj : j = i then p.2 else p.1.2.2 ⟨j, hj⟩)
  invFun x := ((x.1, x.2.1, fun j => x.2.2 j.1), x.2.2 i)
  left_inv p := by
    obtain ⟨⟨a, b, g⟩, x⟩ := p
    simp only [dif_pos rfl, Prod.mk.injEq, true_and, and_true]
    exact ⟨funext fun j => dif_neg j.2, dif_pos trivial⟩
  right_inv x := by
    obtain ⟨a, b, g⟩ := x
    simp only [Prod.mk.injEq, true_and]
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
end Setting

/-- **The next value is uniform** (`Next`), from the uniform view (`Psi`). -/
theorem Setting.next_of (hPsi : Setting.Psi F M) : Setting.Next F M := by
  intro S hOk
  refine ⟨?_, ?_⟩
  · have h := congrArg (PMF.map fun x : Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit) => (x.1, x.2.1))
      (hPsi S hOk [])
    rw [PMF.map_comp, PMF.map_comp] at h
    refine h.trans ?_
    let e : Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit) ≃
        (Tags M × ((s : Side) → Halves s)) × (Fin S.total → Opening .commit) := (Equiv.prodAssoc _ _ _).symm
    rw [← unif_map_equiv e.symm, PMF.map_comp]
    have : ((fun x : Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit) => (x.1, x.2.1)) ∘
        fun x => (S.shapeTags x.1, S.shapeDealt x.2.1, fun o => S.shapeOpening o.val (x.2.2 o))) ∘ e.symm =
        (fun x : Tags M × ((s : Side) → Halves s) => (S.shapeTags x.1, S.shapeDealt x.2)) ∘ Prod.fst := by
      funext x; rfl
    rw [this, ← PMF.map_comp, unif_map_fst]
  · intro t o U h m ho ⟨ω₀, h₀⟩
    let i : Fin S.total := ⟨o, ho⟩
    let y₀ : Tags M × ((s : Side) → Halves s) × (Fin o → Opening .commit) := (U, h, fun o' => S.half ω₀ t o')
    have hc : S.Cons t o U h m = fun ω => (S.tags ω, S.viewDealt ω, fun o' : Fin o => S.half ω t o') = y₀ :=
      funext fun ω => propext (S.cons_iff h₀ ω)
    rw [hc]
    let Ψ' : Hidden M → (Tags M × ((s : Side) → Halves s) × (Fin o → Opening .commit)) × Opening .commit :=
      fun ω => ((S.tags ω, S.viewDealt ω, fun o' => S.half ω t o'), S.half ω t o)
    have hGI := Tools.givenImage (unif (Hidden M)) Ψ' _ y₀ rfl
    refine hGI.trans ?_
    let A' := Tags M × ((s : Side) → Halves s) × ({j : Fin S.total // j ≠ i} → Opening .commit)
    let G : A' → Tags M × ((s : Side) → Halves s) × (Fin o → Opening .commit) := fun a =>
      (S.shapeTags a.1, S.shapeDealt a.2.1, fun o' => S.shapeOpening o'.val (a.2.2 ⟨⟨o'.val, by omega⟩,
        fun e => absurd (congrArg Fin.val e) (by simp [i]; omega)⟩))
    let μB := (unif (Opening .commit)).map (S.shapeOpening o)
    have hμ : (unif (Hidden M)).map Ψ' = ((unif A').map G).bind fun y => μB.map (y, ·) := by
      have h1 : (unif (Hidden M)).map Ψ' = ((unif (Hidden M)).map fun ω => (S.tags ω, S.viewDealt ω, S.halves ω t)).map
          fun x => ((x.1, x.2.1, fun o' : Fin o => x.2.2 ⟨o'.val, by omega⟩), x.2.2 i) := by
        rw [PMF.map_comp]; rfl
      rw [h1, hPsi S hOk t, PMF.map_comp, ← unif_map_equiv (S.splitAt i), PMF.map_comp]
      have h2 : ((fun x : Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit) =>
            ((x.1, x.2.1, fun o' : Fin o => x.2.2 ⟨o'.val, by omega⟩), x.2.2 i)) ∘
          (fun x => (S.shapeTags x.1, S.shapeDealt x.2.1, fun o => S.shapeOpening o.val (x.2.2 o)))) ∘ S.splitAt i =
          fun p => (G p.1, S.shapeOpening o p.2) := by
        funext p
        obtain ⟨⟨a, b, g⟩, x⟩ := p
        simp only [Function.comp_apply, splitAt, Equiv.coe_fn_mk, G, dif_pos rfl]
        congr 3
        funext o'
        have ho' := o'.2
        rw [dif_neg (fun e => by have := congrArg Fin.val e; simp [i] at this; omega)]
      rw [h2]
      exact unif_map_tri G (fun _ x => S.shapeOpening o x) μB fun _ => rfl
    rw [hμ]
    refine given_fst_indep _ μB y₀ ?_
    have h3 : ((unif A').map G) = ((unif (Hidden M)).map Ψ').map Prod.fst := by
      rw [hμ, PMF.map_bind]
      conv_lhs => rw [← PMF.bind_pure ((unif A').map G)]
      congr 1; funext a
      rw [PMF.map_comp]; exact (PMF.map_const _ _).symm
    rw [h3, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    refine ⟨Ψ' ω₀, ?_, ?_⟩
    · rw [PMF.mem_support_map_iff]; exact ⟨ω₀, PMF.mem_support_uniformOfFintype ω₀, rfl⟩
    · exact (S.cons_iff h₀ ω₀).1 h₀
end Nunatak.Engine.Laws
