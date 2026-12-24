import Gyre.Band.Records.Main
import Gyre.Records.Witness.Keeps
/-! # Control: the claims over random functions have a left side above 0, and their premises on measure can be met

The adversary is one list of moves for all tables. It forges gifts on toy primitives, so that an honest party stores a name with a key of the
adversary's choice, and no process starts. The bound then has no term for the signer, and this control does not show such a term to be measurable. -/
noncomputable section
namespace Gyre.Band.Records.Witness
open Common Classical MeasureTheory Gyre.Records
open Finset hiding image
open Gyre.Engine (Setup Suite Valid)
open Gyre.Band.Engine (band)
open Gyre.Records.Witness (toy toySeeds toy_fine encodes script script_fair plays empty scene zeros stores_forged plainKey)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest cast_inj cast_ne)
open Common.LowBits.Mean (tables)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {Γ : Suite}

/-- Where no process can start, the parties read neither `H` nor ExpandA. -/
theorem blind (hp : p.procs = 0) (enc : Text p π → Bytes) (H H' E E') {α : Type}
    (c : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) :
    c.serve (Records.answer enc Γ H E) empty = c.serve (Records.answer enc Γ H' E') empty := by
  let cut (s : State p π) : State p π := { s with procs := [] }
  have e (H₁ E₁) : (fun r => (r.1, cut r.2)) <$> c.serve (fun x s => Records.answer enc Γ H E x (cut s)) empty =
      c.serve (Records.answer enc Γ H₁ E₁) empty := by
    refine serve_abs cut (fun x s => ?_) c empty
    rcases x with x | mv
    · simp only [Records.answer, Functor.map_map]; rfl
    · cases mv
      case enrol => simp only [Records.answer, Records.drive, Functor.map_map]; rfl
      case draw => simp only [Records.answer, Records.drive]; split <;> simp only [_root_.map_bind, LawfulApplicative.map_pure] <;> rfl
      case start =>
        simp only [Records.answer, Records.drive, hp, Nat.not_lt_zero, false_and, if_false]
        split <;> simp only [_root_.map_bind, LawfulApplicative.map_pure] <;> rfl
      case receive =>
        simp only [Records.answer, Records.drive, _root_.map_bind]
        refine congrArg _ (funext fun _ => ?_)
        split
        · rw [LawfulApplicative.map_pure]; cases Reshare.pick .. <;> rfl
        · rfl
      all_goals rfl
  exact (e H E).symm.trans (e H' E')
theorem measurable_valid (a t m σ) : MeasurableSet {H | Valid H a t m σ} := by
  have e (H : Bytes → Out) : fixed H (accepts (call (R := fun _ => Out)) 55 (.of a t) m σ) = .pure (Valid H a t m σ) := by
    obtain ⟨V, e₁, e₂⟩ : ∃ V, accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) m σ = pure V ∧
      fixed H (accepts (call (R := fun _ => Out)) 55 (.of a t) m σ) = .pure V := ⟨_, rfl, rfl⟩
    rw [Engine.accepts_eq] at e₁
    rw [e₂, Prog.ret.inj e₁]
  have := Threshold.Witness.measurable_fixed (accepts (call (R := fun _ => Out)) 55 (.of a t) m σ) True (measurableSet_singleton 1)
  convert this using 1
  ext H
  by_cases h : Valid H a t m σ <;> simp [e, h, PMF.pure_apply]
theorem two_values {V : (Bytes → Out) → (Rho → Mat) → Prop} (hV : ∀ E, MeasurableSet {H | V H E}) (ψ : Prop → ℝ) :
    Measurable (fun H => 𝔼 E, ψ (V H E)) ∧ Integrable (fun H => 𝔼 E, ψ (V H E)) tables := by
  have m (E) : Measurable fun H => ψ (V H E) := measurable_from_top.comp (measurableSet_setOfPred.1 (hV E))
  simp only [expect_eq_sum_div_card]
  refine ⟨(measurable_fun_sum _ fun E _ => m E).div_const _, (integrable_finsetSum _ fun E _ => ?_).div_const _⟩
  refine .of_bound (m E).aestronglyMeasurable (‖ψ True‖ + ‖ψ False‖) (.of_forall fun H => ?_)
  by_cases h : V H E
  · rw [eq_true h]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [eq_false h]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- Four honest parties at the points 1 to 4, with threshold 3 and bound 1, and no process. -/
abbrev idle : Setup := ⟨4, 4, 1, 1, 0, ∅, fun _ _ => 0⟩
def everyone : Committee idle := ⟨univ, fun j => ((j.val + 1 : ℕ) : Fq), 3, 1⟩
theorem everyone_ok : everyone.Ok := by
  refine ⟨by decide, by decide, by decide, by decide, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := j.2; dsimp at this; omega)⟩
  have := cast_inj (by have := i.2; dsimp at this; omega) (by have := j.2; dsimp at this; omega) h
  omega
instance : Inhabited toy.sig.Sig := ⟨()⟩
/-- Control. One adversary meets `Fair`, its chance to forge is measurable and integrable in the table, and both means of it are positive. With no
key generation the terms are measurable and integrable too. -/
theorem means_positive : ∃ (enc : Text idle toy → Bytes) (𝒜 : Adversary idle toy) (a : ℕ), Fair idle toy enc 𝒜 0 a ∧
    (∀ NG N, let f := winsAt idle (fun _ _ => toy) (fun _ _ => enc) (fun _ _ => 𝒜) NG N
      Measurable f ∧ Integrable f tables ∧ 0 < ∫ H, f H ∂tables ∧ 0 < ∫⁻ H, .ofReal (f H) ∂tables) ∧
    ∀ N L pre R, let g := termsAt idle (fun _ _ => toy) (fun _ _ => enc) (fun _ _ => 𝒜) 0 N 0 a L pre R
      Measurable g ∧ Integrable g tables := by
  let E₀ : Rho → Mat := 0
  let ρ := plainKey.2.2; let t := image (E₀ ρ) plainKey.key
  have : Countable Sig := Function.Injective.countable (f := fun s => (s.ct, s.z, s.h)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all
  obtain ⟨σ, hσ⟩ : ∃ σ, tables {H | Valid H (ρ, E₀ ρ) t [] σ} ≠ 0 := by
    by_contra! h
    have all : ⋃ σ, {H | Valid H (ρ, E₀ ρ) t [] σ} = Set.univ := Set.eq_univ_of_forall fun H =>
      let ⟨_, _, _, _, _, _, σ, _, _, _, _, v⟩ := Records.Witness.sign_tape H E₀ []; Set.mem_iUnion.2 ⟨σ, v⟩
    exact one_ne_zero (measure_univ.symm.trans (all ▸ measure_iUnion_null h))
  obtain ⟨H₀, h₀⟩ := nonempty_of_measure_ne_zero hσ
  obtain ⟨enc, he⟩ := encodes (p := idle) (π := toy)
  have hz := toy_fine (p := idle) (by decide)
  obtain ⟨d₁, d₂, h⟩ := scene hz (by decide) everyone_ok everyone_ok 0 0
  obtain ⟨w, hi, rfl, ez, -⟩ := h False enc zeros
  let old : Label idle toy := .born ⟨0, everyone, fun _ => w.spare.1⟩ 0 (fun _ => none) ⟨∅, fun _ => none, []⟩ ρ t
  obtain ⟨c, R, V, n, hR, pc, fc, dc⟩ := stores_forged (Γ := band) (H := H₀) (E := E₀) (old := old) (hi ▸ id : ¬ w.ideal) everyone_ok le_rfl
    (empty_inter _) (show #(honest everyone) ≤ 9 by decide) 0 [0] (show ∀ j ∈ [0], j ∈ honest everyone by decide)
  let name : Label idle toy := .moved old R 0 (fun _ => none) V
  let l := c.log.map (·.1)
  let B (NG N : ℕ) (P : Prop) : Client idle.N toy := fun _ => (fun r => P ∧ (∃ i, (r.2.stored i name).isSome) ∧ name.bare.Fit ∧
    r.2.Protects name.root ∧ ¬ r.2.Excused name.root [] ∧ r.2.born.length ≤ NG ∧ (r.2.first.map (·.2.2)).sum ≤ N) <$>
      aside In.law ((plays l).serve (Records.answer w.enc band H₀ E₀) empty)
  have e (NG N H E) : client w.enc band H E NG N (script l (name, [], σ)) = B NG N (Valid H (ρ, E ρ) t [] σ) := by
    funext k
    simp only [client, B, script, aside, serve_map, _root_.map_bind, Functor.map_map, _root_.bind_map_left]
    rw [← bind_pure_comp, ← blind rfl w.enc H H₀ E E₀]
    refine congrArg _ (funext fun r => ?_)
    erw [Engine.accepts_eq]; rfl
  have fit (x : Committee idle) : x.Fit := (congrArg card (empty_inter _)).trans_le (Nat.zero_le _)
  have m (E : Rho → Mat) := measurable_valid (ρ, E ρ) t [] σ
  refine ⟨w.enc, script l (name, [], σ), l.length, script_fair hz (by decide) (by decide) (by decide) he
    (by rw [List.length_map]; exact n.trans (show #(honest everyone) + 1 ≤ _ by decide)) _, fun NG N => ?_, fun N L pre S => ?_⟩
  · have pos : 0 < chance idle.C False (B NG N True) := by
      rw [← eq_true (show Valid H₀ (ρ, E₀ ρ) t [] σ from h₀), ← e, ← hi]
      refine c.wins (ez ▸ hz) ⟨h₀, ⟨0, by simp [State.stored, dc, name]⟩, ⟨fit _, fit _⟩, ⟨fit _, by simp [fc]⟩, ?_,
        by simp [State.born, fc], by simp [fc]⟩
      rintro ⟨a, _, _, _, _, _, -, ok, -, x⟩
      have := ok.2.1
      simp [pc] at x
      omega
    intro f
    have ef : f = fun H => 𝔼 E : Rho → Mat, chance idle.C False (B NG N (Valid H (ρ, E ρ) t [] σ)) := funext fun H => by simp only [f, winsAt, e]
    obtain ⟨mf, i⟩ := two_values m fun P => chance idle.C False (B NG N P)
    rw [← ef] at mf i
    have nn (H) : 0 ≤ f H := expect_nonneg fun _ _ => ENNReal.toReal_nonneg
    have q : 0 < ∫ H, f H ∂tables := (integral_pos_iff_support_of_nonneg nn i).2 ((pos_iff_ne_zero.2 hσ).trans_le (measure_mono fun H hH => by
      rw [ef]
      exact (expect_pos' (fun _ _ => ENNReal.toReal_nonneg) ⟨E₀, mem_univ _, by
        rw [eq_true (show Valid H (ρ, E₀ ρ) t [] σ from hH)]; exact pos⟩).ne'))
    exact ⟨mf, i, q, ofReal_integral_eq_lintegral_ofReal i (.of_forall nn) ▸ ENNReal.ofReal_pos.2 q⟩
  · intro g
    have eg : g = fun H => 𝔼 E : Rho → Mat, (linkTerms (B 0 N (Valid H (ρ, E ρ) t [] σ)) + oracleTerms idle toy 0 l.length) :=
      funext fun H => by simp only [g, termsAt, e, range_zero, sum_empty, zero_add]
    rw [eg]
    exact two_values m fun P => linkTerms (B 0 N P) + oracleTerms idle toy 0 l.length
end Gyre.Band.Records.Witness
