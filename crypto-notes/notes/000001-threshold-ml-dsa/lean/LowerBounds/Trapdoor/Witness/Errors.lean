import LowerBounds.Trapdoor.Witness.Toy
/-! # Each error of the bound is needed

The inner proof is empty, and so is the set-up, which therefore hides the signer. The verifier's verdict `v` and the
extractor's output `s` are fixed. The toy signer has 10 bits of entropy, so the bound of part (i) fails at `ζ = 1/4`.
Each control meets the premises with one of the three errors at one and the other two at zero. Without that error in the
sum that `ζ` bounds, the claim would apply to the control at `ζ = 1/4`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Witness
open Classical Function Common
open scoped ENNReal

/-- A merge of two signers that sends nothing, with the verdict `v`. -/
abbrev empty (v : Prop) : Merge toy 2 where
  msg _ := []
  X := Empty
  A _ := Unit
  oracle := Env.closed
  PP := Unit
  setup _ := .ret ()
  Y := Unit
  inner _ _ _ := PMF.pure ()
  Out := Unit
  outer _ _ _ := .ret ()
  verify _ _ _ := .ret v
/-- The extractor that always returns `s`. -/
abbrev fixedAt (v : Prop) (s : Sg) (j : Fin 2) : Extractor (empty v) j where
  St := Unit
  start _ _ := .ret ((), ())
  answer x := x.elim
  finish _ _ := .ret s
/-- All tests, attackers and decoders, and the forgers that the proofs build. -/
def every (v : Prop) (s : Sg) : Efficient (empty v) where
  test _ := True
  attacker _ := True
  extractor {j} E := E = fixedAt v s j
  forger B := ∃ j, B = (fixedAt v s j).quiet ∨ B = (fixedAt v s j).forger
  decoder _ _ := True

variable (v : Prop) (s : Sg)

theorem closed : (every v s).Closed where
  honest := trivial
  tested _ _ := trivial
  negate _ _ := trivial
  missTest _ _ _ := trivial
  quiet {j} _ h := ⟨j, .inl (by rw [h])⟩
  forger {j} _ h := ⟨j, .inr (by rw [h])⟩

theorem accepts (B : (empty v).Attacker) : (empty v).accept B = if v then 1 else 0 := by
  have : (empty v).acceptE B = if v then 1 else 0 := by
    rw [Merge.acceptE]
    refine (congrArg _ (funext fun x => ?_)).trans (ex_const _ _)
    obtain ⟨w, ⟨⟩⟩ := x
    refine (congrFun (congrArg DFunLike.coe (distr_eq ((B w).bind _)).symm) True).trans ?_
    rw [distr_bind, bind_apply_ex]
    refine (congrArg _ (funext fun o => ?_)).trans (ex_const _ _)
    change distr (.ret v) True = _
    rw [distr_ret, PMF.pure_apply]
    by_cases h : v <;> simp [h]
  rw [Merge.accept_eq, this]; split_ifs <;> simp

theorem rest_eq (j : Fin 2) (p : Prog Empty (fun _ => Unit) (Option Unit)) (l : Log toy) :
    runs (Γ := toy) () ((fixedAt v s j).rest p ()) l = (distr p).map fun _ => (s, l) := by
  induction p with
  | ret a => rw [distr_ret, PMF.pure_map]; exact runs_ret ..
  | draw q k ih => rw [distr_draw, PMF.map_bind]; exact (runs_draw ..).trans (congrArg _ (funext ih))
  | ask x _ _ => exact x.elim
theorem first_at (j : Fin 2) (k) : (fixedAt v s j).first k = PMF.pure (((), ()), []) := runs_ret ..

theorem extracts_valid (j : Fin 2) (B : (empty v).Attacker) : (fixedAt v (some 0) j).extract B = 1 := by
  have : (fixedAt v (some 0) j).extractE B = 1 := by
    rw [Extractor.extractE]
    refine (congrArg _ (funext fun k => ?_)).trans (ex_const _ _)
    rw [first_at, ex_pure, rest_eq, ex_map]
    simp [Extractor.winE, Pass.valid_eq, ex_const]
  rw [Extractor.extract_eq, this]; simp

theorem hides : Hides (fixedAt v s) 0 := fun j j' => by
  have : (fixedAt v s j).view = (fixedAt v s j').view := by
    ext w; rw [apply_eq_ex, apply_eq_ex, Extractor.ex_view, Extractor.ex_view]
    simp only [first_at, ex_pure]
  rw [this, statDist_self]

theorem tail_none (j : Fin 2) (pks) (σ : Fin 2 → Option Sg) (l : Log toy) :
    ex (runs (Γ := toy) () ((fixedAt v none j).tail () pks () σ) l) (winF (Γ := toy) ()) = 0 := by
  rw [Extractor.tail, runs_draw, ex_bind]
  refine (congrArg _ (funext fun t => ?_)).trans (ex_const _ _)
  have : ex (runs (Γ := toy) () (.ret (([] : Bytes), (none : Sg))) l) (winF (Γ := toy) ()) = 0 := by
    rw [runs_ret, ex_pure]; simp [winF, Pass.valid_eq]
  rcases t with _ | ⟨σ, y⟩ <;> exact this

theorem strong_none : ∀ B, (every v none).forger B → toy.suf Env.closed B ≤ 0 := by
  rintro B ⟨j, rfl | rfl⟩ <;> rw [suf_eq] <;> refine le_of_eq (ENNReal.toReal_eq_zero_iff _ |>.2 (.inl ?_)) <;> rw [sufE] <;>
    refine (congrArg _ (funext fun c => ?_)).trans (ex_const _ 0)
  · have : (fixedAt v none j).quiet c.1 = .draw (keys toy 2) fun _ => .ret ([], none) := rfl
    rw [this, runs_draw, ex_bind]
    simp only [runs_ret, ex_pure, winF, Pass.valid_eq]; simp [ex_const]
  · rw [Extractor.runs_forger, ex_bind]
    refine (congrArg _ (funext fun k => ?_)).trans (ex_const _ 0)
    rw [ex_bind]
    change ex (runs (Γ := toy) () (.ret ((), ())) []) _ = 0
    rw [runs_ret, ex_pure, ex_bind]
    refine (congrArg _ (funext fun σ₀ => ?_)).trans (ex_const _ 0)
    split_ifs
    · rw [ex_bind]
      exact (congrArg _ (funext fun s => tail_none v j _ _ _)).trans (ex_const _ 0)
    · exact tail_none v j _ _ _

/-- The set-up hides the signer, signatures have 10 bits of entropy under each key, and the bound at `ζ = 1/4` fails. -/
def Breaks : Prop := Hides (fixedAt v s) 0 ∧ KeysSpread (empty v) 10 0 ∧
  Real.logb 2 (Fintype.card (empty v).Y) < (2 : ℕ) * minBits 10 0 (1 / 4)

theorem breaks : Breaks v s := by
  refine ⟨hides v s, (list 2).spread, ?_⟩
  have t := entropy_term (min (1 / 4) (1 / 2))
  rw [Fintype.card_unit, minBits]; push_cast; rw [Real.logb_one]; linarith

/-- **Control: strong unforgeability.** An extractor that forges needs no inner proof. -/
theorem strong_needed : Premises (every True (some 0)) (fixedAt True (some 0)) 0 0 1 ∧ Breaks True (some 0) :=
  ⟨⟨closed _ _, fun _ => rfl, by simp [accepts], fun j B _ => by simp [accepts, extracts_valid],
    fun B _ => by rw [suf_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using sufE_le_one B)⟩,
    breaks _ _⟩

/-- **Control: extraction.** A verifier that accepts everything needs no inner proof, and nothing is extracted. -/
theorem extraction_needed : Premises (every True none) (fixedAt True none) 0 1 0 ∧ Breaks True none :=
  ⟨⟨closed _ _, fun _ => rfl, by simp [accepts], fun j B _ => by simp [accepts, Extractor.extract_eq],
    strong_none _⟩, breaks _ _⟩

/-- **Control: completeness.** A verifier that accepts nothing needs no inner proof. -/
theorem completeness_needed : Premises (every False none) (fixedAt False none) 1 0 0 ∧ Breaks False none :=
  ⟨⟨closed _ _, fun _ => rfl, by simp [accepts], fun j B _ => by simp [accepts, Extractor.extract_eq],
    strong_none _⟩, breaks _ _⟩

end LowerBounds.Trapdoor.Witness
