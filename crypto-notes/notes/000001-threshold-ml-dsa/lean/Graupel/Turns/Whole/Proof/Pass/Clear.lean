import Graupel.Proof.Release.Clear
import Graupel.Turns.Whole.Proof.Pass.Reading
import Graupel.Turns.Whole.Statement.Pass.Clear
/-! # Graupel with tokens: from the record on ciphertexts to the record in the clear -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (serve_eq self_leaves via_leaves serve_leaves)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes)
theorem chance_eq (C : Finset Party) (A : Adversary F Z (Forgery types)) :
    chance F Z (goal F Z) C A = (Env.random Oracle.dist).Pr (keys >>= fromKeys F Z (answer F Z) C A) := by
  refine congrArg (Env.random Oracle.dist).Pr ?_
  simp only [play, scheme, deal, keys, Hop.via_bind, map_eq_pure_bind, LawfulMonad.bind_assoc]
  rfl
theorem stays {p : Party → Secrets} (x : Move (scheme F Z)) (g : Config (scheme F Z)) (h : ∀ i, Reached Z (p i) (g.state i)) :
    Leaves (fun r => ∀ i, Reached Z (p i) (r.2.state i)) ((model F Z).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun c => c.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    refine Leaves.bind (P := fun r : (_ × State E) × _ => Reached Z (p i) r.1.2)
      (serve_leaves (P := fun r : _ × State E => Reached Z (p i) r.2) _ (via_leaves _ ?_) _) ?_
    · cases input Z (State.secrets (g.state i)) x with
      | none => exact h i
      | some y => exact Leaves.map _ (via_leaves _ ((self_leaves _).mono fun y u => .step (h i) u))
    · rintro ⟨⟨y, s⟩, z⟩ u j
      by_cases e : j = i
      · subst e; exact (congrArg (Reached Z _) (dif_pos rfl)).mpr u
      · exact (congrArg (Reached Z _) (dif_neg e)).mpr (h j)
theorem same_entries {κ : Keys} (right : E.Right κ) a K b (g : Config (scheme F Z))
    (h : ∀ i, Reached Z (dealt F Z κ a K b i).secrets (g.state i)) (x) (r) :
    meeting F Z (fun _ _ => Release.Clear κ) g x r = entries F Z g x r := by
  unfold entries meeting
  split
  swap; · rfl
  next i run v' _ _ =>
  dsimp only
  cases told : State.run (g.state i) run with
  | told t rid view live =>
    dsimp only
    refine List.filterMap_congr fun n _ => ?_
    cases m : live n with
    | none => rfl
    | some k =>
      cases v' n with
      | none => rfl
      | some l =>
        obtain ⟨-, -, ⟨α, block⟩, iff⟩ := decrypts E Z κ a _ g.state (fun _ => ⟨rfl, rfl, rfl, rfl⟩) h i run t rid view live
          told n k m
        exact if_congr ⟨fun c => (iff α right block l).2 (c α block), fun o α' block' => (iff α' right block' l).1 o⟩ rfl rfl
  | _ => rfl
theorem rest_eq {κ : Keys} (right : E.Right κ) (C A) :
    fromKeys F Z (clearAnswer F Z κ) C A κ = fromKeys F Z (answer F Z) C A κ := by
  unfold fromKeys
  refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg _ (funext fun b => congrArg (· >>= _) ?_)))
  refine serve_eq (I := fun g => ∀ i, Reached Z (dealt F Z κ a K b i).secrets (g.1.state i)) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (stays F Z x g.1 u)) _ _ fun _ => .start _
  exact congrArg (· <$> _) (funext fun r => by rw [same_entries F Z right a K b g.1 u])
theorem keys_law : lazy Oracle.dist keys (fun _ => none) = keyGenDist :=
  Hop.Moment.tables.1 _ _ _ _ _ Graupel.Oracle.dist Oracle.dist Sum.inl (fun _ => id) keyGen Sum.inl_injective fun _ => PMF.map_id _
/-- Two games that agree on right keys differ by ε at most. -/
theorem apart_le {f f' : Keys → Prog Oracle Oracle.Ans Prop} (same : ∀ κ, E.Right κ → f κ = f' κ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : E.Correct ε) : (Env.random Oracle.dist).Pr (keys >>= f) ≤ (Env.random Oracle.dist).Pr (keys >>= f') + ε := by
  let H := (Env.random Oracle.dist).answer
  let s₀ : (Env.random Oracle.dist).σ := fun _ => none
  let μ := lawWith H keys s₀
  have form (f : Keys → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).law (keys >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Oracle.dist).law (keys >>= f) = (lawWith H (keys.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have bad : ∑' r, μ r * (if ¬ E.Right r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have : keyGenDist = μ.map Prod.fst := keys_law.symm.trans (Common.Channels.Quantum.lazy_eq_lawAns _ _ _)
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Oracle.dist).law (keys >>= f) True ≤ (Env.random Oracle.dist).law (keys >>= f') True + .ofReal ε := by
    rw [form, form]
    refine le_trans ?_ (add_le_add le_rfl bad)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases u : E.Right r.1
    · rw [same _ u]; exact le_self_add
    · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  unfold Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]
theorem inClear : InClear := fun _ F Z C A => ⟨chance_eq F Z C A, fun ε h0 h => by
  have up := apart_le (fun κ u => rest_eq F Z u C A) h0 h
  have down := apart_le (fun κ u => (rest_eq F Z u C A).symm) h0 h
  rw [chance_eq, forgeClear]
  exact abs_le.2 ⟨by linarith, by linarith⟩⟩
theorem quantum_step {D ε o m c : ℝ} (hD : 0 ≤ D) (he : 0 ≤ ε) :
    quantumTokensBound D ε o m c + ε ≤ quantumTokensBound D (2 * ε) o m c := by
  unfold quantumTokensBound
  have := Release.root_step ε (2 ^ (-193 : ℝ) + (1.048 * (√(m + rejection c) + √(D / 2 ^ 315)) ^ 2) ^ (4095 / 4096 : ℝ))
    (√(D / 2 ^ 316) + D / 2 ^ 250) he (by positivity) (by positivity)
  simp only [← add_assoc] at this ⊢
  linarith
theorem clearBounds (a : Unforgeable) (b : MembersAlone) : ClearBounds := fun E F Z C ε M fit few pos right =>
  have up A := (abs_le.1 ((inClear E F Z C A).2 ε pos right)).2
  ⟨fun A qH caps => ⟨by
      have := a E F Z C ε A qH M fit few pos right caps; have := up A
      unfold tokensBound at *
      linarith, fun no => by
      have := (b E F Z C ε fit few pos right no).1 A qH M caps; have := up A
      unfold tokensBound at *
      linarith⟩, fun B q d h no caps sends => (sub_le_iff_le_add'.1 (up B.shadow)).trans
    ((add_le_add ((b E F Z C ε fit few pos right no).2 B q d h M caps sends) le_rfl).trans
      (quantum_step (by unfold calls; positivity) pos))⟩
end Graupel.Turns.Whole.Pass
