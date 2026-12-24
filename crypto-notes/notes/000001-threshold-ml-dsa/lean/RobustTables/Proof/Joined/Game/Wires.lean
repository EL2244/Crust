import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.Fits

/-! # The wires of the run have degree `f`, and their points on corrupt holders are known -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTools (lies_point mem_holding wordPoint wordPiece)
open RobustTables.Sworn.Fitting (lies_fill lies_hom lies_hand hand_mem named_congr)
namespace Wiring
variable {U : Sets p.Party p.f}

theorem lies_elim {H R β : Type} [CommRing R] {π : Points H R} {d : ℕ} (o : Option β) {y : β → H → R} (h : ∀ b, Lies π Set.univ d (y b)) :
    Lies π Set.univ d fun l => o.elim 0 fun b => y b l := by
  cases o with
  | none => exact Lies.const _ _ _ 0
  | some b => exact h b
/-- Each wire of the run has degree `f` in the check ring. -/
theorem lies_run (S : J.Stage C) (y : J.RunWire) : Lies J.R.pts Set.univ p.f fun l => S.point U l y := by
  have up {y : p.Party → X.R.R₁} (h : Lies X.R.pts₁ Set.univ p.f y) : Lies J.R.pts Set.univ p.f fun l => J.R.emb (y l) :=
    lies_hom (π := X.R.pts₁) J.R.emb (fun _ => rfl) h
  have hU := U.2.le
  refine lies_elim S.known fun k => ?_
  cases y with
  | key₁ s i => exact up (lies_fill _ _ hU _ _)
  | key₂ s i => exact up (lies_fill _ _ hU _ _)
  | cover a c => exact lies_elim _ fun o => up (lies_fill _ _ hU _ _)
  | mask b n m =>
    refine lies_elim _ fun o => ?_
    by_cases h : n < J.R.deep ∧ m < 15
    · simp only [Course.Ground.mask, dif_pos h]; exact lies_fill _ _ hU _ _
    · simp only [Course.Ground.mask, dif_neg h]; exact Lies.const _ _ _ 0
  | last b s => exact lies_elim _ fun o => lies_fill _ _ hU _ _
  | blind b g i s => exact lies_elim _ fun o => lies_point _ _ _ _
  | word g x a j =>
    rcases x with x | x
    · exact up (lies_point X.R.pts₁ _ _ _)
    · exact lies_point J.R.pts _ _ _
  | entry g P j => exact lies_point _ _ _ _
theorem fill_named {H R : Type} [CommRing R] (π : Points H R) (a v v' : R) {B : Finset H} (y : H → R) {l : H} (hl : l ∈ B) :
    π.fill a B v y l = π.fill a B v' y l := by
  simp only [Points.fill, π.phi_mem a hl, mul_zero]
/-- The point of a corrupt holder on a word reads known streams alone. -/
theorem word_mem {R S : Type} [CommRing R] {π : Points p.Party R} (T : Slots π S) (P : Finset p.Party) (σ : Finset S)
    (hid hid' known : Sets p.Party p.f → RobustTools.Coeffs p.Party R) (j : p.Party) {l : p.Party} (hl : l ∈ C) :
    wordPoint T P σ (fun V => if V ∈ holding p.f C then hid V else known V) j l =
      wordPoint T P σ (fun V => if V ∈ holding p.f C then hid' V else known V) j l :=
  π.point_congr _ fun V hV => by
    have : V ∉ holding p.f C := fun h => hV (mem_holding.1 h hl)
    simp only [wordPiece, if_neg this]
/-- The point of a corrupt holder on a wire of the run reads what was named alone. -/
theorem point_mem (sub : C ⊆ U.1) {S S' : J.Stage C} (hk : S.known = S'.known) (ho : ∀ b, (S.offers b).map (·.1) = (S'.offers b).map (·.1))
    {l : p.Party} (hl : l ∈ C) (y : J.RunWire) : S.point U l y = S'.point U l y := by
  have m := sub hl
  have within (b : Name) {f f' : J.R.Offer × J.R.Masks → J.R.Λ} (h : ∀ o μ μ', f (o, μ) = f' (o, μ')) : (S.offers b).elim 0 f = (S'.offers b).elim 0 f' := by
    have := ho b
    rcases e : S.offers b with _ | ⟨o, μ⟩ <;> rcases e' : S'.offers b with _ | ⟨o', μ'⟩ <;> rw [e, e'] at this
    · rfl
    · cases this
    · cases this
    · obtain rfl : o = o' := Option.some.inj this
      exact h o μ μ'
  unfold Stage.point
  rw [hk]
  cases S'.known with
  | none => rfl
  | some k =>
    cases y with
    | key₁ s i => exact congrArg J.R.emb (fill_named _ _ _ _ _ m)
    | key₂ s i => exact congrArg J.R.emb (fill_named _ _ _ _ _ m)
    | cover a c => exact within _ fun o μ μ' => congrArg J.R.emb (fill_named _ _ _ _ _ m)
    | mask b n i =>
      refine within _ fun o μ μ' => ?_
      unfold Course.Ground.mask
      split_ifs
      exacts [fill_named _ _ _ _ _ m, rfl]
    | last b s => exact within _ fun o μ μ' => fill_named _ _ _ _ _ m
    | blind b g i s =>
      refine within _ fun o μ μ' => J.R.pts.point_congr _ fun V hV => ?_
      have : V ≠ U := fun e => hV (e ▸ m)
      rw [update_of_ne this, update_of_ne this]
    | word g x a j =>
      rcases x with x | x
      · exact congrArg J.R.emb (word_mem _ _ _ _ _ _ _ hl)
      · exact word_mem _ _ _ _ _ _ _ hl
    | entry g P j => exact word_mem _ _ _ _ _ _ _ hl
end Wiring
open Wiring

theorem wires : Wires := fun p X J _ _ C U ε fine ok => by
  refine ⟨fun W c y => ?_, fun w key a t s u src runs side tr l hl => ?_⟩
  · cases c with
    | word =>
      rcases y with y | y
      · exact lies_hand fine ok.ledger W.1 .word y
      · exact lies_hom (π := J.R.pts) J.ι (fun j => (ok.rings.1 _).trans (ok.ledger.words.1 j)) (lies_run W.2 y)
    | key => exact lies_hand fine ok.ledger W.1 .key y
    | wide => exact lies_hand fine ok.ledger W.1 .wide y
    | lane => exact lies_hand fine ok.ledger W.1 .lane y
  · have e : Sworn.handOf J.Y U.1 (worldOf w key a t s src runs side).1 l = Sworn.handOf J.Y U.1 (falseOf C a t u.1 src runs side).1 l := by
      refine hand_mem fine ok.ledger ?_ ?_ ?_ (fun d e h => ?_) hl <;> simp only [worldOf, falseOf, Sworn.worldOf, Sworn.falseOf, named_congr tr.1.1 tr.1.2.1]
      split_ifs
      exacts [(if_pos h).symm, rfl]
    funext c y
    cases c with
    | word =>
      rcases y with y | y
      · exact congrFun (congrFun e .word) y
      · refine congrArg J.ι (point_mem fine.sub tr.2.1.symm (fun b => ?_) hl y)
        simp only [worldOf, falseOf, tr.2.2]
        split_ifs
        · cases s.1.2.1.offers b <;> rfl
        · rfl
    | key => exact congrFun (congrFun e .key) y
    | wide => exact congrFun (congrFun e .wide) y
    | lane => exact congrFun (congrFun e .lane) y

end RobustTables.Knitting
