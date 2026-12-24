import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.SeatTask
import MoulinHelped.Counted.Proof.Programs.TopJoin
import MoulinHelped.Proof.Packed.SizeForms
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinHelped.Counted.Cheaters
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open scoped ENNReal
variable {I Q α I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V' : Z' → Type} {E : Library} {δ : ℝ≥0∞}

section
variable {M M' : Reduction} {o : Q → Bool} {rI : _root_.Cost.Rep I} {rα : _root_.Cost.Rep α} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'} {rI'' : _root_.Cost.Rep I''} {rα'' : _root_.Cost.Rep α''}
  {start start' out out' next next' : ℕ}
theorem stacked {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {U₀ : Port Q R} {U : Port Q' R'} {o' e n S S' mark}
    {J : Port (Q'' ⊕ L'.Z) (Two R'' L'.V)} (C : Cert' E δ M o L U₀ (ontoPort E U 64 e n) S rI rα rI' rα' start (fun _ => out) fun _ => next)
    (void : ∀ x v, o x → ¬ U₀.call x (.inl v)) (C' : Cert' E δ M' o' L' U J S' rI' rα' rI'' rα'' start' (fun _ => out') fun _ => next')
    (F : Fits' E (ontoPort E U 64 e n) U o' mark 64) (ho : out' ≤ next) :
    Cert' E δ (M.comp' M' mark (.num 0)) o (L.comp L') { U₀ with fee := fun x => U₀.fee x + 21 } ((ontoPort E U 64 e n).join' J) (twice' S S')
      rI rα rI'' rα'' (start + start' + 12) (fun _ => out + 12) fun _ => next' :=
  Cert'.comp C (C'.more (fee := U.fee) (out' := fun _ => next) (fun _ => le_rfl) le_rfl fun _ => ho) F
    fun x v s t k hx hc _ => absurd hc (void x v hx)
theorem size_stacked (M M' : Reduction) {mark : Code} (h : mark.size ≤ 40) : (M.comp' M' mark (.num 0)).size ≤ M.size + 3 * M'.size + 250 := by
  simp only [Reduction.comp', handler', Reduction.size, Code.size, Nat.size_zero]; omega
end
theorem join_low [Data Q''] [∀ x, Data (R'' x)] {ρ : ℕ} {U : Port Q' R'} {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} {e' : Z' → ℕ × Val}
    {n' : (z : Z') → Val → V' z} : (ontoPort E U 64 e n).join' (Port.low E R'' ρ e' n') = Port.low E R'' ρ (Sum.elim e e') (joint n n') := by
  unfold Port.join' Port.low; congr 1 <;> funext x <;> rcases x with _ | _ | _ <;> rfl
abbrev callMark : Code := .ite (ap .mul (ap .sub .fst (.num 8)) (ap .sub (.num 14) .fst)) (.num 1) (.num 0)
abbrev wrap (a : Code) : Code := .comp a (.pair (.comp .snd .fst) (.comp .snd .snd))
end MoulinHelped.Counted.Cheaters
