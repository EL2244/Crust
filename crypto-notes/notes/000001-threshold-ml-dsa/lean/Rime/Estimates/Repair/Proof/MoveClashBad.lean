import Rime.Estimates.Proof.Guarded.PointBase
import Rime.Estimates.Repair.Proof.MoveClashHop
import Rime.Estimates.Repair.Proof.MoveMacBadPath
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

def watch : Z3 T → Bool
  | .inr (.inl (.h (.description _))) | .inr (.inl (.h (.other _))) | .inr (.inl (.h (.group ..))) | .inr (.inl (.h (.publicValues _))) =>
    true
  | _ => false
def mark : (z : Z3 T) → V3 T z → Dig
  | .inr (.inl (.h (.description _))), y => y
  | .inr (.inl (.h (.other _))), y => y
  | .inr (.inl (.h (.group ..))), y => y
  | .inr (.inl (.h (.publicValues _))), y => y
  | _, _ => 0
theorem unif_one (c : Dig) : (unif Dig).toOuterMeasure {y | y = c} ≤ .ofReal (1 / 2 ^ 512) := by
  rw [← unit512_real, ENNReal.ofReal_toReal unit512_ne_top]
  have : {y : Dig | y = c} = {c} := rfl
  rw [this, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]; rfl
theorem spread {c} : Spread (lostGame T c) watch mark (1 / 2 ^ 512) := by
  intro z z' y' hz _ _
  rcases z with z | ((x | rho | x | y) | cell)
  all_goals try (simp [watch] at hz; done)
  cases x
  all_goals first | (simp [watch] at hz; done) | exact unif_one _
theorem host_ora (z : Ora T) (s : Over G × Still.State T) :
    Law.nest (moves 1 T).host down (.ora z) s = .ask (.inr (.inl z)) fun y => .ret (y, s) := by
  obtain ⟨o, st⟩ := s
  change hostAt 1 (.ora z) o st = _
  unfold hostAt
  cases o.lost <;> rfl
theorem profile (c : Win) : (lostGame T c).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s hx => by
  cases x <;> simp [Call.isOra] at hx
  case ora z =>
    refine ⟨.ask (.inr (.inr (.inl z))) fun y => .ret y, ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    exact (congrArg lower (host_ora z s)).trans rfl
theorem calls_all {Q α : Type} {R : Q → Type} (c : Q → Bool) {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c p n := by
  induction p generalizing n with
  | ret _ => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem steps {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Still.Keygen.Fit T C' ld w) (c : Win) :
    (lostGame T c).Steps Call.isOra (onSide watch) (fun _ => True) (Keygen.work G w) :=
  let P := paced fit c 1
  ⟨fun _ => spends_of (Strict.Point.calls_lower (calls_all _ P.first)) (leaves_true _),
   fun x s _ _ => spends_of (Strict.Point.calls_lower (calls_all _ (P.host x s))) (leaves_true _),
   fun _ _ _ => Strict.Point.calls_lower (calls_pure _)⟩
end Rime.Estimates.Repair.Moves.Clash
