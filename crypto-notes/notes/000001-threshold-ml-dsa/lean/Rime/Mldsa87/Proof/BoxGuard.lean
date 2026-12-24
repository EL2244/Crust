import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.GuardRedraw
import Rime.Proof.Box.Renyi
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {κ I Q α Z σ : Type} {R : Q → Type} {V : Z → Type}
instance (z : Deep ρ W) : Countable z.Ans := by cases z <;> infer_instance
def startLaw (ρ : Row) (W : World ρ.n) (exact : Bool) : PMF Start := (unif (Key × Mat)).bind fun i => (count (Gs ρ W)).bind fun r =>
  (if exact then ρ.dist.exact else ρ.dist.given).map fun s => ⟨i.1, i.2, r, s⟩
abbrev Front.first (guard : Mat → Prop) (x : κ) (k : Start) : Front ρ W κ :=
  ⟨k, false, none, fun _ => none, decide (¬ guard k.A), .empty, x⟩
theorem on_first {ν : (z : Z) → PMF (V z)} {f f' : Prog Z V (I × σ)} (e : lazyT ν f (fun _ => none) = lazyT ν f' fun _ => none)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν f' h l).chance A := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (chance_nonneg _ _), Core.on_val, Core.on_val, e]
theorem on_opening (exact : Bool) (guard : Mat → Prop) (x : κ) (h : (y : Call ρ W) → Front ρ W κ → D ρ W (y.Reply × Front ρ W κ))
    (l : α → Front ρ W κ → D ρ W Bool) (A) : (Game.on Deep.law (opening exact guard x) h l).chance A =
    (Game.on Deep.law (sample (startLaw ρ W exact) >>= fun k => pure ((k.rho, k.A), Front.first guard x k)) h l).chance A := by
  refine on_first ?_ h l A
  show PMF.bind _ _ = PMF.bind _ _
  simp only [startLaw, PMF.bind_bind, PMF.bind_map]
  rfl
theorem avg_c {β : Type} (p : PMF β) (c : ℝ≥0∞) : Common.avg p (fun _ => c) = c := by
  unfold Common.avg; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
def ind' (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem ite_ind' (P : Prop) [Decidable P] : (if P then (1 : ℝ≥0∞) else 0) = ind' P := by
  unfold ind'; by_cases h : P <;> simp [h]
theorem start_rare (exact : Bool) (E : Mat → Prop) : chance (startLaw ρ W exact) (E ·.A) = chance (unif Mat) E := by
  rw [← avg_event, ← avg_event]
  simp only [startLaw, avg_bind', avg_map', avg_pair]
  simp only [ite_ind', avg_c]
theorem guards : Guards := fun ρ W C' _ _ _ _ B _ _ _ _ exact G G' H serves ε h₀ h => by
  unfold held'
  rw [on_opening, on_opening]
  refine on_differ _ _ _ _ _ _ _ B (¬ G' ·.A) ε (fun k e => ?_) ((start_rare exact (¬ G' ·)).trans_le h) h₀
  simp only [Front.first, not_not.1 e, and_true]
end Rime.Mldsa87.Box
