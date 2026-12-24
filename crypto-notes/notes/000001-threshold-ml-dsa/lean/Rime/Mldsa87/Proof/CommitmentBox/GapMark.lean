import Rime.Mldsa87.Proof.CommitmentBox.GapLaw
import Rime.Mldsa87.Proof.CommitmentBox.GapMarkBase
open Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_const Ex_comm piPMF_map)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat) (M z : ℕ)

def pairOf (r : Role ρ) (hh : Dig → Pack ρ Cn M) : Tape ρ × (Dig → Bool) :=
  (((r.shown O A).1, (r.shown O A).2, fun m => (entryOf O z A r (hh m)).1), fun m => (entryOf O z A r (hh m)).2)
def pairLaw (r : Role ρ) : PMF (Tape ρ × (Dig → Bool)) := (unif (Dig → Pack ρ Cn M)).map (pairOf O A M z r)
variable (B : Caller ρ n)
def hits (tm : Fin n → Tape ρ × (Dig → Bool)) : ℝ≥0∞ :=
  ∑ a, table B A (fun θ => (tm θ).1) a * Lemmas.Binding.ind (∃! θ, (a θ).map (tm θ).2 = some true)
theorem Ex_cast_marks (μ : Fin n → PMF (Role ρ)) :
    Lemmas.Binding.Ex ((piPMF μ).map fun roles => (⟨roles, z, fun a => ∃! θ, a θ = some true, false⟩ : Cast ρ n)) (fun c =>
                     Lemmas.Binding.Ex (unif (Fin n → Dig → Pack ρ Cn M)) fun f =>
                                      ((tapedLaw A B (tapes O A c f)).map fun r => c.flip != (r.1 && decide (c.fin (notes O A c f r.2)))) true) =
    Lemmas.Binding.Ex (piPMF fun θ => (μ θ).bind (pairLaw O A M z)) (hits A B) := by
  rw [Ex_map, ← Tok.Ex_pi_bind]
  refine congrArg _ (funext fun roles => ?_)
  simp only [Bool.false_bne]
  refine Eq.trans (congrArg _ (funext fun f => (sum_table A B (tapes O A ⟨roles, z, fun a => ∃! θ, a θ = some true, false⟩ f)
    (fun s => ∃! θ, notes O A ⟨roles, z, fun a => ∃! θ, a θ = some true, false⟩ f s θ = some true)).symm)) ?_
  rw [← pi_unif]
  exact Tok.Ex_pi_map (fun _ => unif (Dig → Pack ρ Cn M)) (fun θ hh => pairOf O A M z (roles θ) hh) (hits A B)

abbrev Twin (ρ : Row) := Tok.Twin Dig (Mldsa87.Mixes ρ) Dig (Cores ρ) (Cores ρ) (Cols ρ) (Tops ρ)
def pick1 (tw : Twin ρ) (bm : Dig → Bool) : Tape ρ := (tw.1.1, tw.1.2.1, fun m => if bm m then tw.2 m else tw.1.2.2 m)
theorem Ex_twins (sh : Fin n → Bool) (zr : ℝ) (tw : Fin n → PMF (Twin ρ)) :
    Lemmas.Binding.Ex (piPMF fun _ : Fin n × Dig => Tok.bias zr) (fun b' => Lemmas.Binding.Ex (piPMF tw) fun w => Tok.oneHit (table B A) sh w b') =
                     Lemmas.Binding.Ex (piPMF fun θ => (piPMF fun _ : Dig => Tok.bias zr).bind fun bm =>
                                      (tw θ).map fun t => (pick1 t bm, fun m => sh θ && bm m)) (hits A B) := by
  rw [Ex_pi_pairs, ← Tok.Ex_pi_bind]
  refine congrArg _ (funext fun bb => ?_)
  refine Eq.trans ?_ (Tok.Ex_pi_map tw (fun θ t => (pick1 t (bb θ), fun m => sh θ && bb θ m)) (hits A B))
  refine congrArg _ (funext fun w => ?_)
  refine Finset.sum_congr rfl fun a _ => congrArg _ (congrArg _ (propext (existsUnique_congr fun θ => ?_)))
  cases h : a θ <;> simp [h]
end Rime.Mldsa87.Tokens.Gapping
