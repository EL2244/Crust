import ExactSeeds.Prep.Statement.Ideal
import ExactSeeds.Proof.Redraw
import ExactSeeds.Proof.BatchRounds
/-! # The forward draw of a page, and the coins as a program -/
noncomputable section
namespace ExactSeeds.Prep.Proof
open Classical Finset Function ExactSeeds.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known)
open scoped BigOperators ENNReal

variable {N : ℕ} {B : Batch.Program N}
theorem opensOn_eq (s : Start B) (ξ : Residues) : opensOn s ξ = openedBy s ξ := by
  unfold opensOn openedBy
  dsimp only
  congr 1
  funext u i j
  refine congrArg (Option.map · _) (funext fun l => ?_)
  rw [num_plus _ (Nat.mod_lt _ (by positivity)), placeAt, nearAt_eq rfl]
theorem opensOn_law (hB : B.Sound) (s : Start B) : (draw B s.r).map (opensOn s) = openings B s.r := ext_mean fun φ => by
  simpa only [mean_map, opensOn_eq, mean_const] using mean_plain ExactSeeds.Proof.batchLaw hB s fun o _ => φ o
theorem forward : Forward := fun _ _ s hB => ⟨fun _ _ h => (opened_eq hB h).trans (opensOn_eq ..).symm, opensOn_law hB s⟩
theorem coinsWritten : CoinsWritten := fun N B Δ z o m hB ho ⟨ζ, hm⟩ => ext_mean fun φ => by
  refine (mean_bind' (β := Δ.rule.Coins) (ideal B z.r) _ φ).trans
    (Eq.trans (mean_congr _ fun v hv => ?_) (mean_bind' (β := Δ.rule.Coins) (ideal B z.r) _ φ).symm)
  obtain ⟨k, f, g, ζ'⟩ := v
  have mix : (k, f, m.gates, ζ) ∈ (ideal B z.r).support := by
    simp only [ideal_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv hm ⊢
    obtain ⟨_, hk, _, hf, -, -, -, -, rfl, rfl, -⟩ := hv
    obtain ⟨-, -, -, -, _, hg, _, hz, -, -, rfl, rfl⟩ := hm
    exact ⟨_, hk, _, hf, _, hg, _, hz, rfl, rfl, rfl, rfl⟩
  have w := ExactSeeds.Proof.written N B (z.start m.nonces) hB o ho
  dsimp only
  split_ifs
  · exact congrArg (fun p => mean (p >>= _) φ) (w _ _ _ _ hm).symm
  · exact congrArg (fun p => mean (p >>= _) φ) (w _ _ _ _ mix).symm

variable {G : Setting} [G.Chosen] {Δ : Dealing B} (K : Link G Δ) (L : Reading G N) (A : Mat) (s : G.Func) (rid : G.Dg) (R : G.Record)
/-- The same page, with the openings first and the residues given them. -/
def opensGiven : PMF (Page K) := do
  let r := L.req R.req.prog
  let o ← openings B r; let (k, f, g, ζ) ← ideal B r
  let y : Page K := ⟨o, ← K.spare R.req.prog, Classical.arbitrary _, R, false, false⟩
  let ξ ← redraw B ((y.note K L A s rid).start (heldParts (L.start Δ.rule R.req.prog R.car) r)) o (o.parts B r k f g)
  pure { y with a := K.build R.req.prog (known (s.streams R.req.prog rid)) y.ε { ξ with mask := ζ } (← Δ.rest r) }
theorem opens_eq (hB : B.Sound) : opens K L A s rid R = opensGiven K L A s rid R := ext_mean fun φ => by
  simp only [opens, opensGiven, mean_bind', mean_pure', opensOn_eq]
  refine Eq.trans (congrArg _ (funext fun ε => mean_after ExactSeeds.Proof.batchLaw hB
    ((K.note L A R.req.prog (known (s.streams R.req.prog rid)) ε R.named R.stage .blank).start
      (heldParts (L.start Δ.rule R.req.prog R.car) (L.req R.req.prog))) fun o _ ξ =>
    mean (Δ.rest (L.req R.req.prog)) fun κ => φ ⟨o, ε, K.build R.req.prog (known (s.streams R.req.prog rid)) ε ξ κ, R, false, false⟩)) ?_
  simp only [after, mean_bind', mean_pure']
  refine Eq.trans ?_ ((congrArg _ (funext fun o => mean_comm (ideal B _) (K.spare _) _)).trans
    (mean_comm (openings B _) (K.spare _) _)).symm
  rfl
variable {K L A s rid R} in
theorem opens_record {y : Page K} (m : y ∈ (opens K L A s rid R).support) : y.R = R ∧ y.drawn = false ∧ y.mended = false := by
  simp only [opens, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, rfl, rfl⟩
theorem opens_law (hB : B.Sound) : (opens K L A s rid R).map (·.o) = openings B (L.req R.req.prog) := ext_mean fun φ => by
  simp only [opens_eq K L A s rid R hB, opensGiven, mean_map, mean_bind', mean_pure', mean_const]
end ExactSeeds.Prep.Proof
