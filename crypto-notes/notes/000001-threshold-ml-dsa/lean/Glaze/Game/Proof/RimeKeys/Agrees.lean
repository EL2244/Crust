import Glaze.Game.Proof.RimeKeys.AgreesMoves
import Glaze.Game.Proof.RimeKeys.AgreesReal
import Glaze.Game.Proof.RimeKeys.AgreesBound
import Glaze.Game.Proof.RimeKeys.AgreesBelow
import Glaze.Game.Proof.Generated.PlantAgrees
/-! # Calls in order, but for collisions, late preimages and a coin that repeats -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ} {α σ : Type}

theorem kept (hR : runs j ≤ R) (hj : j ∉ C) (p : Prog (Move (scheme₇ Γ fun _ => test)) Move.Reply α) {g : Top Γ fun _ => test} {m : Mach Γ R}
    (k : Kept C j runs g m) : Runs test C j n Qr runs X (p.serve (ruling C n Qr (fun _ => test) runs) g) m fun r m' => Kept C j runs r.2 m' := by
  induction p generalizing g m with
  | ret a => exact Runs.pure k
  | draw l f ih => exact fun e b => ih b k e
  | ask x f ih => exact (keeps effects hR hj x g m k).bind fun r m' k' => ih r.1 k'
/-- The bound under each host, for each list of draws. -/
theorem compared (hR : runs j ≤ R) (hj : j ∉ C) (A) {Q : ℕ} (paid : Hybrid.Paid cost (caller C n Qr (fun _ => test) runs A) Q)
    (h : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (s : σ) :
    mean (lawWith h (aside Ora₇.law ((model₇ Γ (fun _ => test) True runs n.Qa n.Qs Qr).game C forged A)) s) (fun r => ind r.1) ≤
      mean (lawWith h ((caller C n Qr (fun _ => test) runs A).serve (machine test C j n Qr runs 1 X) {}) s) (fun r =>
        mean (lawWith h (valid r.1.1) r.2) fun ok => ind (ok.1 ∧ r.1.2.Won j r.1.1.1 r.1.1.2.1)) +
      Q * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512) := by
  have drop {α : Type} (p : Prog (Inner Γ) Inner.Ans α) : p.serve (plain test C j n Qr runs X) ({}, {}) =
      (fun r => (r.1, r.2.1)) <$> p.serve (watch test C j n Qr runs X) (({}, {}), False) :=
    (serve_abs Prod.fst (h := watch test C j n Qr runs X) (h' := plain test C j n Qr runs X)
      (fun y u => by simp only [watch, Functor.map_map]; exact id_map _) p ((({}, {}) : St Γ R), False)).symm
  have flag := seldom (effects : Effects test C j n Qr runs X) _ Q h s paid
  refine le_trans ?_ (add_le_add (below h _ (fun r hr => ?_) _ s) flag)
  swap
  · exact (mean_le _ fun ok _ => (ind_neg fun c => c.2.1 hr).le).antisymm zero_le
  rw [rewritten test C j n Qr runs X A σ h s, drop, drop, show caller C n Qr (fun _ => test) runs A = Prod.fst <$> whole test C n Qr runs A from rfl]
  simp only [serve_map, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
  refine mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun r hr down => mean_mono _ fun ok _ => ind_mono (And.imp_right fun win => ?_)
  obtain ⟨ok, good⟩ := (lawWith_leaves (kept hR hj _ ⟨ok_start, good_start⟩ _) s r hr).resolve_left down
  exact good.won ok.1 hj win

theorem _root_.Glaze.Game.RimeKeys.Plant.agrees : Agrees := by
  intro Γ test C j n Qr tests runs A _ one hj _ paid
  obtain rfl : tests = fun _ => test := funext one
  generalize n.q + 2 ^ 5 * n.qM = Q at paid ⊢
  generalize hN : ∑ i, runs i = N
  have e : (N * Q / 2 ^ 256 + 2 * Q ^ 2 / 2 ^ 512 : ℝ) = (Q * (N / 2 ^ 256 + 2 * Q / 2 ^ 512) : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.div_ne_top (by finiteness) (by simp))]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]; ring
  refine le_trans ?_ (add_le_add le_rfl (show (N * Q / 2 ^ 256 + 2 * Q ^ 2 / 2 ^ 512 : ℝ) ≤ _ by gcongr; norm_num))
  rw [e]
  refine Generated.Plant.Order.pr_le (world₃ Γ).env _ _ _ (by finiteness) fun X s =>
    (hN ▸ compared (X := X) le_rfl hj A paid _ s).trans (le_of_eq (congrArg (· + _) ?_))
  refine ((mean_lawWith_seq _ _ _ _ _).trans (mean_congr _ ?_)).symm
  rintro ⟨⟨⟨x, M, σ⟩, m⟩, s⟩ -
  refine (mean_lawWith_seq _ _ _ _ _).trans ?_
  exact mean_congr _ fun _ _ => mean_lawWith_pure ..

end Glaze.Game.RimeKeys.Plant.Order
