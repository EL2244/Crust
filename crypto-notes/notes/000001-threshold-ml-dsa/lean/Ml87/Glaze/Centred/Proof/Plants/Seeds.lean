import Ml87.Glaze.Centred.Proof.Plants.SeedsKeep
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Seeds` at the constants of ML-DSA-87.
/-! # Seeds of sets around the corrupt parties may be left out -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Seeding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type}
variable {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {b : Notes π Γ.ρ} {T : Tb π Γ R₀} {ω ω' : Ω Γ.ρ}

/-! ## Seeds that no run holds yet -/
theorem Keep.congr (k : Keep C b T) (h : ∀ x U cm, (b.sec x).origin U = some cm → ω' (cm, U) = ω (cm, U)) :
    fill ω' b = fill ω b ∧ lift ω' T = lift ω T ∧ (Bad ω' T ↔ Bad ω T) := by
  have f (x) : fillSec ω' (b.sec x) = fillSec ω (b.sec x) := congrArg (Sec.mk _ _ _ · _ _) (funext fun U => by
    rcases e : (b.sec x).origin U with _ | cm
    · rfl
    · exact congrArg some (h x U cm e))
  have s (n) (a : T (.root n) ≠ none) : spot π ω' n = spot π ω n := by
    obtain ⟨-, x, -, -, e, -⟩ := k.names n a
    rw [spot, spot, e, conc_name, conc_name, f]
  refine ⟨congrArg (Notes.mk · _ _ _) (funext f), funext fun y => ?_, exists_congr fun n => and_congr_right fun a => or_congr ?_
    (exists_congr fun n' => and_congr_right fun _ => and_congr_right fun a' => by rw [s n a, s n' a'])⟩
  · rcases y with y | _ | _ | _
    · cases y <;> try rfl
      next sid G t =>
      simp only [lift, show (fun n => spot π ω' n = .root sid G t ∧ T (.root n) ≠ none) = fun n => spot π ω n = .root sid G t ∧ T (.root n) ≠ none from
        funext fun n => propext (and_congr_left fun a => by rw [s n a])]
    all_goals rfl
  · rw [s n a]
/-- The seeds that a run draws trade places with the secrets that stand for them. -/
def trade (P : PieceSet Γ.ρ → Prop) (cm : Dig) (x : Ω Γ.ρ × Box Γ.ρ) : Ω Γ.ρ × Box Γ.ρ :=
  (fun y => if y.1 = cm ∧ P y.2 then x.2 y.2 else x.1 y, fun U => if P U then x.1 (cm, U) else x.2 U)
theorem mean_trade (P cm) (K : Ω Γ.ρ × Box Γ.ρ → ℝ≥0∞) : mean (Common.unif _) (fun ω => mean (Common.unif _) fun s => K (ω, s)) =
    mean (Common.unif _) fun ω => mean (Common.unif _) fun s => K (trade P cm (ω, s)) := by
  have inv : Involutive (trade P cm) := fun x => Prod.ext (funext fun y => by
    by_cases c : y.1 = cm ∧ P y.2
    · obtain ⟨rfl, c⟩ := c; simp [trade, c]
    · simp only [trade, c, if_false]) (funext fun U => by by_cases c : P U <;> simp [trade, c])
  rw [← mean_unif_prod K, ← mean_unif_prod fun x => K (trade P cm x)]
  exact (mean_unif_equiv inv.toPerm K).symm

/-! ## One call -/
theorem step_le (k : Keep C b T) {y} (o : b.Open C R₀ y) (f : y.Ans × Safe π Γ R₀ → ℝ≥0∞) :
    mean (step C 4 z u y (b, T)) (fun r => mean (Common.unif _) fun ω => cut ω r.2.2 (f (r.1, fill ω r.2.1, lift ω r.2.2))) ≤
      mean (Common.unif _) fun ω => cut ω T (mean (step C 3 z u y (fill ω b, lift ω T)) f) := by
  have core {ω} {p p' : OnLow π Γ R₀ (y.Ans × Notes π Γ.ρ)} (h : ¬ Bad ω T → Rel ω (Fills ω) p p') :
      mean (lawWith (ro Low.law) p T) (fun r => cut ω r.2 (f (r.1.1, fill ω r.1.2, lift ω r.2))) ≤
        cut ω T (mean (lawWith (ro Low.law) p' (lift ω T)) fun r => f (r.1.1, r.1.2, r.2)) :=
    (reads_le p fun r => f (r.1.1, fill ω r.1.2, r.2)).trans (cut_le fun g => ⟨g, (h g).le _ _ _ fun _ _ _ e => by rw [e]⟩)
  by_cases d : ∃ i cm count keys, y = .deal i cm count keys
  · obtain ⟨i, cm, count, keys, rfl⟩ := d
    simp only [step, code, mean_map, dealing_four, dealing_three, mean_lawWith_sample_seq, ← mean_cut]
    simp only [mean_comm _ (Common.unif (Ω Γ.ρ))]
    rw [mean_trade (fun U => C ⊆ U.1 ∧ Deals i U) cm fun x => mean (lawWith _ (rest C 4 z u i cm count keys b (blanked C x.2)) T) fun r =>
      cut x.1 r.2 (f (r.1.1, fill x.1 r.1.2, lift x.1 r.2))]
    refine mean_mono _ fun ω _ => mean_mono _ fun s _ => ?_
    obtain ⟨e₁, e₂, e₃⟩ := k.congr (ω := ω) (ω' := (trade (fun U => C ⊆ U.1 ∧ Deals i U) cm (ω, s)).1) fun x U c a =>
      if_neg fun h => k.active x U c i a h.2.2 (by rw [show c = cm from h.1]; exact o.2.1)
    rw [show blanked C (trade (fun U => C ⊆ U.1 ∧ Deals i U) cm (ω, s)).2 = blanked C s from funext fun U => by
      by_cases c : C ⊆ U.1 <;> simp [blanked, trade, c]]
    refine (core fun _ => rel_rest fun U a c => if_pos ⟨rfl, a, c⟩).trans ?_
    rw [e₁, e₂, mean_cut, cut, cut, e₃]
  by_cases c : Locking.Coded y
  · simp only [Locking.step_code c, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun ω _ => core fun g => rel_code k g o d
  cases y with
  | peek =>
    refine (mean_pure ..).trans_le (mean_mono _ fun ω _ => cut_le fun g => ⟨g, le_of_eq ((congrArg (f ⟨·, _⟩) (funext fun y => ?_)).trans (mean_pure ..).symm)⟩)
    cases y <;> rfl
  | put n w =>
    have same (y) (p : ¬ Plain y) : written w T y = T y := by
      rcases y with y | _ | _ | _
      · cases y with
        | root => rw [written, show w _ = none from by_contra fun a => by simpa using o.2 _ a]; rfl
        | _ => exact absurd trivial p
      all_goals rfl
    refine (mean_pure ..).trans_le (mean_mono _ fun ω _ => cut_le fun g => ⟨mt (Bad.mono fun y p => (same y p).symm ▸ id) g,
      le_of_eq ((congrArg (f ⟨(), _, ·⟩) (funext fun y => ?_)).trans (mean_pure ..).symm)⟩)
    by_cases p : Plain y
    · rw [lift_plain p]
      cases y with
      | pub y => exact congrArg (w y).or (lift_plain p).symm
      | root => cases p
      | _ => rfl
    · rw [lift_root same p]
      rcases y with y | _ | _ | _
      · cases y with
        | root => rw [written, show w _ = none from by_contra fun a => by simpa using o.2 _ a]; rfl
        | _ => exact absurd trivial p
      all_goals rfl
  | _ => exact (c trivial).elim
theorem open_fill {y} : (fill ω b).Open C R₀ y ↔ b.Open C R₀ y := by cases y <;> rfl

theorem _root_.Glaze.Game.Generated.Plants.seeds : Seeds := fun Γ π R₀ C z E σ α RE H s p Q _ _ _ paid F le => by
  rw [Locking.mean_outcome, Locking.mean_outcome, ← mean_add_const]
  refine mean_mono _ fun u _ => ?_
  let ε : ℝ≥0∞ := Q * ((2 : ℕ) * (2 ^ 256)⁻¹)
  let Good (n : ℕ) (t : Safe π Γ R₀ × σ) := Keep C t.1.1 t.1.2 ∧ t.1.2.size + n ≤ Q
  have last (n t e) (g : Good n t) (le : e ≤ 1) : e ≤ mean (Common.unif (Ω Γ.ρ)) (fun ω => cut ω t.1.2 e) + ε := by
    refine le_trans ?_ (add_le_add_right (bad_le (le_self_add.trans g.2) g.1.formed g.1.two) _)
    rw [← mean_add]
    refine le_mean _ fun ω _ => ?_
    unfold cut; split
    · next h => rwa [ind_pos h, zero_add]
    · exact le_self_add
  refine (below (h := world C 3 z u H) (h' := world C 4 z u H) (E := F ∘ .inl) (F := fun a => F (.inr a)) (Good := Good)
    (Φ := fun _ t f => mean (Common.unif (Ω Γ.ρ)) (fun ω => cut ω t.1.2 (f ((fill ω t.1.1, lift ω t.1.2), t.2))) + ε) (fun _ => le _) (fun _ => le _) last
    (fun _ _ _ _ _ _ => by simp only [mean_add_const, ← mean_cut]; rw [mean_comm]) (fun x n t f g c good _ _ ih => ?_) paid
    (t := (({}, fun _ => none), s)) ⟨⟨fine_start, fun _ h => absurd rfl h, fun _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ h => absurd rfl h, fun _ _ => nofun⟩,
      by simp [Tab.size, Tab.dom]⟩).trans (add_le_add (mean_le _ fun ω _ => ?_) (by simp [ε, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]))
  swap
  · have : lift ω (fun _ => none : Tb π Γ R₀) = fun _ => none := funext fun y => by
      by_cases p : Plain y
      · exact lift_plain p
      · rcases y with y | _ | _ | _
        · cases y <;> first | exact absurd trivial p | exact lift_none rfl fun _ _ => rfl
        all_goals rfl
    unfold cut; split
    · exact zero_le
    · simp only [this]; rfl
  · cases x with
    | stop v => simp only [world, mean_pure]; exact last n t _ good (le _)
    | ext x =>
      simp only [world, mean_map, Sum.elim_inr, ← mean_cut]
      rw [mean_comm, ← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 (t.1, r.2) good
    | safe y =>
      simp only [world, open_fill]
      split
      · next o =>
        simp only [mean_map, Sum.elim_inr]
        refine le_trans ?_ (add_le_add_left (step_le good.1 o fun r => f (r.1, r.2, t.2)) _)
        rw [← mean_add_const]
        exact mean_mono _ fun r hr => ih r.1 (r.2, t.2) ⟨good.1.step o r hr, Locking.room good.2 c (Locking.size_step o r hr)⟩
      · simp only [mean_pure]; exact last n t _ good (le _)

end Glaze.Game.Generated.Plants.Seeding
