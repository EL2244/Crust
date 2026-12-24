import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Plan
import Quantum.Extract.Proof.ExactMixed
import Common.Tools.OracleTable
/-! # All oracles but one may be fixed -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {α σ : Type} (δ : Dare Γ)

abbrev Dare.Side (δ : Dare Γ) := Ora₃ Γ → Option δ.W
/-- The calls of this oracle go to a family of their own, and the others pass on. -/
def Dare.split : (z : Apart Γ) → Prog (Apart Γ ⊕ Ora₃ Γ) (Two Told fun _ => δ.W) (Told z) :=
  δ.route fun z => call (R := Two Told fun _ => δ.W) (.inl z)
/-- The two tables as one. -/
def Dare.join (u : δ.Side × Tab (Told (Γ := Γ))) : Tab (Told (Γ := Γ))
  | .inl z => (δ.pick z).elim (u.2 (.inl z)) fun f => (u.1 z).map f
  | .inr z => u.2 (.inr z)
namespace Chance
variable {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))
theorem under_inl (x : Q) (u : δ.Side × σ) :
    under h (keeps fun _ => Common.unif δ.W) (.inl x) u = (h x u.2).map fun r => (r.1, u.1, r.2) := by
  rw [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_inr (z : Ora₃ Γ) (u : δ.Side × σ) : under h (keeps fun _ => Common.unif δ.W) (.inr z) u =
    (ro (fun _ => Common.unif δ.W) z u.1).map fun r => (r.1, r.2, u.2) := by
  rcases e : u.1 z with _ | v
  · rw [under, ro_none _ e]; simp only [keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [under, ro_some _ e]; simp only [keeps, e, lawWith_pure, PMF.pure_map]
theorem join_other {_ : DecidableEq (Apart Γ)} {z : Apart Γ} (k : ∀ y, z = .inl y → δ.pick y = none) (u : δ.Side × Tab (Told (Γ := Γ))) :
    δ.join u z = u.2 z ∧ ∀ v, δ.join (u.1, update u.2 z v) = update (δ.join u) z v := by
  refine ⟨?_, fun v => funext fun y => ?_⟩
  · rcases z with z | z
    · rw [Dare.join, k z rfl]; rfl
    · rfl
  · by_cases e : y = z
    · subst e
      rcases y with y | y
      · rw [Dare.join, k y rfl]; simp only [Option.elim_none, update_self]
      · simp only [Dare.join, update_self]
    · rcases y with y | y <;> simp only [Dare.join, update_of_ne e]
theorem join_pick {_ : DecidableEq (Apart Γ)} {_ : DecidableEq (Ora₃ Γ)} {z : Ora₃ Γ} {f} (k : δ.pick z = some f) (u : δ.Side × Tab (Told (Γ := Γ))) (v) :
    δ.join (update u.1 z (some v), u.2) = update (δ.join u) (.inl z) (some (f v)) := funext fun y => by
  by_cases c : y = .inl z
  · subst c; rw [update_self, Dare.join, k]; simp only [Option.elim_some, update_self, Option.map_some]
  · rw [update_of_ne c]
    rcases y with y | y
    · simp only [Dare.join, update_of_ne (show y ≠ z from fun e => c (e ▸ rfl))]
    · rfl
theorem law_other {z : Apart Γ} (k : ∀ y, z = .inl y → δ.pick y = none) (u : δ.Side × Tab (Told (Γ := Γ))) :
    ((ro toldLaw z u.2).map fun r => (r.1, δ.join (u.1, r.2))) = ro toldLaw z (δ.join u) := by
  obtain ⟨a, b⟩ := @join_other Γ δ (fun a b => propDecidable (a = b)) z k u
  rcases e : u.2 z with _ | v
  · rw [ro_none _ e, ro_none _ (a.trans e), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk v) (b _))
  · rw [ro_some _ e, ro_some _ (a.trans e), PMF.pure_map]
theorem law_split (z : Apart Γ) (u : δ.Side × Tab (Told (Γ := Γ))) :
    (lawWith (under (ro toldLaw) (keeps fun _ => Common.unif δ.W)) (δ.split z) u).map (fun r => (r.1, δ.join r.2)) = ro toldLaw z (δ.join u) := by
  have other (k : ∀ y, z = .inl y → δ.pick y = none) : (lawWith (under (ro toldLaw) (keeps fun _ => Common.unif δ.W))
      (call (R := Two Told fun _ => δ.W) (.inl z)) u).map (fun r => (r.1, δ.join r.2)) = ro toldLaw z (δ.join u) := by
    rw [lawWith_call, under_inl, PMF.map_comp]; exact law_other δ k u
  rcases z with z | z
  swap; · exact other fun _ e => nomatch e
  rcases k : δ.pick z with _ | f
  · simp only [Dare.split, Dare.route, k, Option.elim_none]
    exact other fun y e => by cases e; exact k
  simp only [Dare.split, Dare.route, k, Option.elim_some]
  rw [lawWith_map, lawWith_call, under_inr, PMF.map_comp, PMF.map_comp]
  have now : δ.join u (.inl z) = (u.1 z).map f := by rw [Dare.join, k]; rfl
  rcases e : u.1 z with _ | v
  · rw [ro_none _ e, ro_none _ (now.trans (by rw [e]; rfl)), ← δ.law z f k, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk (f v)) (join_pick δ k u v))
  · rw [ro_some _ e, ro_some _ (now.trans (by rw [e]; rfl)), PMF.pure_map]; rfl
theorem mean_aside {Z : Type} {V : Z → Type} (k : (z : Z) → Prog (Q ⊕ Ora₃ Γ) (Two R fun _ => δ.W) (V z)) (p : Prog Z V α) (s : σ) (φ : α → ℝ≥0∞) :
    mean (lawWith h (aside (fun _ => Common.unif δ.W) (p.via k)) s) (fun r => φ r.1) =
      mean (lawWith (fun z u => lawWith (under h (keeps fun _ => Common.unif δ.W)) (k z) u) p (fun _ => none, s)) fun r => φ r.1 := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
theorem law_aside (p : Prog (Apart Γ) Told α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro toldLaw) p fun _ => none) (fun r => φ r.1) =
      mean (lawWith (ro toldLaw) (aside (fun _ => Common.unif δ.W) (p.via δ.split)) fun _ => none) fun r => φ r.1 := by
  have e : δ.join (fun _ => none, fun _ => none) = fun _ => none := funext fun
    | .inl z => by rw [Dare.join]; cases δ.pick z <;> rfl
    | .inr _ => rfl
  rw [mean_aside, ← e, ← lawWith_abs δ.join (law_split δ), Common.mean_map, e]
/-- Under a host that fixes the other oracles, the run reads the new family alone. -/
theorem mean_side {g : (z : Apart Γ) → Told z} {rest : (z : Apart Γ) → Prog (Q ⊕ Ora₃ Γ) (Two R fun _ => δ.W) (Told z)} {s : σ}
    (k : ∀ z T, lawWith (under h (keeps fun _ => Common.unif δ.W)) (rest z) (T, s) = .pure (g z, T, s)) (p : Prog (Apart Γ) Told α) (φ : α → ℝ≥0∞) :
    mean (lawWith h (aside (fun _ => Common.unif δ.W) (p.via (δ.route rest))) s) (fun r => φ r.1) =
      mean (lawWith (fun z T => lawWith (under (R' := Nothing) (fun e (_ : Unit) => e.elim) (keeps fun _ => Common.unif δ.W)) (δ.part g z) T) p
        (fun _ => none, ())) fun r => φ r.1 := by
  rw [mean_aside]
  have := lawWith_abs (h := fun z T => lawWith (under (R' := Nothing) (fun e (_ : Unit) => e.elim) (keeps fun _ => Common.unif δ.W)) (δ.part g z) T)
    (fun u : δ.Side × Unit => (u.1, s)) (h' := fun z u => lawWith (under h (keeps fun _ => Common.unif δ.W)) (δ.route rest z) u)
    (fun z u => ?_) p (fun _ => none, ())
  · rw [← this, Common.mean_map]
  rcases z with z | z
  swap; · exact (PMF.pure_map ..).trans (k _ _).symm
  rcases e : δ.pick z with _ | f
  · simp only [Dare.part, Dare.route, e, Option.elim_none]
    exact (PMF.pure_map ..).trans (k _ _).symm
  · simp only [Dare.part, Dare.route, e, Option.elim_some]
    rw [lawWith_map, lawWith_call, under_inr, lawWith_map, lawWith_call, under_inr, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
end Chance
open Chance

theorem parted : Parted := by
  intro Γ δ α p E c pos all
  have key := Extract.mix_le (Lifting.tabled_random (toldLaw (Γ := Γ)) fun _ => true) (p := aside (fun _ => Common.unif δ.W) (p.via δ.split))
    (p' := pure ()) (P := E) (P' := fun _ => True) le_rfl pos fun σ host s still => by
      choose g hg using fun z => still z s rfl
      refine le_trans (le_of_eq ?_) ((all g).trans (by simp))
      simp only [Extract.chance, Textbook.pr, ← mean_ind]
      rw [Dare.split, mean_side δ host (g := g) (fun z T => by rw [lawWith_call, under_inl, hg, PMF.pure_map]) p fun a => ind (E a),
        mean_aside δ _ _ p () fun a => ind (E a)]
  rw [zero_mul, zero_add, Textbook.pr, ← mean_ind, Env.mean_law] at key
  rw [Env.pr_eq_mean]
  refine le_trans (le_of_eq (congrArg _ ?_)) key
  exact ((Common.mean_pure _ fun s => mean (lawWith (ro toldLaw) (E <$> p) s) fun r => ind r.1).trans ((mean_lawWith_map (ro toldLaw) (fun r => ind r.1) E p _).trans (law_aside δ p fun a => ind (E a)))).trans
    (Common.mean_pure _ fun s => mean (lawWith (ro toldLaw) (aside (fun _ => Common.unif δ.W) (p.via δ.split)) s) fun r => ind (E r.1)).symm

end Glaze.Game.At228.Quantum.Argument.Agree
