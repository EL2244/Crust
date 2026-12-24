import Block.Engine.Proof.Witness.Honest
/-! # An honest run in which one party holds all random values and names the public signs -/
open MoulinBlock.Engine MoulinBlock.Engine.Witness MoulinBlock.Engine.Witness.Small
noncomputable section
namespace Block.Joined.Path
open Classical Finset Function
open MoulinBlock.Engine.Witness.Calm (keptOf shares)
variable {G : Setup} (z : Spot → Fp)

/-- The reference string under which the party with the key 1 holds the values `z`. -/
def strOf : Crs G := Small.lone fun k => uncell fun c => z (k, c)
attribute [local irreducible] cell uncell Form.on
def loneCrew (h : Party G) (y : Signs) : Crew G := ⟨fun j => plainTape (if j = h then 1 else 0) 0, fun _ _ => ((0, y), 0, 1, 0), 0⟩
variable {z} {h : Party G} {y : Signs} {D : Scene G}
theorem bit_mem (j : Party G) : (if j = h then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
theorem lone_cells (hs : D.s = strOf z) (j) (x : Spot) :
    Calm.shares (loneCrew h y) D j (.inl x) = if j = h then z x else 0 := by
  refine (Calm.shares_inl j x).trans ((congrArg (cell · x.2) (phase_plain D hs
    (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = h) 0 x.1)).trans ?_)
  split_ifs
  exacts [cell_uncell _ _, cell_zero _]
theorem lone_val (hs : D.s = strOf z) (hh : h ∈ D.t.old) : (loneCrew h y).val D = D.L.exact z :=
  congrArg D.L.exact (funext fun x => (sum_congr rfl fun j _ => (Calm.shares_inl j x).symm.trans (lone_cells hs j x)).trans (by
    rw [sum_ite_eq', if_pos hh]))
theorem lone_fair (hD : Start D) : Calm.Fair (loneCrew h y) D :=
  ⟨ownR, sums_hold, hD, fun j _ => rangedOf _ j D.L.block _ (nulls G j _ 0 rfl _ (bit_mem j)).1⟩
theorem lone_calm (hD : Start D) (hh : h ∈ D.t.old) {out} (ho : ((loneCrew h y).ran D).1 = some out) :
    (fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf (loneCrew h y) D out j) else none) ∈
      (honestRun D 0 fun j => do D.party j (← drawn j D.L.block)).support := by
  have eq := (lone_fair (h := h) (y := y) hD).calm_eq (skip := ∅) (by simp) (by simp)
  have c0 := coins_plain (loneCrew h y) D rfl ⟨h, hh⟩
  have go (j) : ((loneCrew h y).τ j).Goes ((loneCrew h y).late D) j (challenge ((loneCrew h y).coins D).2.2) :=
    goes_plain _ j (by rw [late_c1, c0]) (late_lane _ _ c0) (bit_mem j) _ _
  rw [Calm.outcome, ho, Option.elim_some, if_pos fun j _ => Calm.pass_of_goes (go j)] at eq
  rw [lifts, PMF.mem_support_bind_iff]
  refine ⟨(loneCrew h y).τ, by
    rw [lawD_eq]
    exact (mem_support_family _).2 fun j =>
      lawD_eq false (taped j D.L.block) ▸ (nulls G j _ 0 rfl _ (bit_mem j)).1, ?_⟩
  rw [PMF.mem_support_bind_iff]
  exact ⟨(loneCrew h y).c, PMF.mem_support_uniformOfFintype _,
    (congrArg (_ ∈ PMF.support ·) eq).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
theorem lone_given {j} (hj : j ∈ D.t.new) : (∀ p, ((loneCrew h y).given D j).1 p = (loneCrew h y).val D (.inl (D.L.base p))) ∧
    ((loneCrew h y).given D j).2 = 0 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ ∈ D.t.to := by
    rcases e : D.t.to with _ | ρ
    · simp [Task.new, e] at hj
    · exact ⟨ρ, rfl⟩
  have n0 {α : Type} [Zero α] (e) : nth (0 : Fin 127 → α) e = 0 := by unfold nth; split <;> rfl
  refine ⟨fun p => (Calm.given_fst _ hρ j _).trans ?_, funext fun l => (Calm.given_snd _ hρ j l).trans ?_⟩
  · rw [base, Calm.one_on]
    simp [loneCrew, plainTape, n0]
  · simp [loneCrew, plainTape, n0]
theorem share_cell {j} (σ) (v) : D.share j σ (one v) = σ v ∧
    D.share j σ 0 = 0 := by
  constructor
  · rw [Scene.share, Calm.one_on]; simp [show ∀ v, (one v).2 = 0 from fun _ => rfl]
  · simp [Scene.share, Form.on, show (0 : Form).1 = 0 from rfl, show (0 : Form).2 = 0 from rfl]
theorem lone_signs (hh : h ∈ D.t.old) : ((loneCrew h y).coins D).1.2 = y := by rw [coins_plain (loneCrew h y) D rfl ⟨h, hh⟩]
end Block.Joined.Path
