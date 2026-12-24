import ExactSeeds.Robust.Proof.LuckStep
import ExactSeeds.Robust.Proof.LuckStart
import ExactSeeds.Robust.Proof.Plan
import ExactSeeds.SlotRuns.Proof.LuckRun
/-! From the second middle game to the third: bad steps are rare, so the two games are close. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open scoped ENNReal

/-- The second middle game with a flag, which is set once a step is bad. -/
def Setup.midFlag (X : Setup) (μ : X.G.Streams) (x : X.In) (s : Prop × X.LeftSt) : PMF (Setup.In.Ans X x × Prop × X.LeftSt) :=
  (X.mid μ x s.2).map fun r => (r.1, s.1 ∨ X.Breaks μ x s.2 r, r.2)
/-- Without the flag it is the second middle game. -/
theorem midFlag_forget (X : Setup) (μ : X.G.Streams) {α : Type} (B : X.Caller α) (s : Prop × X.LeftSt) :
    (lawWith (X.midFlag μ) B s).map (fun r => (r.1, r.2.2)) = lawWith (X.mid μ) B s.2 :=
  lawWith_abs (h := X.midFlag μ) (h' := X.mid μ) Prod.snd (fun x s => (PMF.map_comp ..).trans (PMF.map_id (X.mid μ x s.2))) B s

namespace Setup.Luck
theorem coupled_pick {α β : Type} {Rel : α → β → Prop} {q : PMF α} {q' : PMF β} (h : Coupled Rel 1 0 q q') {a : α} (ha : a ∈ q.support) :
    ∃ b, Rel a b := by
  by_contra no
  have k := h (fun z => ind (z = a)) (fun _ => 0) (fun _ => ind_le_one _) fun z b r => (ind_neg fun e : z = a => no ⟨b, e ▸ r⟩).le
  rw [mean_const, mul_zero, add_zero, mean_ind_eq] at k
  exact ha (le_zero_iff.1 k)
/-- The game with the flag against the third middle game, for tests that agree off the flag. -/
theorem flagged (step : Proof.Steps) (X : Setup) (E : Rho → Mat) (μ : X.G.Streams) {α : Type} {B : X.G.Caller X.ρ (.plain X.H E) α}
    {n : Counts} (hn : n.Bound B) {F : α × Prop × X.LeftSt → ℝ≥0∞} {F' : α × X.RightSt → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (last : ∀ a s t, ¬ s.1 ∧ Inv μ none s.2 t → F (a, s) ≤ F' (a, t)) :
    mean (lawWith (X.midFlag μ) B (False, X.leftStart)) F ≤ mean (lawWith (X.shown μ) B X.rightStart) F' +
      3 * (((11 + 2 * X.G.most) * n.calls + n.offers : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg + n.calls * .ofReal X.G.perCall := by
  have empty : core (X := X) (fun _ => none) = fun _ => none := funext fun z => by cases z <;> rfl
  have run := SlotRuns.Proof.run_potential (h := X.midFlag μ) (h' := X.shown μ) (I := fun s t => ¬ s.1 ∧ Inv μ none s.2 t)
    (Bad := fun x s r => X.Breaks μ x s.2 (r.1, r.2.2)) (Φ := fun s => Phi μ s.2.1.1 s.2.1.2.1.1 s.2.2.2)
    (K := fun a b s => Sized n a b s.2) (o := hashing) (o' := offering)
    (fun x s t i G G' one rel => (mean_map _ _ _).le.trans (step X μ x s.2 t i.2 _ G' (fun _ => one _) fun r r' e => rel _ _
      ((Classical.em _).imp_right fun b => ⟨(e.resolve_left b).1, not_or.2 ⟨i.1, b⟩, (e.resolve_left b).2⟩)))
    (fun _ _ _ _ _ i ha hb k r hr => by
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact k.step (inv_ground i.2) ha hb w hw)
    (fun _ _ _ _ _ i ha _ k => (mean_map _ _ _).le.trans (phi_step (inv_ground i.2) ha k)) one last
    (p := B) (bound_hashing hn) (hn.offers.of_le fun x => by rcases x with _ | x <;> [skip; cases x] <;> simp [offering])
    (s := (False, X.leftStart)) ⟨id, inv_start⟩ ⟨by simp [leftStart, empty, Tab.size, Tab.dom], by simp [leftStart, used, Mem.start]⟩
  refine run.trans ?_
  rw [show Phi μ X.leftStart.1.1 X.leftStart.1.2.1.1 X.leftStart.2.2 = 0 from phi_start, zero_add, mul_add, add_right_comm, ← add_mul,
    add_assoc]
  refine add_le_add le_rfl (add_le_add ?_ le_rfl)
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  have : n.calls + n.offers ≤ 3 * total X n := by unfold total; nlinarith
  calc _ ≤ ((3 * total X n : ℕ) : ℝ≥0∞) * total X n := mul_le_mul_left (by exact_mod_cast this) _
    _ = _ := by unfold total; push_cast; ring
end Setup.Luck
open Setup

/-- The flag is rarely set. -/
theorem breaks_rare (step : Steps) (X : Setup) (E : Rho → Mat) (μ : X.G.Streams) (α : Type) (B : X.G.Caller X.ρ (.plain X.H E) α)
    (n : Counts) (hn : n.Bound B) : mean (lawWith (X.midFlag μ) B (False, X.leftStart)) (fun r => ind r.2.1) ≤
      3 * (((11 + 2 * X.G.most) * n.calls + n.offers : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg + n.calls * .ofReal X.G.perCall := by
  simpa only [mean_const, zero_add] using Luck.flagged step X E μ hn (F' := fun _ => 0) (fun r => ind_le_one r.2.1)
    fun _ _ _ i => (ind_neg i.1).le
/-- One ask keeps this: off the flag, some state of the third game meets the invariant. -/
theorem midFlag_keeps (step : Steps) (X : Setup) (μ : X.G.Streams) (x : X.In) (s : Prop × X.LeftSt)
    (h : ¬ s.1 → ∃ t, Inv μ none s.2 t) : ∀ r ∈ (X.midFlag μ x s).support, ¬ r.2.1 → ∃ t, Inv μ none r.2.2 t := by
  intro r hr n
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨t, i⟩ := h (not_or.1 n).1
  obtain ⟨w', e⟩ := Luck.coupled_pick (step X μ x s.2 t i) hw
  exact ⟨w'.2, (e.resolve_left (not_or.1 n).2).2⟩
/-- So it holds at the end of each run. -/
theorem midFlag_inv (step : Steps) (X : Setup) (μ : X.G.Streams) {α : Type} (B : X.Caller α) :
    ∀ r ∈ (lawWith (X.midFlag μ) B (False, X.leftStart)).support, ¬ r.2.1 → ∃ t, Inv μ none r.2.2 t :=
  lawWith_inv (Inv := fun s : Prop × X.LeftSt => ¬ s.1 → ∃ t, Inv μ none s.2 t) (midFlag_keeps step X μ) B fun _ => ⟨_, Luck.inv_start⟩

theorem hopMid_of (step : Steps) : HopMid := by
  intro X E μ α B n hn F hF
  rw [← midFlag_forget X μ B (False, X.leftStart), mean_map]
  refine Luck.flagged step X E μ hn (fun r => by split_ifs; exacts [le_rfl, hF _]) fun a s t i => ?_
  rw [if_neg i.2.tied.fair.1, ind_pos i.2.tied.fair.2, one_mul, i.2.tied.same]
  exact le_rfl
end ExactSeeds.Robust.Proof
