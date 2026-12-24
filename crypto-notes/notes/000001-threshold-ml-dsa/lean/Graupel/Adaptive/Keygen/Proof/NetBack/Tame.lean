import Graupel.Adaptive.Keygen.Proof.NetBack.Far
import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
/-! # Part (b) on the lattice engine: the first draws in the simulator's runs are short but for a small chance -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common
open Moulin.Engine (Setup Face Rules Crs Trapdoor PartyProg lawD Quiet inIdeal Mid Mode)
open Net (Next)
open Net.Exact (ideal_map ahead_quiet)
open scoped ENNReal
variable {G : Setup} {X : Face G} {τ α β : Type} {g : (z : X.Q ⊕ Empty) → τ → PMF (Two X.R Nothing z × τ)} {ρ : Rules G} {s : Crs G}
  {π : Trapdoor G} {W : Moulin.Engine.World G} {t : τ}

theorem ideal_bind (p : Moulin.Engine.Mid X α) (f : α → Moulin.Engine.Mid X β) : inIdeal (p >>= f) = inIdeal p >>= fun a => inIdeal (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih =>
    cases x with
    | base x => exact congrArg (Prog.ask _) (funext ih)
    | draw e l => exact congrArg (Prog.draw _) (funext ih)
    | enter v e => exact ih _
theorem mem_bind {p : Moulin.Engine.Mid X α} {f : α → Moulin.Engine.Mid X β} {r} (m : r ∈ (lawWith g (inIdeal (p >>= f)) t).support) :
    ∃ a ∈ (lawWith g (inIdeal p) t).support, r ∈ (lawWith g (inIdeal (f a.1)) a.2).support := by
  rw [ideal_bind] at m; exact mem_lawWith_seq.1 m
/-- The party, the task and the first draws of each run. -/
def marks (W : Moulin.Engine.World G) := W.runs.map fun b => (b.party, b.dg.1, b.x)
theorem marks_set {i a b} (run : W.runs[i]? = some a) (V : Moulin.Engine.World G) (v : V.runs = W.runs.set i b)
    (e : (b.party, b.dg.1, b.x) = (a.party, a.dg.1, a.x)) : marks V = marks W := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 run
  rw [marks, v, List.map_set, e]
  exact (congrArg _ (List.getElem_map ..).symm).trans (List.set_getElem_self (by simpa using l))
theorem settle_marks {μ : Mode X} {i a b p} (run : W.runs[i]? = some a) (e : (b.party, b.dg.1, b.x) = (a.party, a.dg.1, a.x)) :
    ∀ r ∈ (lawWith g (inIdeal (W.settle μ i b p)) t).support, marks r.1.2 = marks W := fun r m => by
  obtain ⟨⟨(_ | k) | ⟨_, k⟩, _⟩, -, m⟩ := mem_bind m <;> rw [show r = _ from mem_lawWith_pure.1 m]
  · exact marks_set run _ rfl e
  · dsimp only; split_ifs <;> exact marks_set run _ rfl e
  · exact marks_set run _ rfl e
theorem four_marks {μ : Mode X} {d} : ∀ r ∈ (lawWith g (inIdeal (W.four μ d)) t).support, r.1.2.runs = W.runs := fun r m => by
  unfold Moulin.Engine.World.four at m
  split at m
  · rw [show r = _ from mem_lawWith_pure.1 m]
  · rw [ideal_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; rfl
theorem other_marks {μ : Mode X} {x} (n : ∀ j a, x ≠ .start j a) :
    ∀ r ∈ (lawWith g (inIdeal (Moulin.Engine.answer ρ s μ x W)) t).support, marks r.1.2 = marks W := fun r m => by
  rcases x with x | ⟨j, a⟩ | i | ⟨e, d⟩ | ⟨i, v⟩ | ⟨i, y, held, off⟩ | _ <;> simp only [Moulin.Engine.answer] at m
  · split_ifs at m
    · rw [ideal_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; rfl
    · rw [show r = _ from mem_lawWith_pure.1 m]
  · exact (n j a rfl).elim
  · rw [show r = _ from mem_lawWith_pure.1 m]
    rcases run : W.runs[i]? with _ | a
    · rfl
    rw [Option.filter_some]
    split_ifs
    exacts [marks_set run _ rfl rfl, rfl]
  · split_ifs at m
    · rw [ideal_map] at m; obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m; exact congrArg (List.map _) (four_marks y hy)
    all_goals rw [show r = _ from mem_lawWith_pure.1 m]
  · rcases run : W.runs[i]? with _ | a <;> simp only [run] at m
    · rw [show r = _ from mem_lawWith_pure.1 m]
    split_ifs at m
    · rw [ideal_map] at m; obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m; dsimp only; split_ifs <;> rfl
    · rw [show r = _ from mem_lawWith_pure.1 m]
  · rcases run : W.runs[i]? with _ | a <;> simp only [run] at m
    · rw [show r = _ from mem_lawWith_pure.1 m]
    rcases wait : a.wait with _ | ⟨e, k⟩ <;> simp only [wait] at m
    · rw [show r = _ from mem_lawWith_pure.1 m]
    by_cases tests : (a.dg.2 = [] → y.nonces a.party = .inl i ∧ ∀ j m, y.nonces j = .inl m → m < W.runs.length) ∧
      ∀ n ∈ e, W.Tests a.party n a.dg
    swap
    · rw [if_neg tests] at m; rw [show r = _ from mem_lawWith_pure.1 m]; exact marks_set run _ rfl rfl
    rw [if_pos tests] at m
    by_cases four : e = some .four
    · rw [if_pos four] at m
      obtain ⟨y, hy, m⟩ := mem_bind m
      have same := four_marks y hy
      exact (settle_marks (a := a) (same ▸ run) (by rfl) r m).trans (congrArg (List.map _) same)
    · rw [if_neg four, pure_bind] at m; exact settle_marks run (by rfl) r m
  · rw [show r = _ from mem_lawWith_pure.1 m]
/-- A run of the first honest party has long first draws. -/
def Long (W : Moulin.Engine.World G) : Prop := ∃ y ∈ marks W, (Moulin.Engine.honest y.2.1.old).head? = some y.1 ∧ ¬ Modest y.2.2
def risk (n : ℕ) (W : Moulin.Engine.World G) : ℝ≥0∞ := ind (Long W) + (n - (marks W).length : ℕ) * .ofReal (2 ^ (-200 : ℝ))
theorem start_marks {μ : Mode X} {j a} : ∀ r ∈ (lawWith g (inIdeal (Moulin.Engine.answer ρ s μ (.start j a) W)) t).support,
    marks W <+: marks r.1.2 := fun r m => by
  simp only [Moulin.Engine.answer] at m
  split_ifs at m
  rotate_right
  · rw [show r = _ from mem_lawWith_pure.1 m]
  all_goals
    obtain ⟨⟨x | _, _⟩, -, m⟩ := mem_bind m
    · rw [settle_marks (List.getElem?_concat_length ..) rfl r m]; exact ⟨_, (List.map_append ..).symm⟩
    · rw [show r = _ from mem_lawWith_pure.1 m]
theorem long_stays {μ : Mode X} (x) (e : Long W) : ∀ r ∈ (lawWith g (inIdeal (Moulin.Engine.answer ρ s μ x W)) t).support, Long r.1.2 := fun r m => by
  obtain ⟨y, my, e⟩ := e
  by_cases q : ∃ j a, x = .start j a
  · obtain ⟨j, a, rfl⟩ := q; exact ⟨y, (start_marks r m).subset my, e⟩
  · exact ⟨y, (other_marks (fun j a u => q ⟨j, a, u⟩) r m).symm ▸ my, e⟩
theorem risk_step (tails : Tails) (x) :
    mean (lawWith g (inIdeal (Moulin.Engine.answer ρ s (mode ρ s π) x W)) t) (fun r => risk ρ.nb r.1.2) ≤ risk ρ.nb W := by
  by_cases q : ∃ j a, x = .start j a
  swap
  · exact mean_le _ fun r m => by simp only [risk, Long, other_marks (fun j a u => q ⟨j, a, u⟩) r m, le_refl]
  obtain ⟨j, a, rfl⟩ := q
  simp only [Moulin.Engine.answer]
  by_cases ok : a.Ok ∧ j ∈ (a.old ∪ a.new) \ G.C ∧ W.runs.length < ρ.nb ∧ ((Moulin.Engine.honest a.old).head? = some j ∧ a.to.isSome →
    W.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R)
  swap
  · rw [if_neg ok]; exact (mean_pure ..).le
  rw [if_pos ok]
  have len : (marks W).length = W.runs.length := List.length_map ..
  have next (x) (p u) : ∀ r ∈ (lawWith g (inIdeal (Moulin.Engine.World.settle (mode (X := X) ρ s π)
      { W with runs := W.runs ++ [Net.opened j a x] } W.runs.length (Net.opened j a x) p)) u).support, risk ρ.nb r.1.2 ≤
      ind (Long W) + (ρ.nb - (W.runs.length + 1) : ℕ) * .ofReal (2 ^ (-200 : ℝ)) + ind ((Moulin.Engine.honest a.old).head? = some j ∧ ¬ Modest x) := by
    intro r m
    have e : marks r.1.2 = marks W ++ [(j, a, x)] := (settle_marks (List.getElem?_concat_length ..) rfl r m).trans (List.map_append ..)
    rw [risk, Long, e, List.length_append, len, add_right_comm]
    refine add_le_add_left ((ind_mono fun ⟨y, my, u⟩ => ?_).trans (ind_or_le ..)) _
    exact (List.mem_append.1 my).imp (⟨y, ·, u⟩) fun v => by cases List.mem_singleton.1 v; exact u
  have last {y : ℝ≥0∞} (l : y ≤ .ofReal (2 ^ (-200 : ℝ))) :
      ind (Long W) + (ρ.nb - (W.runs.length + 1) : ℕ) * .ofReal (2 ^ (-200 : ℝ)) + y ≤ risk ρ.nb W := by
    rw [risk, len, show ρ.nb - W.runs.length = ρ.nb - (W.runs.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul, add_assoc]
    exact add_le_add_right (add_le_add_right l _) _
  by_cases head : (Moulin.Engine.honest a.old).head? = some j
  · have e : (decide ((Moulin.Engine.honest a.old).head? = some j) && (mode (X := X) ρ s π).exact W.runs.length) = true := by
      simp [Moulin.Engine.hybrid, head, ok.2.2.1]
    rw [e, ideal_advance, ahead_quiet (Quiet.drawn j), PMF.bind_map, mean_bind]
    refine (mean_mono _ fun x _ => mean_le _ (next x _ _)).trans ?_
    rw [mean_add, mean_const]
    exact last ((mean_mono _ fun x _ => ind_mono And.right).trans (tails G j))
  · refine mean_le _ fun r m => ?_
    obtain ⟨⟨x | _, _⟩, -, m⟩ := mem_bind m
    · exact (next x _ _ r m).trans (last ((ind_neg fun u => head u.1).trans_le zero_le))
    · rw [show r = _ from mem_lawWith_pure.1 m]
end Graupel.Adaptive.Keygen.NetBack
