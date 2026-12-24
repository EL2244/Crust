import RobustTables.Proof.Ahead.Feigned.Plan
import RobustTables.Proof.Ahead.Pairs.Front

/-! # The lock -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Gives)
open MoulinCores (coupled_seq coupled_maps)
open Pairs (gives_seq move_stage)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {ε : ℝ}
namespace Lock

theorem fold_off {β γ : Type} (f : Name × γ → β) (l : List (Name × γ)) (v : Name → β) {a} (n : a ∉ l.map (·.1)) :
    l.foldl (fun g x => update g x.1 (f x)) v a = v a := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at n
    rw [List.foldl_cons, ih _ n.2, update_of_ne n.1]
theorem fold_on {β γ : Type} (f : Name × γ → β) (P : Name → β → Prop) (l : List (Name × γ)) (v : Name → β) (e : ∀ x ∈ l, P x.1 (f x)) {a}
    (n : a ∈ l.map (·.1)) : P a (l.foldl (fun g x => update g x.1 (f x)) v a) := by
  induction l generalizing v with
  | nil => cases n
  | cons x l ih =>
    rw [List.foldl_cons]
    by_cases c : a ∈ l.map (·.1)
    · exact ih _ (fun y m => e y (List.mem_cons_of_mem _ m)) c
    · obtain rfl : a = x.1 := (List.mem_cons.1 n).resolve_right c
      rw [fold_off f l _ c, update_self]; exact e x List.mem_cons_self
theorem mem_leaves (ok : X.Ok ε) {b j a} : a ∈ X.leaves b j ↔ X.batch (.attempt a) = b ∧ j ∈ members a := by
  rw [Firm.leaves, List.mem_filter, decide_eq_true_iff, ← (ok.items b).2, attempts, List.mem_filterMap]
  refine and_congr_left' ⟨?_, fun m => ⟨_, m, rfl⟩⟩
  rintro ⟨y, m, e⟩
  cases y <;> cases e
  exact m
/-- Both sides draw the same leaves. -/
theorem rows (σ : Name → Salt) (F : X.Front) (V j) (l : List Name) (u : After.Left X τ) :
    Coupled (fun r r' => r' = (r.map fun x => (x.1, σ x.1, x.2.2), u) ∧ r.map (·.1) = l) 1 0 (ev C ν g (l.mapM fun a => row C' key F V j a .late))
      (lawWith (aheadBy C C' Q ν key h g) (l.mapM fun a => (fun L : Dig => (a, σ a, L)) <$> sample (unif Dig)) u) := by
  induction l with
  | nil => exact Coupled.pure ⟨rfl, rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, ev_seq, lawWith_seq, row, ev_map, ev_fresh, lawWith_map, lawWith_sample, PMF.map_comp]
    refine coupled_seq (coupled_maps (Rel := fun r r' => r' = ((a, σ a, r.2.2), u) ∧ r.1 = a) _ fun L _ => ⟨rfl, rfl⟩) ?_
    rintro ⟨_, m, L⟩ _ ⟨rfl, rfl⟩
    rw [ev_seq, lawWith_seq]
    refine coupled_seq ih ?_
    rintro r _ ⟨rfl, rfl⟩
    exact Coupled.pure ⟨rfl, rfl⟩
end Lock
open Lock

theorem matches_lock (ok : X.Ok ε) (j b) : Matches C C' Q ν key h g (.lock j b) := by
  rintro ⟨G, W, V, t⟩ ⟨⟨F', L', T'⟩, u⟩ i e
  obtain ⟨m, rfl⟩ : ∃ m, F' = { G.front with formed := m } := ⟨_, e.front⟩
  obtain rfl : L' = G.leaf := e.leaf
  simp only [near, Ahead.beside, host, far, under, aheadAt]
  by_cases c : G.front.MayLock C j b
  swap
  · rw [if_neg c]; erw [if_neg c]; rw [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, fun _ => e⟩
  rw [if_pos c]; erw [if_pos c]
  rw [ev_seq, lawWith_seq, PMF.map_bind]
  refine coupled_seq (rows (saltAt g j) G.front V j _ u) ?_
  rintro r _ ⟨rfl, hr⟩
  rw [ev_seq, ev_ask, PMF.pure_bind, gives_seq (by_early _), lawWith_pure, PMF.pure_map, List.map_map]
  refine Coupled.pure ⟨rfl, fun w => ⟨rfl, ?_, e.set, e.held, e.vault, e.hash, fun l a busy mem => ?_, e.used, e.shown⟩⟩
  · show update G.leaf j _ = update G.leaf j _
    rw [List.foldl_map]
  have names : (r.map fun x => (x.1, saltAt g j x.1, x.2.2)).map (·.1) = X.leaves b j := by rw [List.map_map]; exact hr
  show (update m j _ l a).1 = _
  rcases w.busy l _ busy with o | ⟨o, -⟩
  · refine .trans ?_ (e.salt l a o mem)
    by_cases k : l = j
    · subst k
      rw [update_self, fold_off (fun x : Name × Salt × Dig => (x.2.1, (0 : Sent)))]
      rw [names, mem_leaves ok]
      rintro ⟨rfl, -⟩
      have f : G.front.stage l _ = .fresh := c.2.1
      rcases o with o | o | o <;> cases f.symm.trans o
    · rw [update_of_ne k]
  · cases o
    rw [update_self]
    refine fold_on (fun x : Name × Salt × Dig => (x.2.1, (0 : Sent))) (fun a y => y.1 = saltAt g j a) _ _ (fun x hx => ?_)
      (names ▸ (mem_leaves ok).2 ⟨rfl, mem⟩)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rfl

theorem locks : Locks := fun _ _ _ _ _ _ _ _ _ _ F _ j b => matches_lock F.ok j b

end RobustTables.Ahead.Feigned
