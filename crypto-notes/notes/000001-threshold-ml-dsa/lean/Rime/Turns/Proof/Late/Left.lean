import Rime.Turns.Proof.Late.Pass
/-! # Rime in turns: the game over the ideal box, at fixed tables -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
open Rime.Share (peek muIn)
theorem Cpl.bind {α β α' β' : Type} {μ : PMF α} {μ' : PMF β} {f : α → PMF α'} {f' : β → PMF β'} {J : α → β → Prop} {J' : α' → β' → Prop}
    (h : Cpl μ μ' J) (k : ∀ a b, J a b → Cpl (f a) (f' b) J') : Cpl (μ.bind f) (μ'.bind f') J' := fun F F' le => by
  rw [Share.avg_bind', Share.avg_bind']; exact h _ _ fun a b j => k a b j F F' le
theorem each_marks {Q Z Y τ α : Type} {R : Q → Type} {h : (x : Q) → (Z → Y) × τ → PMF (R x × ((Z → Y) × τ))} {m : ℕ} {f : Fin m → Prog Q R α}
    {v : Fin m → α} (P : Fin m → Z → Prop) (val : Z → Y)
    (e : ∀ j s, lawWith h (f j) s = .pure (v j, (fun z => if P j z then val z else s.1 z), s.2)) (s) :
    lawWith h (each m f) s = .pure (v, (fun z => if ∃ j, P j z then val z else s.1 z), s.2) := by
  induction m generalizing s with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (by simp))
  | succ m ih =>
    rw [each_succ, law_then (e 0 s), law_then (ih (fun j => P j.succ) (fun j => e j.succ) _)]
    refine congrArg PMF.pure (Prod.ext (Fin.cons_self_tail v) (Prod.ext (funext fun z => ?_) rfl))
    simp only [Fin.exists_fin_succ]
    by_cases a : P 0 z <;> by_cases b : ∃ j : Fin m, P j.succ z <;> simp [a, b]
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α β : Type} (t : Lo ρ W) (ts : Si ρ W T)
def semL : (y : Gates.Call ρ W T ⊕ Low ρ W) → Gates.Sent ρ × Sh ρ W T → PMF (Two Gates.Reply Dealt.Ora.Ans y × (Gates.Sent ρ × Sh ρ W T))
  | .inl c, u => (lawWith (sideAt ts) (Gates.idealHost c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
  | .inr z, u => .pure (t z, u)
/-- A read of the table shade. -/
def shadeAt (x : Gate ρ W T) (u : Gates.Sent ρ × Sh ρ W T) : PMF (Seed × (Gates.Sent ρ × Sh ρ W T)) :=
  peek (unif Seed) (u.2 x) u fun v => (u.1, update u.2 x (some v))
variable {t ts} {u : Gates.Sent ρ × Sh ρ W T}
theorem left_low (z) : lawWith (semL t ts) (low z) u = .pure (t z, u) := lawWith_call ..
theorem left_f (y) : lawWith (semL t ts) (lowF y) u = .pure (t.f y, u) := lawWith_call ..
theorem left_midRime (g a k room x) (s : Link ρ W T) : lawWith (semL t ts) (midRime g a k room x s) u =
    (rimeAt t g a k room x s.base).map fun r => ((r.1, { s with base := r.2.1 }, r.2.2), u) := by
  rw [midRime, lawWith_map, law_still left_low, fixed_rime, PMF.map_comp]; rfl
theorem left_gates (c) : lawWith (semL t ts) (toGates c) u = (lawWith (sideAt ts) (Gates.idealHost c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) :=
  lawWith_call ..
theorem side_ap (gid mu) (S : Sh ρ W T) : lawWith (sideAt ts) (call (Side.ap gid mu)) S = .pure (ts (.ap gid mu), S) := lawWith_call ..
theorem side_gate (x) (S : Sh ρ W T) : lawWith (sideAt ts) (call (Side.gate x)) S = .pure (ts (.gate x), S) := lawWith_call ..
theorem side_key (p i ap) (S : Sh ρ W T) : lawWith (sideAt ts) (call (Side.key p i ap)) S = .pure (ts (.key p i ap), S) := lawWith_call ..
theorem side_shade (x) : ((lawWith (sideAt ts) (call (Side.shade x)) u.2).map fun r => ((r.1, u.1), r.2)).map
    (fun r => (r.1.1, r.1.2, r.2)) = shadeAt x u := by
  rw [PMF.map_comp, lawWith_call]; exact Share.peek_map _ _ _ _ fun S => (u.1, S)
theorem left_ap (gid mu) : lawWith (semL t ts) (toGates (.send (.ap gid mu))) u = .pure (ts (.ap gid mu), u) :=
  (left_gates _).trans ((congrArg _ (law_then_map (side_ap ..) _)).trans (PMF.pure_map ..))
theorem left_ask_ap (gid mu) : lawWith (semL t ts) (toGates (.ask (.ap gid mu))) u = .pure (ts (.ap gid mu), u) :=
  (left_gates _).trans ((congrArg _ (law_then_map (side_ap ..) _)).trans (PMF.pure_map ..))
theorem left_give (p i ap) : lawWith (semL t ts) (toGates (.send (.give p i ap))) u =
    .pure (ts (.key p i ap), update u.1 (p, i, ap) (some (ts (.key p i ap))), u.2) :=
  (left_gates _).trans ((congrArg _ (law_then_map (side_key ..) _)).trans (PMF.pure_map ..))
theorem left_test (x) : lawWith (semL t ts) (toGates (.look (.test x))) u = .pure (decide (Gates.Right u.1 x (ts (.ap x.gid x.mu))), u) :=
  (left_gates _).trans ((congrArg _ (law_then_map (law_then_map (side_ap ..) _) _)).trans (PMF.pure_map ..))
theorem left_shut (x) : lawWith (semL t ts) (toGates (.send (.shut x))) u = if x.needs = ∅ then .pure (ts (.gate x), u) else shadeAt (x.fill 0) u := by
  rw [left_gates, Gates.idealHost, lawWith_map]
  split_ifs
  · rw [side_gate, PMF.pure_map, PMF.pure_map]
  · exact side_shade _
theorem left_ask_gate (x) : lawWith (semL t ts) (toGates (.ask (.gate x))) u =
    if x.needs ≠ ∅ ∧ Gates.Right u.1 x (ts (.ap x.gid x.mu)) then shadeAt (x.fill 0) u else .pure (ts (.gate x), u) := by
  rw [left_gates, Gates.idealHost, lawWith_map, Gates.idealAt, law_then (side_ap ..)]
  split_ifs
  · exact side_shade _
  · rw [side_gate, PMF.pure_map, PMF.pure_map]
theorem left_gives (i k) (Wk : Workers ρ W) (ap) : lawWith (semL t ts) (each ρ.n fun j => if j ∈ Wk.1 then
      (if j ∈ W.C then pure (known W k j i ap) else toGates (.send (.give i j ap))) else pure 0) u = .pure (keysAt ts i k Wk ap,
      (fun z => if z.1 = i ∧ z.2.1 ∈ Wk.1 \ W.C ∧ z.2.2 = ap then some (keysAt ts i k Wk ap z.2.1) else u.1 z), u.2) := by
  refine (each_marks (v := keysAt ts i k Wk ap) (fun j z => j ∈ Wk.1 \ W.C ∧ z = (i, j, ap)) (fun z => some (ts (.key z.1 z.2.1 z.2.2)))
    (fun j s => ?_) u).trans (congrArg (fun f => PMF.pure (_, f, u.2)) (funext fun z => ?_))
  · unfold keysAt
    by_cases a : j ∈ Wk.1 <;> by_cases b : j ∈ W.C <;> simp only [a, b, if_true, if_false, mem_sdiff, not_true, not_false_eq_true,
      and_false, false_and, true_and, and_true] <;> try rfl
    refine (left_give ..).trans (congrArg (fun f => PMF.pure (_, f, s.2)) (funext fun z => ?_))
    by_cases e : z = (i, j, ap)
    · subst e; simp
    · simp [e]
  · obtain ⟨p, j, ap'⟩ := z
    by_cases c : p = i ∧ j ∈ Wk.1 \ W.C ∧ ap' = ap
    · obtain ⟨rfl, m, rfl⟩ := c
      rw [if_pos ⟨j, m, rfl⟩, if_pos ⟨rfl, m, rfl⟩, keysAt, if_pos (mem_sdiff.1 m).1, if_neg (mem_sdiff.1 m).2]
    · rw [if_neg c, if_neg fun ⟨_, m, e⟩ => c (by cases e; exact ⟨rfl, m, rfl⟩)]
end Rime.Turns
