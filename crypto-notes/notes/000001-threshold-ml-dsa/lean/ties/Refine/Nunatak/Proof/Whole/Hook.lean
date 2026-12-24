import Refine.Nunatak.Proof.Whole.Inv
import Refine.Nunatak.Proof.Whole.Local
/-! # The byte game's hook on fixed tables -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 B64 PairKey hiddenKey RState RandState Seed Part toCap toCount verifierPiece
  Body View RAsk Bad Hook records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Listed Alive)
open nunatak (Abort)

namespace Scene
variable (Y : Scene)
abbrev hook : Hook gfField etaMac world world.Q world.R (RandState gfField etaMac) :=
  letI := EarlyRule.specified
  Nunatak.Engine.Wire.hook world Y.c Y.C.Fw (fun | .inl y => call y | .inr z => pure (Y.T.1 z))
    (fun p sd => pure (Y.C.Fw (Y.k p) sd).1) Y.K.a Y.K.s Y.K.piece Y.keys
end Scene
variable (Y : Scene) (s : RandState gfField etaMac)
theorem hook_ora (z : Call gfField etaMac) : Y.hook.ora (.inr z) s = pure (Y.T.1 z, s) := rfl
theorem hook_run {α : Type} {p : Nunatak.Engine.Ask gfField etaMac α} (h : NoDraw p) :
    Y.hook.run p s = pure (val Y.T.1 p, s) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem hook_src (p rq sd) : ∃ s', Y.hook.src p rq sd s = pure ((Y.C.Fw (Y.key p) sd).1, s') ∧ s'.proto = s.proto := by
  unfold Scene.key
  by_cases h : hiddenKey Y.c p
  · refine ⟨Nunatak.Engine.Wire.note s p rq sd (Y.C.Fw (Y.k p) sd).1, by rw [if_pos h]; exact if_pos h, ?_⟩
    unfold Nunatak.Engine.Wire.note
    dsimp only
    repeat' split
    all_goals rfl
  · exact ⟨s, by rw [if_neg h]; exact if_neg h, rfl⟩
theorem hook_fold (p) (l : List (Sid × Fin Nunatak.Engine.cap)) (acc : List (Sid × Seed gfField etaMac)) :
    ∃ s', l.foldlM (m := world.Prog) (fun (acc : List (Sid × Seed gfField etaMac) × RandState gfField etaMac) x => do
        let (v, s) ← Y.hook.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc, s) =
      pure (acc ++ l.map fun x => (x.1, (Y.C.Fw (Y.key p) x.1).1), s') ∧ s'.proto = s.proto := by
  induction l generalizing acc s with
  | nil => exact ⟨s, by simp, rfl⟩
  | cons x l ih =>
    obtain ⟨s₁, e, a⟩ := hook_src Y s p none x.1
    obtain ⟨s₂, e', b⟩ := ih s₁ (acc ++ [(x.1, (Y.C.Fw (Y.key p) x.1).1)])
    refine ⟨s₂, ?_, b.trans a⟩
    rw [List.foldlM_cons, e, pure_bind, pure_bind]
    simpa using e'
theorem hook_fetch (p rq sd) : ∃ a s', Y.hook.fetch p rq sd s = pure (a, s') ∧ s'.proto = s.proto ∧
    Agree rq.plan sd a fun x => (Y.C.Fw (Y.key p) x).1 := by
  obtain ⟨s₁, e, a⟩ := hook_src Y s p (some rq) sd
  obtain ⟨s₂, e', b⟩ := hook_fold Y s₁ p rq.plan.old []
  refine ⟨_, s₂, by unfold Hook.fetch; rw [e, pure_bind]; dsimp only; erw [e']; rw [pure_bind], b.trans a, if_pos rfl,
    fun o ho => ?_⟩
  dsimp only
  split
  · rename_i x; rw [x]
  · cases f : List.find? (fun x => decide (x.1 = o.1))
        ([] ++ rq.plan.old.map fun x => (x.1, (Y.C.Fw (Y.key p) x.1).1)) with
    | none => exact absurd (List.find?_eq_none.1 f (o.1, _) (List.mem_map.2 ⟨o, ho, rfl⟩)) (by simp)
    | some y =>
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f)
      have := List.find?_some f
      simp only [decide_eq_true_eq] at this
      simp only [Option.map_some, Option.getD_some, this]
theorem bad_slip {z : Z} (k b) (h : Bad z) : Bad (z.slip k b) := by
  unfold RState.slip; split
  exacts [by simp [Bad], h]
theorem not_slip {z : Z} {k b} (h : ¬ Bad (z.slip k b)) : ¬ b := fun x => h (by unfold RState.slip; rw [if_pos x]; simp [Bad])
theorem slip_fields (z : Z) (k b) : ∃ l, z.slip k b = { z with slips := l } := by
  unfold RState.slip; split
  exacts [⟨_, rfl⟩, ⟨z.slips, rfl⟩]
theorem hook_seeds (rq sd) : ∃ a s', Y.hook.seeds rq sd s = pure (a, s') ∧ s'.proto = s.proto ∧
    ∀ J, Agree rq.plan sd (a J) (Y.seed rq.plan.roles J) := by
  obtain ⟨a₀, s₀, e₀, p₀, g₀⟩ := hook_fetch Y s (rq.plan.roles (lacking 0)) rq sd
  obtain ⟨a₁, s₁, e₁, p₁, g₁⟩ := hook_fetch Y s₀ (rq.plan.roles (lacking 1)) rq sd
  obtain ⟨a₂, s₂, e₂, p₂, g₂⟩ := hook_fetch Y s₁ (rq.plan.roles (lacking 2)) rq sd
  refine ⟨![a₀, a₁, a₂], s₂, ?_, p₂.trans (p₁.trans p₀), fun J => by fin_cases J; exacts [g₀, g₁, g₂]⟩
  unfold Hook.seeds
  rw [e₀, pure_bind]; dsimp only
  rw [e₁, pure_bind]; dsimp only
  rw [e₂, pure_bind]
theorem hook_seedsZ (rq sd) (z : Z) : ∃ a l l' s', Y.hook.seedsZ Y.c rq sd z s =
      pure (a, { z with forgerKeys := l, slips := l' }, s') ∧ (Bad z → l' ≠ []) ∧ s'.proto = s.proto ∧
    ∀ J, Agree rq.plan sd (a J) (Y.seed rq.plan.roles J) := by
  obtain ⟨a, s', e, p, g⟩ := hook_seeds Y s rq sd
  obtain ⟨l, w⟩ := slip_fields (z.known Y.c rq sd a) .key
    ((∃ k ∈ (z.known Y.c rq sd a).forgerKeys, k ∈ s'.hiddenKeys) ∨ ¬ s'.hiddenKeys.Nodup)
  refine ⟨a, (z.known Y.c rq sd a).forgerKeys, l, s', ?_, fun b => ?_, p, g⟩
  · unfold Hook.seedsZ
    rw [e, pure_bind]
    exact congrArg (fun x => (pure (a, x, s') : world.Prog _)) w
  · have := bad_slip (z := z.known Y.c rq sd a) .key
      ((∃ k ∈ (z.known Y.c rq sd a).forgerKeys, k ∈ s'.hiddenKeys) ∨ ¬ s'.hiddenKeys.Nodup) b
    rwa [w] at this
theorem named_fields (z : Z) (rq sd) : ∃ l l', z.named rq sd = { z with names := z.names ++ [(rq, sd)], read := l, slips := l' } ∧
    (Bad z → l' ≠ []) ∧ (l' = [] → ∀ x ∈ z.names, x.2 = sd → x.1 = rq) := by
  have k (z' : Z) (e : z' = { z with read := z'.read }) : ∃ l l',
      ({ z'.slip .clash (z'.clash rq sd) with names := z'.names ++ [(rq, sd)] } : Z) =
        { z with names := z.names ++ [(rq, sd)], read := l, slips := l' } ∧
      (Bad z → l' ≠ []) ∧ (l' = [] → ∀ x ∈ z.names, x.2 = sd → x.1 = rq) := by
    obtain ⟨l, w⟩ := slip_fields z' .clash (z'.clash rq sd)
    refine ⟨z'.read, l, by rw [w, e], fun b => ?_, fun n x hx a => by_contra fun b => ?_⟩
    · have := bad_slip (z := z') .clash (z'.clash rq sd) (by rw [e]; exact b)
      rwa [w] at this
    · exact not_slip (z := z') (k := .clash) (b := z'.clash rq sd) (by rw [w]; exact fun h => h n)
        (.inl ⟨x, by rw [e]; exact hx, a, b⟩)
  unfold RState.named
  dsimp only
  split
  exacts [k _ rfl, k _ rfl]
theorem plan_of_request {r : ERun} {rq} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Nunatak.Engine.Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split <;> rfl
theorem records_local {a : Piece → Sid → Seed gfField etaMac} {rq sd} (g : ∀ J, Agree rq.plan sd (a J) (Y.seed rq.plan.roles J))
    {z z' : Z} (e : z'.runs = z.runs) (e' : z'.index = z.index) (st : MState) :
    records Y.c Y.K.a Y.K.piece a rq sd z' st = records Y.c Y.K.a Y.K.piece (Y.seed rq.plan.roles) rq sd z st := by
  have : (fun J => a J sd) = fun J => Y.seed rq.plan.roles J sd := funext fun J => (g J).1
  unfold records
  simp only [RState.indexOf, e, e', fun J => (g J).1]
  rfl

end Refine.Nunatak.Whole
