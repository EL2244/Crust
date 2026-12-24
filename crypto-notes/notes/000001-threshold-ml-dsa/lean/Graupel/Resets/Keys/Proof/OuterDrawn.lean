import Graupel.Proof.Top.OutCoins
import Graupel.Resets.Keys.Proof.OuterBase
import Graupel.Resets.Proof.OuterDrawn
/-! # Graupel under copies, after influenced keys: one coin opener from two points -/
noncomputable section
namespace Graupel.Resets.After.Events
open Classical Finset Function Common Common.Hop Graupel.Proof
open Graupel.Proof.Text (map_twice map_then then_assoc serve_then serve_kept leaves_via leaves_then lazy_of_fixed)
open Graupel.Out.Mu (fst_logger)
open Graupel.Resets.Upper (opens few_openers leaves_nested)
open Graupel.Falls.Mirror (leaves_fixed)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (signed : Rule E)

/-- The invariant of the run in one stage, with no process before the change. -/
def Sound (s : Real E) (l : Hop.Seen Cell.Ans) : Prop :=
  Upper.Sound F C (down s) l ∧ (¬ s.play.changed → s.play.world.procs = [])
theorem host_sound (x s l) (h : Sound F C s l) :
    Leaves (fun r => Sound F C r.1.2 r.2) ((host S F N C T x s).serve (logger opens) l) := by
  by_cases hx : isOracle x
  · rcases x with ((z | _ | _ | _) | _) | _ <;> try cases hx
    rw [host_oracle]; exact fun _ => h
  rcases host_cases S F T N C x hx s with ⟨m, hm, late, rfl⟩ | q
  · rw [host_late S F T N C m s late, Text.serve_map]
    exact leaves_then (Upper.host_sound F C m _ l h.1) fun _ u => ⟨u, fun e => (e late).elim⟩
  refine Out.leaves_mono (q.serve _ l) ?_
  rintro ⟨⟨a, ⟨p, n, ms⟩⟩, l'⟩ ⟨⟨rfl, -, ⟨world, same⟩ | ⟨before, after, d, world⟩⟩, rfl⟩
  · simp only [Sound, Upper.Sound, down] at h world same ⊢
    rwa [world, same]
  · obtain ⟨⟨d', ids, tidy, drawn, starts⟩, none⟩ := h
    refine ⟨⟨p.world.dealt, fun i => ?_, ⟨rfl, ?_⟩, drawn, fun e m => ?_⟩, fun e => (e after).elim⟩
    · rw [show p.world = _ from world]; exact (congrArg (fun d => (d i).secrets.id) tidy.dealt).trans (ids i)
    · rw [show (down _).world = _ from world]; nofun
    · obtain ⟨x, m, -⟩ := starts e m
      rw [show (down s).world.procs = [] from none before] at m
      cases m
theorem first_sound : Leaves (fun r => Sound F C r.1.2 r.2) ((first F T N C).serve (logger opens) []) := by
  obtain ⟨X, pre, κ, own, ids, e⟩ := dealer_eq F T N
  rw [first, opening, map_twice, Text.serve_map, Text.serve_via, serve_kept (r := ora) fun _ => rfl, map_twice, e]
  exact leaves_then (leaves_via (leaves_bind (leaves_true _) fun x _ => leaves_map (P := fun d : Keys × (Party → State E) =>
    ∀ i, (d.2 i).secrets.id = i) _ fun _ i => ids x i) _) fun d h => ⟨⟨d.2, h, ⟨rfl, nofun⟩, nofun, nofun⟩, fun _ => rfl⟩
theorem distinct_le (A : Adversary S E) :
    (event S F T N C signed fun r => r.2.1 ∧ ¬ r.1.2.notes.Distinct).chance A ≤ 1 / 2 ^ 257 := by
  let run := first F T N C >>= fun y => (A y.1).serve (host S F N C T) y.2
  have sound : Leaves (fun r => Sound F C r.1.2 r.2) (run.serve (logger opens) []) := by
    rw [serve_then]
    exact leaves_bind (first_sound F T N C) fun r h => leaves_nested (Sound F C) (host_sound S F T N C) _ _ _ h
  rw [event, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (lazy_of_fixed _ fun g => ?_) (few_openers run))
  rw [play, ← then_assoc]
  conv_lhs => rw [show (first F T N C >>= _) = run from rfl, ← fst_logger opens run [], map_then]
  rw [fixed_bind, fixed_map, bind_true, show ∀ (p : PMF _) φ, p.map φ = p.bind fun r => PMF.pure (φ r) from fun _ _ => rfl, bind_true]
  exact avg_le_avg fun r m => event_state C signed g _ _ _ _ fun u e ok h => by
    convert (leaves_fixed g sound r m).1.rare F C (ok h.1).2.1 (by simpa only [e, down] using h.2)
end Graupel.Resets.After.Events
