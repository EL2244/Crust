import Freshet.Dealing.Statement.Costs
import Freshet.Dealing.Proof.Counts
import Freshet.Dealing.Proof.CostsTools
import Freshet.Proof.Views.Count
import Freshet.Proof.Late.Calls
import ShortLived.Proof.QuantumLayer
import RangeKeys.Proof.Next
/-! # What the lattice solvers call (proofs of `SolverCalls` and `LateCalls`)

A solver reads one challenge ahead for each slot, answers each call of `H` by at most one call, opens each slot once with two
calls, and tests at most one signature at the end. The reductions to the core add five calls for each slot. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
open Freshet.Core.Counts (Within serve_calls within_pure within_bind' within_map)

variable {S : Signer}
/-- What the slots that are not yet opened may still cost: two calls each. -/
def unopened (S : Signer) (st : ShortLived.Sim) : ℕ := ∑ k ∈ range S.cap, if st.sessions k = none then 2 else 0
theorem unopened_open {st : ShortLived.Sim} {k : ℕ} (hk : k < S.cap) (hs : st.sessions k = none) (e : Session) (table t) :
    unopened S ⟨table, t, update st.sessions k (some e)⟩ + 2 = unopened S st := by
  unfold unopened
  have hm : k ∈ range S.cap := mem_range.2 hk
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have : ∑ x ∈ (range S.cap).erase k, (if update st.sessions k (some e) x = none then 2 else 0) =
      ∑ x ∈ (range S.cap).erase k, (if st.sessions x = none then 2 else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [update_self, this, hs, if_true, reduceCtorEq, if_false]
  omega
theorem simStep_within (a : Rho × Mat) (p : Fixed) (x : ShortLived.Move S.X S.Off) (st : ShortLived.Sim) :
    Within (fun _ => true) (fun r m => unopened S r.2 ≤ m ∧ True) (simStep S a p x st)
      ((ShortLived.Move.isHash x).toNat + unopened S st) := by
  cases x with
  | hash y =>
    exact within_map (Core.Counts.within_weaken (within_of_calls (Layers.calls_look st.table y) _) fun _ _ h => ⟨h, trivial⟩)
  | key r o =>
    simp only [simStep, ShortLived.Move.isHash, Bool.toNat_false, Nat.zero_add]
    refine within_pure ⟨?_, trivial⟩
    split <;> exact le_rfl
  | answer k =>
    simp only [simStep, ShortLived.Move.isHash, Bool.toNat_false, Nat.zero_add]
    refine within_pure ⟨?_, trivial⟩
    split
    · split <;> exact le_rfl
    · exact le_rfl
  | «open» k msg g o =>
    simp only [simStep, ShortLived.Move.isHash, Bool.toNat_false, Nat.zero_add]
    split
    · rename_i t _ hs
      split
      · rename_i hk
        have e := unopened_open (S := S) hk hs ⟨[], 0, 0, 0⟩ st.table st.t
        rw [← e, Nat.add_comm]
        refine within_bind' (within_of_calls (Prog.Calls.digest (k := 1) (Layers.calls_look st.table) _ _) _)
          fun mu m hm => within_pure ⟨?_, trivial⟩
        have e' := unopened_open (S := S) hk hs ⟨mu, p.cs k, (p.h k).1, g⟩
          (update st.table (mu ++ w1Encode (S.point o (S.form (image a.2 (p.h k) - scale (p.cs' k) t.2)))) (some (p.outs k))) st.t
        dsimp only
        omega
      · exact within_pure ⟨le_rfl, trivial⟩
    · exact within_pure ⟨le_rfl, trivial⟩
/-- The simulated signer serves a forger with `q` calls of `H` by at most `q + 2 cap` calls. -/
theorem serve_sim (a : Rho × Mat) (p : Fixed) {α : Type} {B : Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply α} {q : ℕ}
    (hq : B.Calls ShortLived.Move.isHash q) : (B.serve (simStep S a p) .empty).Calls (fun _ => true) (q + 2 * S.cap) := by
  have h := serve_calls (unopened S) (fun _ => True) (fun x st _ => simStep_within a p x st) B hq (s := .empty) trivial
  have e : unopened S .empty = 2 * S.cap := by simp [unopened, ShortLived.Sim.empty, mul_comm]
  rwa [e] at h

variable (W : Widths) {B : ShortLived.Adversary S} {q : ℕ} (hq : ∀ a, (B a).Calls ShortLived.Move.isHash q)
  (hl : ∀ a, Leaves (fun r => r.2.length ≤ 1) (B a))
include hq hl
/-- The solver of MLWE around a forger with `q` calls of `H` and at most one signature. -/
theorem toKey_calls (a : Rho × Mat) (t : Vec 6 Fq) : (toKey W B a t).Calls (fun _ => true) (q + 3 * S.cap + 9) := by
  refine Prog.Calls.bind_le (b := q + 2 * S.cap + 9) Layers.calls_ahead (fun x => Prog.Calls.sample_bind fun y => ?_) (by omega)
  exact calls_bind_leaves (serve_sim a _ (hq a)) (RangeKeys.leaves_serve (hl a) _ _) fun r hr =>
    (Layers.calls_wins ..).mono (by omega)
/-- The solver of SelfTargetMSIS around the same forger. -/
theorem toSis_calls (a : Rho × Mat) (t : Vec 6 Fq) : (toSis W B a t).Calls (fun _ => true) (q + 3 * S.cap + 3) := by
  refine Prog.Calls.bind_le (b := q + 2 * S.cap + 3) Layers.calls_ahead
    (fun x => Prog.Calls.sample_bind fun s => Prog.Calls.sample_bind fun ys => ?_) (by omega)
  exact calls_bind_leaves (serve_sim a _ (hq a)) (RangeKeys.leaves_serve (hl a) _ _) fun r hr =>
    Prog.Calls.bind_le (b := 0) (Layers.calls_list (c := 3 * 1) fun s =>
      Prog.Calls.bind (b := 0) (Prog.Calls.recompute (Layers.calls_look _) _ _ s) fun _ => trivial) (fun _ => trivial)
      (by omega)
omit hq hl

theorem solverCalls : SolverCalls := fun G w hw W o₀ 𝒜 qh qm h1 h2 j guess a t => by
  obtain ⟨cH, -, cV⟩ := counts G w hw 𝒜 qh qm h1 h2
  have hq := Core.Counts.embedWith_calls o₀ guess _ (Views.toCore_calls j (toViews 𝒜) _ _ cH cV)
  have hl := Core.Counts.embedWith_leaves o₀ guess (Views.toCore j (toViews 𝒜))
  have e : G.views.S.cap = G.L := rfl
  exact ⟨(toKey_calls W hq hl a t).mono (by rw [e]; unfold Setting.coreCalls; omega),
    (toSis_calls W hq hl a t).mono (by rw [e]; unfold Setting.coreCalls; omega)⟩
theorem lateCalls : LateCalls := fun G w hw W 𝒜 qh qm h1 h2 j a t => by
  obtain ⟨cH, -, cV⟩ := counts G w hw 𝒜 qh qm h1 h2
  exact Core.Late.calls_core _ W _ _ (Views.toCore_calls j (toViews 𝒜) _ _ cH cV) a t
end Freshet.Dealing
