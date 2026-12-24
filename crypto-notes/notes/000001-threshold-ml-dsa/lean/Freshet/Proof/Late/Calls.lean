import Freshet.Statement.Late
import Freshet.Proof.Core.Counts
import ShortLived.Proof.QuantumLayer
/-! # What the reductions of the second bound call (proof of `Late.Calls`)

A slot is bound once, with at most three calls, so the slots that are not yet bound pay for the bindings. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived Classical Finset Function
open Counts (Within serve_calls within_pure within_bind' within_map within_sample_seq)

namespace Counted
variable {S : Signer}
/-- What a slot may still cost. -/
def owes : Option Held → ℕ | some ⟨_, some _, _⟩ => 0 | _ => 3
def owed (S : Signer) (st : Sim) : ℕ := ∑ k ∈ range S.cap, owes (st.slots k)
def Below (S : Signer) (st : Sim) : Prop := ∀ k, st.slots k ≠ none → k < S.cap
theorem owed_update {st : Sim} {k : ℕ} (hk : k < S.cap) (e : Option Held) (table t) :
    owed S ⟨table, t, update st.slots k e⟩ + owes (st.slots k) = owed S st + owes e := by
  unfold owed
  have hm : k ∈ range S.cap := mem_range.2 hk
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have : ∑ x ∈ (range S.cap).erase k, owes (update st.slots k e x) = ∑ x ∈ (range S.cap).erase k, owes (st.slots x) :=
    Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [update_self, this]
  omega
theorem Below.update {st : Sim} (h : Below S st) {k : ℕ} (hk : k < S.cap) (e : Option Held) (table t) :
    Below S ⟨table, t, update st.slots k e⟩ := fun j c => by
  by_cases e' : j = k
  · exact e' ▸ hk
  · exact h j (by simpa only [update_of_ne e'] using c)
theorem within_calls {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (c : ℕ) :
    Within o (fun _ m => c ≤ m) p (n + c) := by
  induction p generalizing n with
  | ret a => exact Nat.le_add_left _ _
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show n + c - (o x).toNat = n - (o x).toNat + c by have := hp.1; omega]
theorem simStep_within (a : Rho × Mat) (p : Fixed) (g : Option ℕ) (x : Move S.X S.Off) (st : Sim) (h : Below S st) :
    Within (fun _ => true) (fun r m => owed S r.2 ≤ m ∧ Below S r.2) (simStep S a p g x st)
      ((Move.isHash x).toNat + owed S st) := by
  cases x with
  | hash y => exact within_map (Counts.within_weaken (within_calls (Layers.calls_look st.table y) _) fun _ _ e => ⟨e, h⟩)
  | key r o =>
    simp only [simStep, Move.isHash, Bool.toNat_false, Nat.zero_add]
    refine within_pure ?_
    split <;> exact ⟨le_rfl, h⟩
  | «show» k r =>
    simp only [simStep, Move.isHash, Bool.toNat_false, Nat.zero_add]
    split
    · rename_i t _ hs
      split
      · rename_i hk
        have keep : ∀ z, owed S ⟨st.table, st.t, update st.slots k (some ⟨z, none, false⟩)⟩ ≤ owed S st := fun z => by
          have := owed_update (st := st) hk (some ⟨z, none, false⟩) st.table st.t
          rw [hs] at this; simp only [owes] at this; omega
        split
        · exact within_sample_seq fun _ => within_pure ⟨keep _, h.update hk _ _ _⟩
        · exact within_pure ⟨keep _, h.update hk _ _ _⟩
      · exact within_pure ⟨le_rfl, h⟩
    · exact within_pure ⟨le_rfl, h⟩
  | bind k msg w1 =>
    simp only [simStep, Move.isHash, Bool.toNat_false, Nat.zero_add]
    split
    · rename_i t z b _ hs
      have hk := h k (by simp [hs])
      have pay : ∀ table y, owed S ⟨table, st.t, update st.slots k (some ⟨z, some y, b⟩)⟩ + 3 = owed S st := fun table y => by
        have := owed_update (st := st) hk (some ⟨z, some y, b⟩) table st.t
        rw [hs] at this; exact this
      obtain ⟨c, hc⟩ : ∃ c, owed S st = 2 * 1 + (1 + c) := ⟨owed S st - 3, by have := pay st.table ([], w1); omega⟩
      rw [hc]
      refine within_sample_seq fun salt => within_bind'
        (within_calls (Prog.Calls.digest (k := 1) (Layers.calls_look st.table) _ _) _) fun mu m hm => ?_
      obtain ⟨c', rfl⟩ : ∃ c', m = 1 + c' := ⟨m - 1, by omega⟩
      split
      · refine within_bind' (within_calls (Layers.calls_look st.table _).map c') fun table m hm' =>
          within_pure ⟨?_, h.update hk _ _ _⟩
        have := pay table (mu, w1); dsimp only; omega
      · refine within_pure ⟨?_, h.update hk _ _ _⟩
        have := pay (update st.table (mu ++ w1Encode w1) (some (p.outs k))) (mu, w1); dsimp only; omega
    · exact within_pure ⟨le_rfl, h⟩
  | answer k =>
    simp only [simStep, Move.isHash, Bool.toNat_false, Nat.zero_add]
    refine within_pure ?_
    split
    · rename_i z b c hs
      have hk := h k (by simp [hs])
      split
      · have := owed_update (st := st) hk (some ⟨z, some b, true⟩) st.table st.t
        rw [hs] at this
        exact ⟨le_of_eq this, h.update hk _ _ _⟩
      · exact ⟨le_rfl, h⟩
    · exact ⟨le_rfl, h⟩
theorem serve_sim (a : Rho × Mat) (p : Fixed) (g : Option ℕ) {α : Type} {B : Prog (Move S.X S.Off) Move.Reply α} {q : ℕ}
    (hq : B.Calls Move.isHash q) : (B.serve (simStep S a p g) .empty).Calls (fun _ => true) (q + 3 * S.cap) := by
  have h := serve_calls (owed S) (Below S) (simStep_within a p g) B hq (s := .empty) fun _ c => absurd rfl c
  have e : owed S .empty = 3 * S.cap := by simp [owed, Sim.empty, owes, mul_comm]
  rwa [e] at h
end Counted

open Counted in
theorem calls_core : Calls := by
  intro S W 𝒜 q hq a t
  refine ⟨?_, fun g => ?_⟩
  · refine Prog.Calls.bind_le (b := q + 3 * S.cap + 6) Layers.calls_ahead (fun x => Prog.Calls.sample_bind fun y => ?_) (by omega)
    refine Prog.Calls.bind (serve_sim a _ _ (hq a)) fun r => ?_
    unfold test
    split
    · trivial
    · exact Prog.Calls.bind_le (b := 2 * 1 + 0) (Prog.Calls.accepts (k := 1) (Layers.calls_look _) _ _ _ _)
        (fun _ => Prog.Calls.bind (Prog.Calls.digest (Layers.calls_look _) _ _) fun _ => trivial) (by omega)
  · refine Prog.Calls.bind_le (b := q + 3 * S.cap + 6) Layers.calls_ahead
      (fun x => Prog.Calls.sample_bind fun s => Prog.Calls.sample_bind fun ys => ?_) (by omega)
    exact Prog.Calls.bind (serve_sim a _ _ (hq a)) fun r =>
      Prog.Calls.bind_le (b := 0) (Prog.Calls.recompute (k := 1) (Layers.calls_look _) _ _ _) (fun _ => trivial) (by omega)
end Freshet.Core.Late
