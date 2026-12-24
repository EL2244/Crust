import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.ShownPlan
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}

theorem calls_sum {Q α : Type} {R : Q → Type} {c : Q → Bool} {k : ℕ} {f : Fin k → Prog Q R α} {w : Fin k → ℕ}
    (h : ∀ i, Law.Calls c (f i) (w i)) : Law.Calls c (each k f) (∑ i, w i) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact calls_add (h 0) fun _ => calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial
theorem calls_reply (kap u want) (e : Keep ρ W) : Law.Calls (fun _ => true) (reply kap u want e) 8 := by
  unfold reply
  split
  · split_ifs with h
    · refine Law.calls_map.2 (Law.calls_mono (calls_sum (w := fun m => if want m then 2 else 0) fun m => ?_) ?_)
      · rename_i z _ _
        cases z m <;> cases want m <;> try trivial
        exact Law.calls_map.2 (calls_add (n := 1) (m := 1) (calls_one _) fun _ => Law.calls_map.2 (calls_one _))
      · rw [← sum_filter, sum_const, smul_eq_mul]; omega
    · trivial
  · trivial
def count (kept : Fin ρ.n → Option (Loaded ρ W)) (l : List (Fin ρ.n)) : ℕ := l.countP fun i => (kept i).isSome
section Marks
variable {c : Rest.Dealt.Call (Low ρ W) ⊕ Dig → Bool} {a b : ℕ} (hf : ∀ y, Law.Calls c (below (.f y)) a)
  (hs : ∀ gid, Law.Calls c (side gid) a) (hb : ∀ x, ¬ isOra' x → Law.Calls c (below x) b)
include hb in
theorem calls_loads (kept h l) : Law.Calls c (loads kept h l) (count kept l * b) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [loads, count, List.countP_cons]
    cases kept i with
    | none => exact ih
    | some x => exact calls_le (hb _ nofun) (fun _ => ih) (by simp [count, Nat.add_mul, Nat.add_comm])
include hf hb in
theorem calls_request (kap i l free x e) : Law.Calls c (request kap i l free x e) (a * 8 + b) := by
  cases x with
  | answer u want =>
    exact Law.calls_map.2 (Law.calls_mono (calls_via (k := a) (calls_reply ..) fun y => by simpa using hf y) (by omega))
  | _ => exact Law.calls_map.2 (Law.calls_mono (hb _ nofun) (by omega))
end Marks

def left (s : Above ρ W) (m : ℕ) : ℕ := m + if s.hints = none then count s.kept (parties (Gs ρ W)) else 0
theorem count_update (kept : Fin ρ.n → Option (Loaded ρ W)) (i x l) : count (update kept i x) l ≤ count kept l + l.count i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [count, List.countP_cons, List.count_cons] at ih ⊢
    by_cases e : j = i
    · subst e; simp only [beq_self_eq_true, if_true]; split_ifs <;> omega
    · rw [update_of_ne e]; split_ifs <;> omega
end Rime.Estimates.Shown
