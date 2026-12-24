import SeedEngine.Specified.Proof.CipherBase
import Common.Tools.Prog
/-! The calls of a rule that runs, and of the solver against the cipher. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open Common.Prog (Calls)

namespace Probe
variable {I V Q : Type} {R : Q → Type}

/-- A run makes the calls of one request for each entry that is not yet known. -/
theorem run_calls [Fintype I] {get : I → Prog Q R V} {o : Q → Bool} {a : ℕ} (hg : ∀ i, (get i).Calls o a) (p : Probe I V)
    (T : I → Option V) : (p.run get T).Calls o (a * #{i | T i = none}) := by
  induction p generalizing T with
  | stop => trivial
  | ask i k ih =>
    rcases c : T i with _ | v
    · simp only [run, c]
      have m : i ∈ (univ.filter fun j => T j = none) := by simp [c]
      refine Calls.bind_le (b := a * #((univ.filter fun j => T j = none).erase i)) (hg i) (fun v => (ih v _).mono (le_of_eq ?_)) (le_of_eq ?_)
      · congr 2
        ext j
        by_cases e : j = i
        · subst e; simp
        · simp [e]
      · rw [← card_erase_add_one m]; ring
    · simp only [run, c]
      exact ih v T

theorem run_calls_card [Fintype I] {get : I → Prog Q R V} {o : Q → Bool} (hg : ∀ i, (get i).Calls o 1) (p : Probe I V) (T : I → Option V) :
    (p.run get T).Calls o (Fintype.card I) :=
  (run_calls hg p T).mono (by rw [one_mul]; exact card_le_univ _)

theorem run_calls_zero {get : I → Prog Q R V} {o : Q → Bool} (hg : ∀ i, (get i).Calls o 0) (p : Probe I V) (T : I → Option V) :
    (p.run get T).Calls o 0 := by
  induction p generalizing T with
  | stop => trivial
  | ask i k ih =>
    rcases c : T i with _ | v <;> simp only [run, c]
    · exact Calls.bind (a := 0) (b := 0) (hg i) fun v => ih v _
    · exact ih v T

/-- A run on a fixed table, with its calls counted. -/
theorem run_serve (t : I → V) (p : Probe I V) (T : I → Option V) (hT : ∀ i v, T i = some v → v = t i) (n : ℕ) :
    (p.run call T).serve (Q' := Empty) (R' := fun _ => Unit) (fun i n => pure (t i, n + 1)) n =
      pure (fun i => if i ∈ p.asked t then some (t i) else T i, n + #{i ∈ p.asked t | T i = none}) := by
  induction p generalizing T n with
  | stop => simp [run, asked]
  | ask i k ih =>
    rcases c : T i with _ | v
    · simp only [run, c, serve_seq, serve_call, pure_bind]
      rw [ih _ _ fun j v hv => ?_]
      · congr 2
        · funext j
          by_cases a : j = i
          · subst a; simp [asked]
          · simp [asked, a]
        · have m : i ∈ ((Probe.ask i k).asked t).filter fun j => T j = none := by simp [asked, c]
          rw [← card_erase_add_one m, add_assoc, add_comm 1]
          congr 3
          ext j
          by_cases a : j = i
          · subst a; simp
          · simp [asked, a]
      · by_cases a : j = i
        · subst a; simpa using hv.symm
        · exact hT j v (by simpa [a] using hv)
    · obtain rfl := hT i v c
      simp only [run, c]
      rw [ih _ _ hT]
      congr 2
      · funext j
        by_cases a : j = i
        · subst a; simp [asked, c]
        · simp [asked, a]
      · congr 2
        ext j
        by_cases a : j = i
        · subst a; simp [c]
        · simp [asked, a]
end Probe

namespace Proof

theorem run_counts (I V : Type) (p : Probe I V) (t : I → V) : (p.run call fun _ => none).serve (Q' := Empty) (R' := fun _ => Unit)
    (fun i n => pure (t i, n + 1)) 0 = pure (fun i => if i ∈ p.asked t then some (t i) else none, #(p.asked t)) := by
  rw [Probe.run_serve t p _ fun _ _ h => by cases h]
  simp

/-- The solver against the cipher asks for each block of one stream once at most, and calls the other oracles as often as before. -/
theorem asking_calls {O L Blk α : Type} {RO : O → Type} {Y : L → Type} {long : L → Prop} {C : Keyed.Counter {l // long l} (fun l => Y l) Blk}
    [Nonempty Blk] [∀ l, Nonempty (Y l)] (N : Probes C) (B : Prog (O ⊕ L) (Two RO Y) α) :
    (∀ b, (∀ l, C.len l ≤ b) → B.Calls Sum.isRight 1 → (B.via N.asking).Calls Sum.isRight b) ∧
      ∀ h, B.Calls Sum.isLeft h → (B.via N.asking).Calls Sum.isLeft h := by
  refine ⟨fun b hb h => ?_, fun n h => ?_⟩
  · rw [← mul_one b]
    refine Calls.via (fun x => ?_) h
    rcases x with y | l
    · exact Calls.call_zero rfl _
    · simp only [Probes.asking]
      split_ifs with e
      · refine Calls.map (Calls.mono (Probe.run_calls_card (fun i => ?_) _ _) (by simpa using hb ⟨l, e⟩))
        exact Calls.call_one _
      · trivial
  · rw [← one_mul n]
    refine Calls.via (fun x => ?_) h
    rcases x with y | l
    · exact Calls.call_one _
    · simp only [Probes.asking]
      split_ifs with e
      · refine Calls.map (Calls.mono (Probe.run_calls_zero (fun i => ?_) _ _) (Nat.zero_le _))
        exact Calls.call_zero rfl _
      · trivial
end Proof

end SeedEngine.Specified
