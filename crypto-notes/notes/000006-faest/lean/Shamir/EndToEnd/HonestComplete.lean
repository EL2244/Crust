import Shamir.Spec.HonestRun
import Shamir.Spec.Completeness
import Shamir.EndToEnd.CtrLaw
import Shamir.EndToEnd.SanityNet
import Shamir.Protocol.Setup
/-! The protocol completes under a fair schedule, whatever the seeds expand to. -/
namespace Faest.Shamir.E2E.Honest
open Rep3 (K Program)
open List (finRange)
open Sanity (sweep mem_sweep)
variable {n : Nat}

theorem seed_eq (E : Setting n) (hc : ∀ i, E.corrupt i = false) {ids h i s} (m : s ∈ ids) (held : StreamId.heldBy i s = true) :
    seedOf ids (E.fresh i) i (Lock.first E ids h i) s =
      (sum fun j => times (s.heldBy j) (E.fresh j s).1, sum fun j => times (s.heldBy j) (E.fresh j s).2) := by
  unfold seedOf
  refine Prod.ext (congrArg sum (funext fun j => ?_)) (congrArg sum (funext fun j => ?_)) <;> split
  all_goals first
    | (rename_i e; simp only [e, held, times, ite_true]; done)
    | (cases b : s.heldBy j
       · rfl
       · have g := Ctr.strings_get (ids := ids) (i := j) (j := i) (s := s) (List.mem_filter.2 ⟨m, by simp [b, held]⟩) (E.fresh j)
         simp only [Lock.first, hc, Bool.false_eq_true, ite_false, g])

theorem cut_onto (ids : List (StreamId n)) (B : Nat) (τ : Streams n) : ∃ σ, ∀ s ∈ ids, ∀ k, k < B → cut ids B σ s k = τ s k := by
  refine ⟨bvOfFn _ fun m => (ids[m / B]?.map fun s => τ s (m % B)).getD false, fun s m k lt => ?_⟩
  have i := List.idxOf_lt_length_iff.2 m
  have b : ids.idxOf s * B + k < ids.length * B := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (Nat.succ_mul .. ▸ Nat.mul_le_mul_right B i)
  have d : (ids.idxOf s * B + k) / B = ids.idxOf s := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add]
  have r : (ids.idxOf s * B + k) % B = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  simp [cut, lt, b, d, r, List.getElem?_eq_getElem i]

theorem completes (hs : Secure) (hf : Finishes) {G : Committee n} {P : Program} {choice : Bits → Choice n} {D : Nat} (laws : G.scheme.Laws)
    (valid : ∀ ident, (choice ident).Valid G P D) (ident) :
    ∃ schedule, Completes (G.frame D) (protocol G P.inputs choice) P ident schedule := by
  obtain ⟨N, hN⟩ := hf n G P choice D ident laws (valid ident)
  refine ⟨(List.replicate N (sweep n)).flatten, fun expand fresh input => ?_⟩
  let E : Setting n := ⟨fun _ => false, fresh, expand⟩
  obtain ⟨σ, hσ⟩ := cut_onto G.ids D fun s =>
    expand s (sum fun j => times (s.heldBy j) (fresh j s).1, sum fun j => times (s.heldBy j) (fresh j s).2)
  have k := hN input
    ((finRange n).map (fun i => .join i ident (input i)) ++ (List.replicate N (sweep n)).flatten.map fun c => .deliver c.1 c.2)
    ⟨_, _, congrArg (_ ++ ·) List.map_flatten, fun i => ?_, by simp, fun g m i j ne => ?_⟩ E σ fun _ => rfl
  · rw [Setting.real, (Lock.same_start E G.ids _ _ (protocol G P.inputs choice) _ expand fun _ i _ => ?_).1] at k
    · exact k
    refine (hs n G P choice D laws valid).reads i _ _ _ _ fun s m held k a => ?_
    rw [seed_eq (ids := G.ids) E (fun _ => rfl) m held, ← hσ s m k a]
    simp [Setting.streams, hidden, E]
  · have (l : List (Fin n)) (h : i ∈ l) : joined (l.map fun i => Action.join i ident (input i)) i = some (ident, input i) := by
      induction l with
      | nil => cases h
      | cons a l ih =>
        by_cases e : a = i
        · simp [joined, e]
        · have := ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))
          simpa [joined, e] using this
    exact this _ (List.mem_finRange i)
  · rw [List.map_replicate] at m
    rw [List.eq_of_mem_replicate m]
    exact List.mem_map.2 ⟨(i, j), mem_sweep.2 ne.symm, rfl⟩

theorem deploymentsComplete_of (hs : Secure) (hf : Finishes) : DeploymentsComplete := fun D L v ident => by
  have all (job pk) : ∃ schedule, job.Proper → L.allows job →
      Completes ((D.running L).frame job) ((D.running L).protocol job pk) ((D.running L).program job pk) ident schedule := by
    by_cases c : job.Proper ∧ L.allows job = true
    · obtain ⟨x, hx⟩ := completes hs hf (G := D.committee L job) v.1 (fun ident => v.2 job pk ident c.1 c.2) ident
      refine ⟨x, fun _ a => ?_⟩
      simp only [ite_eq_left a]
      cases job <;> exact hx
    · exact ⟨[], fun a b => absurd ⟨a, b⟩ c⟩
  exact ⟨fun job pk => (all job pk).choose, fun job pk => (all job pk).choose_spec⟩

end Faest.Shamir.E2E.Honest
