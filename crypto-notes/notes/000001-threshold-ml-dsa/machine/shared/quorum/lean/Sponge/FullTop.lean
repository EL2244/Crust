import Sponge.FullFace
import Small.Top
/-! Events without the calls of hash functions. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {k : Nat}

theorem unhash_append (a b : Events) : unhash (a ++ b) = unhash a ++ unhash b := List.filter_append ..
theorem NoHash.unhash {l : Events} (h : NoHash l) : unhash l = l := List.filter_eq_self.2 fun x hx => by
  cases x <;> first | rfl | exact absurd hx (h _ _ _)
theorem hash_feed (T : Tr) {t : Events} {d p o} (h : Ev.hash d p o ∈ (T.feed t).1) : Ev.hash d p o ∈ t := by
  induction T generalizing t with
  | done => rw [feed_done] at h; cases h
  | put l k ih => rw [feed_put] at h; exact (List.mem_cons.1 h).elim nofun ih
  | get k ih =>
    cases t with
    | nil => cases h
    | cons x t =>
      rcases leak_or x with ⟨l, rfl⟩ | z
      · rw [feed_leak] at h; exact List.mem_cons_of_mem _ (ih _ h)
      · rw [feed_mark _ z] at h
        exact (List.mem_cons.1 h).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih _ m)
theorem Drives.lumped5 {π c tbl m0 N R φ n s u s'} (d : Drives π c k tbl m0 N R φ) (h : Steps (lump5 N) n s u s') (hu : Few u) {j t}
    (e : R j s' = φ t) : R (n + j) s = φ (unhash u ++ t) := by
  induction h with
  | refl => simpa [unhash] using e
  | step a _ ih =>
    have i := ih (fun l n m => hu l n (List.mem_append_right _ m)) e
    rw [unhash_append, List.append_assoc, Nat.add_assoc]
    rcases a with a | ⟨x, p, o, ws, rfl, a | ⟨rfl, a, b⟩⟩
    · rw [(d.plain _ _ _ _ a).unhash]; exact d.step _ _ _ _ _ _ a i
    · rw [show unhash (.hash x p o :: ws.map .leak) = unhash (ws.map .leak) from rfl, (noHash_leaks ws).unhash]; exact d.steps a i
    · exact absurd (hu p o List.mem_cons_self a) (Nat.not_lt.2 b)
theorem noLeak_unhash (u : Events) : noLeak (unhash u) = noLeak u := by
  unfold noLeak unhash
  rw [List.filter_filter]
  exact List.filter_congr fun x _ => by cases x <;> rfl
end Small
