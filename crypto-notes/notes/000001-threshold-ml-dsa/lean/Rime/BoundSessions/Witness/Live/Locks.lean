import Rime.BoundSessions.Model.Protocol
import Rime.BoundSessions.Model.Signing
import Rime.Witness.Live.KeyZero
noncomputable section
namespace Rime.BoundSessions.Locks
open Classical Finset Function Shared.Games Shared.GamesRime
open Rime.Live (mem_above mem_below)
variable {G : Setting}
theorem xor_twice {n : ℕ} (x k : B n) : xor (xor x k) k = x := by
  funext i; apply Fin.ext; simp [xor, Nat.xor_assoc]
theorem xor_swap {n : ℕ} (x a b : B n) : xor (xor x a) b = xor (xor x b) a := by
  funext i; apply Fin.ext; simp only [xor]; rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (a i).val]
theorem xor_cancel {n : ℕ} {x a b : B n} (h : xor x a = xor x b) : a = b := by
  funext i; apply Fin.ext
  have := congrArg (fun y : B n => (x i).val ^^^ (y i).val) h
  simpa [xor, ← Nat.xor_assoc] using this
theorem unlock_xor (x k : Seed) (l : List Seed) : unlock (xor x k) l = xor (unlock x l) k := by
  induction l with
  | nil => rfl
  | cons a l ih => show xor (unlock (xor x k) l) a = xor (xor (unlock x l) a) k; rw [ih, xor_swap]
theorem unlock_twice (x : Seed) (l : List Seed) : unlock (unlock x l) l = x := by
  induction l with
  | nil => rfl
  | cons a l ih => show xor (unlock (xor (unlock x l) a) l) a = x; rw [unlock_xor, xor_twice, ih]
theorem mem_dealers {m l : Party G} : m ∈ dealers l ↔ m < l ∧ dealtBy m ≠ [] := by simp [dealers, mem_below]
def entry (op : Party G → Seed) (L : Party G → Party G → Seed) (j : Party G) : List Seed :=
  (if dealtBy j = [] then [] else [unlock (op j) ((above j).map (L j))]) ++ (dealers j).map (L · j)
theorem entry_length (op : Party G → Seed) (L) (j : Party G) : (entry op L j).length = fourLength j := by
  unfold entry fourLength; split <;> simp [Nat.add_comm]
theorem opening_entry (op : Party G → Seed) (L) (m : Party G) :
    openingOf (entry op L) m = if dealtBy m = [] then none else some (op m) := by
  unfold openingOf
  split
  · rfl
  next h =>
  have e : (above m).map (fun l => (entry op L l).getD ((if dealtBy l = [] then 0 else 1) + (dealers l).idxOf m) 0) =
      (above m).map (L m) := List.map_congr_left fun l hl => by
    have k : m ∈ dealers l := mem_dealers.2 ⟨mem_above.1 hl, h⟩
    have b := List.idxOf_lt_length_of_mem k
    unfold entry
    rw [List.getD_append_right _ _ _ _ (by split <;> simp)]
    split <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
  rw [e, entry, if_neg h]
  exact congrArg some (unlock_twice ..)
theorem unlock_differs {ι : Type} (x : Seed) {f f' : ι → Seed} {a : ι} (n : f' a ≠ f a) (s : ∀ b ≠ a, f' b = f b) :
    ∀ l : List ι, l.Nodup → a ∈ l → unlock x (l.map f') ≠ unlock x (l.map f)
  | [], _, m => nomatch m
  | b :: l, d, m => by
    show xor (unlock x (l.map f')) (f' b) ≠ xor (unlock x (l.map f)) (f b)
    by_cases e : b = a
    · subst e
      rw [List.map_congr_left (f := f') (g := f) fun c hc => s c fun q => (List.nodup_cons.1 d).1 (q ▸ hc)]
      exact fun q => n (xor_cancel q)
    · rw [s b e]
      intro q
      have := congrArg (xor · (f b)) q
      simp only [xor_twice] at this
      exact unlock_differs x n s l (List.nodup_cons.1 d).2 ((List.mem_cons.1 m).resolve_left (Ne.symm e)) this
theorem opening_differs (e e' : Party G → List Seed) {m l : Party G} (d : dealtBy m ≠ []) (lt : m < l) (s : ∀ j ≠ l, e' j = e j)
    (n : (e' l).getD ((if dealtBy l = [] then 0 else 1) + (dealers l).idxOf m) 0 ≠
      (e l).getD ((if dealtBy l = [] then 0 else 1) + (dealers l).idxOf m) 0) : openingOf e' m ≠ openingOf e m := by
  unfold openingOf
  rw [if_neg d, if_neg d, s m lt.ne]
  exact fun q => unlock_differs _ (a := l) n (fun b hb => by rw [s b hb]) _ ((List.nodup_finRange _).filter _) (mem_above.2 lt)
    (Option.some.inj q)
end Rime.BoundSessions.Locks
