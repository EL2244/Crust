import LedgerRules.StepBounds
/-! Substitution in the completeness test ends: a solved column stands for smaller columns, so a table of n columns needs n substitutions at most. -/
namespace StepBounds
open CompiledCircuits
abbrev Rising (x : Kv) : Prop := x.Pairwise (·.1 < ·.1)
abbrev Cols (P : Nat → Prop) (x : Kv) : Prop := ∀ e ∈ x, P e.1
theorem addF_cols {P} : ∀ n {a b}, Cols P a → Cols P b → Cols P (addF n a b)
  | n, [], _, _, h => by cases n <;> exact h
  | n, _ :: _, [], h, _ => by cases n <;> simpa only [addF, List.append_nil] using h
  | 0, _ :: _, _ :: _, h, k => List.forall_mem_append.2 ⟨h, k⟩
  | n + 1, _ :: _, _ :: _, h, k => by
    have ⟨h0, h1⟩ := List.forall_mem_cons.1 h; have ⟨k0, k1⟩ := List.forall_mem_cons.1 k
    simp only [addF]; split_ifs
    exacts [addF_cols n h1 k1, List.forall_mem_cons.2 ⟨h0, addF_cols n h1 k1⟩, List.forall_mem_cons.2 ⟨h0, addF_cols n h1 k⟩, List.forall_mem_cons.2 ⟨k0, addF_cols n h k1⟩]
theorem addF_rising : ∀ n {a b : Kv}, a.length + b.length ≤ n → Rising a → Rising b → Rising (addF n a b)
  | n, [], _, _, _, h => by cases n <;> exact h
  | n, _ :: _, [], _, h, _ => by cases n <;> simpa only [addF, List.append_nil] using h
  | 0, _ :: _, _ :: _, f, _, _ => by simp at f
  | n + 1, x :: _, y :: _, f, h, k => by
    have ⟨h0, h1⟩ := List.pairwise_cons.1 h; have ⟨k0, k1⟩ := List.pairwise_cons.1 k
    simp only [List.length_cons] at f
    simp only [addF]; split_ifs with p _ q
    · exact addF_rising n (by omega) h1 k1
    · exact .cons (addF_cols (P := (x.1 < ·)) n h0 (p ▸ k0)) (addF_rising n (by omega) h1 k1)
    · exact .cons (addF_cols (P := (x.1 < ·)) n h0 (List.forall_mem_cons.2 ⟨q, fun e m => q.trans (k0 e m)⟩)) (addF_rising n (by simp; omega) h1 k)
    · have r : y.1 < x.1 := by omega
      exact .cons (addF_cols (P := (y.1 < ·)) n (List.forall_mem_cons.2 ⟨r, fun e m => r.trans (h0 e m)⟩) k0) (addF_rising n (by simp; omega) h k1)
theorem addF_last (e) : ∀ n (y : Kv), y.length < n → Cols (· < e.1) y → addF n [e] (y ++ [e]) = y
  | n + 1, [], _, _ => by simp only [List.nil_append, addF, if_true]
  | n + 1, b :: y, f, h => by
    have ⟨h0, h1⟩ := List.forall_mem_cons.1 h
    rw [List.cons_append, addF, if_neg (by omega), if_neg (by omega), addF_last e n y (by simpa using f) h1]
theorem scl_cols {P c a} (h : Cols P a) : Cols P (scl c a) := by
  unfold scl; split_ifs; exacts [nofun, h, List.forall_mem_map.2 h]
theorem scl_rising {c a} (h : Rising a) : Rising (scl c a) := by
  unfold scl; split_ifs; exacts [.nil, h, List.pairwise_map.2 h]
theorem sub_cols {P f} : ∀ {x : Kv}, (∀ e ∈ x, Cols P (f e.1)) → Cols P (sub f x)
  | [], _ => nofun
  | e :: _, h => addF_cols _ (scl_cols (h e (.head _))) (sub_cols fun a m => h a (.tail _ m))
theorem sub_rising {f} (h : ∀ c, Rising (f c)) : ∀ x, Rising (sub f x)
  | [] => .nil
  | _ :: x => addF_rising _ le_rfl (scl_rising (h _)) (sub_rising h x)

/-- each column of the table stands for a form over smaller columns -/
def Solved (σ : Sg) : Prop := ∀ c f, σ[c]? = some f → Rising f ∧ Cols (· < c) f
theorem red_rising {σ} (h : Solved σ) : ∀ n {x}, Rising x → Rising (red σ n x)
  | 0, _, r => r
  | n + 1, _, r => by
    rw [red]; split; swap; exact r
    exact red_rising h n (sub_rising (fun c => by cases k : σ[c]?; exacts [List.pairwise_singleton .., (h _ _ k).1]) _)
theorem elim_solved {σ} (h : Solved σ) (q) : Solved (elim σ q) := by
  unfold elim; split; swap; exact h
  dsimp only; split; swap; exact h
  split; exact h
  next a l _ =>
  intro c f e; rw [Std.HashMap.getElem?_insert] at e; split at e; swap; exact h c f e
  next b =>
  have r := red_rising h _ (sub_rising (fun _ => List.pairwise_singleton ..) q.2) |> fun r : Rising (red σ _ (sub vr q.2)) => (List.getLast?_eq_some_iff.1 l).imp fun _ p => And.intro p (p ▸ r)
  obtain ⟨y, p, r⟩ := r; cases e
  have ⟨r, _, s⟩ := List.pairwise_append.1 r; have s : Cols (· < a.1) y := fun x m => s x m a (.head _)
  rw [p, add, addF_last a _ y (by simp; omega) s, ← beq_iff_eq.1 b]; exact ⟨scl_rising r, scl_cols s⟩
theorem elims_solved (E : Array Rq) {σ} (h : Solved σ) : Solved (E.foldl elim σ) := Array.foldl_induction (fun _ s => Solved s) h fun _ _ x => elim_solved x _
theorem empty_solved : Solved {} := fun _ _ e => by simp at e
/-- the solved columns up to c -/
def upTo (σ : Sg) (c : Nat) : Nat := (σ.keys.filter (· ≤ c)).length
theorem upTo_lt {σ : Sg} {c d} (k : σ.contains c) (l : d < c) : upTo σ d < upTo σ c := by
  have s : σ.keys.filter (· ≤ d) = (σ.keys.filter (· ≤ c)).filter (· ≤ d) := by rw [List.filter_filter]; congr; funext x; simp; omega
  rw [upTo, s]; exact List.length_filter_lt_length_iff_exists.2 ⟨c, List.mem_filter.2 ⟨Std.HashMap.mem_keys.2 k, by simp⟩, by simpa using l⟩
theorem red_ends {σ} (h : Solved σ) : ∀ n {x}, Cols (fun c => σ.contains c → upTo σ c ≤ n) x → (red σ n x).any (σ.contains ·.1) = false
  | 0, _, b => List.any_eq_false.2 fun e m k => (List.length_pos_of_mem (List.mem_filter.2 ⟨Std.HashMap.mem_keys.2 k, by simp⟩)).not_ge (b e m k)
  | n + 1, _, b => by
    rw [red]; split; swap; exact Bool.eq_false_iff.2 ‹_›
    refine red_ends h n (sub_cols fun e m => ?_)
    have c := Std.HashMap.contains_eq_isSome_getElem? (m := σ) (a := e.1)
    cases k : σ[e.1]? <;> rw [k] at c
    · exact List.forall_mem_singleton.2 fun z => by cases z.symm.trans c
    · exact fun a u _ => by have := upTo_lt c ((h _ _ k).2 a u); have := b e m c; omega
/-- As many substitutions as the table has columns leave nothing to substitute. -/
theorem red_size {σ} (h : Solved σ) (x) : (red σ σ.size x).any (σ.contains ·.1) = false :=
  red_ends h _ fun _ _ _ => (List.length_filter_le ..).trans_eq Std.HashMap.length_keys
/-- On every table that the test builds, any larger count gives the same result. -/
theorem red_count (F E : Array Rq) {n} (x) : let σ := E.foldl elim (F.foldl elim {}); σ.size ≤ n → red σ n x = red σ σ.size x ∧ (red σ n x).any (σ.contains ·.1) = false := fun l =>
  have s := red_size (elims_solved E (elims_solved F empty_solved)) x; have e := red_settled _ _ _ x s l; ⟨e, e ▸ s⟩
#print axioms red_count
end StepBounds
