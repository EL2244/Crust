import NistP.Cert.Shell.VtMath
/-!
# The unrolled loop of the check of steps, by induction on the number of turns
-/
namespace NistP.Shell
open Isa NistP.Vartime

def nodesFrom : Nat → Nat → List Atom
  | _, 0 => []
  | o, k + 1 => .n o :: nodesFrom (o + 1) k

theorem eval_nodesFrom (σ : Nat → W) : ∀ k o, (nodesFrom o k).map (·.eval σ) = seg σ o k
  | 0, _ => rfl
  | k + 1, o => congrArg (σ o :: ·) (eval_nodesFrom σ k (o + 1))

/-- `n` calls of function `f` from turn `k` on, each on the results of the one before; the first result is node `i`. -/
def turnCalls (f T c w g : Nat) : Nat → Atom → Atom → List Atom → Nat → Nat → List Stmt
  | 0, _, _, _, _, _ => []
  | n + 1, a, l, t, i, k => .app f (a :: l :: .n k :: (t ++ [.n c, .n w, .n g, .c (BitVec.ofNat 64 k)])) (T + 2) ::
      turnCalls f T c w g n (.n i) (.n (i + 1)) (nodesFrom (i + 2) T) (i + (T + 2)) (k + 1)

theorem sat_turns {F : Calls} {σ : Nat → W} {p : SlotParams} {f T c w g : Nat}
    (h : ∀ x s, Holds (word x 0) (word x 1) (sub x 3 T) s → Holds (word (F.fn f x) 0) (word (F.fn f x) 1) (sub (F.fn f x) 2 T)
      (turn p (word x (T + 4)) (word x (T + 5)) (word x (T + 3)) s (word x 2) (word x (T + 6))))
    (n : Nat) {a l : Atom} {t : List Atom} {i k : Nat} {r : List Stmt} {s : SlotState} (hs : Sat F σ i r)
    (e : t.length = T ∧ r.take (n + 1) = turnCalls f T c w g (n + 1) a l t i k) (h0 : Holds (a.eval σ) (l.eval σ) (t.map (·.eval σ)) s) :
    Holds (σ (i + n * (T + 2))) (σ (i + n * (T + 2) + 1)) (seg σ (i + n * (T + 2) + 2) T) (turns p (σ w) (σ g) (σ c) s (seg σ k (n + 1)) k) ∧
      Sat F σ (i + (n + 1) * (T + 2)) (r.drop (n + 1)) := by
  induction n generalizing a l t i k r s with
  | zero | succ n ih =>
    obtain ⟨ht, e⟩ := e
    obtain _ | ⟨st, r⟩ := r
    · cases e
    rw [List.take_succ_cons, turnCalls, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨res, hs⟩ := sat_app hs
    simp only [List.map_cons, List.map_append, List.map_nil] at res
    have len : (t.map (·.eval σ)).length = T := by rw [List.length_map, ht]
    generalize t.map (·.eval σ) = u at res h0 len
    have tail (j : Nat) (v : List W) (x y z : W) : word (x :: y :: z :: (u ++ v)) (T + (j + 3)) = word v j := by
      simp [word, ← Nat.add_assoc, ← len, List.getElem?_append_right]
    have mid (v : List W) (x y z : W) : sub (x :: y :: z :: (u ++ v)) 3 T = u := by
      refine List.ext_getElem (by rw [length_sub, len]) fun j h1 h2 => ?_
      rw [List.getElem_eq_getD 0, sub, seg_getD (len ▸ h2), Nat.add_comm]
      simp [List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
    have k1 := h (a.eval σ :: l.eval σ :: (Atom.n k).eval σ :: (u ++ [(Atom.n c).eval σ, (Atom.n w).eval σ, (Atom.n g).eval σ,
      (Atom.c (BitVec.ofNat 64 k)).eval σ])) s (by rw [mid]; exact h0)
    rw [res.one 0 (by omega), res.one 1 (by omega), res.part 2 T (by omega), tail 1, tail 2, tail 0, tail 3] at k1
    first
    | have := ih hs ⟨by rw [← List.length_map (·.eval σ), eval_nodesFrom, length_seg], e⟩ (by rw [eval_nodesFrom]; exact k1)
      rw [show i + (T + 2) + n * (T + 2) = i + (n + 1) * (T + 2) by rw [Nat.succ_mul]; omega,
        show i + (T + 2) + (n + 1) * (T + 2) = i + (n + 1 + 1) * (T + 2) by rw [Nat.succ_mul (n + 1)]; omega] at this
      exact this
    | simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]; exact ⟨k1, hs⟩

end NistP.Shell
