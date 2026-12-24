import NistP.Small.Prep.Joined
/-! # fit, with the places in a tree -/
namespace NistP.Small.Prep
open Isa Isa.Sym

def movesIn (t : Trie ℕ) : Arg → Arg → Bool
  | .elem c l, .elem c' l' | .data c l, .data c' l' => c == c' && l'.map t.get == l.map some
  | _, _ => false
theorem looked {st l l' : List ℕ} (h : l'.map (Trie.ofList st).get = l.map some) : (l'.all (· < st.toArray.size) && l'.map (st.toArray.getD · 0) == l) = true := by
  induction l' generalizing l with
  | nil => cases l <;> simp_all
  | cons a r ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      simp only [List.map_cons, List.cons.injEq, Trie.get_ofList] at h
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h.1
      have := ih h.2
      simp_all
theorem moves_of {st : List ℕ} {a b} (h : movesIn (Trie.ofList st) a b = true) : moves st.toArray a b = true := by
  cases a <;> cases b <;> simp only [movesIn, moves, Bool.and_eq_true, beq_iff_eq, Bool.and_assoc] at h ⊢ <;>
    first | exact ⟨h.1, by simpa using looked h.2⟩ | exact h
def quick (D : Dump) (st : List ℕ) (move : Arg → Arg) (i : ℕ) (t : Trie ℕ) : Bool := (wants D i).all fun x => movesIn t x.1 (move x.1)
theorem fit_of {D st move i t} (e : Trie.ofList st = t) (q : quick D st move i t = true)
    (r : (st.take 40 == List.range' 170 40 && st.all (fun c => 170 ≤ c && c < 210 || 504 ≤ c && c < 7704) && ((D.pieces i).head?.map (·.2) == some [.data 0 (number9 (slot 20))])) = true) : fit D st move i := by
  subst e
  simp only [fit, placed, Bool.and_eq_true] at r ⊢
  exact ⟨⟨⟨List.all_eq_true.2 fun x hx => moves_of (List.all_eq_true.1 q x hx), r.1.1⟩, r.1.2⟩, r.2⟩

end NistP.Small.Prep
