import Gyre.Async.Proof.Arith.AheadRun
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Ahead
open Classical

variable {α β : Type} {n : ℕ}

theorem late_fresh {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ v, Late (f v)) : Late (fresh n >>= f) := h
theorem late_hash {x : Bytes} {f : Out → Circ Fq (Option α)} (h : ∀ v, Late (f v)) :
    Late (Coin.call (Op.hash x) >>= f) := h
theorem late_reveal {v : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (reveal v >>= f) := h
theorem late_discard {v : Fin n → Fq} {f : PUnit → Circ Fq (Option α)} (h : Good (f ⟨⟩)) :
    Late (discard (reveal v) >>= f) := fun _ => h
theorem late_multiply {x y l : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (multiply x y l >>= f) := h
theorem late_product {x y : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (product x y >>= f) := fun _ _ => h _
theorem late_differ {x y : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (differ x y >>= f) := fun _ _ => h _

theorem leaf_discard {v : Fin n → Fq} {f : PUnit → Circ Fq α} {w}
    (h : Leaf (whole Coin.call (discard (reveal v) >>= f)) w) : ∃ w', Leaf (whole Coin.call (f ⟨⟩)) w' ∧ w.2 = w'.2 := by
  obtain ⟨w', hw', rfl⟩ := leaf_map.1 h
  exact ⟨w', hw', rfl⟩

theorem flag_update (b : Bool) (ts : ℕ → Attempt) (i : ℕ) (c : Attempt) :
    (fun j => (b, Function.update ts i c j)) = Function.update (fun j => (b, ts j)) i (b, c) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

end Gyre.Async.Arith.Ahead
