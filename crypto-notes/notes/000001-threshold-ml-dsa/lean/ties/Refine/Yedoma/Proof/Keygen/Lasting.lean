import Refine.Yedoma.Statement.KeygenSafe
import Refine.Yedoma.Proof.Gives
import Refine.Yedoma.Proof.Deal.Lasts
import Refine.Yedoma.Proof.Lines.Codes
/-! # Sizes in key generation, and facts that last -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal
open _root_.seed_engine.program (Wire Public Ring)
variable {n n' : Net} {D D' : Dealing}

theorem share_le (c s i : ℕ) (h : i < s) : Pieces.size c s i ≤ c := by
  have : c * (i + 1) / s ≤ c := Nat.div_le_of_le_mul (by rw [mul_comm s]; exact Nat.mul_le_mul_left _ h)
  exact (Nat.sub_le _ _).trans this
theorem groups_le {c : ℕ} (h : c ≤ 2816) : groups c ≤ 616 := by
  have : c.sqrt ≤ 53 := Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (h.trans_lt (by decide)))
  unfold groups upTo; omega
theorem known_sizes {k : Code} (h : k.Known) : 0 < k.lines ∧ k.lines ≤ 25 ∧ k.leadersOf < k.words := by
  have := h.cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem upto_mul_le (a b : ℕ) : upto a b * b ≤ a + b - 1 := Nat.div_mul_le_self _ _
theorem upto_mul {a b : ℕ} (h : 0 < b) : upto (a * b) b = a := by
  unfold upto
  rw [show a * b + b - 1 = b - 1 + a * b by omega, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (by omega), zero_add]

/-- The price of opening some entries. -/
theorem open_price (D : Dealing) (late : Bool) :
    (D.entries.map fun e => if e.late = late then 2305 + 25 * e.count else 0).sum ≤ 2305 * D.entries.length + 25 * D.load := by
  unfold Dealing.load
  induction D.entries with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split <;> omega
theorem load_eq (a : Extends D D') (h : D'.entries.length = D.entries.length) : D'.load = D.load :=
  congrArg List.sum (List.ext_getElem (by simp [h]) fun i h1 h2 => by
    simp only [List.length_map] at h1 h2
    simpa [h1, h2] using a.count h2)

theorem IsNode.within {w ring c r made rule} (h : IsNode n w ring c r made rule) (a : n.Within n') : IsNode n' w ring c r made rule := by
  obtain ⟨h0, y, hy, h⟩ := h
  obtain ⟨o, e, -⟩ := a.node hy
  exact ⟨h0, _, e, h⟩
theorem IsReply.within {c r u} (h : IsReply n c r u) (a : n.Within n') : IsReply n' c r u := by
  obtain ⟨h0, y, hy, h⟩ := h
  exact ⟨h0, y, a.shown hy, h⟩
theorem cover_within {c r l} (h : Pieces.Cover n c r l) (a : n.Within n') : Pieces.Cover n' c r l := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun k hk => ?_⟩
  obtain ⟨⟨o, e⟩, e'⟩ := h.2.2.2 k hk
  obtain ⟨o', e, -⟩ := a.node e
  exact ⟨⟨o', e⟩, a.shown e'⟩
theorem lead_mem {L : Lines} (hk : D.code.Known) (h : Covers D L) : L.words[D.code.leadersOf]! ∈ L.words := by
  have := (known_sizes hk).2.2
  have e := h.2.1
  rw [getElem!_pos L.words _ (by omega)]
  exact List.getElem_mem _
theorem First.Laid.grow {x : First} (h : x.Laid D n) (hk : D.code.Known) (a : n.Within n') (b : Extends D D') : x.Laid D' n' := by
  refine ⟨⟨h.lines.1.extends b, h.lines.2.1.extends b, h.lines.2.2⟩, fun y hy => ?_,
    ⟨h.trits.1.within a, h.trits.2.1.within a, a.shown h.trits.2.2⟩, cover_within h.opened a, fun w m y m' => ?_⟩
  · rw [b.1] at hy
    have lt := ((h.lines.1.2.2.2 _ (lead_mem hk h.lines.1)).2.2 y hy).1
    rw [b.2.2.2 _ lt]
    exact h.late y hy
  · rw [b.2.2.2 _ ((h.lines.2.1.2.2.2 w m).2.2 y m').1]
    exact h.early w m y m'
theorem Slot.Laid.within {x : Slot} {slots tops} (h : x.Laid slots tops n) (a : n.Within n') : x.Laid slots tops n' := by
  refine ⟨⟨h.picks.1, a.shown h.picks.2⟩, ⟨h.digits.1, fun u m => (h.digits.2.1 u m).within a, fun u m => (h.digits.2.2 u m).within a⟩, ?_⟩
  have := h.again
  split at this
  · obtain ⟨x, hx, y, hy, h1, h2, h3, h4, h5⟩ := this
    rw [if_pos ‹_›]
    exact ⟨x, hx, y, hy, h1.within a, h2.within a, h3.within a, h4, fun w m => (h5 w m).within a⟩
  · rwa [if_neg ‹_›]

variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {k : ℕ} {t : List Wire}
theorem within_of (h : (reading E V).Later k t u u') : u.net.Within u'.net := h.2.2.1.1
theorem calls_of (h : (reading E V).Later k t u u') : u.net.calls ≤ u'.net.calls := h.2.2.1.2.2.2.2

section Rules
variable {σ W S α β : Type} {G : Gates σ W S} {R : Reading σ W S} (C : Clear G R) {v : R.World} {j : ℕ} {x : Does σ α} {f : α → Does σ β}
  {q : β → R.World → Prop}
include C
omit X
/-- One step after another, where the second has room for the price m. -/
theorem seq (m : ℕ) {p : α → R.World → Prop} (hx : R.Gives j v x p) (h : j + m ≤ k)
    (hf : ∀ a v', R.Later j [] v v' → p a v' → R.Gives m v' (f a) q) : R.Gives k v (x >>= f) q :=
  C.bind hx (by omega) fun a v' l hp => (hf a v' l hp).more (by omega)
/-- A step that only reads, and then another. -/
theorem reads {p : α → Prop} (hx : R.Gives 0 v x fun a v' => p a ∧ v' = v) (hf : ∀ a, p a → R.Gives k v (f a) q) : R.Gives k v (x >>= f) q :=
  C.bind hx (by omega) fun a _ _ h => h.2 ▸ hf a h.1
theorem needs {p : Prop} {f : Unit → Does σ β} (h : p) (hf : R.Gives k v (f ()) q) : R.Gives k v (need p >>= f) q :=
  C.bind (C.need (k := 0) h) (by omega) fun _ _ _ h => h ▸ hf
end Rules

end Refine.Yedoma.Keygen
