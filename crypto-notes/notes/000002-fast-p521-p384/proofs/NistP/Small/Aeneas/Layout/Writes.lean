import NistP.Small.Aeneas.Layout.Signs
import NistP.Small.Aeneas.Numbers
/-! # Loops that write words -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)

theorem for_loop {σ β} {body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β)} {n : Usize} (I : ℕ → σ → Prop) {Q : β → Prop} {s} (h : I 0 s)
    (more : ∀ r s, r.end = n → r.start.val < n.val → I r.start.val s → body (r, s) ⦃ c => ∃ r' s', c = .cont (r', s') ∧ r'.end = n ∧ r'.start.val = r.start.val + 1 ∧ I (r.start.val + 1) s' ⦄)
    (last : ∀ r s, r.end = n → r.start.val = n.val → I n.val s → body (r, s) ⦃ c => ∃ b, c = .done b ∧ Q b ⦄) : loop body ({ start := 0#usize, «end» := n }, s) ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (fun x => n.val - x.1.start.val) (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧ I x.1.start.val x.2)
  · rintro ⟨r, s⟩ ⟨e, le, i⟩
    rcases le.lt_or_eq with c | c
    · apply spec_mono (more r s e c i)
      rintro _ ⟨r', s', rfl, a, b, d⟩
      exact ⟨⟨a, by simp only at c ⊢; omega, b ▸ d⟩, by simp only at c ⊢; omega⟩
    · apply spec_mono (last r s e c (c ▸ i))
      rintro _ ⟨b, rfl, q⟩; exact q
  · exact ⟨rfl, by simp, h⟩

theorem spec_imp {α} {x : Result α} {h : Prop} {P : α → Prop} (t : x ⦃ _ => True ⦄) (c : h → x ⦃ P ⦄) : x ⦃ z => h → P z ⦄ := by
  by_cases k : h
  · exact spec_mono (c k) fun _ p _ => p
  · exact spec_mono t fun _ _ p => absurd p k

@[step] theorem field_at : machine.FIELD_AT ⦃ r => r.val = 504 ⦄ := by
  unfold machine.FIELD_AT machine.DIGITS_AT machine.SLOT machine.SLOTS; step*
theorem capacity : machine.CAPACITY.val = 600 := by unfold machine.CAPACITY; rfl

/-- Word p -/
def g (l : List U64) (p : ℕ) : W := (wl l).getD p 0
theorem g_eq (l : List U64) (p) : g l p = (l[p]?.map (·.bv)).getD 0 := by simp [g, wl]
theorem g_get {l : List U64} {p} (h : p < l.length) : g l p = l[p].bv := by simp [g_eq, h]
theorem g_congr {l l' : List U64} {p q} (h : l[p]? = l'[q]?) : g l p = g l' q := by rw [g_eq, g_eq, h]
theorem words_g (l : List U64) (n) (f : ℕ → ℕ) : words (wl l) ((List.range n).map f) = (List.range n).map fun j => g l (f j) := by simp [words, g]
theorem range_g (l : List U64) {n} (h : l.length = n) : (List.range n).map (g l) = wl l := Cert.Inv.range_map_getD (by simp [wl, h])

/-- l' is l with the words val j at the places pos j, j < n. -/
def Set (l l' : List U64) (pos : ℕ → ℕ) (val : ℕ → W) (n : ℕ) : Prop :=
  l'.length = l.length ∧ (∀ j < n, g l' (pos j) = val j) ∧ ∀ p, (∀ j < n, p ≠ pos j) → l'[p]? = l[p]?

theorem Set.zero (l pos val) : Set l l pos val 0 := ⟨rfl, nofun, fun _ _ => rfl⟩
theorem Set.step {l l' pos val n} (h : Set l l' pos val n) {p} {x : U64} (e : p = pos n) (lt : pos n < l.length) (new : ∀ j < n, pos j ≠ pos n) (v : x.bv = val n) :
    Set l (l'.set p x) pos val (n + 1) := by
  subst e
  refine ⟨by simp [h.1], fun j hj => ?_, fun p hp => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← h.2.1 j c]; exact g_congr (List.getElem?_set_ne (new j c).symm)
    · rw [g_eq, List.getElem?_set_self (h.1 ▸ lt)]; exact v
  · rw [List.getElem?_set_ne (hp n (by omega)).symm]; exact h.2.2 p fun j hj => hp j (by omega)

theorem Set.put {l x : List U64} {a} (h : a + x.length ≤ l.length) : Set l (l.take a ++ x ++ l.drop (a + x.length)) (a + ·) (g x) x.length := by
  refine ⟨by simp; omega, fun j hj => g_congr ?_, fun p hp => ?_⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp), List.length_take, min_eq_left (by omega), Nat.add_sub_cancel_left]
  · by_cases c : p < a
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c]
    · have : a + x.length ≤ p := by by_contra d; exact hp (p - a) (by omega) (by dsimp only; omega)
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 1; simp; omega

end NistP.Small.Aeneas.Layout
