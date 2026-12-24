import Rust.Std.Spec
/-! # Loops that fill a vector block by block -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Finset

variable {T : Type} [Inhabited T] {l l' l'' : List T} {a d : ℕ} {P : ℕ → T → Prop}
/-- l' is l but on the d places from a on, where it meets P. -/
def Patch (l l' : List T) (a d : ℕ) (P : ℕ → T → Prop) : Prop :=
  l'.length = l.length ∧ (∀ j, a ≤ j → j < a + d → P j l'[j]!) ∧ ∀ j, j < a ∨ a + d ≤ j → l'[j]! = l[j]!
theorem Patch.zero : Patch l l a 0 P := ⟨rfl, fun _ _ _ => by omega, fun _ _ => rfl⟩
theorem Patch.next {e : ℕ} (h : Patch l l' a e P) (h' : Patch l' l'' (a + e) d P) : Patch l l'' a (e + d) P := by
  refine ⟨h'.1.trans h.1, fun j h1 h2 => ?_, fun j hj => (h'.2.2 j (by omega)).trans (h.2.2 j (by omega))⟩
  by_cases c : j < a + e
  · rw [h'.2.2 j (.inl c)]; exact h.2.1 j h1 c
  · exact h'.2.1 j (by omega) (by omega)
theorem Patch.mono {Q : ℕ → T → Prop} (h : Patch l l' a d P) (m : ∀ j x, a ≤ j → j < a + d → P j x → Q j x) : Patch l l' a d Q :=
  ⟨h.1, fun j h1 h2 => m j _ h1 h2 (h.2.1 j h1 h2), h.2.2⟩
theorem Patch.set {v : T} (ha : a < l.length) (hv : P a v) : Patch l (l.set a v) a 1 P := by
  refine ⟨by simp, fun j h1 h2 => ?_, fun j hj => ?_⟩
  · obtain rfl : j = a := by omega
    simpa [ha] using hv
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show a ≠ j by omega)]
theorem sliced_at {b i : ℕ} (hi : a + i < b) : (l.slice a b)[i]! = l[a + i]! := by
  simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, show i < b - a by omega]
theorem Patch.slice {s : List T} (hs : s.length = d) (ha : a + d ≤ l.length) (h : ∀ i < d, P (a + i) s[i]!) :
    Patch l (l.setSlice! a s) a d P := by
  have n : min s.length (l.length - a) = d := by omega
  refine ⟨by simp [List.setSlice!]; omega, fun j h1 h2 => ?_, fun j hj => ?_⟩
  · have := h (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at this
    convert this using 1
    simp only [List.setSlice!, n, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp [show min a l.length = a by omega, List.getElem?_take, show j - a < d by omega]
  · simp only [List.setSlice!, n, List.getElem!_eq_getElem?_getD]
    rcases hj with hj | hj
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_take, hj]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 2; simp; omega
theorem setSlice_val (v : alloc.vec.Vec T) (s : List T) : (v.setSlice! a s).val = v.val.setSlice! a s := by
  simp [alloc.vec.Vec.setSlice!]; rfl
theorem Patch.vec {v : alloc.vec.Vec T} {s : Slice T} (hs : s.val.length = d) (ha : a + d ≤ v.val.length)
    (h : ∀ i < d, P (a + i) s.val[i]!) : Patch v.val (v.setSlice! a s.val).val a d P := setSlice_val v s.val ▸ .slice hs ha h
theorem get_of {j : ℕ} {x : T} {h : j < l.length} (e : x = l[j]) : l[j]! = x := by rw [e, getElem!_pos]

/-- Turn e of the loop patches block e, of d places, and may read what lies at or past that block as it was at the start. -/
theorem blocks {σ β : Type} (val : σ → List T) (J : σ → Prop) (P : ℕ → T → Prop) (a d : ℕ)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (post : β → Prop) (m : Usize) (s₀ : σ) (h0 : J s₀)
    (hs : ∀ (e : Usize) it it' s, e.val < m.val → nextOf it = ok (some e, it') → J s → (val s).length = (val s₀).length →
      (∀ j, a + d * e.val ≤ j → (val s)[j]! = (val s₀)[j]!) →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ J s' ∧ Patch (val s) (val s') (a + d * e.val) d P ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → J s → Patch (val s₀) (val s) a (d * m.val) P →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, m⟩, s₀) ⦃ post ⦄ := by
  refine index_loop body (fun e s => J s ∧ Patch (val s₀) (val s) a (d * e) P) post _ _ _ (by simp) ⟨h0, .zero⟩ ?_
    fun it it' s e h => hd it it' s e h.1 h.2
  intro e it it' s he hn ⟨hJ, hp⟩
  refine spec_mono (hs e it it' s he hn hJ hp.1 fun j hj => hp.2.2 j (.inr hj)) ?_
  rintro _ ⟨s', rfl, hJ', hp'⟩
  exact ⟨s', rfl, hJ', by rw [Nat.mul_succ]; exact hp.next hp'⟩
/-- The same with one place a turn, from place 0. -/
theorem cells {σ β : Type} (val : σ → List T) (J : σ → Prop) (P : ℕ → T → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (post : β → Prop) (m : Usize) (s₀ : σ) (h0 : J s₀)
    (hs : ∀ (e : Usize) it it' s, e.val < m.val → nextOf it = ok (some e, it') → J s → (val s).length = (val s₀).length →
      (val s)[e.val]! = (val s₀)[e.val]! →
      body (it, s) ⦃ r => ∃ s' v, r = cont (it', s') ∧ J s' ∧ val s' = (val s).set e.val v ∧ P e.val v ⦄)
    (hm : m.val ≤ (val s₀).length)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → J s → Patch (val s₀) (val s) 0 m.val P →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, m⟩, s₀) ⦃ post ⦄ := by
  refine blocks val J P 0 1 body post m s₀ h0 (fun e it it' s he hn hJ hl hv => ?_) fun it it' s e hJ h => hd it it' s e hJ (by simpa using h)
  refine spec_mono (hs e it it' s he hn hJ hl (hv _ (by omega))) ?_
  rintro _ ⟨s', v, rfl, hJ', e', hp⟩
  refine ⟨s', rfl, hJ', ?_⟩
  rw [e', show 0 + 1 * e.val = e.val by omega]
  exact .set (by omega) hp
theorem row_le {n c k : ℕ} (h : c < k) : n * c + n ≤ k * n := by
  rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ h
theorem at_row {n c i : ℕ} (h : i < n) : (n * c + i) / n = c ∧ (n * c + i) % n = i := by
  have : 0 < n := by omega
  rw [Nat.mul_add_div this, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
end Refine.MoulinUnaided.Ring
