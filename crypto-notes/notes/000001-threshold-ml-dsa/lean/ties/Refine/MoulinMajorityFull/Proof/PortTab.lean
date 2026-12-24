import Aeneas
import Mathlib.Tactic
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow

abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

section
variable {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f g : ℕ → β}
def Tab (R : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), R l[i] (f i)
theorem Tab.len (h : Tab R l n f) : l.length = n := h.1
theorem Tab.get (h : Tab R l n f) (i : ℕ) (hi : i < l.length) : R l[i] (f i) := h.2 i hi
theorem Tab.nil (f : ℕ → β) : Tab R [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Tab.congr (h : Tab R l n f) (e : ∀ i < n, f i = g i) : Tab R l n g :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Tab.mono {S : α → β → Prop} (h : Tab R l n f) (e : ∀ x v, R x v → S x v) : Tab S l n f :=
  ⟨h.1, fun i hi => e _ _ (h.2 i hi)⟩
theorem Tab.push (h : Tab R l n f) {x : α} (hx : R x (f n)) : Tab R (l ++ [x]) (n + 1) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by simp at hi; omega
    simpa using hx
theorem Tab.append {l' : List α} {m : ℕ} (h : Tab R l n f) (h' : Tab R l' m fun i => f (n + i)) :
    Tab R (l ++ l') (n + m) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp [h'.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · rw [List.getElem_append_right (by omega)]
    have := h'.2 (i - l.length) (by simp at hi; omega)
    simpa only [show l.length + (i - l.length) = i by omega] using this
theorem Tab.set (h : Tab R l n f) {i : ℕ} {x : α} (hx : R x (g i)) (e : ∀ j < n, j ≠ i → f j = g j) :
    Tab R (l.set i x) n g := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]
  have hj' : j < l.length := by simpa using hj
  split_ifs with c
  · exact c ▸ hx
  · exact e j (h.1 ▸ hj') (Ne.symm c) ▸ h.2 j hj'
theorem Tab.replicate {x : α} (hx : ∀ i < n, R x (f i)) : Tab R (List.replicate n x) n f :=
  ⟨by simp, fun i hi => by simpa using hx i (by simpa using hi)⟩
theorem Tab.take (h : Tab R l n f) {m : ℕ} (hm : m ≤ n) : Tab R (l.take m) m f :=
  ⟨by simp [h.1, hm], fun i hi => by rw [List.getElem_take]; exact h.2 i _⟩
theorem Tab.drop (h : Tab R l n f) (m : ℕ) : Tab R (l.drop m) (n - m) fun i => f (m + i) :=
  ⟨by simp [h.1], fun i hi => by rw [List.getElem_drop]; exact h.2 _ _⟩
theorem Tab.slice (h : Tab R l n f) {a b : ℕ} (hb : b ≤ n) : Tab R (l.slice a b) (b - a) fun i => f (a + i) :=
  (h.drop a).take (by omega)

theorem deref_val (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem Tab.deref {v : alloc.vec.Vec α} (h : Tab R v.val n f) : Tab R (alloc.vec.Vec.deref v).val n f := by rwa [deref_val]
theorem hcast_small (i : Usize) (h : i.val < 2 ^ 63) : (UScalar.hcast .I64 i).val = i.val := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem tab_slice (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_vec (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_array {N : Usize} (s : Array α N) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_slice_mut (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_mut_usize i ⦃ x back => R x (f i.val) ∧ ∀ y, (back y).val = s.val.set i.val y ⦄ := by
  have := h.1; step as ⟨x, back, e, e'⟩; exact ⟨e ▸ h.2 _ _, fun y => by simp [e']⟩
end

section
variable {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {l : List α} {n i : ℕ} {f : ℕ → β} {g : ℕ → γ}
def Upto (R : α → β → Prop) (l : List α) (n i : ℕ) (f : ℕ → β) : Prop :=
  l.length = n ∧ ∀ c (h : c < l.length), c < i → R l[c] (f c)
theorem Upto.zero (h : l.length = n) : Upto R l n 0 f := ⟨h, fun _ _ c => absurd c (Nat.not_lt_zero _)⟩
theorem Upto.tab (h : Upto R l n n f) : Tab R l n f := ⟨h.1, fun c hc => h.2 c hc (h.1 ▸ hc)⟩
theorem Upto.set (h : Upto R l n i f) {x : α} {j : ℕ} (e : j = i) (hx : R x (f i)) : Upto R (l.set j x) n (i + 1) f := by
  subst e
  refine ⟨by simp [h.1], fun c hc hi => ?_⟩
  rw [List.getElem_set]
  split_ifs with e
  · exact e ▸ hx
  · exact h.2 c (by simpa using hc) (by omega)
def Midway (R : α → β → Prop) (f : ℕ → β) (S : α → γ → Prop) (g : ℕ → γ) (l : List α) (n i : ℕ) : Prop :=
  Upto S l n i g ∧ ∀ c (h : c < l.length), i ≤ c → R l[c] (f c)
theorem Midway.zero (h : Tab R l n f) : Midway R f S g l n 0 := ⟨.zero h.1, fun c hc _ => h.2 c hc⟩
theorem Midway.tab (h : Midway R f S g l n n) : Tab S l n g := h.1.tab
theorem Midway.set (h : Midway R f S g l n i) {x : α} {j : ℕ} (e : j = i) (hx : S x (g i)) : Midway R f S g (l.set j x) n (i + 1) := by
  refine ⟨h.1.set e hx, fun c hc hi => ?_⟩
  rw [List.getElem_set, if_neg (by omega)]
  exact h.2 c _ (by omega)
theorem mid_array {N : Usize} (s : Array α N) (j : Usize) (h : Midway R f S g s.val n j.val) (hi : j.val < n) :
    s.index_usize j ⦃ x => R x (f j.val) ⦄ := by
  have := h.1.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _ le_rfl
end

end Refine.MoulinMajorityFull.Check
