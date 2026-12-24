import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Proof.Impl.ZqMul
/-! Loop and slice lemmas for the proofs about tail B. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.B
variable {q : ℕ}

/-- A loop that counts from 0 to `n` and keeps the invariant `I`. -/
theorem count_loop {σ : Type} (body : σ × Usize → Result (ControlFlow (σ × Usize) σ)) (n : ℕ)
    (I : ℕ → σ → Prop) (s₀ : σ) (h0 : I 0 s₀)
    (hstep : ∀ s (i : Usize), i.val < n → I i.val s → body (s, i) ⦃ r => ∃ s' i', r = cont (s', i') ∧
      i'.val = i.val + 1 ∧ I (i.val + 1) s' ⦄)
    (hdone : ∀ s (i : Usize), n ≤ i.val → body (s, i) = ok (done s)) :
    loop body (s₀, 0#usize) ⦃ r => I n r ⦄ := by
  apply loop.spec_decr_nat (fun p : σ × Usize => n - p.2.val) (fun p => p.2.val ≤ n ∧ I p.2.val p.1)
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    by_cases hi : i.val < n
    · apply WP.spec_mono (hstep s i hi h2)
      rintro r ⟨s', i', rfl, e, h⟩
      dsimp only at *
      exact ⟨⟨by omega, e ▸ h⟩, by omega⟩
    · rw [hdone s i (by omega)]
      simp only [WP.spec_ok]
      dsimp only at *
      rwa [show n = i.val by omega]
  · exact ⟨by simp, by simpa using h0⟩

theorem getElem!_concat {α} [Inhabited α] (l : List α) (x : α) (i : ℕ) :
    (l ++ [x])[i]! = if i = l.length then x else l[i]! := by
  split_ifs with h
  · subst h; simp
  · by_cases h' : i < l.length
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h']
    · rw [getElem!_neg (l ++ [x]) i (by simp; omega), getElem!_neg l i h']

theorem vec_push {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {x : U64} (hx : x.val < q)
    (e : (x.val : ZMod q) = f n) : IsVec q (n + 1) (l ++ [x]) f := by
  refine ⟨by simp [h.len], fun i hi => ?_, fun i hi => ?_⟩
  · rw [getElem!_concat]; split_ifs with c
    · exact hx
    · exact h.bd i (by simp at hi; omega)
  · unfold vw; rw [getElem!_concat, h.len]; split_ifs with c
    · rw [c, e]
    · exact h.val i (by omega)

theorem mat_push {r c M} {f : ℕ → ℕ → ZMod q} (h : IsMat q r c M f) {x : VecU} (hx : IsVec q c x.val (f r)) :
    IsMat q (r + 1) c (M ++ [x]) f := by
  refine ⟨by simp [h.len], fun i hi => ?_⟩
  rw [getElem!_concat, h.len]; split_ifs with e
  · rwa [e]
  · exact h.row i (by omega)

theorem vec_nil (f : ℕ → ZMod q) : IsVec q 0 [] f := ⟨rfl, fun _ h => by simp at h, fun _ h => by omega⟩
theorem mat_nil (c) (f : ℕ → ℕ → ZMod q) : IsMat q 0 c [] f := ⟨rfl, fun _ h => by omega⟩

theorem getElem!_app {α} [Inhabited α] (a b : List α) (i : ℕ) :
    (a ++ b)[i]! = if i < a.length then a[i]! else b[i - a.length]! := by
  split_ifs with h
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]

theorem vec_append {n m a b} {f g : ℕ → ZMod q} (ha : IsVec q n a f) (hb : IsVec q m b g)
    (e : ∀ i < m, g i = f (n + i)) : IsVec q (n + m) (a ++ b) f := by
  refine ⟨by simp [ha.len, hb.len], fun i hi => ?_, fun i hi => ?_⟩
  · rw [getElem!_app]; split_ifs with c
    · exact ha.bd i c
    · exact hb.bd _ (by simp at hi; omega)
  · unfold vw; rw [getElem!_app, ha.len]; split_ifs with c
    · exact ha.val i c
    · refine (hb.val _ (by omega)).trans ?_
      rw [e _ (by omega)]; congr 1; omega

theorem mat_append {n m c a b} {f g : ℕ → ℕ → ZMod q} (ha : IsMat q n c a f) (hb : IsMat q m c b g)
    (e : ∀ i < m, ∀ j < c, g i j = f (n + i) j) : IsMat q (n + m) c (a ++ b) f := by
  refine ⟨by simp [ha.len, hb.len], fun i hi => ?_⟩
  rw [getElem!_app, ha.len]; split_ifs with h
  · exact ha.row i h
  · refine (hb.row _ (by omega)).congr fun j hj => ?_
    rw [e _ (by omega) j hj]; congr 1; omega

theorem vec_slice {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    IsVec q (b - a) (l.slice a b) fun i => f (a + i) := by
  have hl := h.len
  have g : ∀ i < b - a, (l.slice a b)[i]! = l[a + i]! := fun i hi => by simp_lists
  have len : (l.slice a b).length = b - a := by simp [List.slice]; omega
  refine ⟨len, fun i hi => ?_, fun i hi => ?_⟩
  · rw [g i (len ▸ hi)]; exact h.bd _ (by omega)
  · unfold vw; rw [g i hi]; exact h.val _ (by omega)

theorem range_spec (s : Slice U64) (a b : Usize) {n k} {f : ℕ → ZMod q} (h : IsVec q n s.val f)
    (hk : b.val = a.val + k) (hb : b.val ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s
      ⦃ r => IsVec q k r.val fun i => f (a.val + i) ⦄ := by
  have := h.len
  step as ⟨r, hr, _⟩
  have := vec_slice h (show a.val ≤ b.val by omega) hb
  rwa [show b.val - a.val = k by omega, ← hr] at this

theorem vrange_spec (s : VecU) (a b : Usize) {n k} {f : ℕ → ZMod q} (h : IsVec q n s.val f)
    (hk : b.val = a.val + k) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) s { start := a, «end» := b }
      ⦃ r => IsVec q k r.val fun i => f (a.val + i) ⦄ :=
  range_spec s.slice a b h hk hb

theorem to_vec_spec (s : Slice U64) :
    alloc.slice.Slice.to_vec core.clone.CloneU64 s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl)
  rintro r rfl; rfl

theorem row_spec (s : Slice VecU) (i : Usize) {r c} {f : ℕ → ℕ → ZMod q} (h : IsMat q r c s.val f) (hi : i.val < r) :
    s.index_usize i ⦃ x => IsVec q c x.val (f i.val) ⦄ := by
  have := h.len
  step with idx_spec as ⟨x, hx⟩
  exact hx ▸ h.row _ hi

theorem ent_spec (s : Slice U64) (i : Usize) {n} {f : ℕ → ZMod q} (h : IsVec q n s.val f) (hi : i.val < n) :
    s.index_usize i ⦃ x => x.val < q ∧ (x.val : ZMod q) = f i.val ⦄ := by
  have := h.len
  step with idx_spec as ⟨x, hx⟩
  exact ⟨hx ▸ h.bd _ (by omega), hx ▸ h.val _ hi⟩

theorem vdot_spec {z : zq.Zq} (h : Zq.WF z q) (a b : Slice U64) {n m} {f g : ℕ → ZMod q} (ha : IsVec q n a.val f)
    (hb : IsVec q m b.val g) (hn : n ≤ m) (h16 : n ≤ 2 ^ 15) :
    z.dot a b ⦃ r => r.val < q ∧ (r.val : ZMod q) = ∑ i ∈ range n, f i * g i ⦄ := by
  have := ha.len; have := hb.len
  apply WP.spec_mono (dot_spec h a b (by scalar_tac) (by scalar_tac) ha.bd hb.bd)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [show a.length = n from ha.len]
  exact sum_congr rfl fun i hi => by rw [ha.val i (mem_range.1 hi), hb.val i (by have := mem_range.1 hi; omega)]

theorem vmac_spec {z : zq.Zq} (h : Zq.WF z q) {s : zq.AccVec} {n k} {F f g : ℕ → ZMod q} (a b : Slice U64)
    (hs : AccVec.Rep q s n k F) (hk : k < 2 ^ 15) (ha : IsVec q n a.val f) (hb : IsVec q n b.val g) :
    s.mac z a b ⦃ r => ∃ G, AccVec.Rep q r n (k + 1) G ∧ ∀ i < n, G i = F i + f i * g i ⦄ := by
  have := ha.len; have := hb.len
  apply WP.spec_mono (AccVec.mac_spec h hs hk a b ha.bd hb.bd (by scalar_tac) (by scalar_tac))
  exact fun r hr => ⟨_, hr, fun i hi => by rw [ha.val i hi, hb.val i hi]⟩

theorem dv {n} {v : VecU} {f : ℕ → ZMod q} (h : IsVec q n v.val f) : IsVec q n (alloc.vec.Vec.deref v).val f := by
  rwa [deref_val]
theorem dm {r c} {v : alloc.vec.Vec VecU} {f : ℕ → ℕ → ZMod q} (h : IsMat q r c v.val f) :
    IsMat q r c (alloc.vec.Vec.deref v).val f := by
  rwa [deref_val]

end Sylvanite.Impl.B
