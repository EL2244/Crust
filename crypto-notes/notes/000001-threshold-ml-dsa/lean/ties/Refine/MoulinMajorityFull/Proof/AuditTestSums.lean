import Refine.MoulinMajorityFull.Proof.AuditDraw
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Audit.Test
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)

variable {d : audit.Drawn} {T K A rows}
theorem audited_len (hd : DrawnOf d T K A rows) : d.audited.val.length = K := by
  have := congrArg List.length hd.audited
  rwa [nats_length, length_sort, hd.card] at this
theorem audited_at (hd : DrawnOf d T K A rows) (k : Usize) (hk : k.val < K) :
    d.audited.index_usize k ⦃ c =>
      c.val = (A.sort (· ≤ ·)).getD k.val 0 ∧ c.val < T + K ⦄ := by
  have l := audited_len hd
  step as ⟨c, e⟩
  have m : c.val ∈ nats d.audited.val := List.mem_map.2 ⟨c, e ▸ List.getElem_mem _, rfl⟩
  refine ⟨?_, mem_range.1 (hd.within ((mem_sort _).1 (hd.audited ▸ m)))⟩
  rw [← hd.audited, List.getD_eq_getElem _ _ (by simpa [l] using hk), e]
  simp [nats]
theorem tab_at {α β : Type} {R : α → β → Prop} {n f} (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem seed_spec (seeds : Slice U8) (k : Usize) {K : ℕ} (hs : seeds.val.length = 64 * K) (hk : k.val < K) :
    audit.seed seeds k ⦃ s => bytes s.val = seedAt (bytes seeds.val) k.val ⦄ := by
  unfold audit.seed link.RUN_KEY
  have := seeds.property
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨s, e, _⟩
  rw [e, List.slice, bytes_take, bytes_drop, seedAt, h2, h1, hi, show 64 * (k.val + 1) - 64 * k.val = 64 by omega]
theorem add_small_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (v : Slice F) (z : Slice I64) {n f e}
    (hv : Tab (Is L) v.val n f) (hz : Tab IsZ z.val n e) :
    audit.add_small I v z ⦃ r => Tab (Is L) r.val n fun j => f j + (e j : ZMod m) ⦄ := by
  unfold audit.add_small audit.add_small_loop
  have l : (Slice.len v).val = n := by simpa using hv.len
  refine Scan.span_loop _ (fun p (r : Slice F) => Tab (Is L) r.val n fun j => if j < p then f j + (e j : ZMod m) else f j) _ _ _ _
    (by simp) (hv.congr fun j _ => by simp) ?_ ?_
  · intro p it it' r _ hp h J
    rw [l] at hp
    simp only [audit.add_small_loop.body, h, bind_tc_ok]
    step with tab_slice r p J hp as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := ht
    step with tab_slice z p hz hp as ⟨i, hi⟩
    step with L.small i as ⟨u, u1, u2⟩
    step with L.add t u t1 u1 as ⟨w, w1, w2⟩
    have := J.len
    step as ⟨s, hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs, Slice.set_val_eq]
    refine J.set ⟨w1, ?_⟩ fun j _ c => if_congr (by omega) rfl rfl
    rw [w2, t2, u2, hi, if_neg (by omega), if_pos (by omega)]
  · intro it it' r h J
    simp only [audit.add_small_loop.body, h, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun j hj => if_pos (l ▸ hj)⟩
theorem Tab.setSlice {α β : Type} {R : α → β → Prop} {l s : List α} {n m a : ℕ} {f g : ℕ → β} (h : Tab R l n f)
    (hs : Tab R s m fun j => g (a + j)) (e : ∀ j < n, j < a ∨ a + m ≤ j → f j = g j) :
    Tab R (l.setSlice! a s) n g := by
  have l1 := h.len
  have l2 := hs.len
  refine ⟨by simp [l1], fun j hj => ?_⟩
  have hj' : j < n := by simpa [l1] using hj
  by_cases c : j < a ∨ a + m ≤ j
  · rw [List.getElem_setSlice!_same l s a j (by omega)]
    exact e j hj' c ▸ h.get j _
  · rw [List.getElem_setSlice!_middle l s a j (by omega)]
    have := hs.get (j - a) (by omega)
    rwa [show a + (j - a) = j by omega] at this
theorem add_at {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (v : alloc.vec.Vec F) (a b : Usize) (z : Slice I64) {n f e g k}
    (hv : Tab (Is L) v.val n f) (hz : Tab IsZ z.val 2816 e) (ha : a.val = 2816 * k) (hb : b.val = 2816 * (k + 1)) (hn : b.val ≤ n)
    (e1 : ∀ j < 2816, g (2816 * k + j) = f (2816 * k + j) + e j) (e2 : ∀ j < n, j < 2816 * k ∨ 2816 * k + 2816 ≤ j → f j = g j) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F) v ⟨a, b⟩ ⦃ s back =>
      audit.add_small I s z ⦃ r => Tab (Is L) (back r).val n g ⦄ ⦄ := by
  have := hv.len
  step as ⟨s, back, h1, _, h3⟩
  have t : Tab (Is L) s.val 2816 fun j => f (2816 * k + j) := by
    have := hv.slice (a := a.val) hn
    rwa [← h1, show b.val - a.val = 2816 by omega, ha] at this
  refine spec_mono (add_small_spec L s z t hz) fun r hr => ?_
  rw [h3]
  rw [show (v.setSlice! a.val r.val).val = v.val.setSlice! a.val r.val by
    simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val], ha]
  exact Tab.setSlice hv (hr.congr fun j hj => (e1 j hj).symm) e2
end Refine.MoulinMajorityFull.Audit.Test
