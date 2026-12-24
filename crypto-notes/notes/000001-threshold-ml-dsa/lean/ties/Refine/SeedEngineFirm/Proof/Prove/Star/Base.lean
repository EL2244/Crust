import Refine.SeedEngineFirm.Proof.Prove.Star.Lay
import Refine.SeedEngine.Proof.Check.Math
import Refine.SeedEngine.Proof.Images
/-! # Loops on the parts of a star, and points in planes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {α β σ γ : Type}

theorem vec_got {v : alloc.vec.Vec α} {i : Usize} {a : α} (h : At v.val i.val a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (vec_at v i (List.getElem?_eq_some_iff.1 h).1)
  rw [e, Option.some.inj (hb.symm.trans h)]
theorem vec_then {v : alloc.vec.Vec α} {i : Usize} {a : α} (h : At v.val i.val a) {k : α → Result β} {post : β → Prop} (hk : k a ⦃ post ⦄) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i >>= k) ⦃ post ⦄ := by rwa [vec_got h, bind_tc_ok]
theorem clone_words (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun x _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem rel_at {r : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ r l k) {i : ℕ} {a : α} (ha : At l i a) : ∃ b, At k i b ∧ r a b := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  exact ⟨_, at_get (h.length_eq ▸ hi), (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)⟩
theorem rel_of_at {r : α → β → Prop} {l : List α} {k : List β} (e : l.length = k.length) (h : ∀ i a b, At l i a → At k i b → r a b) :
    List.Forall₂ r l k := List.forall₂_iff_get.2 ⟨e, fun i h1 h2 => h i _ _ (at_get h1) (at_get h2)⟩
theorem At.lt {l : List α} {i : ℕ} {a : α} (h : At l i a) : i < l.length := (List.getElem?_eq_some_iff.1 h).1
theorem At.eq {l : List α} {i : ℕ} {a b : α} (h : At l i a) (h' : At l i b) : a = b := Option.some.inj (h.symm.trans h')

/-- Turn i reads item i of a list l, which stands for item i of k. -/
theorem rel_loop {r : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ r l k) (body : Span × σ → Result (ControlFlow (Span × σ) γ))
    (I : List β → σ → Prop) (post : γ → Prop) (n : Usize) (hn : n.val = l.length) (s : σ) (h0 : I [] s)
    (hs : ∀ (i : Usize) it it' x a b pre rest, k = pre ++ b :: rest → pre.length = i.val → At l i.val a → r a b → nextOf it = ok (some i, it') →
      I pre x → body (it, x) ⦃ u => ∃ x', u = cont (it', x') ∧ I (pre ++ [b]) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → I k x → body (it, x) ⦃ u => ∃ y, u = done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  have e := h.length_eq
  refine index_loop body (fun j x => I (k.take j) x) post _ n s (by simp) (by simpa using h0) (fun i it it' x hi nx hx => ?_)
    fun it it' x nx hx => hd it it' x nx (by rwa [hn, e, List.take_length] at hx)
  obtain ⟨b, hb, hr⟩ := rel_at h (at_get (hn ▸ hi))
  have lt := At.lt hb
  obtain rfl := At.eq hb (at_get lt)
  rw [List.take_add_one, show k[i.val]? = _ from hb]
  exact hs i it it' x _ _ _ (k.drop (i.val + 1)) (by simp) (by simp; omega) (at_get (hn ▸ hi)) hr nx hx

/-- Turn i replaces item i of a list that the state shows. -/
theorem swap_loop (view : σ → List α) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → α → Prop) (n : Usize) (s : σ)
    (hn : n.val = (view s).length)
    (hs : ∀ (i : Usize) it it' x a, nextOf it = ok (some i, it') → At (view x) i.val a → At (view s) i.val a →
      body (it, x) ⦃ u => ∃ x' v, u = cont (it', x') ∧ view x' = (view x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ u => u = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ u => (view u).length = (view s).length ∧ ∀ j a, At (view u) j a → P j a ⦄ := by
  refine index_loop body (fun k x => (view x).length = (view s).length ∧ (∀ j < k, ∀ a, At (view x) j a → P j a) ∧
    ∀ j, k ≤ j → (view x)[j]? = (view s)[j]?) _ _ n s (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi nx ⟨h1, h2, h3⟩
    have a := at_get (l := view s) (hn ▸ hi)
    refine spec_mono (hs i it it' x _ nx ((h3 _ le_rfl).trans a) a) ?_
    rintro _ ⟨x', v, rfl, e, hv⟩
    refine ⟨_, rfl, by rw [e, List.length_set, h1], fun j hj b hb => ?_, fun j hj => by rw [e, List.getElem?_set_ne (by omega), h3 j (by omega)]⟩
    unfold At at hb
    by_cases c : i.val = j
    · subst c
      rw [e, List.getElem?_set_self (by omega)] at hb
      exact Option.some.inj hb ▸ hv
    · rw [e, List.getElem?_set_ne c] at hb
      exact h2 j (by omega) b hb
  · rintro it it' x nx ⟨h1, h2, -⟩
    exact spec_mono (hd it it' x nx) fun u e => ⟨x, e, h1, fun j a ha => h2 j (by have := At.lt ha; omega) a ha⟩

variable {m : ℕ} {l : List U64} {y : List (Lam 17)}
theorem lane_along (m n count : ℕ) (l : List U64) (i : ℕ) :
    (along (zetaL m n) m fun c => (nats l)[c * count + i]!) = laneAt (zetaL m n) m count l i := sm_congr fun _ _ => (rd_w64 ..).symm
theorem _root_.Refine.SeedEngineFirm.Prove.Points.lane (h : Points m l y) {i : ℕ} (hi : i < y.length) : laneAt (zetaL m 17) m y.length l i = y.getD i 0 := by
  conv_rhs => rw [← h.2]
  rw [pointsZ, Check.Proof.getD_range_map, if_pos hi, lane_along]
theorem points_of (h : l.length = m * y.length) (e : ∀ i < y.length, laneAt (zetaL m 17) m y.length l i = y.getD i 0) : Points m l y :=
  ⟨h, Check.Proof.ext_getD (by simp [pointsZ]) fun i hi => by
    have hi : i < y.length := by simpa [pointsZ] using hi
    rw [pointsZ, Check.Proof.getD_range_map, if_pos hi, lane_along, e i hi]⟩
theorem _root_.Refine.SeedEngineFirm.Prove.Points.div (h : Points m l y) (h0 : 0 < m) : l.length / m = y.length := by rw [h.1, Nat.mul_div_cancel_left _ h0]
theorem root17 (hm : Degree m) : Gr.Root m (zetaL m 17) := ⟨two_pow_L (by omega), (zetaL_spec hm (by omega)).1⟩

end Refine.SeedEngineFirm.Prove.Stars
