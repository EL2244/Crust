import Refine.PingoHelped.Proof.Desk.BlocksBase
/-! # Scores and the call -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)
namespace Bk
open Signer (scoreBytes)
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}

section
variable {x : Slice (alloc.vec.Vec U8)} {n size : ℕ} (hm : Counted (owned x.val) n (2 * size)) (hs : size < 2 ^ 16) (hn : n ≤ 17) (k : Usize) (hk : k.val < size)
include hm hk
theorem cut_spec (i : ℕ) (hi : i < x.val.length) (a b : Usize) (ha : a.val = 2 * k.val) (hb : b.val = 2 * k.val + 2) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) x.val[i] ⟨a, b⟩ ⦃ s =>
      s.val.length = 2 ∧ (scoreBytes (owned x.val) k.val).take (i + 1) = (scoreBytes (owned x.val) k.val).take i ++ [bytes s.val] ⦄ := by
  have l : x.val[i].val.length = 2 * size := by
    rw [← bytes_length, ← owned_get _ _ hi]
    exact hm.2 _ (by rw [getElem!_pos _ _ (by rw [owned_length]; omega)]; exact List.getElem_mem _)
  have q : x.val[i].slice.val = x.val[i].val := rfl
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [if_pos ⟨by scalar_tac, by show b.val ≤ x.val[i].val.length; omega⟩]
  refine (spec_ok _).2 ⟨by simp [List.slice, ha, hb, q, l]; omega, ?_⟩
  rw [List.take_succ_eq_append_getElem (by simp [scoreBytes, owned, hi])]
  simp [scoreBytes, owned, List.slice, ha, hb, bytes_take, bytes_drop, q]
include hn hs
theorem scores_of_spec : glaze_helped.coordinator.scores_of x k ⦃ r => Res (fun a l => nats a.val = l) r
    (if Signer.Scores (owned x.val) k.val then .ok ((scoreBytes (owned x.val) k.val).map number) else .error .Malformed) ⦄ := by
  have big := @usize_big
  have lx : x.val.length = n := by rw [← owned_length, hm.1]
  set z := scoreBytes (owned x.val) k.val with hz
  have lz : z.length = n := by simp [hz, scoreBytes, hm.1]
  unfold glaze_helped.coordinator.scores_of glaze_helped.coordinator.scores_of_loop
  refine span_loop stepsSize _ (fun j (v : alloc.vec.Vec U16) => nats v.val = (z.take j).map number ∧ ∀ o ∈ z.take j, number o < 2 ^ 13)
    _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
  · intro i it it' v _ hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    have vl : v.val.length = i.val := by simpa [lz, show i.val ≤ n by omega] using congrArg List.length h1
    simp only [glaze_helped.coordinator.scores_of_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    subst hw
    step with cut_spec hm k hk i.val hi a b ha (by omega) as ⟨s, l2, cut⟩
    rw [← hz] at cut
    step with reader_new_spec as ⟨r, _, l0⟩
    step with score_spec l0 as ⟨y, r', hy⟩
    have whole : (bytes s.val).take 2 = bytes s.val := List.take_of_length_le (by simp [l2])
    obtain ⟨-, ⟨o, q, -, e1, rfl, e2, -⟩ | ⟨-, e1, rfl, -⟩ | ⟨c, -⟩⟩ := hy.cases
    · rw [whole, getScore] at e1
      split_ifs at e1 with c
      cases e1
      simp only [branch_ok, bind_tc_ok]
      step as ⟨v1, hv1⟩
      refine .inl ⟨_, rfl, by rw [cut, hv1, nats_append, h1]; simp [nats, e2], fun u hu => ?_⟩
      rw [cut] at hu
      rcases List.mem_append.1 hu with m | m
      exacts [h2 u m, List.mem_singleton.1 m ▸ c]
    · rw [whole, getScore] at e1
      split_ifs at e1 with c
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      rw [if_neg fun t => c (t _ (List.mem_of_mem_take (i := i.val + 1) (by rw [cut]; simp)))]
      rfl
    · simp [l2] at c
  · intro it it' v e ⟨h1, h2⟩
    simp only [glaze_helped.coordinator.scores_of_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lz, lx])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (show Signer.Scores (owned x.val) k.val from h2)]; exact h1⟩
theorem add_scores_spec (hw : Words64) (v : alloc.vec.Vec U8) (hv : v.val.length < 2 ^ 10) : glaze_helped.coordinator.add_scores x k v ⦃ r =>
    bytes r.val = bytes v.val ++ (scoreBytes (owned x.val) k.val).flatten ∧ r.val.length < 2 ^ 11 ⦄ := by
  have mx := hw.max
  have lx : x.val.length = n := by rw [← owned_length, hm.1]
  set z := scoreBytes (owned x.val) k.val with hz
  have lz : z.length = n := by simp [hz, scoreBytes, hm.1]
  unfold glaze_helped.coordinator.add_scores glaze_helped.coordinator.add_scores_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => bytes o.val = bytes v.val ++ (z.take j).flatten ∧ o.val.length = v.val.length + 2 * j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [glaze_helped.coordinator.add_scores_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    subst hw
    step with cut_spec hm k hk i.val hi a b ha (by omega) as ⟨s, l2, cut⟩
    rw [← hz] at cut
    step with extend_spec o s (by omega) as ⟨o1, ho1⟩
    exact ⟨_, rfl, by rw [cut, ho1, bytes_append, h1]; simp, by rw [ho1, List.length_append]; omega⟩
  · intro it it' o e ⟨h1, h2⟩
    simp only [glaze_helped.coordinator.add_scores_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lz, lx])] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1, by simp [lx] at h2; omega⟩
end

variable (h : IsDesk co K D) (full : D.coins.length = K.blocks * K.size) {x : Slice (alloc.vec.Vec U8)}
  (hm : Counted (owned x.val) Γ.row.active (2 * K.size))
include h full hm
/-- The test of the window on attempt k of block b. -/
theorem passes_at (b k i : Usize) (hb : b.val < K.blocks) (hk : k.val < K.size) (hi : i.val = b.val * K.size + k.val) (v : alloc.vec.Vec U16)
    (hv : nats v.val = (scoreBytes (owned x.val) k.val).map number) :
    (alloc.vec.Vec.index_usize co.coins.masked i >>= fun c => names.passes co.group.val.d c v.deref) ⦃ r =>
      (r = true ↔ K.Passes (owned x.val) D b.val k.val) ⦄ := by
  have lc : co.coins.masked.val.length = K.blocks * K.size := by rw [← nats_length, h.coins.2.1, full]
  have : b.val * K.size + k.val < K.blocks * K.size := by nlinarith
  have f := h.group.1.facts
  step as ⟨u, hu⟩
  have hu : u.val = D.coins[b.val * K.size + k.val]! := by
    rw [← h.coins.2.1, getElem!_pos _ _ (by rw [nats_length]; omega), hu]; simp [nats, hi]
  have l : v.deref.length = Γ.row.active := by
    have := congrArg List.length hv
    simpa [scoreBytes, hm.1] using this
  refine spec_mono ((seats Γ K.j _ h.group.1.row.1).2.2 u v.deref (by omega)) fun r hr => ?_
  rw [hr, Signer.Passes, Signer.Window, ← hu, ← hv]
  have e : ∀ n (h : n = v.deref.length), Coin.total (u.val : Coin.Score) Finset.univ (fun a : Fin v.deref.length => ((v.deref.val[a.val]!).val : Coin.Score)) =
      Coin.total (u.val : Coin.Score) Finset.univ fun a : Fin n => ((nats v.val)[a.val]! : Coin.Score) := by
    rintro _ rfl
    congr 1
    funext a
    have := a.2
    rw [getElem!_pos v.deref.val _ a.2, getElem!_pos (nats v.val) _ (by simpa using this)]; simp [nats]
  rw [e _ l.symm]

end Bk

end Refine.PingoHelped
