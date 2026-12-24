import Refine.GlazeJoined.Proof.Coord.Start
/-! # The loops that take seeds and scores, and the request for Score -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Vec unpack pack nats_get range_get list_set_get)
namespace Coord

theorem seeds_loop (w64 : Words64) (p : pool.Public) (b : Usize) (cms : Vec Digest) (x : Replies) (size n : Usize) (hs : 1 ≤ size.val ∧ size.val ≤ 64)
    (hn : n.val ≤ x.val.length ∧ n.val ≤ cms.val.length ∧ n.val ≤ p.set.val.length ∧ n.val ≤ 25) (s : Vec U8) (h0 : s.val = []) :
    coordinator.Block.take_seeds_loop ⟨0#usize, n⟩ p b cms x size s ⦃ q r => q = p ∧ r.val.length ≤ size.val * n.val ∧
      (r.val.length = size.val * n.val ↔ ∀ l < n.val, (owned x.val)[l]!.length = size.val ∧
        padCommit cshake (context (bytes p.sid.val) (nats p.set.val)[l]! b.val) (owned x.val)[l]! = (strs cms.val)[l]!) ∧
      (r.val.length = size.val * n.val → text r = ((owned x.val).take n.val).flatten) ⦄ := by
  have big := w64.max
  unfold coordinator.Block.take_seeds_loop
  refine index_loop _ (fun k (r : Vec U8) => r.val.length ≤ size.val * k ∧ (r.val.length = size.val * k ↔ ∀ l < k, (owned x.val)[l]!.length = size.val ∧
    padCommit cshake (context (bytes p.sid.val) (nats p.set.val)[l]! b.val) (owned x.val)[l]! = (strs cms.val)[l]!) ∧
    (r.val.length = size.val * k → text r = ((owned x.val).take k).flatten)) _ _ _ _ (by simp) (by simp [h0, text]) ?_ ?_
  · intro l it it' r hl e ⟨h1, h2, h3⟩
    have q : size.val * (l.val + 1) = size.val * l.val + size.val := by ring
    have q' : size.val * l.val ≤ 64 * 25 := Nat.mul_le_mul hs.2 (by omega)
    simp only [coordinator.Block.take_seeds_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    step with context_spec p.sid i _ as ⟨c, ec⟩
    step as ⟨y, ey⟩
    have ey' : (owned x.val)[l.val]! = bytes y.val := by rw [owned, Base.map_at _ _ _ (by omega), ey]
    rw [context_cast, show i.val = (nats p.set.val)[l.val]! by rw [nats_get _ (by omega), ei, getElem!_pos]] at ec
    rw [Nat.forall_lt_succ_right, ey', ← ec, bytes_length, owned_take _ (show l.val < x.val.length by omega), ← ey, q]
    have skip (z : ¬ (y.val.length = size.val ∧ padCommit cshake (bytes c.val) (bytes y.val) = (strs cms.val)[l.val]!)) : ∃ s',
        (ControlFlow.cont (it', r) : ControlFlow _ (pool.Public × Vec U8)) = .cont (it', s') ∧ s'.val.length ≤ size.val * l.val + size.val ∧
        (s'.val.length = size.val * l.val + size.val ↔ (∀ l' < l.val, (owned x.val)[l']!.length = size.val ∧
          padCommit cshake (context (bytes p.sid.val) (nats p.set.val)[l']! b.val) (owned x.val)[l']! = (strs cms.val)[l']!) ∧
          y.val.length = size.val ∧ padCommit cshake (bytes c.val) (bytes y.val) = (strs cms.val)[l.val]!) ∧
        (s'.val.length = size.val * l.val + size.val → text s' = ((owned x.val).take l.val ++ [text y]).flatten) :=
      ⟨r, rfl, by omega, ⟨fun k => by omega, fun k => absurd k.2 z⟩, fun k => by omega⟩
    split
    · rename_i c1
      have c1 : y.val.length = size.val := by scalar_tac
      step as ⟨y2, ey2⟩
      obtain rfl : y2 = y := ey2.trans ey.symm
      step with pad_commit_spec c.to_slice y2.deref ⟨by simp, by simp; omega⟩ as ⟨a, ea⟩
      step as ⟨a1, ea1⟩
      rw [array_eq, bind_tc_ok]
      rw [to_slice_val, deref_val] at ea
      have k : a = a1 ↔ padCommit cshake (bytes c.val) (bytes y2.val) = (strs cms.val)[l.val]! := by
        rw [← ea, Glaze.strs_index _ _ (by omega), ← ea1, bytes_inj, Aeneas.Std.Array.eq_iff]
      split
      · rename_i c2
        step as ⟨y3, ey3⟩
        obtain rfl : y3 = y2 := ey3.trans ey.symm
        have : r.val.length + y3.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
        step as ⟨w, ew⟩
        have lw : w.val.length = r.val.length + size.val := by rw [ew]; simp [c1]
        refine ⟨_, rfl, by omega, ⟨fun z => ⟨h2.1 (by omega), c1, k.1 (by simpa using c2)⟩, fun z => by rw [lw, h2.2 z.1]⟩, fun z => ?_⟩
        rw [text, ew, bytes_append, ← text, h3 (by omega)]; simp [text]
      · rename_i c2
        exact (spec_ok _).2 (skip fun z => c2 (by simpa using k.2 z.2))
    · rename_i c1
      exact (spec_ok _).2 (skip fun z => c1 (by have := z.1; scalar_tac))
  · intro it it' r e hr
    simp only [coordinator.Block.take_seeds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hr⟩
theorem score_loop (w64 : Words64) (p : Vec (Option steer.Pick)) (hp : p.val.length < 2 ^ 32) (out : Vec U8) (ho : out.val.length = 12) (n : Usize) (hn : n.val ≤ 64) :
    coordinator.Block.score_request_loop ⟨0#usize, p.len⟩ p out n ⦃ r =>
      text r = text out ++ (p.val.map (Option.map pickOf)).flatMap (·.elim (zeros n.val) (·.ct.take n.val)) ⦄ := by
  have big := w64.max
  unfold coordinator.Block.score_request_loop
  refine index_loop _ (fun k (r : Vec U8) => text r = text out ++ ((p.val.take k).map (Option.map pickOf)).flatMap (·.elim (zeros n.val) (·.ct.take n.val)) ∧
    r.val.length ≤ 12 + 64 * k) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · intro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < p.val.length := by simpa using hk
    simp only [coordinator.Block.score_request_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [List.take_succ_eq_append_getElem hk, ← eo, List.map_append, List.flatMap_append, ← List.append_assoc, ← h1]
    cases o with
    | none =>
      step as ⟨s, s1, s2⟩
      have ls : s.val.length = n.val := s2
      step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_, by rw [ew, List.length_append]; omega⟩
      rw [text, ew, bytes_append, Glaze.Argument.head_of s1, used, Array.repeat_val, bytes, bytes, List.map_replicate, List.take_replicate,
        Nat.min_eq_left (b := (64#usize).val) hn]
      simp [text, bytes, zeros]; exact .inr rfl
    | some y =>
      step as ⟨s, s1, s2⟩
      have ls : s.val.length = n.val := s2
      step as ⟨w, ew⟩
      exact ⟨_, rfl, by rw [text, ew, bytes_append, Glaze.Argument.head_of s1]; simp [text, used, pickOf], by rw [ew, List.length_append]; omega⟩
  · intro it it' r e hr
    simp only [coordinator.Block.score_request_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr.1⟩
/-- The scores by attempt, from the scores by member. -/
def Across (s : List (Vec Fp)) (per : ℕ) (v : List (List F)) : Prop := s.length = per ∧ ∀ k < per, Holds s[k]!.val (v.map (·[k]!))
theorem push_scores (s : Vec (Vec Fp)) (per : Usize) (v : List (List F)) (hv : v.length ≤ 25) (h : Across s.val per.val v) (y : Vec Fp)
    (hy : Words y.val ∧ y.length = per.val) :
    coordinator.Block.take_scores_loop0_loop0 ⟨0#usize, per⟩ s y ⦃ r => Across r.val per.val (v ++ [y.val.map fp]) ⦄ := by
  have := usize_big
  have ly : y.val.length = per.val := hy.2
  unfold coordinator.Block.take_scores_loop0_loop0
  refine index_loop _ (fun j (r : Vec (Vec Fp)) => r.val.length = per.val ∧ ∀ k < per.val,
    Holds r.val[k]!.val ((if k < j then v ++ [y.val.map fp] else v).map (·[k]!))) _ _ _ _ (by simp) ⟨h.1, by simpa using h.2⟩ ?_ ?_
  · intro k it it' r hk e ⟨h1, h2⟩
    simp only [coordinator.Block.take_scores_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hback⟩
    have old := h2 _ hk
    rw [if_neg (by omega), getElem!_pos r.val _ (by omega), ← ha] at old
    have la : a.val.length = v.length := by simpa using congrArg List.length old.2
    step as ⟨f, ef⟩; step as ⟨a1, ea⟩
    refine ⟨_, rfl, by rw [hback, alloc.vec.Vec.set_val_eq]; simpa using h1, fun j hj => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, list_set_get _ _ _ _ (by omega)]
    split
    · rename_i c
      rw [c, if_pos (by omega), ea, List.map_append, List.map_singleton, Base.map_at fp _ _ (by omega), ← ef]
      exact ⟨fun w m => (List.mem_append.1 m).elim (old.1 w) fun m => List.mem_singleton.1 m ▸ hy.1 _ (ef ▸ List.getElem_mem _),
        by rw [List.map_append, old.2]; rfl⟩
    · rw [if_congr (show j < k.val + 1 ↔ j < k.val by omega) rfl rfl]; exact h2 j hj
  · intro it it' r e ⟨h1, h2⟩
    simp only [coordinator.Block.take_scores_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun k hk => by simpa only [if_pos hk] using h2 k hk⟩
theorem scores_loop (w64 : Words64) (old : Vec (Vec Fp)) (x : Replies) (hx : x.val.length ≤ 25 ∧ ∀ y ∈ x.val, y.length < 2 ^ 32) (per : Usize) (s : Vec (Vec Fp))
    (h : Across s.val per.val []) : coordinator.Block.take_scores_loop0 ⟨0#usize, x.len⟩ old x per s ⦃ b r =>
      match (owned x.val).mapM (unpackF per.val) with
      | none => b = false ∧ r = old
      | some v => b = true ∧ Across r.val per.val v ⦄ := by
  unfold coordinator.Block.take_scores_loop0
  refine span_loop stepsSize _ (fun k (r : Vec (Vec Fp)) => ∃ v ∈ ((owned x.val).take k).mapM (unpackF per.val), Across r.val per.val v) _ _ _ _
    ⟨[], rfl, h⟩ ?_ ?_
  · rintro l it it' r - hl e ⟨v, hv, h1⟩
    have hl : l.val < x.val.length := by simpa using hl
    have lv : v.length ≤ 25 := by rw [(mapM_shape (Q := fun _ => True) (fun _ _ _ => trivial) hv).1, List.length_take, owned_length]; omega
    simp only [coordinator.Block.take_scores_loop0.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    step with get_fps_spec w64 y.deref (by simpa using hx.2 y (ey ▸ List.getElem_mem hl)) per as ⟨o, o1, o2⟩
    rw [deref_val] at o1
    have nx := mapM_snoc (unpackF per.val) ((owned x.val).take l.val) (text y)
    rw [show _ = some v from hv, Option.bind_some, text, ← o1, ey, ← text, ← owned_take _ hl] at nx
    cases o with
    | none =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [← List.take_append_drop (l.val + 1) (owned x.val), List.mapM_append, nx]
      exact ⟨rfl, rfl⟩
    | some u =>
      step with push_scores r per v lv h1 u (o2 u rfl) as ⟨r1, hr⟩
      exact .inl ⟨_, rfl, _, nx, hr⟩
  · rintro it it' r e ⟨v, hv, h1⟩
    simp only [coordinator.Block.take_scores_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [owned])] at hv
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show _ = some v from hv]; exact ⟨rfl, h1⟩

end Coord
end Refine.GlazeJoined
