import Refine.Aggregate.Proof.Messages.DigestFour

namespace Refine.Aggregate.Messages.Digest
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak Refine.Aggregate.Math.Sponge Refine.Aggregate.Rounds aggregate_verify ControlFlow

variable {T : Type} (inst : core.borrow.Borrow T messages.MessageList)

theorem extend_spec {α : Type} (c : core.clone.Clone α) (v : alloc.vec.Vec α) (s : Slice α)
    (hc : ∀ x ∈ s.val, c.clone x = ok x) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', h1, h2⟩ := WP.spec_imp_exists (Slice.clone_spec hc)
  subst h2
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split <;> rename_i e <;> simp [h1] at e
  subst e
  simp

theorem clone_digest (x : Array U64 7#usize) : (core.clone.CloneArray 7#usize core.clone.CloneU64).clone x = ok x := by
  obtain ⟨y, h1, h2⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 x fun _ _ => rfl)
  rw [← h2] at h1
  exact h1

theorem four_loop_spec (salt : List Lane) (four : Slice T) (code : ℕ → List Lane) (calls : Array Usize 4#usize)
    (n : Usize) (s : Array (Array U64 8#usize) 25#usize) (out : Array (Array U64 7#usize) 4#usize)
    (h4 : four.length ≤ 4) (h : Lends inst four.val code) (hC : Calls4 calls four.length code) (hn : n.val ≤ 2 ^ 20)
    (hs : ∀ k < four.length, column (wAt s) k = ivM salt) :
    messages.digest_four_loop inst { start := 0#usize, «end» := n } four s calls out ⦃ r =>
      ∀ k < four.length, callsM (code k).length ≤ n.val → bvs r.val[k]!.val = digestM salt (code k) ⦄ := by
  unfold messages.digest_four_loop
  refine range_loop _ n (fun t (q : Array (Array U64 8#usize) 25#usize × Array (Array U64 7#usize) 4#usize) =>
    ∀ k < four.length, (t < callsM (code k).length → column (wAt q.1) k = stateM salt (code k) t) ∧
      (callsM (code k).length ≤ t → bvs q.2.val[k]!.val = digestM salt (code k))) _ ?_ ?_ _ _ (by simp) ?_
  · rintro t it it' ⟨s, out⟩ ht hI hx
    simp only [messages.digest_four_loop.body, hx, bind_tc_ok]
    unfold inner_hash.MSG messages.ROUNDS
    step with put_blocks_spec inst s four calls t code as ⟨live, s1, hL, h1⟩
    step as ⟨s2, h2⟩
    step as ⟨s3, h3⟩
    step with take_digests_spec as ⟨o, ho⟩
    have e2 (w : ℕ) (k : ℕ) (hk : k < 8) : wAt s2 w k = if w = 16 then 0 else wAt s1 w k := by
      rw [wAt, h2, set_get _ _ _ _ (by decide)]
      by_cases c : w = 16
      · rw [if_pos (by simpa using c), if_pos c, repeat_get _ _ _ hk]; rfl
      · rw [if_neg (by simpa using c), if_neg c]; rfl
    refine ⟨_, rfl, fun k hk => ?_⟩
    have hc : calls.val[k]!.val = callsM (code k).length := by rw [hC k (by omega), if_pos hk]
    have next (hlt : t.val < callsM (code k).length) : column (wAt s3) k = stateM salt (code k) (t.val + 1) := by
      refine column_step (s := wAt s) (s₁ := wAt s2) ((hI k hk).1 hlt) (fun w hw => ?_) ?_ (fun w a b => ?_) ?_
      · rw [e2 w k (by omega), if_neg (by omega), h1 w (by omega), if_pos ⟨hk, hc ▸ hlt, hw⟩]
      · rw [e2 16 k (by omega), if_pos rfl]
      · rw [e2 w k (by omega), if_neg (by omega), h1 w b, if_neg (by omega)]
      · rw [← column_wAt, ← column_wAt]
        exact h3 k (by omega) (hL k hk (hc ▸ hlt))
    refine ⟨fun a => next (by omega), fun a => ?_⟩
    show bvs o.val[k]!.val = _
    rw [ho k (by omega), hc]
    split_ifs with c
    · exact column_read (next (by omega)) c
    · exact (hI k hk).2 (by omega)
  · rintro it it' ⟨s, out⟩ hI hx
    simp only [messages.digest_four_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, fun k hk => (hI k hk).2⟩
  · intro k hk
    refine ⟨fun _ => hs k hk, fun a => ?_⟩
    unfold callsM at a
    simp at a

theorem digest_four_spec (salt : Array U64 7#usize) (four : Slice T) (code : ℕ → List Lane) (h4 : four.length ≤ 4)
    (h : Lends inst four.val code) : messages.digest_four inst salt four ⦃ r => ∃ d, r = some d ∧
      ∀ k < four.length, bvs d.val[k]!.val = digestM (bvs salt.val) (code k) ⦄ := by
  unfold messages.digest_four
  step with started_four_spec inst salt four code as ⟨s, calls, o, ho, hs, hC⟩
  subst ho
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨a0, h0⟩
  step as ⟨a1, h1⟩
  step as ⟨m1, g1⟩
  step as ⟨a2, h2⟩
  step as ⟨m2, g2⟩
  step as ⟨a3, h3⟩
  step as ⟨m3, g3⟩
  rw [get_eq] at h0 h1 h2 h3
  have hm : m3.val = max (max (max a0.val a1.val) a2.val) a3.val := by simp [g1, g2, g3]
  have hb (k : ℕ) (hk : k < 4) : calls.val[k]!.val ≤ 2 ^ 20 := by
    rw [hC k hk]
    split_ifs with c
    · obtain ⟨_, _, _, hl⟩ := h k c
      exact (callsM_le _ hl).2
    · omega
  have b0 : a0.val = calls.val[0]!.val := by rw [h0]
  have b1 : a1.val = calls.val[1]!.val := by rw [h1]
  have b2 : a2.val = calls.val[2]!.val := by rw [h2]
  have b3 : a3.val = calls.val[3]!.val := by rw [h3]
  have hle : m3.val ≤ 2 ^ 20 := by
    have := hb 0 (by omega); have := hb 1 (by omega); have := hb 2 (by omega); have := hb 3 (by omega)
    omega
  step with four_loop_spec inst (bvs salt.val) four code as ⟨d, hd⟩
  refine ⟨_, rfl, fun k hk => hd k hk ?_⟩
  have := hC k (by omega)
  rw [if_pos hk] at this
  have hk4 : k < 4 := by omega
  rw [← this]
  interval_cases k <;> omega

theorem digests_plain (salt : Array U64 7#usize) (leaves : Slice T) (code : ℕ → List Lane)
    (h : Lends inst leaves.val code) : messages.digests inst salt leaves ⦃ r => ∃ v, r = some v ∧
      v.val.map (fun d => bvs d.val) = (List.range leaves.length).map fun k => digestM (bvs salt.val) (code k) ⦄ := by
  unfold messages.digests messages.digests_loop
  apply loop.spec_decr_nat (fun q => leaves.length - q.2.val) (fun q => q.2.val ≤ leaves.length ∧
    q.1.val.map (fun d => bvs d.val) = (List.range q.2.val).map fun k => digestM (bvs salt.val) (code k))
  · rintro ⟨out, p⟩ ⟨hp, hI⟩
    simp only at hp hI
    have hlen : out.val.length = p.val := by simpa using congrArg List.length hI
    simp only [messages.digests_loop.body]
    split
    · have hlt : p.val < leaves.val.length := by scalar_tac
      step as ⟨m, hm, _⟩
      step as ⟨n, hn⟩
      have hn' : n.val = min (leaves.val.length - p.val) 4 := by simp [hn, hm]
      split
      · obtain ⟨l, hb, hc, hl⟩ := h p.val hlt
        have hl' : l.code.length < 2 ^ 24 := by rw [← hc, bvs_length] at hl; exact hl
        have h1 : n.val = 1 := by scalar_tac
        step as ⟨x, hx⟩
        rw [hx, hb, bind_tc_ok]
        step as ⟨d, o, ho, hd⟩
        subst ho
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
        step as ⟨out1, e1⟩
        step as ⟨p1, e2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [e1, e2, h1, List.map_append, hI, List.range_succ, List.map_append]
        simp [hd, hc]
      · step as ⟨e, he⟩
        step as ⟨s, s1, s2⟩
        have hs : s.val.length = n.val := by scalar_tac
        have hL : Lends inst s.val fun k => code (p.val + k) := fun k hk => by
          obtain ⟨l, hb, hc⟩ := h (p.val + k) (by omega)
          refine ⟨l, ?_, hc⟩
          rw [← hb]
          congr 1
          simp [s1, List.slice]
        step with digest_four_spec inst salt s _ (by scalar_tac) hL as ⟨d, o, ho, hd⟩
        subst ho
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
        step as ⟨u, u1, u2⟩
        step with extend_spec _ out u (fun x _ => clone_digest x) (by scalar_tac) as ⟨out1, e1⟩
        step as ⟨p1, e2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [e1, e2, List.map_append, hI, List.range_add, List.map_append, List.map_map]
        congr 1
        have hu : u.val = d.val.take n.val := by simp [u1, List.slice]
        have hd4 : d.val.length = 4 := by simp
        refine List.ext_getElem (by simp [hu]; omega) fun k k1 k2 => ?_
        have hk : k < n.val := by simpa using k2
        simp only [List.getElem_map, List.getElem_range, Function.comp, hu, List.getElem_take]
        rw [get_eq, hd k (by scalar_tac)]
    · refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hI, show p.val = leaves.length by scalar_tac]
  · simp [alloc.vec.Vec.with_capacity]

end Refine.Aggregate.Messages.Digest
