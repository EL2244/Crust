import Refine.MoulinMajorityFull.Proof.GreetCaps
open Common MoulinMajority
open moulin_majority_full.key.kem_exchange
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

theorem source_reads (y : Bytes) :
    ReadsAt (hash.opened 136#usize (X.calls.g (label "source") y)) (X.toTables.source y) 0 :=
  Opens.at ⟨_, rfl, by rw [X.calls.g_eq]; exact reads_join _ _⟩

omit X in
theorem for_kem : hash.FOR_KEM.val = 0 := by unfold hash.FOR_KEM; rfl
omit X in
theorem for_nonce : hash.FOR_NONCE.val = 1 := by unfold hash.FOR_NONCE; rfl
omit X in
theorem for_batch : hash.FOR_BATCH.val = 2 := by unfold hash.FOR_BATCH; rfl
omit X in
theorem for_wide : hash.FOR_WIDE.val = 3 := by unfold hash.FOR_WIDE; rfl

theorem line_fresh_ok {pu : U64} (l l' : Line) (y : Bytes) (hh : l.host.isSome) (hf : l.fresh pu.val = (some (.fresh (some y)), l')) :
    link.line.Line.fresh l pu = .ok (.Ok (hash.opened 136#usize (X.calls.g (label "source") y)), l') := by
  have hb : link.line.Line.bare l = false := by
    simp [link.line.Line.bare, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.1 hh]
  simp only [link.line.Line.fresh, hb, Bool.false_eq_true, if_false, hf]

theorem line_fresh_err {pu : U64} (l l' : Line) (a : Option Answer) (hh : l.host.isSome) (hf : l.fresh pu.val = (a, l'))
    (ha : ∀ y, a ≠ some (.fresh (some y))) :
    link.line.Line.fresh l pu = .ok (.Err .Source, l') := by
  have hb : link.line.Line.bare l = false := by
    simp [link.line.Line.bare, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.1 hh]
  simp only [link.line.Line.fresh, hb, Bool.false_eq_true, if_false, hf]

omit X in
theorem prep_nonce_spec (s : hash.Stream) (g : MoulinMajority.Stream) (h : ReadsAt s g 0) :
    prep.nonce s ⦃ r => Rust.bytes r.1.val = g.read 0 64 ⦄ := by
  unfold prep.nonce
  refine spec_bind (h.bytes 64#usize (by simp)) fun r hr => ?_
  obtain ⟨a, s'⟩ := r
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Code.to_vec_spec _) fun v hv => ?_
  simp only [spec_ok]
  rw [hv, Code.to_slice_val]
  exact hr.1

omit X in
theorem k1_data_loop_spec (sent : secret.Secret (alloc.vec.Vec U8)) (n : Usize) (hn : 1 ≤ n.val)
    (data : alloc.vec.Vec (alloc.vec.Vec U8)) (hroom : data.val.length + n.val ≤ Usize.max) :
    k1_data_loop { start := 1#usize, «end» := n } sent data ⦃ r =>
      r.val.map (·.val) = data.val.map (·.val) ++ List.replicate (n.val - 1) (sent : alloc.vec.Vec U8).val ⦄ := by
  unfold k1_data_loop
  refine Turns.span_loop _ (fun k (d : alloc.vec.Vec (alloc.vec.Vec U8)) => 1 ≤ k ∧ d.val.length = data.val.length + (k - 1) ∧
      d.val.map (·.val) = data.val.map (·.val) ++ List.replicate (k - 1) (sent : alloc.vec.Vec U8).val)
    (fun (r : alloc.vec.Vec (alloc.vec.Vec U8)) =>
      r.val.map (·.val) = data.val.map (·.val) ++ List.replicate (n.val - 1) (sent : alloc.vec.Vec U8).val)
    1#usize n data (by simpa using hn) (by simp) ?_ ?_
  · rintro i it it' d hi e ⟨I0, IL, I⟩
    unfold k1_data_loop.body
    simp only [Turns.nextOf] at e
    simp only [e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (Code.to_vec_spec _) fun v hv => ?_
    have hlen : d.val.length < Usize.max := by rw [IL]; omega
    refine spec_bind (alloc.vec.Vec.push_spec d v hlen) fun d' hd' => ?_
    refine (spec_ok _).2 ⟨d', rfl, by omega, by rw [hd']; simp [IL]; omega, ?_⟩
    rw [hd', List.map_append, I]
    have : i.val + 1 - 1 = (i.val - 1) + 1 := by omega
    rw [this, List.replicate_succ', List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [hv, Code.deref_val]
  · rintro it it' d e ⟨-, -, I⟩
    unfold k1_data_loop.body
    simp only [Turns.nextOf] at e
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨d, rfl, I⟩
end Refine.MoulinMajorityFull
