import Refine.Pingo.Proof.Bodies
import Refine.Pingo.Proof.Steps.Roots
import Refine.Pingo.Proof.Steps.Toss
import Refine.Pingo.Proof.Steps.Commit
import Refine.Pingo.Proof.Steps.Reveal
import Refine.Pingo.Proof.Steps.Score
import Refine.Pingo.Proof.Steps.Prove
import Refine.Pingo.Proof.Steps.Answer
/-! # All calls of a signer -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
variable {Γ : Family}

theorem request_length (set : List ℕ) (a b : ℕ) : (request set a b).length = 2 * set.length + 4 := by
  have := input_length [] set
  simp only [input, List.nil_append, List.length_nil] at this
  simp only [request, List.length_append, two_length]; omega

theorem name_step [Ext] (hx : Laws) (hw : Words64) (key : alloc.sync.Arc key.Key) {K : Signer Γ} (hk : IsKey key.val K) (O live)
    (x : Slice U8) (most : engine.Layout) (fresh) : Runs (session.Pool.name key x most fresh)
      (opens K (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes x.val)).run (Res fun r y => bytes r.2.val = y.1.1 ∧
        let ℓ := y.1.2.1; (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
          Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val r.1 y.1.2.2) := by
  have f := row_facts hk.row.1
  have m64 := hw.max
  have len : key.val.set.val.length = Γ.row.T := (get_of_map hk.set.1).1
  unfold session.Pool.name opens
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with reader_new_spec as ⟨r, _, l0⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 2 * Γ.row.T = i1.val by simp at h1; omega]
  refine (take_reads l0 i1).bind (fun _ r2 _ s2 _ _ l2 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (number_reads l2).bind (fun a r4 _ s4 _ ⟨ea, la⟩ l4 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (number_reads l4).bind (fun b r6 _ s6 _ ⟨eb, lb⟩ l6 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ea eb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step ?_; step with done_spec l6 as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.bind_some, run_need]
  have : a.val * b.val < 2 ^ 32 := by nlinarith
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine Runs.step ?_; step with request_spec hw (alloc.vec.Vec.deref key.val.set) ⟨a, b⟩ (by simp [len]; omega) as ⟨v, hv⟩
  rw [deref_val, hk.set.1] at hv
  have ne : Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU8 x v = ok (!decide (x.val = v.val)) := by
    unfold Shared0Slice.Insts.CoreCmpPartialEqVec.ne core.cmp.sameList
    split
    · rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.PartialEqU8, core.cmp.impls.PartialEqU8.eq, liftFun2])]; simp
    · have : x.val ≠ v.val := fun e => by simp_all
      simp [this]
  have most' : params.MOST_ATTEMPTS ⦃ m => m.val = 2 ^ 16 ⦄ := by
    unfold params.MOST_ATTEMPTS
    have w : System.Platform.numBits = 64 := hw
    step as ⟨m, hm, _⟩
    rw [hm, Usize.size, Usize.numBits, UScalarTy.numBits, w]; rfl
  rw [ne, bind_tc_ok, ← hv, ← hn]
  split
  · rename_i k
    rw [if_neg fun h => by simp [bytes_inj.1 h.1] at k]; exact Runs.ok rfl
  have same : x.val = v.val := by rename_i k; simpa using k
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  refine Runs.step ?_; step with most' as ⟨m, hm⟩
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  have fine : 0 < n.val ∧ n.val ≤ 2 ^ 16 ∧ a.val ≤ most.blocks.val ∧ b.val ≤ most.attempts.val := by scalar_tac
  rw [if_pos ⟨by rw [same], fine⟩]
  refine Runs.some ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (bytes_spec hx _ (named' "pingo/fresh" (by simp)) _ (by simp)) fun y hy => ?_
  step as ⟨z, hz⟩
  simp only [to_vec_eq, bind_tc_ok, spec_ok]
  have e : bytes z.val = read (stream cshake "pingo/fresh" [bytes fresh.val]) 0 32 := by rw [hz, hy]; simp [parts]
  refine ⟨by simpa using e, hn ▸ fine.1, hn ▸ fine.2.1, la, lb, rfl, ⟨rfl, rfl⟩, rfl, e, ?_⟩
  show (bytes x.val).length < _
  rw [same, hv, request_length, List.length_ofFn]; omega

theorem own_party [Ext] {k} {K : Signer Γ} (h : IsKey k K) : (k.set.val[k.place.val]!).val = K.party K.j := by
  obtain ⟨l, g⟩ := get_of_map h.set.1
  have := K.j.isLt
  rw [h.set.2, getElem!_pos _ _ (by omega)]
  exact g K.j _
theorem revealFor_step [Ext] {key : key.Key} {K : Signer Γ} {O live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s) (x : Slice U8)
    (a : session.Approval) : Runs (session.Pool.reveal_for p x a) (described (bytes key.group.val.did.val) (bytes a.did.val)
      (K.revealFor (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val)) s) (Gave (Stands K O live key)) := by
  have hk := c.isKey
  have e : p.key.val = key := h.1
  have full (v : alloc.vec.Vec Usize) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Usize) v () = ok (alloc.vec.Vec.deref v) := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref, Slice.eq_iff]; rfl
  have same (u v : Slice Usize) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u v = ok (decide (nats u.val = nats v.val)) := by
    obtain ⟨r, q, g⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize u v fun x y => by simp)
    rw [q, Bool.eq_iff_iff.2 (g.trans ((Slice.eq_iff u v).trans
      (((List.map_injective_iff.2 fun _ _ h => UScalar.eq_of_val_eq h).eq_iff).symm.trans decide_eq_true_iff.symm)))]
    rfl
  have l := (get_of_map hk.set.1).1
  have j := K.j.isLt
  have pl := hk.set.2
  have n8 (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq u v)
  have nu (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqUsize) (same u v)
  have no (f : ¬ K.For (bytes a.kid.val) (nats a.set.val) a.party.val) : Runs (ok (.Err .Refused, p))
      (K.revealFor (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val) s) (Gave (Stands K O live key)) := by
    rw [Signer.revealFor, if_neg f]; exact Runs.ok ⟨rfl, h⟩
  unfold session.Pool.reveal_for
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Nm.full_index, full, e, n8, nu,
    deref_val, hk.set.1, Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; rw [described, if_neg fun f => n (bytes_inj.1 f)]; exact Runs.ok ⟨rfl, h⟩
  rename_i n0
  rw [described, if_pos (show bytes a.did.val = bytes key.group.val.did.val by rw [not_not.1 n0])]
  split
  · rename_i n; exact no fun f => n (bytes_inj.1 (f.1.trans hk.names.1.symm))
  rename_i n1
  split
  · rename_i n; exact no fun f => n f.2.1
  rename_i n2
  refine Runs.step ?_; step as ⟨i, hi⟩
  have hi' : i.val = K.party K.j := by rw [← own_party hk, hi, getElem!_pos _ _ (by omega)]
  split
  · rename_i n; exact no fun f => by have := f.2.2; scalar_tac
  · rename_i n
    rw [Signer.revealFor, if_pos ⟨by rw [not_not.1 n1]; exact hk.names.1, not_not.1 n2, by scalar_tac⟩]
    have := reveal_step c h x a.ctx.deref a.message.deref
    rwa [deref_val, deref_val] at this

theorem refines : Refines := by
  intro _ hw Γ key K O live hk hm
  have hx := laws hw
  refine ⟨fun ℓ p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
    Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val p s, name_step hx hw key hk O live, ?_⟩
  rintro ℓ p s ⟨hℓ, h⟩
  have c : Ctx key.val { K with blocks := ℓ.1, size := ℓ.2 } O live :=
    ⟨hx, hw, ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩,
      ⟨hm.toMeetsRest, hm.fix, hm.latent, hm.nonce⟩, hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2⟩
  have g {x y} (h : Runs x y (Gave (Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val))) :
      Runs x y (Gave fun p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
        Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val p s) := h.mono fun _ _ _ h => ⟨h.1, hℓ, h.2⟩
  exact ⟨fun x => ⟨g (start_step c h x), g (coins_step c h x), g (toss_step c h x), (ready_step c h x).mono fun _ _ _ h => ⟨h.1, hℓ, h.2⟩,
      fun f => ⟨g (roots_step c h x f), g (commit_step c h x f), g (score_step c h x f)⟩, fun a => g (revealFor_step c h x a),
      g (prove_step c h x), g (answer_step c h x)⟩,
    fun b => ⟨spec_mono (ahead_step c h b) fun _ h => ⟨h.1, hℓ, h.2⟩, spec_mono (close_step c h b) fun _ h => ⟨hℓ, h⟩⟩,
    by have := due_step c h; cases s <;> exact this⟩

end Refine.Pingo
