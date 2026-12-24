import Refine.PingoHelped.Statement.DealtDesk
import Refine.PingoHelped.Proof.Dealt.Names
import Refine.PingoHelped.Proof.Desk.Base
import Refine.PingoHelped.Proof.Desk.BlocksScores
/-! # Small facts on the coordinator on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}
open Signer (scoreBytes)

theorem group_facts {g} (h : IsGroup g G) : G.row.T = 25 ∧ G.row.N = 25 ∧ G.row.f = 12 ∧ (G.cell = 10 ∨ G.cell = 11) ∧ G.row.dev2 < 2 ^ 17 := by
  obtain ⟨l, m, e1, e2⟩ := h.row.2.2.2.2
  rw [← e1, ← e2]
  exact (by decide : ∀ l ∈ dealtLines, l.base.T = 25 ∧ l.base.N = 25 ∧ l.base.f = 12 ∧ (l.cell = 10 ∨ l.cell = 11) ∧ l.base.dev2 < 2 ^ 17) l m
/-- (A2) on all holders. -/
theorem admits_spec {g} (h : IsGroup g G) (V : U64) :
    (glaze_helped.rows.Plan.all g.plan >>= glaze_helped.rows.Plan.approving g.plan V) ⦃ b => (b = true ↔ G.Admits V.val) ⦄ := by
  obtain ⟨t, n, -⟩ := group_facts h
  have eT := h.row.1.T; have eN := h.row.1.N
  have base := h.row.2.1
  have op : glaze_helped.rows.Plan.is_open g.plan = ok false := by
    unfold glaze_helped.rows.Plan.is_open
    rw [base, if_neg (by scalar_tac)]
  unfold glaze_helped.rows.Plan.all glaze_helped.rows.Plan.approving
  rw [base, op]
  step with shl_one g.d.row.n (by omega) as ⟨a, ha⟩
  have : 1 ≤ a.val := ha ▸ Nat.one_le_two_pow
  step as ⟨s, hs⟩
  rw [ha, eN, n] at hs
  simp only [lift, bind_tc_ok, Bool.false_eq_true, if_false]
  have sub : V &&& ~~~s = 0#u64 ↔ V.val < 2 ^ 25 := by
    have bits : ∀ i, (V &&& ~~~s).val.testBit i = (V.val.testBit i && (decide (i < 64) && !s.val.testBit i)) := fun i => by
      show (V.bv &&& ~~~s.bv).getLsbD i = (V.bv.getLsbD i && (decide (i < 64) && !s.bv.getLsbD i))
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    simp only [hs, Nat.testBit_two_pow_sub_one] at bits
    constructor
    · intro e
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      by_cases lt : i < 64
      · have := bits i
        rw [e] at this
        simpa [lt, show ¬ i < 25 by omega] using this
      · exact Nat.testBit_lt_two_pow ((show V.val < 2 ^ 64 from V.bv.isLt).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · intro e
      refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)
      rw [bits]
      by_cases c : i < 25
      · simp [c]
      · simp [Nat.testBit_lt_two_pow (e.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 25 ≤ i)))]
  unfold Group.Admits
  split
  · rename_i c
    unfold glaze_helped.rows.size
    step as ⟨k, hk⟩
    have : (UScalar.cast .Usize k).val = k.val := by simp
    simp only [decide_eq_true_eq, UScalar.eq_equiv, this, hk, h.plan.1, sub.1 c, true_and]
    rfl
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun e => c (sub.2 e.1)

theorem lengths_spec (x : Slice (alloc.vec.Vec U8)) (c n : Usize) :
    glaze_helped.dealt.coordinator.lengths x c n ⦃ r => r = if Counted (owned x.val) c.val n.val then .Ok () else .Err .Malformed ⦄ := PingoHelped.lengths_spec x c n
theorem joined_spec (x : Slice (alloc.vec.Vec U8)) (h : (owned x.val).flatten.length ≤ Usize.max) :
    joined x ⦃ r => bytes r.val = (owned x.val).flatten ⦄ := PingoHelped.joined_spec x h

section
variable {x : Slice (alloc.vec.Vec U8)} {n size : ℕ} (hm : Counted (owned x.val) n (2 * size)) (hs : size < 2 ^ 16) (hn : n ≤ 25) (k : Usize) (hk : k.val < size)
include hm hk hn hs
theorem scores_of_spec : scores_of x k ⦃ r => Res (fun a l => nats a.val = l) r
    (if Signer.Scores (owned x.val) k.val then .ok ((scoreBytes (owned x.val) k.val).map number) else .error .Malformed) ⦄ := by
  have big := @usize_big
  have lx : x.val.length = n := by rw [← Bk.owned_length, hm.1]
  set z := scoreBytes (owned x.val) k.val with hz
  have lz : z.length = n := by simp [hz, scoreBytes, hm.1]
  unfold scores_of scores_of_loop
  refine span_loop stepsSize _ (fun j (v : alloc.vec.Vec U16) => nats v.val = (z.take j).map number ∧ ∀ o ∈ z.take j, number o < 2 ^ 13)
    _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
  · intro i it it' v _ hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    have vl : v.val.length = i.val := by simpa [lz, show i.val ≤ n by omega] using congrArg List.length h1
    simp only [scores_of_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    subst hw
    step with Bk.cut_spec hm k hk i.val hi a b ha (by omega) as ⟨s, l2, cut⟩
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
    simp only [scores_of_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lz, lx])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (show Signer.Scores (owned x.val) k.val from h2)]; exact h1⟩
theorem add_scores_spec (hw : Words64) (v : alloc.vec.Vec U8) (hv : v.val.length < 2 ^ 10) : add_scores x k v ⦃ r =>
    bytes r.val = bytes v.val ++ (scoreBytes (owned x.val) k.val).flatten ∧ r.val.length < 2 ^ 11 ⦄ := by
  have mx := hw.max
  have lx : x.val.length = n := by rw [← Bk.owned_length, hm.1]
  set z := scoreBytes (owned x.val) k.val with hz
  have lz : z.length = n := by simp [hz, scoreBytes, hm.1]
  unfold add_scores add_scores_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => bytes o.val = bytes v.val ++ (z.take j).flatten ∧ o.val.length = v.val.length + 2 * j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [add_scores_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    subst hw
    step with Bk.cut_spec hm k hk i.val hi a b ha (by omega) as ⟨s, l2, cut⟩
    rw [← hz] at cut
    step with extend_spec o s (by omega) as ⟨o1, ho1⟩
    exact ⟨_, rfl, by rw [cut, ho1, bytes_append, h1]; simp, by rw [ho1, List.length_append]; omega⟩
  · intro it it' o e ⟨h1, h2⟩
    simp only [add_scores_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lz, lx])] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1, by simp [lx] at h2; omega⟩
end

variable (h : IsDesk co G D)
include h
theorem IsDesk.t : Coordinator.t co = ok 25#usize := by
  have := h.group.1.row.1.T
  rw [(group_facts h.group.1).1] at this
  unfold Coordinator.t
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  exact congrArg ok (UScalar.eq_of_val_eq this)
theorem IsDesk.count : engine.Layout.count co.layout ⦃ n => n.val = G.blocks * G.size ⦄ := by
  obtain ⟨a, b, -, -, -, c⟩ := h.group.2
  have := @usize_big
  unfold engine.Layout.count
  step as ⟨n, hn⟩
  rw [hn, a, b]
theorem owns_eq {c y} (hc : IsSummed G c y) : Coordinator.owns co c = ok (if G.Owns D y then .Ok () else .Err .Refused) := by
  have p : c.pid = co.pid ↔ y.pid = D.pid := by
    rw [← hc.1, ← h.names.1, bytes_inj]; exact ⟨fun e => e ▸ rfl, Std.Array.ext _ _⟩
  have l : c.b < co.layout.blocks ↔ y.b < G.blocks := by rw [← hc.2.1, ← h.group.2.1]; exact UScalar.lt_equiv _ _
  simp only [Coordinator.owns, array_eq, bind_tc_ok, decide_eq_true_eq, p, l, Group.Owns]
  by_cases a : y.pid = D.pid <;> by_cases b : y.b < G.blocks <;> simp [a, b]
theorem IsDesk.cells : G.cellsLength < 2 ^ 30 := by
  have := h.group.2.2.2.2.1
  rcases (group_facts h.group.1).2.2.2.1 with c | c <;> rw [Group.cellsLength, c] <;> omega

end Refine.PingoHelped.Dealt
