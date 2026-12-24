import Refine.StatelessKeygen.Proof.EngineProofBase
import Refine.StatelessKeygen.Proof.WriteBase
/-! # Masks and chains of challenges -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP Halving Finset
variable [Outside] {C : Calls} (law : Laws C)
include law

omit [Outside] law in
theorem elements_first (n : ℕ) (f : ℕ → Fq) : first n (element ((first (16 * n) f)[·]!)) = first n (element f) := by
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  unfold element
  exact K.mk_congr fun t ht => first_get _ (by omega)

theorem chain_start_spec (ctx : Std.Array U8 64#usize) (h : Usize) (nu : extension.Fq16) (hh : h.val < 4) (ln : Low nu.val) :
    engine.chain_start ctx h nu ⦃ r => bytes r.val = C.firstLink (bytes ctx.val) h.val (elem nu) ⦄ := by
  have big := usize_big
  unfold engine.chain_start
  step as ⟨c, ec⟩
  have l0 : c.bytes.val.length = 0 := by simp [ec]
  step as ⟨s, es⟩
  have ls : s.val.length = 64 := by simp [es]
  step as ⟨c1, e1, l1⟩
  step as ⟨i, ei⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨v, ev, lv⟩
  step as ⟨p, ep⟩
  refine spec_mono (view_spec law p v.deref (by simp [ep]) (by simp; omega)) fun r e => ?_
  have : i.val = h.val := by rw [ei]; scalar_tac
  rw [e "proof-start" (by rw [ep]; rfl), Calls.firstLink]
  simp [ev, e2, e1, ec, es, this]
theorem chain_next_spec (link : Std.Array U8 64#usize) (a b : extension.Fq16) (la : Low a.val) (lb : Low b.val) :
    engine.chain_next link a b ⦃ r => bytes r.val = C.nextLink (bytes link.val) (elem a) (elem b) ⦄ := by
  have big := usize_big
  unfold engine.chain_next
  step as ⟨c, ec⟩
  have l0 : c.bytes.val.length = 0 := by simp [ec]
  step as ⟨s, es⟩
  have ls : s.val.length = 64 := by simp [es]
  step as ⟨c1, e1, l1⟩
  step as ⟨v, ev, lv⟩
  step as ⟨v1, ev1, lv1⟩
  step as ⟨p, ep⟩
  refine spec_mono (view_spec law p v1.deref (by simp [ep]) (by simp; omega)) fun r e => ?_
  rw [e "proof-level" (by rw [ep]; rfl), Calls.nextLink]
  simp [ev1, ev, e1, ec, es]
theorem proof_digest_spec (ctx : Std.Array U8 64#usize) (h : Usize) (p : engine.Proof) (hh : h.val < 4) (gp : GoodProof p) :
    engine.proof_digest ctx h p ⦃ r => bytes r.val = C.G "proof" (bytes ctx.val ++ n4 h.val ++ (toProof p).bytes) ⦄ := by
  have big := usize_big
  unfold engine.proof_digest
  step as ⟨c, ec⟩
  have l0 : c.bytes.val.length = 0 := by simp [ec]
  step as ⟨s, es⟩
  have ls : s.val.length = 64 := by simp [es]
  step as ⟨c1, e1, l1⟩
  step as ⟨i, ei⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨v, ev, lv⟩
  step as ⟨x, ex⟩
  refine spec_mono (view_spec law x v.deref (by simp [ex]) (by simp; omega)) fun r e => ?_
  have : i.val = h.val := by rw [ei]; scalar_tac
  rw [e "proof" (by rw [ex]; rfl)]
  simp [ev, e2, e1, ec, es, this]
theorem masks_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (me h : Usize) (ctx : Std.Array U8 64#usize) (c : Usize)
    {k : ℕ → Bytes} (hs : IsSeeds me.val seeds k) (hme : me.val < 4) (hh : h.val < 4) (hc : c.val ≤ 14) :
    engine.masks seeds me h ctx c ⦃ m => AllLow m.val ∧
      m.val.map elem = first (2 * c.val + 4) (C.masks k me.val (bytes ctx.val) h.val) ⦄ := by
  have d := degree
  unfold engine.masks
  step as ⟨s, es⟩
  step as ⟨i, ei⟩
  step with label_spec s ctx i (by simp [es]) as ⟨v, ev, lv⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have n : i3.val = 16 * (2 * c.val + 4) := by rw [e3, e2, e1, d]
  step with rand_share_spec law seeds me v.deref i3 k hs hme (by simp [lv, es]) (by omega) as ⟨w, hw⟩
  step with elements_spec w hw.1 as ⟨m, em, lm⟩
  refine ⟨lm, ?_⟩
  have : i.val = h.val := by rw [ei]; scalar_tac
  have lab : bytes v.deref.val = Calls.label "proof" (bytes ctx.val) h.val := by
    rw [← this, ← ev "proof" (by rw [es]; rfl)]; simp
  rw [em, hw.length, hw.2, lab, n, Nat.mul_div_cancel_left _ (by norm_num), Calls.masks]
  exact elements_first _ _
theorem challenges_spec (ctx : Std.Array U8 64#usize) (h : Usize) (p : engine.Proof) (hh : h.val < 4) (gp : GoodProof p) :
    engine.challenges ctx h p ⦃ r => AllLow r.val ∧ r.val.map elem = first (p.rounds.val.length / 2) fun n =>
      C.challenge (C.link (bytes ctx.val) h.val (toProof p) (n + 1)) ⦄ := by
  have big := usize_big
  have small := gp.2.1
  have lr : AllLow p.rounds.val := gp.2.2
  unfold engine.challenges
  step with chain_start_spec law ctx h p.nu hh gp.1 as ⟨l0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨n, en⟩
  have en' : n.val = p.rounds.val.length / 2 := by simpa using en
  unfold engine.challenges_loop
  refine index_loop _ (fun k (x : Std.Array U8 64#usize × alloc.vec.Vec extension.Fq16) =>
    bytes x.1.val = C.link (bytes ctx.val) h.val (toProof p) k ∧ AllLow x.2.val ∧
    x.2.val.map elem = first k fun n => C.challenge (C.link (bytes ctx.val) h.val (toProof p) (n + 1))) _ _ _ _ (by simp)
    ⟨e0, by simp [alloc.vec.Vec.with_capacity, AllLow], by simp [alloc.vec.Vec.with_capacity, first]⟩ ?_ ?_
  · rintro i it it' ⟨l, o⟩ hi e ⟨el, lo, eo⟩
    have : o.val.length = i.val := by simpa using congrArg List.length eo
    unfold engine.challenges_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨f, ef⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    step as ⟨f1, ef1⟩
    step with chain_next_spec law l f f1 (lr.at _ ef) (lr.at _ ef1) as ⟨l1, el1⟩
    step with coin_spec law l1 as ⟨g, lg, eg⟩
    step as ⟨o1, eo1⟩
    have nx : bytes l1.val = C.link (bytes ctx.val) h.val (toProof p) (i.val + 1) := by
      rw [el1, el, elem_at _ ef, elem_at _ ef1, ea, ec, eb]; rfl
    exact ⟨_, rfl, nx, eo1 ▸ lo.snoc lg, by rw [eo1, List.map_append, eo, first_succ, List.map_singleton, eg, nx]⟩
  · rintro it it' ⟨l, o⟩ e ⟨-, lo, eo⟩
    unfold engine.challenges_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lo, en' ▸ eo⟩

end Refine.StatelessKeygen
