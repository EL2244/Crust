import Refine.MoulinMajorityFull.Proof.CheckSizes
import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.PointsSpecBase
import Refine.MoulinMajorityFull.Proof.Stream
import Rust.MoulinMajorityFull.Funs.Dealt
open MoulinMajority
open moulin_majority_full.dealt moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority

def SizesIs (s : dealt.Sizes) (P : Plan) : Prop :=
  s.signs.val = P.signs ∧ s.masks.val = P.masks ∧ s.kept.val = P.kept ∧ s.kept_q.val = P.keptModQ ∧ s.products.val = P.products

theorem dealt_KEY_is {G : Setup} (ρ : ℕ) : SizesIs dealt.Sizes.KEY (Task.plan (G := G) (.keygen ρ)) := by
  simp [SizesIs, dealt.Sizes.KEY, Task.plan]

@[step] theorem dealt_batch_spec {G : Setup} (S : Finset (Party G)) (key : KeyInfo) (tries : Usize)
    (h : 72329 * tries.val ≤ Usize.max) :
    dealt.Sizes.batch tries ⦃ s => SizesIs s (Task.plan (.batch S key tries.val)) ∧ s.made.val = 40000 * tries.val ⦄ := by
  unfold dealt.Sizes.batch
  step*
  simp_all [SizesIs, Task.plan]

theorem count_of_not_reshare {G : Setup} (t : MoulinMajority.Task G) (P : Plan) (ht : ∀ S k ρ, t ≠ .reshare S k ρ) (b : Bool) :
    P.count t b = if b then (P.kept + 8, P.keptModQ + 16) else (P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2, 16) := by
  cases t with
  | reshare S k ρ => exact absurd rfl (ht S k ρ)
  | keygen ρ => cases b <;> rfl
  | batch S k K => cases b <;> rfl

@[step] theorem dealt_deals_spec {G : Setup} {P : Plan} (t : MoulinMajority.Task G) (ht : ∀ S k ρ, t ≠ .reshare S k ρ) (s : dealt.Sizes) (hs : SizesIs s P) (hP : Check.Sized P)
    (h : P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2 ≤ Usize.max) (hk : P.kept + 8 ≤ Usize.max)
    (hq : P.keptModQ + 16 ≤ Usize.max) :
    s.deals ⦃ d => ∃ d0 d1 : engine.deal.Deal, d.val = [d0, d1] ∧
      d0.kept = false ∧ d0.«to» = Side.Dealers ∧
      d0.counts.val.map (·.val) = [(P.count t false).1, (P.count t false).2] ∧
      d1.kept = true ∧ d1.«to» = Side.Old ∧ d1.counts.val.map (·.val) = [(P.count t true).1, (P.count t true).2] ⦄ := by
  rw [count_of_not_reshare t P ht, count_of_not_reshare t P ht]
  simp only [if_true, if_false, Bool.false_eq_true]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  unfold dealt.Sizes.deals
  step
  step with Check.values_spec s.products h5 hP
  step*
  simp only [engine.deal.Deal.new, bind_tc_ok, spec_ok]
  refine ⟨_, _, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩ <;> (simp_all [engine.check.PLAIN_Q, Array.make]; try omega)

@[step] theorem dealt_resharing_spec {G : Setup} {P : Plan} (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ)
    (shares : Array Usize 2#usize) (hs : shares.val.map (·.val) = [2944, 1280]) :
    Deals.resharing shares ⦃ d => ∃ d0 d1 : engine.deal.Deal, d.val = [d0, d1] ∧
      d0.kept = false ∧ d0.«to» = Side.Dealers ∧
      d0.counts.val.map (·.val) = [(P.count (.reshare S key ρ) false).1, (P.count (.reshare S key ρ) false).2] ∧
      d1.kept = true ∧ d1.«to» = Side.New ∧
      d1.counts.val.map (·.val) = [(P.count (.reshare S key ρ) true).1, (P.count (.reshare S key ρ) true).2] ⦄ := by
  have hlen : shares.val.length = 2 := by simp
  rcases h : shares.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [h] at hlen
  rw [h] at hs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  unfold Deals.resharing
  simp only [engine.deal.Deal.new, bind_tc_ok]
  step*
  case hmax => simp only [i2_post, h]; simp only [List.getElem_cons_succ, List.getElem_cons_zero, hs.2]; scalar_tac
  refine ⟨_, _, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · simp [Plan.count, Array.make]
  · simp only [Array.make]
    simp only [Plan.count, if_true]
    simp [i1_post, i3_post, i_post, i2_post, h, hs.1, hs.2]
def plusL (kept shown : List field.Fp) (start stop : ℕ) : List (ZMod Moulin.P) :=
  if start ≤ stop ∧ stop ≤ kept.length then
    (List.range (min (stop - start) shown.length)).map fun k => fpLaws.val kept[start + k]! + fpLaws.val shown[k]!
  else []

theorem pts_plus_push {T : Type} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e

theorem pts_plus_loop_spec (kept : secret.Secret (alloc.vec.Vec field.Fp)) (i : Usize) (shown : Slice field.Fp)
    (count : Usize) (out : secret.Secret (alloc.vec.Vec field.Fp)) (hk : Goods fpLaws (show alloc.vec.Vec field.Fp from kept).val)
    (hs : Goods fpLaws shown.val) (hc : i.val + count.val ≤ (show alloc.vec.Vec field.Fp from kept).val.length)
    (hc2 : count.val ≤ shown.val.length) (hout : (show alloc.vec.Vec field.Fp from out).val = []) :
    dealt.Points.plus_loop ⟨0#usize, count⟩ kept i shown out ⦃ r => Goods fpLaws (show alloc.vec.Vec field.Fp from r).val ∧
      (show alloc.vec.Vec field.Fp from r).val.map fpLaws.val = (List.range count.val).map fun k =>
        fpLaws.val (show alloc.vec.Vec field.Fp from kept).val[i.val + k]! + fpLaws.val shown.val[k]! ⦄ := by
  unfold dealt.Points.plus_loop
  refine Turns.span_loop _ (fun k (o : secret.Secret (alloc.vec.Vec field.Fp)) =>
      Goods fpLaws (show alloc.vec.Vec field.Fp from o).val ∧
      (show alloc.vec.Vec field.Fp from o).val.map fpLaws.val = (List.range k).map (fun k =>
        fpLaws.val (show alloc.vec.Vec field.Fp from kept).val[i.val + k]! + fpLaws.val shown.val[k]!) ∧
      (show alloc.vec.Vec field.Fp from o).val.length = k) _ _ _ _ (by simp)
    ⟨by simp [Goods, hout], by simp [hout], by simp [hout]⟩ ?_ ?_
  · intro g it it' o hg en J
    simp only [dealt.Points.plus_loop.body, en, bind_tc_ok, secret_deref]
    step as ⟨i1, hi1⟩
    step as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    have hfk : fpLaws.good f := hk _ (by rw [hf]; exact List.getElem_mem _)
    have hfs : fpLaws.good f1 := hs _ (by rw [hf1]; exact List.getElem_mem _)
    step with fp_add_spec f f1 hfk hfs as ⟨f2, hf2, ef2⟩
    step with pts_plus_push field.Fp.Insts.ZeroizeDefaultIsZeroes o f2 (by scalar_tac) as ⟨o', ho'⟩
    refine ⟨o', rfl, ?_, ?_, ?_⟩
    · intro x hx; rw [ho'] at hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exacts [J.1 x hx, hf2]
    · rw [ho', List.map_append, J.2.1, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      show _ = _ ++ [_]
      congr 2
      show fpOf f2 = _
      rw [ef2, hf, hf1]
      show _ = fpOf _ + fpOf _
      rw [getElem!_pos _ _ (by scalar_tac), getElem!_pos _ _ (by scalar_tac)]
      simp only [hi1]
    · rw [ho', List.length_append, J.2.2]; simp
  · intro it it' o en J
    simp only [dealt.Points.plus_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, J.1, J.2.1⟩

@[step] theorem dealt_plus_spec (p : dealt.Points) (masks : core.ops.range.Range Usize) (shown : Slice field.Fp)
    (hk : Goods fpLaws p.kept.val) (hs : Goods fpLaws shown.val) :
    p.plus masks shown ⦃ r => Goods fpLaws r.val ∧
      r.val.map fpLaws.val = plusL p.kept.val shown.val masks.start.val masks.end.val ⦄ := by
  unfold dealt.Points.plus
  simp only [secret_new, bind_tc_ok]
  split
  · rename_i h1
    simp only [secret_deref, bind_tc_ok]
    split
    · rename_i h2
      step as ⟨i1, hi1⟩
      have hcount : ∀ c : Usize, c.val = min (masks.end.val - masks.start.val) shown.val.length →
          (dealt.Points.plus_loop ⟨0#usize, c⟩ p.kept masks.start shown (alloc.vec.Vec.with_capacity field.Fp c)) ⦃ r =>
            Goods fpLaws r.val ∧ r.val.map fpLaws.val = plusL p.kept.val shown.val masks.start.val masks.end.val ⦄ := by
        intro c hc
        refine spec_mono (pts_plus_loop_spec p.kept masks.start shown c _ hk hs (by scalar_tac) (by omega) rfl) ?_
        rintro r ⟨g, e⟩
        refine ⟨g, ?_⟩
        rw [e, plusL, if_pos ⟨by scalar_tac, by scalar_tac⟩, hc]
      split
      · step as ⟨c, hc⟩
        exact hcount c (by rw [hc]; scalar_tac)
      · rename_i h3
        simp only [bind_tc_ok]
        exact hcount (Slice.len shown) (by have e := Slice.len_val shown; scalar_tac)
    · simp only [spec_ok]
      refine ⟨by simp [Goods], ?_⟩
      rw [plusL, if_neg (by intro h; exact ‹¬ _› (by scalar_tac))]; simp
  · simp only [spec_ok]
    refine ⟨by simp [Goods], ?_⟩
    rw [plusL, if_neg (by intro h; exact ‹¬ _› (by scalar_tac))]; simp

@[step] theorem dealt_unmasked_spec (p : dealt.Points) (prog : program.Program) (masked : program.Masked)
    (v : Slice field.Fp) (hv : program.Program.revealed prog masked.revealed = ok v) (hk : Goods fpLaws p.kept.val)
    (hs : Goods fpLaws v.val) :
    p.unmasked prog masked ⦃ r => Goods fpLaws r.val ∧
      r.val.map fpLaws.val = plusL p.kept.val v.val masked.masks.start.val masked.masks.end.val ⦄ := by
  unfold dealt.Points.unmasked
  rw [hv, bind_tc_ok]
  exact dealt_plus_spec p masked.masks v hk hs
end Refine.MoulinMajorityFull
