import Refine.GlazeLasting.Statement.Desk
import Refine.GlazeLasting.Proof.Desk.Loops
import Refine.GlazeLasting.Proof.Use.Channel
import Refine.MoulinUnaided.Proof.Gather
/-! # The coordinator of a pool -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec fp text)
open glaze_proof.field (Fp)
open MoulinUnaided (Word)
open MoulinUnaided.Wire hiding Abort Holds

variable [X : glaze_lasting.Ext]
/-- What the coordinator reads of the request q among the indices S. -/
structure Below (q : pool.Request) (c : Course) (S : List ℕ) : Prop where
  size : q.set.val.length = S.length ∧ S.length ≤ 32
  rounds : q.rounds ⦃ r => r.val = c.rounds ⦄ ∧ c.rounds < 2 ^ 32
  fields : ∀ r : Usize, q.fields r ⦃ v => FieldsAre v.val ⟨false, S, 0⟩ (c.fields r.val) ⦄
  some : ∀ r, c.fields r ≠ []
  hand : ∀ x : Slice U64, session.hand_out q.plan q.set.len x ⦃ v => List.Forall₂ (fun a b => Holding a.val b) v.val (c.handOut (nats x.val)) ⦄
  hands : ∀ r (g : Gather), g.fields = c.fields r → g.parties = ⟨false, S, 0⟩ → Hands g (if r = 6 then c.handOut g.products else [])
  moved : ∀ {x v}, Word x v → pool.moved x ⦃ y => Canon y ∧ fp y = v ⦄
/-- The state p holds h. -/
structure Holds' (p : coordinator.Pool) (c : Course) (S : List ℕ) (h : Hub) : Prop where
  channel : ChanIs p.channel h.ch ∧ h.ch.parties = ⟨false, S, 0⟩ ∧ ¬ h.ch.party
  gather : Option.Rel GatherIs p.gather h.gather ∧ ∀ g ∈ h.gather, g.fields = c.fields h.round ∧ g.parties = h.ch.parties ∧ h.round < c.rounds ∧ h.last = []
  round : p.round.val = h.round
  last : Holds p.last.val h.last

omit X in
theorem check_eq' (e : error.Abort) (b : Bool) : error.check e b = ok (if b then .Ok () else .Err e) := by
  unfold error.check; cases b <;> simp [ct.open]
theorem moved_loop (w : Wide) (mv : ∀ {x v}, Word x v → pool.moved x ⦃ y => Canon y ∧ fp y = v ⦄) (u : Vec U64) (v : List F) (hv : Holding u.val v)
    (o : Vec Fp) (ho : o.val = []) : coordinator.Pool.close_loop ⟨0#usize, u.len⟩ o u ⦃ r => Holds r.val v ⦄ := by
  have := u.property
  have lv : u.val.length = v.length := by simpa [nats] using congrArg List.length hv
  unfold coordinator.Pool.close_loop
  refine index_loop _ (fun j (r : Vec Fp) => Holds r.val (v.take j)) _ _ _ _ (by simp) (by simp [ho, Holds]) ?_ ?_
  · intro j it it' r hj e k
    have hj : j.val < u.val.length := by simpa using hj
    have lr : r.val.length = j.val := by have := congrArg List.length k.2; simp at this; omega
    simp only [coordinator.Pool.close_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    have : Word f (v[j.val]'(lv ▸ hj)) := by simpa [nats, Word, ef] using List.getElem_of_eq hv (i := j.val) (by simpa [nats] using hj)
    step with mv this as ⟨y, y1, y2⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [ez, List.take_succ_eq_append_getElem (lv ▸ hj)]
    exact ⟨List.forall_mem_append.2 ⟨k.1, by simpa using y1⟩, by simp [k.2, y2]⟩
  · intro it it' r e k
    simp only [coordinator.Pool.close_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lv])] at k⟩
variable (w64 : Words64) {p : coordinator.Pool} {c S h} (B : Below p.request c S) (H : Holds' p c S h)
include w64 H
theorem take_spec (j : Usize) (y : Slice U8) : p.take j y ⦃ r => outcome id r.1 = (h.take j.val (bytes y.val)).1 ∧
    r.2.request = p.request ∧ Holds' r.2 c S (h.take j.val (bytes y.val)).2 ⦄ := by
  have g1 := H.gather.1; have g2 := H.gather.2
  unfold coordinator.Pool.take Hub.take
  generalize eG : p.gather = G at g1; generalize eg : h.gather = g at g1 g2
  cases g1 with
  | none => exact (spec_ok _).2 ⟨rfl, rfl, H⟩
  | @some G g k =>
    dsimp only
    step with gather_take w64.max k j y as ⟨r, G', hr⟩
    cases e : g.take j.val (bytes y.val) with
    | ok g' =>
      rw [e] at hr
      obtain ⟨rfl, k'⟩ : r = .Ok () ∧ GatherIs G' g' := hr
      have same : g'.fields = g.fields ∧ g'.parties = g.parties := by
        unfold Gather.take check at e
        split at e <;> cases e
        exact ⟨rfl, rfl⟩
      simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl, H.channel, ⟨.some k', by rintro _ ⟨⟩; rw [same.1, same.2]; exact g2 g rfl⟩, H.round, H.last⟩
    | error a =>
      rw [e] at hr
      obtain ⟨rfl, rfl⟩ : r = .Err a ∧ G' = G := hr
      simp only [branch_err, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        error.Abort.Insts.CoreConvertFromAbort.from]
      exact (spec_ok _).2 ⟨rfl, rfl, H.channel, ⟨by rw [eg]; exact .some k, H.gather.2⟩, H.round, H.last⟩
include B
theorem close_spec' : p.close ⦃ r => outcome (owned ·.val) r.1 = (h.close calls c).1 ∧ r.2.request = p.request ∧ Holds' r.2 c S (h.close calls c).2 ⦄ := by
  have w : Wide := w64.max; have big := w64.max
  have g1 := H.gather.1; have g2 := H.gather.2
  obtain ⟨ch, ps, np⟩ := H.channel
  unfold coordinator.Pool.close Hub.close coordinator.complete
  generalize eG : p.gather = G at g1; generalize eg : h.gather = g at g1 g2
  cases g1 with
  | none =>
    simp only [check_eq', bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, rfl, H⟩
  | @some G g k =>
    obtain ⟨f1, f2, f3, f4⟩ := g2 g rfl
    simp only [LawfulMonad.bind_assoc]
    step with gather_owing w k as ⟨ow, ho⟩
    step as ⟨b, hb⟩
    by_cases all : g.owing = []
    swap
    · have : b = false := by rw [hb, ← ho] at *; cases e : ow.val <;> simp_all [nats]
      simp only [this, check_eq', bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err, if_pos all]
      exact (spec_ok _).2 ⟨rfl, rfl, H⟩
    have : b = true := by rw [hb]; rw [all] at ho; simpa [nats] using ho
    simp only [this, check_eq', bind_tc_ok, if_true, branch_ok, core.option.Option.take, core.option.Option.ok_or, if_neg (not_not.2 all)]
    have hh := B.hands _ g f1 (f2.trans ps)
    generalize eh : (if h.round = 6 then c.handOut g.products else []) = handed at hh
    refine spec_bind (Pₘ := fun v : Vec (Vec U64) => List.Forall₂ (fun a b => Holding a.val b) v.val handed) ?_ fun v hv => ?_
    · have m : pool.MULTIPLY.val = 6 := by simp [pool.MULTIPLY]
      have r := H.round
      split
      · step with gather_products w k as ⟨s, hs⟩
        rw [← eh, if_pos (by scalar_tac), ← hs]; exact B.hand s
      · rw [← eh, if_neg (by scalar_tac)]; exact (spec_ok _).2 (by simp)
    step with gather_close w k all hv hh as ⟨L, pr, l1, l2, l3⟩
    have ne : (g.landed handed).fields ≠ [] := fun z => B.some _ (f1.symm.trans z)
    step with chan_absorb w ch l1 (fun z => absurd rfl z) (fun _ => ne) as ⟨c', hc⟩
    have := B.rounds.2; have r := H.round
    step as ⟨i, hi⟩
    step with B.rounds.1 as ⟨n, hn⟩
    have keep : (h.ch.absorb calls (g.landed handed)).parties = h.ch.parties ∧ (h.ch.absorb calls (g.landed handed)).party = h.ch.party := by
      unfold Chan.absorb; split <;> exact ⟨rfl, rfl⟩
    have pl : g.parties.places .all = List.range S.length := by rw [f2, ps]; rfl
    have fin : coordinator.replies L.common.deref pr.deref p.request.set.len ⦃ r => owned r.val = (g.parties.places .all).map (g.reply handed calls) ⦄ := by
      have lp : pr.val.length = S.length := by simpa [owned, pl] using congrArg List.length l2
      have hc : bytes L.common.val = (g.landed handed).common.flatten := by simpa [Gather.landed] using l1.common
      refine spec_mono (replies_spec w64 _ _ _ (by simp [lp, B.size.1]) (by rw [deref_val, ← bytes_length, hc]; exact l1.short) (by simpa using l3)) fun r hr => ?_
      rw [hr, pl, show p.request.set.len.val = S.length by simp [B.size.1]]
      refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.1 hj
      rw [Gather.reply, if_pos (by rw [f2, ps]; simpa [Parties.IsNew] using hj), deref_val, deref_val, hc, l2, pl, Glaze.range_get _ hj]
    rw [← r, ← hi, ← hn]
    split <;> rename_i lt
    · rw [if_pos (by scalar_tac)]
      step with B.fields i as ⟨fs, hf⟩
      simp only [parties_clone, bind_tc_ok, moulin_mpc.channel.Landed.all_common]
      step with gather_new w (p := c'.parties) ⟨hc.parties, hc.fine⟩ (by rw [keep.1, ps]; exact hf) as ⟨G', k'⟩
      step with fin as ⟨o, eo⟩
      exact ⟨congrArg _ eo, ⟨hc, keep.1.trans ps, keep.2 ▸ np⟩, ⟨.some k', by rintro _ ⟨⟩; exact ⟨rfl, rfl, by scalar_tac, f4⟩⟩, rfl, H.last⟩
    · rw [if_neg (by scalar_tac)]
      have pos := List.length_pos_iff.2 ne
      have fit := ((landed_formed k all hh f2 np).2 0 _ (List.getElem?_eq_getElem pos)).1 (fun z => absurd z np)
      have sm := (Field.Fine.forms w ch.fine (f2 ▸ k.fields.fine _ (List.getElem_mem pos)) 0).2.2.1
      step with values_p w l1 (i := 0#usize) pos (by have := fit.1; simp only [UScalar.ofNatCore_val_eq] at *; omega) as ⟨u, hu⟩
      step with moved_loop w B.moved u _ hu p.last (by have := H.last.2; rw [f4] at this; simpa using this) as ⟨z, hz⟩
      simp only [bind_tc_ok, moulin_mpc.channel.Landed.all_common]
      step with fin as ⟨o, eo⟩
      exact ⟨congrArg _ eo, ⟨hc, keep.1.trans ps, keep.2 ▸ np⟩, ⟨.none, by simp⟩, rfl, by rw [f4]; exact hz⟩

end Refine.GlazeLasting.Desk
