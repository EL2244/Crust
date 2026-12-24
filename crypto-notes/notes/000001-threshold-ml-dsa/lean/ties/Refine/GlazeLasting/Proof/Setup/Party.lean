import Refine.GlazeLasting.Proof.Setup.Party.Start
import Refine.GlazeLasting.Proof.Setup.Party.Engine
import Refine.GlazeLasting.Proof.Setup.Party.Links
import Refine.GlazeLasting.Proof.Setup.Party.Deal
import Refine.GlazeLasting.Proof.Setup.Party.Late
/-! # A party of a set-up computes the text -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)
variable [X : glaze_lasting.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ}

/-- What take gives: a message with a run whose round is raised next, or the store. -/
def Took (B : Box I L En σ) (q : setup.Request) (x : core.result.Result setup.Step error.Abort × setup.Run E) : Except error.Abort (Step × Option (Run' ε ω)) → Prop
  | .ok z => (∃ y r, x.1 = .Ok (.Send y) ∧ z = (.send (text y), some r) ∧
      (r.round < 10 ∨ 19 ≤ r.round → (text y).length = len ((r.ask.fields En r.round).flatMap (·.sent r.ch.parties r.ch.place))) ∧ x.2.request = q ∧ x.2.round.val ≤ 23 ∧
      ∀ i : Usize, i.val = x.2.round.val + 1 → RunIs' B { x.2 with round := i } r) ∨ ∃ s t, x.1 = .Ok (.Done s) ∧ z = (.done t, none) ∧ IsStore s t
  | .error e => x.1 = .Err e
theorem run_mapped {α β} (f : α → β) (t : Go α) : (f <$> t).run = t.run.map (Except.map f) := by
  cases e : t.run with
  | none => rw [show t = ExceptT.mk none from e]; rfl
  | some y => rw [show t = ExceptT.mk (some y) from e]; cases y <;> rfl
theorem runs_image {α β γ} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun r y => R r (g y)) : Runs x (s.map g) R := by
  cases s <;> exact h
theorem took_send {q k} (hk : k ≤ 23) {x : Result _} {t : Go (Bytes × Run' ε ω)} (h : Runs x t.run (Went B q k)) {K}
    (yes : ∀ y s, K (.Ok y, s) = ok (.Ok (.Send y), s)) (no : ∀ e s, K (.Err e, s) = ok (.Err e, s)) :
    Runs (x >>= K) ((fun z => (Step.send z.1, some { z.2 with round := k + 1 })) <$> t).run (Took B q) := by
  rw [run_mapped]
  refine Glaze.Runs.map h ?_
  rintro ⟨a, s⟩ (e | z) - g
  · obtain rfl : a = .Err e := g
    rw [no]; exact (spec_ok _).2 rfl
  · obtain ⟨⟨y, rfl, hy⟩, g0, g1, g2, g3⟩ := g
    rw [yes]; exact (spec_ok _).2 (.inl ⟨y, { z.2 with round := k + 1 }, rfl, by rw [hy], fun x => hy ▸ g0 (by dsimp only at x; omega), g1, g2 ▸ hk, fun i hi => g3 i (g2 ▸ hi)⟩)
theorem beside_loop {s a} (hs : ShapeIs s a) (r own n b : Usize) (hn : n.val < 32) (hb : b.val ≤ 2 ^ 30) :
    setup.Run.take_loop ⟨0#usize, n⟩ r own s.form s.threshold s.parties b ⦃ x =>
      x.val = b.val + ∑ k ∈ Finset.range n.val, linked r.val (partner own.val k) own.val ∧ x.val ≤ 2 ^ 31 ⦄ := by
  have := big32
  unfold setup.Run.take_loop
  refine index_loop _ (fun k (x : Usize) => x.val = b.val + ∑ k ∈ Finset.range k, linked r.val (partner own.val k) own.val ∧ x.val ≤ b.val + 400000 * k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    simp only [setup.Run.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (partner_spec own k (by omega)) fun j hj => spec_bind (linked_spec hs r j own) fun m hm => ?_
    have := linked_le r.val j.val own.val
    step as ⟨u, hu⟩
    exact ⟨_, rfl, by rw [hu, h1, hm, hj, Finset.sum_range_succ, add_assoc], by omega⟩
  · rintro it it' x e ⟨h1, h2⟩
    simp only [setup.Run.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, by omega⟩

variable [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {F : Trees.Fns} [Transfers.Laws G] [Tests G F] [Rows G F] [Shares]
theorem take_runs (w : Wide) {c r plan} (sg : σ.signers = r.ask.indices) (h : RunIs' B c r) (st : Stages B c.request.shape r.ask plan) (crs)
    (ready : Stocks crs L σ.crs σ.signers → B.Ready crs) (y : Slice U8) :
    Runs (setup.Run.take I c crs y) (r.take calls En plan G F (Stocks crs L σ.crs σ.signers) (bytes y.val)).run (Took B c.request) := by
  have hs := h.request.1
  have ⟨_, _, hN, _, _, h4, h32⟩ := hs
  obtain ⟨hc, hp, seat, ps, first⟩ := h.channel
  have er := h.round.1
  have top := h.round.2
  have ep : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  have big := w
  have := deal_val; have := toss_val
  unfold Wide at big
  have old : ¬ r.ch.parties.IsNew r.π.place := by
    have := seat.2.1; rw [← seat.1] at this; rw [h.pairs.2.1]; simpa [Parties.IsNew, Chan.seat] using this
  unfold setup.Run.take Run'.take moulin_mpc.prep.Prep.impl.layout
  have cl : setup.shape.Shape.Insts.CoreCloneClone.clone c.request.shape = ok c.request.shape := by
    simp [setup.shape.Shape.Insts.CoreCloneClone.clone, params.Form.Insts.CoreCloneClone.clone, Std.lift]
  simp only [cl, bind_tc_ok, h.prep.1]
  refine .step (spec_mono (fields_spec w B sg hs c.round) fun fs hf => ?_)
  rw [er, show r.ask.parties = r.ch.parties from ps.symm] at hf
  have forms := fun f m => Field.Fine.forms w hc.fine (hf.fine f m) r.π.place
  refine .step (spec_mono (common_to_spec hc.are (fs := fs.deref) (by simpa using hf)) fun u hu => ?_)
  rw [ep, if_neg old, List.append_nil, List.flatMap_congr fun f _ => if_pos (.inl old)] at hu
  have ul : len (formsOf u.deref.val) ≤ 2 ^ 60 := by rw [deref_val, hu, len_flatMap]; exact fields_sum hf.few fun f m => (forms f m).2.2.1
  refine .step (spec_mono (len_ok w (fun a ha => ?_) ul) fun i hi => ?_)
  · obtain ⟨f, m, ha⟩ := List.mem_flatMap.1 (by simpa [hu] using ha); exact (forms f m).1 a (by simp [ha])
  refine .step (spec_mono (private_to_spec hc.are (fs := fs.deref) (by simpa using hf)) fun v hv => ?_)
  rw [ep] at hv
  have vl : len (formsOf v.deref.val) ≤ 2 ^ 60 := by rw [deref_val, hv, len_flatMap]; exact fields_sum hf.few fun f m => (forms f m).2.2.2.1
  refine .step (spec_mono (len_ok w (fun a ha => ?_) vl) fun i1 hi1 => .step ?_)
  · obtain ⟨f, m, ha⟩ := List.mem_flatMap.1 (by simpa [hv] using ha); exact (forms f m).1 a (by simp [ha])
  step as ⟨cut, hcut⟩
  rw [hi, hi1, deref_val, deref_val, hu, hv] at hcut
  rw [deref_val, hu] at ul; rw [deref_val, hv] at vl
  refine .step (spec_mono (summed_spec hs c.round c.pairs.place) fun b hb => .step ?_)
  have lb : b.val ≤ 2 ^ 30 := by
    have := handed_le hs c.pairs.place.val
    rw [hb]; unfold Ask.summed Ask.sums; split_ifs <;> omega
  step as ⟨m, hm⟩
  refine .step (spec_mono (beside_loop hs _ _ m b (by omega) lb) fun b1 ⟨hb1, lb1⟩ => .step ?_)
  step as ⟨i4, hi4⟩
  rw [hb, hm, hN, er, ep] at hb1
  rw [← hcut, ← hb1, bytes_length, GlazeLasting.check_eq, bind_tc_ok]
  by_cases fit : y.val.length = cut.val + b1.val
  swap
  · rw [need_no fit, if_neg (by scalar_tac)]; exact .some (by simp [branch_err, residual_err, Took])
  rw [need_ok fit, if_pos (by scalar_tac)]
  simp only [branch_ok, bind_tc_ok]
  by_cases mid : 11 ≤ r.round ∧ r.round < 19
  · rw [if_pos mid, if_pos (by scalar_tac), if_pos (by scalar_tac)]
    have : cut.val = 0 := by
      rw [hcut, Ask.fields, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos mid.2]; rfl
    refine took_send top (links_runs w sg h mid y (by omega)) ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  rw [if_neg mid]
  have one {α} {a b : α} : (if setup.shape.DEAL ≤ c.round then (if c.round < setup.shape.TOSS then a else b) else b) = b := by
    split_ifs <;> first | rfl | scalar_tac
  refine one.symm ▸ .step ?_
  step as ⟨s4, e4, l4⟩
  have b4 : bytes s4.val = (bytes y.val).take cut.val := by rw [e4, List.slice_zero_j, bytes_take]
  obtain ⟨wait, fields⟩ := h.waiting (by omega)
  refine .step (spec_mono (receive_spec w answers hc hp wait (fun t => by rw [fields, first t]; nofun) s4) ?_)
  rintro ⟨o, n⟩ ho
  rw [b4] at ho
  generalize r.ch.receive calls r.waiting _ = got at ho ⊢
  rcases got with e | ⟨l, ch⟩
  · obtain rfl : o = .Err e := ho
    rw [engined_error]; exact .some (by simp [branch_err, from_engine, Took])
  obtain ⟨M, rfl, hM, f1, rfl, formed, hn⟩ := ho
  have hl : Heard r.ch (r.ask.fields En r.round) M l := ⟨hM, formed, f1.trans fields⟩
  rw [engined_ok]
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [if_pos (by scalar_tac)]
  by_cases c9 : r.round < 9
  · rw [if_pos c9, if_pos (by scalar_tac)]
    refine took_send top (engine_runs w sg h hn hl st crs ready c9) ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  rw [if_neg c9, if_neg (by scalar_tac), er]
  have : r.round = 9 ∨ r.round = 10 ∨ r.round = 19 ∨ r.round = 20 ∨ r.round = 21 ∨ r.round = 22 ∨ r.round = 23 := by omega
  rcases this with e | e | e | e | e | e | e
  · have := hand_runs w sg h hn hl e
    rw [if_pos e]; rw [e] at this ⊢
    refine took_send (by omega) this ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  · rw [if_neg (by omega), if_pos e]
    have := deal_runs (G := G) (F := F) w sg h hn hl e
    rw [e] at this ⊢
    refine .step ?_
    step as ⟨s5, e5, l5⟩
    rw [← bytes_drop, ← e5]
    refine took_send (by omega) (this s5) ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  · have := claim_runs (G := G) (F := F) w sg h hn hl e
    rw [if_neg (by omega), if_neg (by omega), if_pos e]; rw [e] at this ⊢
    refine took_send (by omega) this ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  · have := claimed_runs (G := G) (F := F) w sg h hn hl e
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e]; rw [e] at this ⊢
    refine took_send (by omega) this ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  · have := tie_runs (G := G) (F := F) w sg h hn hl e
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e]; rw [e] at this ⊢
    refine took_send (by omega) this ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  · have := tied_runs (G := G) (F := F) w sg h hn hl e
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e]; rw [e] at this ⊢
    refine took_send (by omega) this ?_ ?_ <;> intros <;> simp [branch_ok, branch_err, residual_err]
  · have := store_runs (G := G) (F := F) w sg h hn hl e
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), run_mapped, e]
    refine runs_image (this.mono ?_)
    rintro ⟨a | a, s⟩ (z | z) - g <;> simp only [Alike] at g
    · cases a with
      | Send _ => exact g.elim
      | Done t => exact .inr ⟨t, z, rfl, rfl, g⟩
    · exact congrArg _ g

omit [Arith.Laws] [Streams.Laws] [Links.Laws] [Transfers.Laws G] [Tests G F] [Rows G F] [Shares] X in
theorem Party.claim : Party.Claim := by
  intro _ w64 G F _ _ _ _ _ _ _ E ε ω A En σ q a L B plan c hq lay sg crs st ready
  have w : Wide := by unfold Wide; rw [w64.max]
  refine ⟨fun m μ task count fresh hm seat => start_spec w B hq lay sg crs st c task count fresh hm seat, fun y => ?_, fun yes s r y h eq => ?_⟩
  · simp [setup.Party.round, core.option.Option.take, due_none, branch_err, from_engine]
  have same : r.ask = a := by
    obtain ⟨⟨-, h1, h2, -⟩, h3⟩ := h.request; obtain ⟨⟨-, g1, g2, -⟩, g3⟩ := hq
    rw [eq] at h1 h2 h3
    cases a; cases e : r.ask; simp_all
  subst same eq
  unfold setup.Party.round
  simp only [core.option.Option.take, Std.uncurry_apply_pair, due_some, branch_ok, bind_tc_ok]
  rw [← Option.map_id_apply (x := ExceptT.run _)]
  refine Glaze.Runs.map (take_runs w sg h st c yes y) ?_
  rintro ⟨o, t⟩ (e | z) - g
  · obtain rfl : o = .Err e := g
    simp [branch_err, residual_err]
  · obtain ⟨u, r', rfl, rfl, -, g1, g2, g3⟩ | ⟨u, v, rfl, rfl, g⟩ := g
    · have := big32
      simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨i, hi⟩
      exact ⟨⟨_, rfl, rfl⟩, .some ⟨g3 i hi, g1⟩⟩
    · simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      exact ⟨⟨_, rfl, g⟩, .none⟩
end Refine.GlazeLasting.Setup
