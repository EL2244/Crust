import Refine.GlazeSamples.Proof.Setup.Base
import Refine.GlazeSamples.Proof.Setup.Task
/-! # Round 0 of a party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)
theorem start_loop (n : Usize) : setup.Party.start_loop ⟨0#usize, n⟩ (alloc.vec.Vec.new Usize) ⦃ v => nats v.val = List.range n.val ⦄ := by
  unfold setup.Party.start_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = List.range k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' v hk e hv
    have : v.val.length = k.val := by simpa using congrArg List.length hv
    simp only [setup.Party.start_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    exact ⟨_, rfl, by rw [hu, nats_append, hv, List.range_succ]; rfl⟩
  · intro it it' v e hv
    simp only [setup.Party.start_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem request_clone (q) : setup.Request.Insts.CoreCloneClone.clone q = ok q := by
  simp [setup.Request.Insts.CoreCloneClone.clone, setup.shape.Shape.Insts.CoreCloneClone.clone, params.Form.Insts.CoreCloneClone.clone, array_clone, Std.lift]
variable [X : glaze_lasting_samples.Ext] [Streams.Laws] {E ε ω : Type} {A : setup.Allowed E} {En : Engine ε ω} {σ : Seat} {L}
theorem start_spec (w : Wide) (B : Box A.moulin_mpcengineEngineInst L En σ) {q a plan} (hq : RequestIs q a) (lay : q.shape.layout = .ok L) (sg : σ.signers = a.indices)
    (crs : σ.crs = some a.seed) (st : Stages B q.shape a plan) (c) {m μ} (task : Slice U8) (count fresh) (hm : IsMember m μ) (seat : σ.place = μ.party) :
    setup.Party.start A c m q task count fresh ⦃ r => Alike (fun x y => text x.2 = y.1 ∧ ∃ s ∈ x.1.run, RunIs B s y.2 ∧ s.request = q) r
      (Run.start calls En (Stocks c L σ.crs σ.signers) μ a (bytes task.val) count.val (bytes fresh.val)) ⦄ := by
  have no {P : Prop} {e β γ} {f : Unit → Except glaze_lasting.error.Abort β} {R : γ → β → Prop} (h : ¬ P) : ok (core.result.Result.Err e) ⦃ r => Alike R r (need P e >>= f) ⦄ := by
    rw [need, if_neg h]; exact (spec_ok _).2 rfl
  have yes {P : Prop} {e β} {f : Unit → Except glaze_lasting.error.Abort β} (h : P) : need P e >>= f = f () := by rw [need, if_pos h]; rfl
  have ⟨⟨_, hT, hN, fit⟩, hk⟩ := hq
  have sized := hm.2
  unfold setup.Party.start Run.start
  refine spec_bind (task_spec hq) fun t ht => ?_
  rw [lay, bind_tc_ok, ← LawfulMonad.bind_assoc]
  refine spec_bind (task_is' ht fit w task) fun b ⟨hb, short⟩ => ?_
  refine spec_bind (Pₘ := fun b1 => (b1 = true ↔ bytes task.val = encode (Setup.task a) ∧ count.val < 1024 ∧ μ.key = a.key) ∧ (b1 = true → b = true)) ?_ fun b1 ⟨h1, h1'⟩ => ?_
  · split
    · next y =>
      have : params.MOST_SETUPS ⦃ i => i.val = 1024 ⦄ := by unfold params.MOST_SETUPS; step*
      refine spec_bind this fun i hi => ?_
      split
      · next z =>
        refine spec_bind (Streams.Laws.key hm) fun k e => ?_
        rw [array_eq]
        exact (spec_ok _).2 ⟨by rw [decide_eq_true_eq, and_iff_right (hb.1 y), and_iff_right (by scalar_tac), ← e, ← hk, bytes_inj]; exact ⟨congrArg _, Aeneas.Std.Array.ext _ _⟩, fun _ => y⟩
      · exact (spec_ok _).2 ⟨iff_of_false nofun fun d => by scalar_tac, nofun⟩
    · next y => exact (spec_ok _).2 ⟨iff_of_false nofun fun d => y (hb.2 d.1), nofun⟩
  cases b1 <;> simp only [GlazeLasting.check_eq, bind_tc_ok, if_true, Bool.false_eq_true, if_false, branch_ok, branch_err, residual_err]
  · exact no fun d => absurd (h1.2 d) nofun
  rw [yes (h1.1 rfl)]
  refine spec_bind (Streams.Laws.threshold hm) fun i hi => ?_
  refine spec_bind (Pₘ := fun b2 => b2 = true ↔ μ.T = a.T ∧ μ.pairs.length = a.N) ?_ fun b2 h2 => ?_
  · split
    · next y => exact spec_bind (Streams.Laws.parties hm) fun n e => (spec_ok _).2 (by rw [decide_eq_true_eq, UScalar.eq_equiv, e, hN, ← hi, y, hT]; simp)
    · next y => exact (spec_ok _).2 (iff_of_false nofun fun d => y (by scalar_tac))
  cases b2 <;> simp only [bind_tc_ok, if_true, Bool.false_eq_true, if_false, branch_ok, branch_err, residual_err]
  · exact no fun d => absurd (h2.2 d) nofun
  obtain ⟨eT, eN⟩ := h2.1 rfl
  rw [yes ⟨eT, eN⟩]
  obtain ⟨sd, esd, hsd⟩ := spec_imp_exists (seed_spec hq)
  simp only [esd, bind_tc_ok]
  refine spec_bind (holds_spec' w c _ _ _ ⟨0, 0, [], σ.signers, [], []⟩ (by simpa [sg] using ht.2.2)) fun b3 h3 => ?_
  replace h3 : b3 = true ↔ Stocks c L σ.crs σ.signers := by rw [h3, Option.map_some, hsd, ← crs]; rfl
  cases b3 <;> simp only [bind_tc_ok, if_true, Bool.false_eq_true, if_false, branch_ok, branch_err, residual_err, Std.lift]
  · exact no fun d => absurd (h3.2 d) nofun
  rw [yes (h3.1 rfl)]
  refine spec_bind (GlazeJoined.blank_spec _) fun b4 h4 => ?_
  rw [to_slice_val] at h4
  cases b4 <;> simp only [bind_tc_ok, if_true, Bool.false_eq_true, if_false, branch_ok, branch_err, residual_err, not_true, not_false_eq_true, decide_true, decide_false]
  swap
  · exact no fun d => absurd (h4.2 d) nofun
  rw [yes (h4.1 rfl)]
  refine spec_bind (Streams.Laws.party hm) fun own ho => ?_
  obtain ⟨key, ekey, hkey⟩ := spec_imp_exists (Streams.Laws.pair own hm (ho ▸ sized.2.2.2.2))
  simp only [ekey, secret_new, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, Array.to_slice_mut]
  have := short (h1' rfl)
  refine spec_bind (Glaze.draw_new_spec (l := "glaze-samples/setup-start") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ (by simp; omega)) fun d hd => ?_
  have one : [byte (UScalar.cast .U8 own)] = Rust.le 1 μ.party := by rw [← ho, ← GlazeJoined.le_mod, ← Rust.le_one, UScalar.cast_val_eq]; rfl
  simp only [parts, to_slice_val, Array.make_val, List.map_cons, List.map_nil, hkey, ho, u64_to_le, bytes_cons, bytes_nil, one] at hd
  simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry_apply_pair, pure]
  refine spec_bind (Glaze.fill_spec d _ hd) fun ⟨_, s8⟩ ⟨l8, e8, _⟩ => ?_
  have l192 : (Array.repeat 192#usize 0#u8).to_slice.length = 192 := by rw [Slice.length, to_slice_val, Array.repeat_val, List.length_replicate]; rfl
  rw [l192] at l8 e8
  simp only [Std.uncurry_apply_pair]
  have all := Glaze.back_val (Array.repeat 192#usize 0#u8) s8 l8
  generalize (Array.repeat 192#usize 0#u8).from_slice s8 = z at all ⊢
  rw [← all] at e8
  rw [← e8]
  step as ⟨s10, e10, l10⟩; step as ⟨s11, e11⟩; step as ⟨s13, e13, l13⟩; step as ⟨s14, e14⟩; step as ⟨s15, e15, l15⟩
  refine spec_bind (coins_new _ _) fun co hco => ?_
  rw [e15, Glaze.back_val _ _ (by rw [e11]; simpa using l10), e11, e10, List.slice_zero_j, List.slice, to_slice_val, bytes_take, bytes_take, bytes_drop] at hco
  refine spec_bind (nonce_spec hco nofun ((task_signers ht fit).trans (by norm_num))) fun u ⟨hu, lu⟩ => ?_
  rw [ht.1] at hu
  rw [show (128 - 64 : ℕ) = 64 from rfl] at hu hco
  rw [hu]
  refine spec_bind (start_loop _) fun v hv => ?_
  rw [hN] at hv
  have me : μ.party < a.N := eN ▸ sized.2.2.2.2
  have among : μ.Among (nats v.deref.val) := by
    rw [deref_val, hv]; exact ⟨List.pairwise_lt_range, fun j m => eN ▸ List.mem_range.1 m, List.mem_range.2 me⟩
  refine spec_bind (Streams.Laws.channel_keys _ hm among) fun ks hks => ?_
  rw [deref_val, hv] at hks
  have each : ∀ x ∈ μ.keysOn "glaze-joined/engine-pair" (List.range a.N), x.length = 32 := by
    simp only [Member.keysOn, List.forall_mem_map]; intro j _; split <;> simp [GlazeJoined.zeros, Mldsa.read]
  rw [request_clone, bind_tc_ok]
  refine spec_bind (channel_spec ht fit (key := fun j => (μ.keysOn "glaze-joined/engine-pair" (List.range a.N))[j]!) hsd true fun _ => ⟨ho ▸ me, ?_, fun j hj _ => ?_⟩)
    fun n ⟨hn, pn⟩ => ?_
  · rw [← bytes_length, show bytes ks.val = _ from hks, List.length_flatten, List.map_congr_left each]; simp [Member.keysOn, mul_comm, Function.comp_def]
  · rw [show bytes ks.val = _ from hks]; exact flatten_at each (by simpa [Member.keysOn] using hj)
  rw [ho, show ({ n with is_party := true } : moulin_mpc.channel.Channel) = n by rw [← pn]] at hn
  refine spec_bind (Streams.Laws.new _ hm among) fun p hp => ?_
  rw [deref_val, hv] at hp
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (prep_new w B (ch := (channel a μ.party ((μ.keysOn "glaze-joined/engine-pair" (List.range a.N))[·]!) true).sent) st.1) fun pr hpr => ?_
  simp only [moulin_mpc.toss.Tosses.new, moulin_mpc.check.MacCheck.idle, secret_new, bind_tc_ok]
  refine spec_bind (send_spec' w B sg hq.1 hpr.1.1 hn rfl rfl 0#usize _ (data := [bytes u.val]) (by simp [alloc.slice.Slice.into_vec, owned]) ?_) ?_
  · exact .cons (fun _ _ => by simp [plain, Field.sent, Field.entryOf, channel, Ask.channel, Parties.places, Ask.indices, me, lu, len, Form.len, Form.bytes]) .nil
  rintro _ ⟨y, n', rfl, g1, g2, g3⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
  refine ⟨g1, _, rfl, ?_, rfl⟩
  have later : bytes ((Array.repeat 64#usize 0#u8).from_slice s14).val = (bytes z.val).drop 128 := by
    rw [Glaze.back_val _ _ (by rw [e14]; simpa using l13), e14, e13, to_slice_val, bytes_drop]
  have seated : Seated (channel a μ.party ((μ.keysOn "glaze-joined/engine-pair" (List.range a.N))[·]!) true).sent σ := by
    have := fit.2.2.2
    refine ⟨?_, by simp [sg, seat, Ask.indices, me], by rw [sg]; exact (List.pairwise_lt_range' 1).isChain, fun i m => ?_⟩
    · show (⟨a.indices, μ.party, some a.seed⟩ : Seat) = σ
      rw [← sg, ← seat, ← crs]
    · rw [sg, Ask.indices, List.mem_range'_1] at m; omega
  have place : (List.range a.N).idxOf μ.party = μ.party := by
    have := List.nodup_range.idxOf_getElem (xs := List.range a.N) μ.party (by simpa using me)
    rwa [List.getElem_range] at this
  exact {
    request := hq, round := ⟨rfl, by simp [Run.send]⟩, channel := ⟨g2, rfl, seated, rfl, fun _ => rfl⟩, waiting := fun _ => ⟨g3, rfl⟩
    pairs := ⟨⟨hp, rfl⟩, place, ho ▸ hkey⟩
    coins := ⟨hco, fun _ => nofun, later, .none⟩
    tosses := ⟨⟨rfl, rfl, rfl, nofun, nofun⟩, rfl, rfl, rfl, by simp [Run.send]⟩
    prep := ⟨hpr.1.1, fun _ => ⟨hpr.1, by simp [Run.send]⟩, fun _ => rfl, by simp [Run.send], by simp [Run.send], by simp [Run.send]⟩
    kept := ⟨.none, .none⟩, lifted := ⟨rfl, rfl, by simp [Run.send]⟩, share := ⟨.nil, by simp [Run.send], .none, rfl, by simp [Run.send]⟩
    ends := ⟨.nil, fun _ => ⟨rfl, rfl, rfl⟩, by simp [Run.send], by simp [Run.send], by simp [Run.send]⟩, columns := ⟨.nil, .nil, rfl, rfl⟩
    weights := ⟨.none, .none, rfl, by simp [Run.send]⟩, mac := by simp [Run.send] }
end Refine.GlazeSamples.Setup
