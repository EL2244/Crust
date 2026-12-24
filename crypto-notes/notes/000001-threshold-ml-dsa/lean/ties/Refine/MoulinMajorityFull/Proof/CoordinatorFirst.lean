import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateEarly
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateFit
open _root_.Rust MoulinMajority MoulinMajority.ByteBlame
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : coordinator.Relay} {D : RunState G} {b : Board G} {l : Link G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
open MoulinMajority.ByteBlame.Road (Batch Fitted atN at_fits)
open MoulinMajority.Linking.Keep (mem_olds)
open Finset

theorem first_fields (hb : Batch t) (tries : Usize) (e : tries.val = t.attempts) : batch.first (kindOf t) tries ⦃ fs =>
    List.Forall₂ (FieldIs t 0 false) fs.val [.nonces, .octets (t.rounders.sort (· ≤ ·))] ∧ (∀ c ∈ fs.val, c.other_entry.val.length ≤ 4) ∧
      ∃ c ∈ fs.val, c.to ≠ .Signers ⦄ := by
  have k : t.attempts ≤ 32 := attempts_le hb
  have big := Code.usize_big
  have tl : link.TOLD.val = 192 := by unfold link.TOLD; rfl
  unfold batch.first wire.Field.new
  refine spec_bind (rounds_nonces_spec (G := G)) fun f hf => ?_
  step as ⟨f1, e1⟩
  · simp [alloc.vec.Vec.with_capacity]; omega
  refine spec_bind (Audit.candidates_spec _ tries (by omega)) fun i1 h1 => ?_
  have h1 : i1.val = t.candidates := by rw [h1, e, Audit.audits_kind]; rfl
  have cl : t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split <;> omega
  step as ⟨i2, h2⟩
  refine spec_bind (vector_bytes_spec i2) fun v hv => ?_
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; omega)) fun u hu => ?_
  refine spec_bind (field_of_spec _ _) fun g ⟨a1, _, _, a3, a4, _, a6, _⟩ => spec_bind (field_from_spec g _) fun g' eg => ?_
  have uv : u.val = [v] := by simpa [alloc.vec.Vec.with_capacity] using hu
  have oo : OneOctets u (192 * t.candidates) := ⟨v, uv, by rw [show 192 * t.candidates = i2.val by rw [h2, h1, tl]]; exact hv⟩
  have e1 : f1.val = [f] := by simpa [alloc.vec.Vec.with_capacity] using e1
  step as ⟨f2, e2⟩
  obtain ⟨-, -, -, ⟨w, ew, -⟩, eo⟩ := hf t 0 false
  rw [e2, e1, eg]
  refine ⟨.cons (hf t 0 false) (.cons ⟨rfl, fun _ => ⟨nofun, by rw [a6]; nofun⟩, a1, a3 ▸ oo, a4 ▸ oo⟩ .nil), ?_,
    _, List.mem_append_right _ (List.mem_singleton_self _), by rw [a6]; nofun⟩
  simp [eo, ew, a4, uv]
theorem nonce_entry (hc : QuorumFits c t) {y : Received} {fs : List (MoulinMajority.Field G)} {n kept common} (h : LandedIs y t n kept (.nonces :: fs) common [])
    (fits : CommonFits t (.nonces :: fs) common) (ec : y.quorum.val = c) (p : Usize) (hp : p.val < t.partyList.length) :
    y.entry 0#usize p ⦃ s => bytes s.val = (common.drop (64 * p.val)).take 64 ⦄ := by
  have few := Out.few hc
  have big := Out.wide hc.wide
  obtain ⟨f, rest, ef, hf⟩ : ∃ f rest, y.fields.val = f :: rest ∧ FieldIs t n kept f .nonces := by
    have := h.fields; generalize y.fields.val = u at this; cases this; exact ⟨_, _, rfl, ‹_›⟩
  obtain ⟨sd, -, -, ⟨v, ev, ov⟩, eo⟩ := hf
  have one (q : Usize) (_ : q.val < t.partyList.length) : f.entry_of c q ⦃ s => s.val = [v] ⦄ :=
    spec_mono (field_entry_of_spec hc.is (Out.small hc) q) fun s es => by rw [es, eo, ite_self, ev]
  have len (s : Slice wire.Vector) (e : s.val = [v]) : wire.len s ⦃ r => r.val = 64 ⦄ :=
    spec_mono (FormsAre.len_spec (l := [([], 64)]) (by rw [e, ← ev]; exact formsAre_octets ⟨v, ev, ov⟩) (by simp [sizeOf', Form.size]; omega))
      fun r er => by simpa [sizeOf', Form.size] using er
  have sz : formsSize (Field.common t .nonces) = 64 * t.partyList.length := by
    simp [Field.common, Out.news hc, formsSize, Function.comp_def, Form.size, Nat.mul_comm]
  unfold Received.entry
  step as ⟨f', ef'⟩
  obtain rfl : f' = f := by simp [ef', ef]
  simp only [plain, bind_tc_ok, ec]
  refine spec_bind (Out.places hc f'.from) fun r hr => ?_
  have r0 : r.start.val = 0 ∧ r.end.val = t.partyList.length := by
    have := hr; rw [partiesOn, sd, Field.senders, Out.news hc, List.append_nil] at this
    obtain ⟨a, b', e⟩ := this
    have := congrArg List.length e; simp at this; omega
  clear hr
  refine then_at (fun x : Usize => x.val = 64 * p.val) ?_ fun st hst => ?_
  · unfold Received.entry_loop
    refine loop.spec_decr_nat (fun s => p.val - s.2.val) (fun s => s.2.val ≤ p.val ∧ s.1.val = 64 * s.2.val) _ _ _ ?_ ⟨by simp [r0.1], by simp [r0.1]⟩
    rintro ⟨a, o⟩ ⟨a1, a2⟩
    unfold Received.entry_loop.body
    dsimp only at *
    by_cases ho : o < p
    · have ho' : o.val < p.val := ho
      rw [if_pos (show o < r.end from show o.val < r.end.val by omega), if_pos ho]
      refine spec_bind (one o (by omega)) fun s es => spec_bind (len s es) fun m em => ?_
      step as ⟨x, ex⟩
      step as ⟨o', eo'⟩
      omega
    · have ho' : ¬ o.val < p.val := ho
      split <;> simp only [spec_ok] <;> omega
  refine spec_bind (landed_common_spec h fits 0#usize (by simp)) fun s hs => ?_
  have sl : s.val.length = 64 * t.partyList.length := by
    rw [← bytes_length, hs, ← sz]; exact bytesOf_length _ _ 0 (by simp) _ fits
  step as ⟨s1, e1⟩
  refine spec_bind (one p hp) fun s2 e2 => spec_bind (len s2 e2) fun m em => ?_
  have s1l : s1.val.length = s.val.length - st.val := by rw [e1]; simp [List.slice]
  have : m.val ≤ s1.length := by simp only [Slice.length]; omega
  step as ⟨s3, e3⟩
  have hs : bytes s.val = common.take (64 * t.partyList.length) := by rw [hs, ← sz]; simp [bytesOf, formsOf, fieldForms, formsSize]
  rw [e3, e1]
  simp only [List.slice, Nat.sub_zero, List.drop_zero, bytes_take, bytes_drop, hs, hst, em, List.drop_take, List.take_take]
  congr 1; omega
structure FirstIs (t : MoulinMajority.Task G) (y : Received) (k : Cargo) : Prop where
  nonce : ∀ i : Usize, i.val < #t.rounders → y.entry 0#usize i ⦃ x => bytes x.val = (k.common.drop (64 * i.val)).take 64 ⦄
  hashes : Received.impl.held y 1#usize ⦃ h => owned h.val = k.held.getD 1 [] ⦄
  length : ∀ i ∈ t.rounders, (k.entry t 1 i).length = 192 * t.candidates
theorem held_at {y fs k} (la : LandedAt t y fs b k) (n : Usize) (hn : n.val < b.fields.length) :
    Received.impl.held y n ⦃ h => owned h.val = k.held.getD n.val [] ⦄ := by
  have := la.is.held
  refine spec_mono (landed_held_spec y n (by omega)) fun h eh => ?_
  rw [eh, ← la.held, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
theorem on_early (hf : b.fields = l.fields) (hn : b.n = l.n) : b.On l :=
  ⟨hf, fun j f _ => by rw [hn]; cases f <;> rfl⟩
theorem octets_entry (hb : Batch l.task) (hf : b.fields = l.fields) (hn : b.n = l.n) {k} (br : b.Brings l.task k) {n s m w} (u : l.fields[n]? = some (.octets s))
    (hj : j ∈ s) (jo : j ∈ l.task.parties) (form : sentForm l j (.octets s) = .replicate m ([], w))
    (nc : ∀ e, Field.clear e ∉ l.fields) : (k.entry l.task n j).length = w * m := by
  obtain ⟨x, hm, rfl⟩ := br
  have ft := fitted_of (on_early hf hn) hm
  have v := at_fits (n := n) hb ft (List.mem_zipIdx_iff_getElem?.2 (by simpa using u)) hj
  rw [form] at v
  obtain ⟨a1, a2⟩ := Early.fills_all v
  have : (b.cargo l.task x).entry l.task n j = (atN x j n).flatten := by
    rw [Cargo.entry, Board.cargo, Board.held, hf, List.filter_eq_self.2 (fun x m => by
      have := List.fst_mem_of_mem_zipIdx m; rcases x with ⟨f, _⟩; cases f <;> first | rfl | exact (nc _ this).elim), List.getD_eq_getElem?_getD (i := n), List.getElem?_map, List.getElem?_zipIdx, u]
    simp only [Option.map_some, Option.getD_some, zero_add]
    exact Early.getD_idxOf _ _ (mem_olds.2 jo)
  rw [this, List.length_flatten, List.map_congr_left a2, List.map_const', List.sum_replicate, a1, smul_eq_mul, Nat.mul_comm]
theorem rounders_old {i} (h : i ∈ t.rounders) : i ∈ t.parties := mem_olds.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem first_is (hc : QuorumFits c l.task) (n : l.n = 0) (z : l.attempts = 0) {y fs k} (hf : b.fields = l.fields) (hn : b.n = l.n) (la : LandedAt l.task y fs b k) :
    FirstIs l.task y k := by
  have F := fields_zero hc.batch n z
  have R : #l.task.rounders ≤ l.task.partyList.length := by
    rw [Task.partyList, length_sort]; exact card_le_card fun _ => rounders_old
  refine ⟨fun i hi => ?_, held_at la 1#usize (by simp [hf, F]), fun i hi => ?_⟩
  · have is := la.is; have fits := la.fits
    rw [hf, F] at is fits
    exact nonce_entry ⟨is.group, hc.ok, hc.batch, hc.wide⟩ is fits rfl i (by omega)
  · rw [octets_entry hc.batch hf hn la.brings (n := 1) (by rw [F]; rfl) ((mem_sort _).2 hi) (rounders_old hi) (m := l.task.candidates) (w := 192)
      (by simp [sentForm, Field.senders, hi, n]) (by simp [F])]
variable [X : MoulinMajority.Rust.Ext]
theorem first_meets (e : RunStateIn tt d D) (n : D.l.n = 0) (h : Before D)
    (k : task.Task) (kind : k.kind = kindOf D.l.task) (parts : (MoulinMajorityFull.asked k).parts = D.l.parts) (few : k.parties.val.length ≤ 128)
    (tries : Usize) (ht : tries.val = D.l.task.attempts) : batch.first k.kind tries ⦃ fs =>
    Meets X.toTables (runStateLine tt) endKind (d.open k fs) ((earlyP role (exchange {})).run D) (runStateLine tt d) fun r d' v =>
      ∃ y c, r = .Ok y ∧ FirstIs D.l.task y c ∧ RunStateAt tt D.l.task d' v.2 ∧ v = landed X.toTables D false c ⦄ := by
  rw [kind]
  refine spec_mono (first_fields e.group.batch tries ht) fun fs ⟨fi, ot, nk⟩ => ?_
  have z := h.attempts; have st := h.start
  have F := fields_zero e.group.batch n z
  have F' : D.l.task.rounds.getD D.l.n [] = _ := (if_pos z).symm.trans F
  have w : Computes X.toTables D.word [] := by
    unfold RunState.word; dsimp only
    rw [if_neg (by simp [z]), if_neg (by omega), if_neg (by omega)]
    split_ifs <;> first | omega | exact computes_pure _
  have bo := (runState_round (dt := .new _) e h (by split_ifs <;> omega) (by omega) (by rw [F', n]; exact fi) ot w
    (by rw [F']; rintro (_ | _ | m) g q a <;> simp at q <;> subst q <;> exact a.elim) (read_of nk (by rw [F']; simp))).1
  have m := open_meets e n z k (by
    rw [kind]; obtain ⟨S, key, K, q⟩ := e.group.batch.form; rw [q, kindOf]; split_ifs <;> simp) parts few bo
  rw [exchange, earlyP]
  simp only [runState_send, runState_after, StateT.run_bind, StateT.run_get, pure_bind]
  rw [show d.open k fs = d.open k fs >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
  refine meets_bind m ?_ fun r d' h q => ⟨r, rfl, q⟩
  rintro _ d' _ ⟨y, rfl, fl⟩
  obtain ⟨c, la, e', rfl⟩ := fl.landed rfl (flat_of e bo.1 (by omega))
  refine meets_computes (v := landed X.toTables D false c) ?_ ⟨y, c, rfl, first_is e.group n z (F'.trans F.symm) rfl la, ⟨e', rfl, Nat.succ_ne_zero _, by
    show D.l.start ≤ _; omega⟩, rfl⟩
  have : (RunState.after false false).run (landed X.toTables D false c).2 = pure ((), (landed X.toTables D false c).2) := by
    unfold RunState.after
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [if_pos ⟨z, show D.l.n + 1 ≤ _ by split_ifs <;> omega⟩, if_neg (show ¬ (landed X.toTables D false c).2.l.n = 4 by show ¬ D.l.n + 1 = 4; omega)]; rfl
  show Computes _ ((RunState.after false false >>= _).run (landed X.toTables D false c).2) _
  rw [StateT.run_bind, this]; exact computes_pure _
end Refine.MoulinMajorityFull.Coordinator
