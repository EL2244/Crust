import Refine.SeedEngineFirm.Proof.Dispute.PadsSum
import Refine.SeedEngine.Proof.Name
/-! # The vector that a sender has sent -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {a : walk.pads.Under} {p i e : ℕ} {c : Carrier} {sets : List ℕ} {d : walk.Desk}
theorem decode_there {ring n x m} (h : decode ring n x = some m) : m.There := by
  unfold decode at h
  split at h <;> first
    | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Vec.There, bitsOf, residuesOf, numbersOf, wholeSix, wholeLarge, Batch.bitsOf])
    | (split at h <;> cases h; simp [Vec.There])
open Proof.Vectors in
/-- The points of a bundle have no bit past their ring. -/
theorem take_vec (W : Words64) {t : keys.Terms} (ht : Valid t) {l y} (ha : IsLoad l y) (hp : Pointed (degreeOf t) y) (x : Slice U8) :
    bundle.firm.take t l x ⦃ o => ∀ m ∈ takeBundle (degreeOf t) y (bytes x.val), ∃ z, o = .Ok z ∧
      IsVec (degreeOf t) (degreeOf t) y.ring y.count z m ∧ m.There ∧ ∀ k q, m = .two k q → ∃ n, y.ring = .Z n ∧ k = n.val ⦄ := by
  rcases hp.ring with k | ⟨n, k, n1, n2⟩
  · refine spec_mono (take_spec W ht ha hp x) fun o ho m hm => ?_
    rw [hm] at ho
    rcases Take.cases ho with ⟨-, e⟩ | ⟨z, _, rfl, e, hz⟩
    · cases e
    obtain rfl := Option.some.inj e
    have hz : IsVec (degreeOf t) (degreeOf t) y.ring y.count z m ∧ m.There := by rcases k with k | k | k <;> rw [k] at hz ⊢ <;> exact hz
    refine ⟨z, rfl, hz.1, hz.2, ?_⟩
    rintro k' q rfl
    cases z <;> simp only [IsVec] at hz <;> obtain ⟨⟨⟨_, e, -⟩, -⟩, -⟩ := hz <;> rcases k with k | k | k <;> simp [k] at e
  have M := umax W
  have h8 := (degree_of ht).1.bounds
  obtain ⟨f1, f2, f3, -⟩ := ha.fields
  have hc := hp.count
  rw [cap_eq, ← f3] at hc
  have b1 : degreeOf t * l.ask.count.val ≤ 8 * l.ask.count.val := Nat.mul_le_mul_right _ h8.2.1
  unfold bundle.firm.take takeBundle
  step as ⟨s, hs⟩
  rw [f1, ← f3, k]
  simp only [show classAt (.Z n) = .Wide from rfl, bits_eq (f2.trans k), bind_tc_ok]
  refine spec_bind (Usize.mul_spec (x := s.m) (y := l.ask.count) (by rw [hs.2.1]; omega)) fun j hj => ?_
  rw [hs.2.1] at hj
  step with take_wide_spec W x j n (by omega) (by omega) as ⟨o, ho⟩
  rw [hj] at ho
  rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨w, z, rfl, e1, rfl⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e1]
  rw [unpack] at e1
  split at e1 <;> simp only [Option.some.injEq, reduceCtorEq] at e1
  refine (spec_ok _).2 ?_
  rintro _ ⟨⟩
  refine ⟨_, rfl, ⟨⟨n, rfl, n1, le_rfl, n2, fun _ => rfl⟩, by simpa [split] using (congrArg List.length e1).symm, fun q m => ?_, rfl⟩, nofun,
    by rintro _ _ ⟨⟩; exact ⟨n, rfl, rfl⟩⟩
  obtain ⟨_, -, e⟩ := List.mem_map.1 (show q.val ∈ split _ _ _ from e1 ▸ (show q.val ∈ nats w.val from List.mem_map_of_mem m))
  exact e ▸ Nat.mod_lt _ (Nat.pow_pos (by omega))
theorem rank_below {P : Plan} {h : ℕ} (m : h ∈ listed (preparers P)) : rank P h < (members (preparers P)).card := by
  obtain ⟨lt, bit⟩ := mem_listed.1 m
  refine card_lt_card ⟨fun j mj => ?_, fun sub => ?_⟩
  · simp only [SeedEngine.members, mem_filter, Nat.testBit_mod_two_pow, Bool.and_eq_true] at mj ⊢; exact ⟨mj.1, mj.2.2⟩
  · have := sub (show h ∈ SeedEngine.members (preparers P) by simp [SeedEngine.members, lt, bit])
    simp [SeedEngine.members, Nat.testBit_mod_two_pow] at this
theorem rank_spec (P : Plan) {me : ℕ} (m : U32) (hm : m.val = 2 ^ me - 1) :
    core.num.U32.count_ones (P.parties.preparers &&& m) ⦃ i => (UScalar.cast .Usize i).val = rank P me ⦄ := by
  refine spec_mono (count_members_spec _) fun r er => ?_
  rw [U32.cast_Usize_val_eq, er, UScalar.val_and, hm, rank]
  exact congrArg (fun U => (SeedEngine.members U).card) (Nat.and_two_pow_sub_one_eq_mod ..)
theorem loadAt_room (l : List Load) {i h : ℕ} (hi : i < l.length) (b : l[i]!.senders.testBit h) : loadAt l i h + l[i]!.bytes ≤ loadAt l l.length h := by
  have : loadAt l (i + 1) h = loadAt l i h + l[i]!.bytes := by
    rw [getElem!_pos l i hi] at b ⊢
    simp [loadAt, List.take_succ_eq_append_getElem hi, List.filter_append, b, -List.take_append_getElem]
  rw [← this]
  exact (((List.take_sublist_take_left hi).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem message_spec (h : On C I d.v b) (hl : Full b.P ⟨d.log⟩) (ha : Under C b a p i c e sets) (me r : Usize) (m : me.val ∈ listed (step b.P p).senders.val)
    (hr : r.val = rank b.P me.val) : walk.pads.message d a me r ⦃ o => ∃ z n y planes, o = .Ok (z, n) ∧ vectorOf (logOf ⟨d.log⟩) b.P p c me.val = some y ∧
      (planes = 1 ∨ planes = deg b.P) ∧ IsVec (deg b.P) planes (step b.P p).ring n.val z y ∧ y.There ∧ (∀ k q, y = .two k q → k ≤ 22) ∧ e < n.val ⦄ := by
  have W := h.words
  have um := umax W
  obtain ⟨e1, mem, rg, sd, -, -, -⟩ := carrier_facts h.facts ha.lane.1 ha.carrier.1
  obtain ⟨r1, r2⟩ := round_facts h.facts ha.lane.1
  obtain ⟨lt, bit⟩ := mem_listed.1 m
  have sub := (h.framed.steps _ ha.lane.1).2.2.2.2.2.2.1
  have mp : me.val ∈ listed (preparers b.P) := mem_listed.2 ⟨lt, by rw [← sub, Nat.testBit_and] at bit; simpa using (Bool.and_eq_true _ _ ▸ bit).2⟩
  obtain ⟨g1, g2⟩ := hl.2.2 _ mp
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (g2 p ha.lane.1 c ha.carrier.1 (sd ▸ bit))
  have fr := h.facts.rings p ha.lane.1
  have b22 := h.facts.wires.1
  have rk := rank_below mp
  have l1 := hl.1
  unfold walk.pads.message
  rw [h.sees.1]
  refine spec_bind ha.load fun l hld => spec_bind (step_at _ (ha.place.1 ▸ ha.lane.1)) fun s es => ?_
  rw [ha.place.1] at es
  subst es
  obtain ⟨c1, c2, -, c4⟩ := ha.carrier.2
  generalize a.carrier = k at c1 c2
  obtain ⟨w, j, _⟩ := k
  simp only [uncurry_apply_pair]
  refine spec_bind ((((loads_holds W _ h.facts.plan.1).2.2 _ r1 r2).2 w.deref j (by simpa [e1] using c1) (by
    rw [deref_val, c1.length_eq]; exact c2 ▸ c4.le)).1 me lt) fun fr' ef => ?_
  rw [← e1, show j.val = c.i from c2] at ef
  have l1 : d.log.val.length = rounds b.P + 1 := l1
  step as ⟨v1, ev1⟩
  have l2 : v1.val.length = (members (preparers b.P)).card := hl.2.1 v1 (ev1 ▸ List.getElem_mem _)
  step as ⟨v2, ev2⟩
  have eb : logOf ⟨d.log⟩ (step b.P p).round.val (rank b.P me.val) = bytes v2.val := by
    simp [logOf, ← hr, List.getElem?_eq_getElem (show (step b.P p).round.val < d.log.val.length by omega), ← ev1,
      List.getElem?_eq_getElem (show r.val < v1.val.length by omega), ev2, show (⟨d.log⟩ : alloc.vec.Vec _).val = d.log.val from rfl]
  have room := loadAt_room c.loads c4 (h := me.val) (sd ▸ bit)
  have lb : l.bytes.val = c.load.bytes := by rw [hld.2]
  have lv : v2.val.length = sentFirm b.P (step b.P p).round.val me.val := by rw [← g1 _ r1 r2, eb]; simp [bytes]
  rw [sentFirm, ← e1] at lv
  have := v2.property
  step as ⟨i1, ei⟩
  · unfold Carrier.load at lb; scalar_tac
  step as ⟨msg, em⟩
  · unfold Carrier.load at lb; scalar_tac
  have em : bytes msg.val = ((logOf ⟨d.log⟩ (step b.P p).round.val (rank b.P me.val)).drop (loadAt c.loads c.i me.val)).take c.load.bytes := by
    simp [em, eb, ei, ef, lb, bytes, List.slice, List.map_take, List.map_drop]
  have ey' := ey
  rw [vectorOf, ← em] at ey'
  refine spec_bind (packed_spec hld) fun pk hpk => ?_
  split
  · next t =>
    rw [if_pos (hpk.1 t)] at ey'
    obtain ⟨s, most, _, B, -⟩ := (carrier_kinds h.facts ha.lane.1 ha.carrier.1).2.2.resolve_right fun k => by
      obtain ⟨_, e⟩ := hpk.1 t; rw [k.2.1] at e; cases e
    refine spec_bind (take_vec W h.framed.terms hld (B.pointed (by have := h.framed.deg_bounds; omega)) msg) fun o ho => ?_
    obtain ⟨z, rfl, h1, h2, h3⟩ := ho y ey'
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine (spec_ok _).2 ⟨z, _, y, _, rfl, ey, .inr rfl, by rw [← rg, hld.fields.2.2.1]; exact h1, h2, fun k q ek => ?_,
      hld.fields.2.2.1 ▸ (ha.bundle.1 (hpk.1 t)).2.2⟩
    obtain ⟨n, en, rfl⟩ := h3 k q ek
    rw [← rg, en] at fr
    rcases fr with (r | r | r | r) | (r | r) | ⟨_, -, ⟨r, c⟩ | ⟨r, c⟩⟩ <;> cases r
    omega
  · next t =>
    rw [if_neg (mt hpk.2 t)] at ey'
    have sz := h.framed.sized ha.lane.1
    refine spec_bind (Batch.Proof.decode_spec W (deg b.P) _ _ msg sz.ring (by have := sz.count; rw [cap_eq] at this; omega)) fun o ho => ?_
    rw [ey'] at ho
    rcases Take.cases (o := some y) ho with ⟨-, k⟩ | ⟨z, _, rfl, k, hz⟩
    · cases k
    obtain rfl := Option.some.inj k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, _, y, 1, rfl, ey, .inl rfl, hz, decode_there ey', value_bits hz fr b22,
      (ha.bundle.2 (mt hpk.2 t)).1 ▸ ha.lane.2.1⟩

end Refine.SeedEngineFirm.Dispute
