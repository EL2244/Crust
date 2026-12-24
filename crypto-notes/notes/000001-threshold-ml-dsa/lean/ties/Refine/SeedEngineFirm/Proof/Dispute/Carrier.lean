import Refine.SeedEngineFirm.Proof.Dispute.Lists
/-! # The vector that carries a place -/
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

open Proof.Vectors in
theorem first_in_spec (s : Slice (Usize × Usize × Usize)) (p : Usize) :
    asks.first_in s p ⦃ r => r.map (·.val) = ((triples s.val).find? (·.1 = p.val)).map (·.2.2) ⦄ := by
  unfold asks.first_in asks.first_in_loop
  refine span_scan stepsSize _ (fun k => ((triples s.val).take k).find? (·.1 = p.val) = none) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e g
    have hi : i.val < s.val.length := by simpa using hi
    simp only [asks.first_in_loop.body, e, bind_tc_ok]
    step as ⟨a, a1, a2, ha⟩
    have t : (triples s.val)[i.val]'(by simpa using hi) = (a.val, a1.val, a2.val) := by rw [triples_get _ hi, ← ha]
    split
    · next c =>
      step as ⟨d, d1, d2, hd⟩
      refine .inr ⟨_, rfl, ?_⟩
      rw [← List.take_append_drop i.val (triples s.val), List.find?_append, g, List.drop_eq_getElem_cons (by simpa using hi), t]
      obtain ⟨-, -, rfl⟩ : a = d ∧ a1 = d1 ∧ a2 = d2 := by simpa using ha.trans hd.symm
      simp [c]
    · next c =>
      refine (spec_ok _).2 (.inl ⟨rfl, ?_⟩)
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.find?_append, g, t]
      simpa using fun k => c (UScalar.eq_of_val_eq k)
  · intro it it' e g
    simp only [asks.first_in_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at g
    exact (spec_ok _).2 ⟨_, rfl, by simp [g]⟩
/-- The first lane of place p in a vector that carries it. -/
def firstIn (p : ℕ) (l : Load) : Option ℕ := match l.carry with
  | .plain k => if k = p then some 0 else none
  | .packed s => (s.find? (·.1 = p)).map (·.2.2)
  | _ => none
theorem carrier_eq (P : Plan) (p : ℕ) : carrier P p = let l := loads P (step P p).round.val
    l.zipIdx.findSome? fun a => (firstIn p a.1).map fun f => ⟨l, a.2, f⟩ := by
  unfold carrier firstIn
  dsimp only
  congr 1
  funext a
  split <;> simp [*, Function.comp_def]
theorem first_lane_spec {a l} (h : IsLoad a l) (p : Usize) : asks.first_lane a p ⦃ r => r.map (·.val) = firstIn p.val l ⦄ := by
  unfold asks.first_lane
  rw [h.2, firstIn]
  cases a.carry with
  | Packed s => exact spec_mono (first_in_spec _ p) fun r e => by rw [e, deref_val]; rfl
  | Plain k =>
    dsimp only [carryOf]
    split
    · next c => simp [c]
    · next c => simpa using fun k => c (UScalar.eq_of_val_eq k)
  | _ => simp [carryOf]
def IsCarrier (a : alloc.vec.Vec program.firm.Load × Usize × Usize) (c : Carrier) : Prop :=
  List.Forall₂ IsLoad a.1.val c.loads ∧ a.2.1.val = c.i ∧ a.2.2.val = c.first ∧ c.i < c.loads.length
theorem round_facts {len} (h : Facts b len) {p} (hp : p < b.P.steps.val.length) :
    1 ≤ (step b.P p).round.val ∧ (step b.P p).round.val ≤ rounds b.P := ⟨(h.plan.1.steps p hp).2.2.2.1, (h.plan.1.steps p hp).2.2.2.2.1⟩
theorem IsCarrier.load {a c} (h : IsCarrier a c) : Batch.Proof.cell a.1 a.2.1 ⦃ x => IsLoad x c.load ⦄ := by
  obtain ⟨h1, h2, -, h3⟩ := h
  have hi : a.2.1.val < a.1.val.length := by rw [h1.length_eq, h2]; exact h3
  refine spec_mono (alloc.vec.Vec.index_usize_spec _ _ hi) fun x e => ?_
  rw [e, Carrier.load, getElem!_pos c.loads _ h3]
  simpa only [h2, List.get_eq_getElem] using (List.forall₂_iff_get.1 h1).2 a.2.1.val hi (h2 ▸ h3)
theorem carrier_spec (W : Words64) {len} (h : Facts b len) (p : Usize) (hp : p.val < b.P.steps.val.length) :
    asks.carrier b.P p ⦃ r => Option.Rel IsCarrier r (carrier b.P p.val) ⦄ := by
  obtain ⟨r1, r2⟩ := round_facts h hp
  unfold asks.carrier asks.carrier_loop
  refine spec_bind (step_at _ hp) fun s es => ?_
  subst es
  refine spec_bind ((loads_holds W _ h.plan.1).2.2 _ r1 r2).1 fun x hx => ?_
  rw [carrier_eq]
  dsimp only
  generalize loads b.P (step b.P p.val).round.val = l at hx
  have hl := hx.length_eq
  let g (a : Load × ℕ) : Option Carrier := (firstIn p.val a.1).map fun f => ⟨l, a.2, f⟩
  refine span_scan stepsSize _ (fun k => (l.zipIdx.take k).findSome? g = none) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e k
    have hi : i.val < l.length := by simpa [hl] using hi
    simp only [asks.carrier_loop.body, e, bind_tc_ok]
    refine spec_bind (IsCarrier.load (a := (x, i, i)) (c := ⟨l, i.val, i.val⟩) ⟨hx, rfl, rfl, hi⟩) fun a ha => ?_
    rw [Carrier.load, getElem!_pos l _ hi] at ha
    refine spec_bind (first_lane_spec ha p) fun o eo => ?_
    cases o with
    | none =>
      refine (spec_ok _).2 (.inl ⟨rfl, ?_⟩)
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.findSome?_append, k]
      simp [g, ← eo]
    | some f =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [← List.take_append_drop i.val l.zipIdx, List.findSome?_append, k, List.drop_eq_getElem_cons (by simpa using hi)]
      simp only [Option.none_or, List.getElem_zipIdx, List.findSome?_cons, ← eo, Option.map_some]
      exact .some ⟨hx, by simp, rfl, by simpa using hi⟩
  · intro it it' e k
    simp only [asks.carrier_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [hl])] at k
    exact (spec_ok _).2 ⟨_, rfl, by rw [k]; exact .none⟩

open Proof.Vectors in
/-- The vector is a bundle that holds the place, or the plain vector of the place. -/
theorem carrier_kinds {len} (h : Facts b len) {p c} (hp : p < b.P.steps.val.length) (hc : carrier b.P p = some c) :
    c.loads = loads b.P (step b.P p).round.val ∧ c.i < c.loads.length ∧
    ((∃ s most k, IsBundle b.P c.load s most ∧ (p, k, c.first) ∈ s) ∨ IsSingle b.P c.load p ∧ c.load.carry = .plain p ∧ c.first = 0) := by
  obtain ⟨r1, r2⟩ := round_facts h hp
  rw [carrier_eq] at hc
  obtain ⟨a, ha, e⟩ := List.exists_of_findSome?_eq_some hc
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨hi, e⟩ := List.mem_zipIdx' ha
  have el : Carrier.load ⟨loads b.P (step b.P p).round.val, a.2, f⟩ = a.1 := (getElem!_pos (loads b.P (step b.P p).round.val) _ hi).trans e.symm
  refine ⟨rfl, hi, ?_⟩
  rw [el]
  unfold firstIn at hf
  rcases load_cases (spaced h.plan.1) r1 r2 (e ▸ List.getElem_mem hi : a.1 ∈ _) with ⟨s, most, B⟩ | ⟨q, S⟩
  · rw [B.carry] at hf
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hf
    refine .inl ⟨s, most, t.2.1, B, ?_⟩
    rw [← show t.1 = p by simpa using List.find?_some ht]
    exact List.mem_of_find?_eq_some ht
  · split at hf
    · next k ek =>
      split at hf
      · next c =>
        have := S.places
        rw [Load.places, ek] at this
        obtain rfl : k = q := by simpa using congrArg (List.map (·.1)) this
        exact .inr ⟨c ▸ S, c ▸ ek, (Option.some.inj hf).symm⟩
      · cases hf
    · next s ek => exact (S.unpacked ⟨s, ek⟩).elim
    · cases hf
theorem upto_room {a m : ℕ} (h : 0 < m) : a ≤ m * upto a m ∧ upto a m ≤ a := ⟨le_mul_upto a h, upto_le a h⟩
/-- The count of pads of a plain vector. -/
def plainCount (P : Plan) (s : Step) : ℕ := match s.ring with
  | .Z n => units n.val * s.count.val
  | .L n => units n.val * 256 * s.count.val
  | ring => if classOf ring = 0 then size s else wordCount (deg P) s.ring s.count.val
open Proof.Vectors in
theorem plain_facts {P : Plan} {l p} (run : P.run = false) (S : IsSingle P l p) (e : l.carry = .plain p) :
    l.count = plainCount P (step P p) ∧ ∀ j, (step P p).kind ≠ .Input j ∧ (step P p).kind ≠ .Note j := by
  obtain ⟨-, -, w, rfl⟩ := S.place
  unfold single at e ⊢
  dsimp only at e ⊢
  split_ifs at e ⊢ with a b c
  · simp [run] at c
  · simp [run] at c
  · exact ⟨rfl, fun j => ⟨fun e => a ⟨j, .inl e⟩, fun e => a ⟨j, .inr e⟩⟩⟩
/-- What holds of the vector that carries a place. -/
theorem carrier_facts {len} (h : Facts b len) {p c} (hp : p < b.P.steps.val.length) (hc : carrier b.P p = some c) :
    c.loads = loads b.P (step b.P p).round.val ∧ c.load ∈ c.loads ∧ c.load.ring = (step b.P p).ring ∧ c.load.senders = (step b.P p).senders.val ∧
    0 < c.load.count ∧ (c.load.Packed ↔ (step b.P p).packed.isSome) ∧ (∀ i < (step b.P p).count.val, Padded b.P p i) := by
  obtain ⟨e, hi, k⟩ := carrier_kinds h hp hc
  have ok := h.plan.1.steps p hp
  have m := h.plan.1.toFramed.deg_bounds
  refine ⟨e, bang_mem hi, ?_⟩
  rcases k with ⟨s, most, k, B, mem⟩ | ⟨S, e, -⟩
  · obtain ⟨-, r, pk, -⟩ := B.places _ mem
    obtain ⟨k', ek, -⟩ := Option.map_eq_some_iff.1 pk
    obtain ⟨-, -, a, -, -, d⟩ := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k' ek
    refine ⟨r.symm, B.senders.trans a.symm, ?_, ⟨fun _ => by simp [ek], fun _ => ⟨s, B.carry⟩⟩, fun i hi => ⟨hp, hi, d.imp_right .inl⟩⟩
    have := upto_pos B.full.1 (show 0 < deg b.P by omega)
    have := B.full.1
    rw [B.count]
    rcases B.ring with (e | e | e) | ⟨n, e, -⟩ <;> rw [e] <;> simpa [wordCount]
  · obtain ⟨e1, e2⟩ := plain_facts h.plan.2.1 S e
    have cut := h.plan.1.span.2 _ (step_eq hp ▸ List.getElem_mem hp)
    refine ⟨S.ring, S.senders, ?_, ⟨fun k => (S.unpacked k).elim, fun k => by simp [S.place.2.1] at k⟩, fun i hi => ⟨hp, hi, ?_⟩⟩
    · have c0 : 0 < (step b.P p).count.val := ok.2.1
      have sz : size (step b.P p) = ringBytes (step b.P p).ring (step b.P p).count.val := by
        unfold Batch.size; split
        · exact (cut _ ‹_›).elim
        · rfl
      have ro := (h.plan.1.toFramed.sized hp).ring
      rw [e1, plainCount, sz]
      generalize (step b.P p).ring = r at ro
      cases r <;> simp [classOf, ringBytes, wordCount, units, upto, c0] <;> first | omega | (have := RingOk.bits (by first | exact .inl ro | exact .inr ro); omega)
    · have lo := (h.plan.2.2.2.2.2.places _ (step_eq hp ▸ List.getElem_mem hp)).2.2.1
      cases k : (step b.P p).kind
      exacts [((e2 _).1 k).elim, ((e2 _).2 k).elim, .inl rfl, .inr (.inl rfl), (lo _ k).elim, .inr (.inr rfl), (cut _ k).elim]

theorem grid (m : ℕ) {n : ℕ} (h : 0 < n) : (List.range (m * n)).map (fun j => (j / n, j % n)) = List.range m ×ˢ List.range n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.map_map]
    simp only [SProd.sprod, List.product, List.flatMap_append, List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    simp [Nat.mul_comm m n, Nat.mul_add_div h, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
/-- The lanes in one element of a bundle. -/
def eachOf (P : Plan) (ring : Ring) : ℕ := if ring = .Bit ∨ ∃ n, ring = .Z n then deg P else 1
theorem each_spec {P : Plan} (h : Valid P.terms) (ring : Ring) : asks.each P ring ⦃ r => r.val = eachOf P ring ⦄ := by
  unfold asks.each eachOf
  cases ring <;> simp only [bind_tc_ok, if_true, Bool.false_eq_true, if_false, spec_ok] <;>
    first | exact spec_bind (small_deg h) fun e k => (spec_ok _).2 (by simpa using k) | simp
open Proof.Vectors in
theorem entries_spec (W : Words64) {len} (h : Facts b len) {p c a} (hp : p < b.P.steps.val.length) (hc : carrier b.P p = some c)
    (ha : IsLoad a c.load) (e : Usize) (he : e.val < c.load.count ∨ ¬ c.load.Packed) : asks.entries b.P a e ⦃ r =>
      r.val.map (nats ·.val) = (entries b.P c.load e.val).map (fun x => [x.1, x.2.1, x.2.2.1, x.2.2.2]) ∧ r.val.length < 2 ^ 36 ∧
      ∀ x ∈ entries b.P c.load e.val, x.1 < b.P.terms.slots.val ∧ x.2.2.1 < b.P.steps.val.length ∧ x.2.2.2 < (step b.P x.2.2.1).count.val ∧
        (step b.P x.2.2.1).ring = c.load.ring ∧ c.load.slots.1 ≤ x.1 ∧ x.1 < c.load.slots.1 + c.load.slots.2 ∧
        x.2.1 < if c.load.ring = .Bit ∨ ∃ n, c.load.ring = .Z n then deg b.P else 1 ⦄ := by
  have M := umax W
  have cap := cap_eq
  have m := h.plan.1.toFramed.deg_bounds
  have ec : carryOf a.carry = c.load.carry := by rw [ha.2]
  have er : a.ring = c.load.ring := by rw [ha.2]
  have en : a.ask.count.val = c.load.count := by rw [ha.2]
  unfold asks.entries asks.entries_loop
  refine spec_bind (each_spec h.plan.1.terms _) fun n hn => ?_
  have n0 : 0 < n.val ∧ n.val ≤ 8 := by rw [hn, eachOf]; split <;> omega
  rcases (carrier_kinds h hp hc).2.2 with ⟨s, most, k, B, -⟩ | ⟨S, ep, -⟩
  swap
  · refine spec_bind (Pₘ := fun r => r.val = []) ?_ fun st es => ?_
    · unfold asks.places
      cases k : a.carry <;> simp only [k, ep, carryOf, reduceCtorEq] at ec <;> exact empty_spec _
    step as ⟨z, hz⟩
    refine index_loop _ (fun _ (o : alloc.vec.Vec (Array Usize 4#usize)) => o.val = []) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' o hi
      simp [hz, es] at hi
    · intro it it' o e g
      simp only [asks.entries_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp [g, entries, ep]⟩
  have he := he.resolve_right (not_not.2 ⟨s, B.carry⟩)
  have lc : c.load.count ≤ most := by
    rw [B.count]; rcases B.ring with (e | e | e) | ⟨n, e, -⟩ <;> rw [e] <;> simp [wordCount, upto_le most (show 0 < deg b.P by omega)]
  have := B.full.2
  have := B.length
  refine spec_bind (Pₘ := fun r => triples r.val = s) ?_ fun st es => ?_
  · unfold asks.places
    cases k : a.carry <;> simp only [k, B.carry, carryOf, reduceCtorEq, Carry.packed.injEq] at ec
    exact (spec_ok _).2 (by rw [deref_val]; exact ec)
  have ls : st.val.length = s.length := by rw [← es, triples_length]
  have b1 : st.val.length * n.val ≤ 2 ^ 32 * 8 := Nat.mul_le_mul (by omega) n0.2
  step as ⟨z, hz⟩
  let g (j : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := let a := s[j.1]!; let i := j.2 * c.load.count + e.val
    if a.2.2 ≤ i ∧ i < a.2.2 + (step b.P a.1).count.val then some (a.2.1, j.2, a.1, i - a.2.2) else none
  have all : entries b.P c.load e.val = ((List.range z.val).map fun j => (j / n.val, j % n.val)).filterMap g := by
    rw [hz, Slice.len_val, Slice.length, grid _ n0.1, entries, B.carry, ls, hn, er]
    simp only [SProd.sprod, List.product, List.filterMap_flatMap, List.filterMap_map]
    conv_lhs => rw [← List.map_id s, Proof.map_of_get (f := id) (g := fun i => s[i]!) rfl fun _ _ => rfl, List.flatMap_map]
    rfl
  refine index_loop _ (fun k (o : alloc.vec.Vec (Array Usize 4#usize)) => o.val.length ≤ k ∧ o.val.map (nats ·.val) =
    (((List.range k).map fun j => (j / n.val, j % n.val)).filterMap g).map fun x => [x.1, x.2.1, x.2.2.1, x.2.2.2]) _ _ _ _ (by simp)
    ⟨by simp, rfl⟩ ?_ ?_
  · rintro i it it' o hi ei ⟨g1, g2⟩
    have hi : i.val < st.val.length * n.val := by simpa [hz] using hi
    simp only [asks.entries_loop.body, ei, bind_tc_ok]
    step as ⟨i1, e1⟩
    have h1 : i1.val < st.val.length := e1 ▸ (Nat.div_lt_iff_lt_mul n0.1).2 hi
    refine spec_bind (Slice.index_usize_spec _ _ h1) ?_
    rintro ⟨pl, sl, fi⟩ et
    have et : s[i.val / n.val]! = (pl.val, sl.val, fi.val) := by
      rw [← es, ← e1, getElem!_pos _ _ (by simpa using h1), triples_get _ h1, ← et]
    obtain ⟨q1, -, -, -, -, q2⟩ := B.places _ (et ▸ bang_mem (by omega : i.val / n.val < s.length))
    step as ⟨j, ej⟩
    have : j.val < n.val := ej ▸ Nat.mod_lt _ n0.1
    have b2 : j.val * a.ask.count.val ≤ 8 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨x, ex⟩
    step as ⟨lane, el⟩
    have el : lane.val = i.val % n.val * c.load.count + e.val := by rw [el, ex, ej, en]
    rw [List.range_succ, List.map_append, List.filterMap_append, List.map_append, ← g2]
    simp only [List.map_singleton, List.filterMap_cons, List.filterMap_nil, g, et, ← el]
    split
    · next k1 =>
      have k1 : fi.val ≤ lane.val := k1
      refine spec_bind (step_at _ q1) fun t ek => ?_
      dsimp only at q2
      rw [← ek] at q2 ⊢
      step as ⟨y, ey⟩
      split
      · next k2 =>
        have k2 : lane.val < y.val := k2
        step as ⟨d, ed⟩
        step as ⟨o', eo⟩
        refine ⟨_, rfl, by rw [eo]; simpa using g1, ?_⟩
        rw [eo, if_pos ⟨k1, by omega⟩]
        simp [nats, ed, ej]
      · next k2 =>
        have k2 : ¬ lane.val < y.val := k2
        exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [if_neg (by omega)]; simp⟩
    · next k1 =>
      have k1 : ¬ fi.val ≤ lane.val := k1
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [if_neg (by omega)]; simp⟩
  · rintro it it' o ei ⟨g1, g2⟩
    simp only [asks.entries_loop.body, ei, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, all ▸ g2, by simp at hz; omega, fun x hx => ?_⟩
    rw [entries, B.carry] at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨q1, q2, -, q3, q4, -⟩ := B.places t ht
    have := B.slots
    dsimp only at hx
    split at hx
    · obtain rfl := Option.some.inj hx
      exact ⟨by dsimp only; omega, q1, by dsimp only; omega, q2, q3, q4, List.mem_range.1 hj⟩
    · cases hx

end Refine.SeedEngineFirm.Dispute
