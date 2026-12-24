import Refine.SeedEngineFirm.Proof.Dispute.Turns
import Refine.SeedEngineFirm.Proof.Dispute.StartCalls
import Refine.SeedEngineFirm.Proof.Plans.Offsets
/-! # Step 1 of the search -/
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

variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
variable {l : Slice walk.start.Blind} {c : Slice (alloc.vec.Vec (sums.Value T))} {z : List (List R)}

theorem rank_of_listed (P : Plan) {j : ℕ} (h : j < (listed (preparers P)).length) : rank P (listed (preparers P))[j] = j := by
  have s := listed_sorted (preparers P)
  have e : listed (preparers P % 2 ^ (listed (preparers P))[j]) = (listed (preparers P)).take j := by
    refine List.Pairwise.eq_of_mem_iff (listed_sorted _) (s.sublist (List.take_sublist ..)) fun i => ?_
    rw [mem_listed, Nat.testBit_mod_two_pow, List.mem_take_iff_getElem]
    refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_listed.2 ⟨h1, h2.2⟩)
      refine ⟨k, lt_min (by_contra fun n => ?_) hk, rfl⟩
      rcases (not_lt.1 n).eq_or_lt with rfl | n
      exacts [lt_irrefl _ h2.1, lt_asymm h2.1 (List.pairwise_iff_getElem.1 s j k h hk n)]
    · rintro ⟨k, hk, rfl⟩
      have m := mem_listed.1 (List.getElem_mem (show k < (listed (preparers P)).length by omega))
      exact ⟨m.1, by simp [m.2, List.pairwise_iff_getElem.1 s k j (by omega) h (by omega)]⟩
  rw [rank, ← listed_length, e]; simp [h.le]
theorem factors_at (ha : Idle C a v W) (j : Usize) (hj : j.val < (members (preparers v.P)).card) :
    Batch.Proof.cell a.factors j ⦃ f => C.Are f.deref.val (W.factors.getD j.val []) ∧ (W.factors.getD j.val []).length = v.P.terms.slots.val ⦄ := by
  have hf : AllAre C a.factors W.factors := ha.1.2.2.2.1
  have l1 : j.val < W.factors.length := ha.2.factors.1 ▸ hj
  have l2 : j.val < a.factors.val.length := hf.length_eq ▸ l1
  rw [List.getD_eq_getElem _ _ l1]
  exact spec_mono (alloc.vec.Vec.index_usize_spec _ j l2) fun f e =>
    ⟨by rw [deref_val, e]; exact (List.forall₂_iff_get.1 hf).2 _ l2 l1, ha.2.factors.2 _ (List.getElem_mem l1)⟩
theorem start_claims {n} (hc : AreClaims C (.replicate n True) c.val z) (j : Usize) (hj : j.val < z.length) :
    Slice.index_usize c j ⦃ q => Wholes C q.val (z.getD j.val []) n ∧ (z.getD j.val []).length = n ⦄ :=
  have l : j.val < c.val.length := hc.length_eq ▸ hj
  spec_mono (Slice.index_usize_spec c j l) fun _ e => ⟨e ▸ AreClaims.wholes hc l, by simpa using (AreClaims.at hc l).2.1⟩

theorem tally_facts (h : OnTest C I u v) : 1 ≤ rounds v.P ∧ 0 < (tallies v.P).length ∧ v.test < (ringsOf v.P 0).length ∧
    eachBytes ((ringsOf v.P 0).take v.test) + C.size True ≤ (tails v.P (rounds v.P)).1 := by
  have rv := h.facts.plan.2.2.2.1
  have r1 : 1 ≤ rounds v.P := by by_contra n; simp [revealIn, show rounds v.P = 0 by omega] at rv
  have lt : v.test < (ringsOf v.P 0).length := by simpa [ringsOf] using h.test.test.1
  have rt : (ringsOf v.P 0)[v.test] = C.whole := by
    rw [← h.test.test.2.1.ring, View.t, getElem!_pos (tallies v.P)[0]!.tests.val v.test h.test.test.1]; simp only [ringsOf, List.getElem_map]
  refine ⟨r1, ?_, lt, ?_⟩
  · rw [revealIn, if_neg (by omega)] at rv
    simpa using (List.mem_filter.1 (List.mem_of_getLast? rv)).1
  · have := (List.take_sublist (v.test + 1) ((ringsOf v.P 0).map (ringBytes · 1))).sum_le_sum (by simp)
    rw [← List.map_take, List.take_succ_eq_append_getElem lt, rt, List.map_append, List.sum_append] at this
    simp only [tails, rv, Dead.size, if_true, eachBytes]
    simp at this ⊢; omega
/-- The last message of rank j. -/
theorem last_message {P : Plan} {g : Slice (alloc.vec.Vec (alloc.vec.Vec U8))} (h : Full P ⟨g⟩) (r1 : 1 ≤ rounds P) (r j : Usize) (er : r.val = rounds P)
    (hj : j.val < (members (preparers P)).card) {β : Type} {k : alloc.vec.Vec U8 → Result β} {post}
    (hk : ∀ m, bytes m.val = logOf ⟨g⟩ (rounds P) j.val → (tails P (rounds P)).1 ≤ m.val.length → k m ⦃ post ⦄) :
    (do let q ← Slice.index_usize g r; let m ← Batch.Proof.cell q j; k m) ⦃ post ⦄ := by
  obtain ⟨g1, g2, g3⟩ := h
  have few := listed_length (preparers P)
  have lr : r.val < g.val.length := by rw [show g.val.length = _ from g1]; omega
  have lm : j.val < g.val[r.val].val.length := by rw [g2 _ (List.getElem_mem lr)]; exact hj
  have em : logOf ⟨g⟩ (rounds P) j.val = bytes g.val[r.val].val[j.val].val := by
    rw [← er, logOf, List.getD_eq_getElem (List.map _ _) _ (by simpa using lr), List.getD_eq_getElem _ _ (by simpa using lm)]; simp
  refine spec_bind (Slice.index_usize_spec g r lr) ?_
  rintro _ rfl
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ j lm) ?_
  rintro _ rfl
  refine hk _ em.symm ?_
  have := (g3 _ (List.getElem_mem (show j.val < _ by omega))).1 _ r1 le_rfl
  rw [rank_of_listed, em, sentFirm] at this
  simp [bytes] at this; omega
theorem false_starts_spec (h : Turn C I d v a W cache x y) (hl : l.val.map blindOf = blinds v.t)
    (hc : AreClaims C (.replicate (claimsOf v.t) True) c.val z) (hz : ByRank v.P z) : walk.start.Walk.false_starts I a d v.t l c ⦃ r => r.val =
      names (preparers v.P) fun j => ¬ (revealed C v (logOf ⟨d.log⟩) j = some ((z.getD j []).take (1 + tested v.t)).sum ∧ ∀ i < tested v.t,
        (v.t.levels.val = [] ∧ v.t.rows.val ≠ [] ∧ i = 0) ∨ termOf C v (W.factors.getD j []) (z.getD j []) i = cell z j (1 + i)) ⦄ := by
  have L := h.laws
  have lay := h.facts.plan.1
  have few := h.few
  have lc := hc.length_eq
  have tl := tested_le h.test.test.2.1
  have cl : 1 + tested v.t ≤ claimsOf v.t := Nat.le_add_right ..
  obtain ⟨r1, t0, lt, room⟩ := tally_facts h.toOnTest
  obtain ⟨r4, rok⟩ := Plans.ringsOf_ok lay t0
  have et : a.ask.test.val = v.test := (congrArg Ask.test h.idle.1.2.2.2.2.1).trans h.ok.ask.1
  obtain ⟨k1, k2, -⟩ := loads_holds h.words v.P lay
  unfold walk.start.Walk.false_starts walk.start.Walk.false_starts_loop
  rw [h.plan]
  refine spec_bind (rounds_spec _) fun r er => spec_bind (k1 0#usize t0) fun rs ers => ?_
  have lrs : a.ask.test.val ≤ rs.val.length := by rw [et, show rs.val = ringsOf v.P 0 from ers]; omega
  step as ⟨s, es⟩
  have es : s.val = (ringsOf v.P 0).take v.test := by simpa [ers, et] using es
  refine spec_bind (elements_spec h.words s (fun q m => rok q (List.mem_of_mem_take (es ▸ m))) (by rw [es]; simp; omega)) fun fr efr => ?_
  refine spec_bind (k2 r) ?_
  rintro ⟨tail, _⟩ e
  have etl : tail.val = (tails v.P (rounds v.P)).1 := by rw [← er, ← show _ = tails v.P r.val from e]
  rw [es] at efr
  refine index_loop _ (fun k (s : U32) => s.val = namesTo (preparers v.P) (fun j => ¬ (revealed C v (logOf ⟨d.log⟩) j =
    some ((z.getD j []).take (1 + tested v.t)).sum ∧ ∀ i < tested v.t, (v.t.levels.val = [] ∧ v.t.rows.val ≠ [] ∧ i = 0) ∨
      termOf C v (W.factors.getD j []) (z.getD j []) i = cell z j (1 + i))) k) _ _ _ _ (by simp) rfl ?_ ?_
  swap
  · intro it it' bad e hb
    simp only [walk.start.Walk.false_starts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb.trans (namesTo_all _ (by simp [lc, few, show z.length = _ from hz]))⟩
  intro j it it' bad hj e hb
  have hj : j.val < z.length := by simpa [lc] using hj
  have hj' : j.val < (members (preparers v.P)).card := hz ▸ hj
  simp only [walk.start.Walk.false_starts_loop.body, e, bind_tc_ok, L.rings.1, lift, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
  refine last_message h.log r1 r j er hj' fun m em len => ?_
  have top : m.val.length ≤ Usize.max := m.property
  refine spec_bind (Usize.sub_spec (by rw [vec_len_val]; omega)) fun i2 e3 => ?_
  have e3 : i2.val = m.val.length - tail.val := by simpa using e3.1
  refine spec_bind (Usize.add_spec (by omega)) fun first e4 => last_message h.log r1 r j er hj' fun m' em' _ => ?_
  have lm : m'.val.length = m.val.length := by simpa [bytes] using congrArg List.length (em'.trans em.symm)
  refine spec_bind (ringBytes_spec h.words _ _ L.shape.2.2.2.2.2.2.2.2.ok (by decide)) fun i3 e5 => ?_
  have e5 : i3.val = C.size True := e5.trans (if_pos trivial).symm
  refine spec_bind (Usize.add_spec (by omega)) fun i4 e6 => ?_
  refine spec_bind (Pₘ := fun y : Slice U8 => y.val.length = C.size True ∧ C.take True (bytes y.val) = revealed C v (logOf ⟨d.log⟩) j.val) ?_ fun entry e7 => ?_
  · step as ⟨y, ey⟩
    refine ⟨by rw [ey]; simp [List.slice]; omega, ?_⟩
    simp only [revealed, ← em', ey]
    simp [bytes, List.slice, e6, e4, e3, e5, etl, efr, lm, List.map_take, List.map_drop]
  refine spec_bind (factors_at h.idle j hj') fun f hf => spec_bind (start_claims hc j hj) fun q hq => ?_
  refine spec_bind (terms_of_spec h.toOnTest hl hf.1 hf.2 (a := q.deref) (by rw [deref_val]; exact hq.1) |> fun k => by rw [← h.plan]; exact k) fun ts hts => ?_
  refine spec_bind (start_claims hc j hj) fun q1 hq1 => ?_
  have um := umax h.words
  have lq := hq1.1.1
  refine spec_bind (Usize.add_spec (by rw [vec_len_val, hts.1]; simp; omega)) fun i6 e10 => ?_
  have e10 : i6.val = 1 + tested v.t := by rw [e10, vec_len_val, hts.1]; rfl
  refine spec_bind (Pₘ := fun y : Slice (sums.Value T) => Wholes C y.val (z.getD j.val []) (1 + tested v.t)) ?_ fun s5 h5 => ?_
  · step as ⟨y, ey⟩
    exact ⟨by simp [ey, e10]; omega, fun k hk => by simpa [ey] using hq1.1.2 k (by simp [ey] at hk; omega)⟩
  refine spec_bind (sums_to_spec L h5 (by rw [hq.2]; exact cl) entry e7.1) fun b1 h1 => spec_bind (start_claims hc j hj) fun q2 hq2 => ?_
  refine spec_bind (same_terms_spec h.words L v.t (s := ts.deref) (by rw [deref_val]; exact hts) (a := q2.deref) (by rw [deref_val]; exact hq2.1)
    (by omega) (by omega)) fun b2 h2 => spec_bind (listed_at h.idle.all j (by omega)) fun i8 e12 => ?_
  refine spec_bind (mark (by omega) _ ?_ i8 e12 bad hb) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
  rw [decide_eq_true_eq, Bool.and_eq_true, h1, h2, e7.2]; rfl
theorem unfit_blind_spec (h : OnTest C I u v) (ha : Idle C a v W) (hl : l.val.map blindOf = blinds v.t)
    (hc : AreClaims C (.replicate (claimsOf v.t) True) c.val z) (hz : ByRank v.P z) (i : Usize) : walk.start.Walk.unfit_blind I a l i c ⦃ r =>
      r.map blindOf = (blinds v.t).find? fun b => b.tested = i.val ∧ ¬ Fits C v (column z b.place) ⦄ := by
  have ll : l.val.length = (blinds v.t).length := by simp [← hl]
  unfold walk.start.Walk.unfit_blind walk.start.Walk.unfit_blind_loop
  refine loop.spec_decr_nat (fun it : Span => l.val.length - it.start.val) (fun it => it.end = l.len ∧ it.start.val ≤ l.val.length ∧
    ((blinds v.t).take it.start.val).find? (fun b => b.tested = i.val ∧ ¬ Fits C v (column z b.place)) = none) _ _ _ ?_ ⟨rfl, by simp, by simp⟩
  rintro it ⟨h1, h2, h3⟩
  unfold walk.start.Walk.unfit_blind_loop.body
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  split at e1
  · next k =>
    obtain ⟨rfl, e1⟩ := e1
    have k : it.start.val < l.val.length := by scalar_tac
    obtain ⟨kb, eb⟩ := blind_at hl it.start k
    have b1 := (blinds_ok h.test.test.2.1 (List.getElem_mem kb)).1
    have go : ¬ ((blinds v.t)[it.start.val].tested = i.val ∧ ¬ Fits C v (column z (blinds v.t)[it.start.val].place)) →
        ((blinds v.t).take it'.start.val).find? (fun b => b.tested = i.val ∧ ¬ Fits C v (column z b.place)) = none := fun n => by
      rw [e1, find_take kb, h3, if_neg (by simpa using n)]; rfl
    step as ⟨q, eq⟩
    rw [← eq] at eb
    rw [← eb] at b1 go
    split
    swap; · next g => exact (spec_ok _).2 ⟨e2, by omega, go fun n => g (UScalar.eq_of_val_eq n.1), by omega⟩
    next g =>
    step as ⟨q', eq'⟩
    rw [← eq] at eq'
    subst eq'
    refine spec_bind (column_spec hc q'.at (by rw [List.length_replicate]; exact b1)) fun w hw => spec_bind (fits_spec h ha (x := w.deref) (by simpa using hw)
      (by simpa [ByRank, column_length] using hz)) fun f hf => ?_
    split
    · next t => exact (spec_ok _).2 ⟨e2, by omega, go fun n => n.2 (hf.1 t), by omega⟩
    next t =>
    step as ⟨q2, e2'⟩
    rw [← List.take_append_drop (it.start.val + 1) (blinds v.t), List.find?_append, find_take kb, h3, ← eb,
      if_pos (by simpa [blindOf, g] using mt hf.2 t), e2', ← eq]
    rfl
  · next k =>
    obtain ⟨rfl, -⟩ := e1
    exact (spec_ok _).2 (by rw [List.take_of_length_le (by scalar_tac)] at h3; exact h3.symm)
theorem blind_spec (h : OnTest C I u v) (ha : Idle C a v W) (hl : l.val.map blindOf = blinds v.t)
    (hc : AreClaims C (.replicate (claimsOf v.t) True) c.val z) (hz : ByRank v.P z) (i : Usize) : walk.start.Walk.blind I a l i c ⦃ r =>
      Idle C r v { W with factors := W.factors.mapIdx fun j f => f.mapIdx fun s x =>
        ((blinds v.t).find? fun b => b.tested = i.val ∧ b.slot = s).elim 0 fun b => x * cell z j b.place } ⦄ := by
  have lc := hc.length_eq
  have lw : W.factors.length = z.length := ha.2.factors.1.trans hz.symm
  let G (j : ℕ) (f : List R) := f.mapIdx fun s x => ((blinds v.t).find? fun b => b.tested = i.val ∧ b.slot = s).elim 0 fun b => x * cell z j b.place
  have idle : ∀ k {r : walk.Walk T}, r = { a with factors := r.factors } → AllAre C r.factors (W.factors.mapIdx fun j f => if j < k then G j f else f) →
      Idle C r v { W with factors := W.factors.mapIdx fun j f => if j < k then G j f else f } := fun k r e hf => by
    rw [e]
    refine ⟨⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, hf, ha.1.2.2.2.2⟩, ⟨by simpa [ByRank] using ha.2.factors.1, fun f m => ?_⟩, ha.2.ask, trivial⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 m
    have := ha.2.factors.2 _ (List.getElem_mem hj)
    split <;> simpa [G] using this
  unfold walk.start.Walk.blind walk.start.Walk.blind_loop
  refine index_loop _ (fun k (r : walk.Walk T) => r = { a with factors := r.factors } ∧
    AllAre C r.factors (W.factors.mapIdx fun j f => if j < k then G j f else f)) _ _ _ _ (by simp) ⟨rfl, by
      rw [show (W.factors.mapIdx fun j f => if j < (0#usize).val then G j f else f) = W.factors from List.ext_getElem (by simp) fun _ _ _ => by simp]
      exact ha.1.2.2.2.1⟩ ?_ ?_
  · rintro k it it' r hk e ⟨er, hr⟩
    have hk : k.val < z.length := by simpa [lc] using hk
    have lr : r.factors.val.length = z.length := by simpa [lw] using hr.length_eq
    simp only [walk.start.Walk.blind_loop.body, e, bind_tc_ok]
    refine spec_bind (factors_at (idle _ er hr) k (hz ▸ hk)) fun f hf => spec_bind (start_claims hc k hk) fun q hq => ?_
    refine spec_bind (with_blinds_spec h hl i hf.1 hf.2 (a := q.deref) (by simpa using hq.1)) fun w hw => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by rw [er], List.forall₂_iff_get.2 ⟨by simp [eb, lr, lw], fun j h1 h2 => ?_⟩⟩
    have jz : j < z.length := by simpa [lw] using h2
    simp only [eb, alloc.vec.Vec.set_val_eq, List.get_eq_getElem, List.getElem_set, List.getElem_mapIdx]
    split
    · next ej =>
      subst ej
      rw [List.getD_eq_getElem _ _ (by simp; omega)] at hw
      simpa [G, cell] using hw
    · next ej => simpa [show (j < k.val + 1) = (j < k.val) from propext (by omega)] using (List.forall₂_iff_get.1 hr).2 j (by omega) (by simp; omega)
  · rintro it it' r e ⟨er, hr⟩
    simp only [walk.start.Walk.blind_loop.body, e, bind_tc_ok]
    have : (W.factors.mapIdx fun j f => if j < c.len.val then G j f else f) = W.factors.mapIdx G :=
      List.ext_getElem (by simp) fun j h1 _ => by simp [show j < c.val.length by simp at h1; omega]
    exact (spec_ok _).2 ⟨_, rfl, this ▸ idle _ er hr⟩
theorem by_slot_ranks (hz : ByRank v.P z) (i : ℕ) : ∀ q ∈ bySlot v z i, ByRank v.P q := fun q m => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 m
  cases ((blinds v.t).find? fun b => b.tested = i ∧ b.slot = s).bind (·.part) <;> simpa [ByRank, column_length] using hz
theorem after_start_spec (h : OnTest C I u v) (ha : Idle C a v W) (hca : IsCache cache v.toSeen) (hl : l.val.map blindOf = blinds v.t)
    (hc : AreClaims C (.replicate (claimsOf v.t) True) c.val z) (hz : ByRank v.P z) (i : Usize) (hi : i.val < tested v.t) :
    walk.start.Walk.after_start I a v.t v.P.terms.slots l i c ⦃ r a' => Moves C v (
      if v.t.gap.val ≠ [] ∧ i.val = tested v.t - 1 then put W (preparers v.P) 6 [] (.ties (bySlot v z i.val))
      else if v.t.levels.val ≠ [] then put W (preparers v.P) 1 [] (.levels
        ((List.range v.t.lasts.val.length).map fun k => column z (1 + tested v.t + 2 * k)) (bySlot v z v.t.lasts.val.length))
      else onRows v { W with factors := W.factors.mapIdx fun j f => f.mapIdx fun s x =>
        ((blinds v.t).find? fun b => b.tested = i.val ∧ b.slot = s).elim 0 fun b => x * cell z j b.place } 0 (rows v).length (column z (1 + i.val))) r a' cache ⦄ := by
  have um := umax h.words
  have ht := h.test.test.2.1
  have tl := tested_le ht
  have cl : 1 + tested v.t ≤ claimsOf v.t := Nat.le_add_right ..
  have five : nats (Array.repeat 5#usize 0#usize).val = [] ++ .replicate (5 - ([] : List ℕ).length) 0 := by simp [nats]
  unfold walk.start.Walk.after_start
  refine spec_bind (tested_spec h.words ht) fun n en => ?_
  rw [if_neg (by scalar_tac)]
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  step as ⟨j, ej⟩
  split
  · next k =>
    have k : v.t.gap.val ≠ [] ∧ i.val = tested v.t - 1 := by simpa [UScalar.eq_equiv, ej, en] using k
    rw [if_pos k]
    exact spec_bind (by_slot_spec h hl hc i) fun p hp => spec_bind (everyone_spec ha.all) fun U eU => put_spec ha hca U _ _ eU kinds.2.2.2.2.2.2.1 five hp
      (ha.ok (by simp) (Nat.and_self _) ⟨rfl, k.1, by simp [bySlot], by_slot_ranks hz _⟩)
  next k =>
  have k : ¬ (v.t.gap.val ≠ [] ∧ i.val = tested v.t - 1) := by simpa [UScalar.eq_equiv, ej, en] using k
  rw [if_neg k]
  split
  · next e =>
    have e : v.t.levels.val = [] := by simpa using e
    rw [if_neg (not_not.2 e)]
    have r0 : v.t.rows.val ≠ [] := fun r => by
      have := ht.lasts.2.1 (List.eq_nil_of_length_eq_zero (by rw [← ht.levels.1, e]; rfl))
      by_cases g : v.t.gap.val = [] <;> simp [tested, r, this, g] at hi k; omega
    have o0 := List.length_pos_iff.2 (h.test.parts.1 r0)
    have p0 : 0 < (rows v).length := List.length_pos_of_mem (a := (0, 0)) (List.mem_flatMap.2 ⟨((Slots.order v.t)[0], 0),
      List.mem_zipIdx_iff_getElem?.2 (by simp), List.mem_map.2 ⟨0, List.mem_range.2 (ht.lines _ (List.getElem_mem o0)).1, rfl⟩⟩)
    refine spec_bind (blind_spec h ha hl hc hz i) fun a1 h1 => spec_bind (rows_len h h1.1.1) fun len el => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (column_spec hc i2 (by simp; omega)) fun q hq => ?_
    have := rows_move h h1 hca 0#usize len (by simpa [el] using p0) el.le hq (by simpa [ByRank, column_length] using hz)
    simpa only [el, e2, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl] using this
  next e =>
  have e : v.t.levels.val ≠ [] := by simpa using e
  rw [if_pos e]
  refine spec_bind (lefts_spec ht hl hc) fun p hp => spec_bind (by_slot_spec h hl hc _) fun q hq => spec_bind (everyone_spec ha.all) fun U eU => ?_
  refine put_spec ha hca U _ _ eU kinds.2.1 five ⟨hp, by simpa using hq⟩ (ha.ok (by simp) (Nat.and_self _) ⟨rfl, e, by simp, by simp [bySlot], fun w m => ?_⟩)
  rcases List.mem_append.1 m with m | m
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
    simpa [ByRank, column_length] using hz
  · exact by_slot_ranks hz _ w m

theorem start_step [X : Ext] {aes} (A : Aes X aes) (h : Turn C I d v a W cache x y) (ho : IsOuter J o v.toSeen) (hw : W.wait = .start) :
    walk.start.Walk.start I J a d cache o v.t x ⦃ r a' c => Moves C v (start C v W (revealed C v (logOf ⟨d.log⟩)) y) (either r) a' c ⦄ := by
  have L := h.laws
  have ht := h.test.test.2.1
  have ha := h.idle
  have tl := tested_le ht
  have cl : 1 + tested v.t ≤ claimsOf v.t := Nat.le_add_right ..
  have all : W.asked = preparers v.P := by simpa [hw] using h.ok.wait
  unfold walk.start.Walk.start start reading naming
  refine spec_bind (blinds_spec h.words ht) ?_
  rintro ⟨l, count⟩ ⟨hl, ec⟩
  refine spec_bind (tested_spec h.words ht) fun n en => ?_
  simp only [L.rings.1, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind h.base fun base hb => spec_bind (fromElem_spec _ true rfl count) fun f ef => ?_
  refine spec_bind (read_spec h.toOnTest ha hb h.answers.1 h.answers.2 f.deref (forms := .replicate (claimsOf v.t) True)
    (by rw [deref_val, ef, ec]; exact List.forall₂_iff_get.2 ⟨by simp, fun _ _ _ => by simp⟩)) fun r hr => ?_
  rw [show 1 + tested v.t + ((blinds v.t).map fun b => if b.part = none then 1 else 2).sum = claimsOf v.t from rfl]
  cases r with
  | Err e =>
    obtain ⟨k, U, rfl, eU⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_neg k,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 (ha.stop h.cache eU)
  | Ok val =>
  obtain ⟨k, hc⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos k]
  have hz : ByRank v.P (y.map fun q => (C.takeAll (.replicate (claimsOf v.t) True) q).getD []) := by simpa [ByRank, all] using h.answers.2
  generalize (y.map fun q => (C.takeAll (.replicate (claimsOf v.t) True) q).getD []) = z at hc hz ⊢
  replace hl : l.deref.val.map blindOf = blinds v.t := by simpa using hl
  replace hc : AreClaims C (.replicate (claimsOf v.t) True) val.deref.val z := by simpa using hc
  refine spec_bind (false_starts_spec h hl hc hz) fun U eU => spec_bind (named_spec U) ?_
  rintro _ rfl
  rw [← eU]
  by_cases k : U.val = 0
  swap
  · simp only [if_neg k, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 (ha.stop h.cache rfl)
  simp only [if_pos k, bind_tc_ok]
  refine spec_bind (column_spec hc 0#usize (by simp; omega)) fun q hq => spec_bind (total_spec L (x := q.deref) (by simpa using hq)) fun s hs => ?_
  refine spec_bind (L.is_zero _ hs.1) fun e he => ?_
  rw [hs.2] at he
  split
  swap
  · next t =>
    rw [if_pos (mt he.2 t)]
    refine spec_bind (words_spec L hc (by omega) (hz ▸ members_le _)) fun w hw' => (spec_bind (Pₘ := fun p => p = (.Accounts (.Word C.whole) w,
      { a with wait := .Over })) ((spec_ok _).2 rfl) ?_)
    rintro _ rfl
    exact (spec_ok _).2 ⟨⟨rfl, hw'⟩, ⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1, ha.1.2.2.2.2.1, ha.1.2.2.2.2.2.1, trivial⟩, ha.2, h.cache⟩
  next t =>
  rw [if_neg (not_not.2 (he.1 t))]
  refine spec_bind (first_open_spec h.words L hc n (by omega) (by omega)) fun i ei => ?_
  refine spec_bind (unfit_blind_spec h.toOnTest ha hl hc hz i) fun g eg => ?_
  rw [en] at ei
  cases e1 : firstOf (tested v.t) fun i => (column z (1 + i)).sum ≠ 0 with
  | none =>
    rw [e1, Option.getD_none] at ei
    obtain rfl : g = none := Option.map_eq_none_iff.1 (eg.trans (List.find?_eq_none.2 fun b m => by
      have := (blinds_ok ht m).2.2.1
      simp only [decide_eq_true_eq]; omega))
    unfold walk.start.Walk.after_start
    simp only [bind_assoc]
    refine spec_bind (tested_spec h.words ht) fun n' en' => ?_
    rw [if_pos (by scalar_tac), bind_tc_ok]
    exact (spec_ok _).2 (ha.stuck h.cache)
  | some j =>
  obtain rfl : i.val = j := by simpa [e1] using ei
  have hi : i.val < tested v.t := List.mem_range.1 (List.mem_of_find?_eq_some e1)
  simp only [Option.elim_some, ← eg]
  cases g with
  | none =>
    simp only [Option.map_none, h.plan]
    exact spec_bind (after_start_spec h.toOnTest ha h.cache hl hc hz i hi) fun ⟨_, _⟩ hm => (spec_ok _).2 hm
  | some b =>
    obtain ⟨b1, -, -, -, w⟩ := blinds_ok ht (List.mem_of_find?_eq_some eg.symm)
    have w : IsWire v.P b.wire.val C.whole 1 := w
    refine spec_bind (descend_move A h.toOnTest ha h.cache ho (.Lane b.wire 0#usize) ⟨w.1, by simp [w.2.2], by rw [w.2.1]; rfl⟩ hc hz b.at (by rw [List.length_replicate]; exact b1)
      ⟨fun _ => by rw [atOf, WholeAt, w.2.1]; exact L.shape.2.2.2.2.2.2.2.1, fun _ => by rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact b1)]; simp⟩) ?_
    exact fun ⟨_, _, _⟩ hm => (spec_ok _).2 hm

end Refine.SeedEngineFirm.Dispute
