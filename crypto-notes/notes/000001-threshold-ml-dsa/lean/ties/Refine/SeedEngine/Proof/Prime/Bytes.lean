import Refine.SeedEngine.Proof.Prime.Words
import Refine.SeedEngine.Proof.Wide
/-! # Draws and byte forms modulo P -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Pads Take ControlFlow
open Refine.Mldsa (Gives read)

theorem drawP_spec {t i x j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : belowWide t i = some (x, j)) :
    prime.draw st ⦃ r st' => r.val = x ∧ Gives st' t j ⦄ := by
  unfold prime.draw prime.draw_loop
  refine spec_bind (ghost_loop _ (fun g (z : mldsa.keccak.Stream × Array U8 8#usize × Bool) =>
      if z.2.2 then g = 0 ∧ Gives z.1 t j ∧ number (bytes z.2.1.val) % wideP = x
      else ∃ a, g = j - a + 1 ∧ Gives z.1 t a ∧ belowWide t a = some (x, j))
    (fun r => Gives r.1 t j ∧ number (bytes r.2.val) % wideP = x) ?_ (j - i + 1) _ ⟨i, rfl, h, e⟩) ?_
  · rintro g ⟨s, b, good⟩ hI
    unfold prime.draw_loop.body
    cases good
    · obtain ⟨a, rfl, h1, h2⟩ := hI
      dsimp only at h1
      simp only [Bool.false_eq_true, if_false, Array.to_slice_mut, lift, bind_tc_ok]
      step as ⟨s2, y, l1, e1, g1⟩
      have l8 : b.to_slice.val.length = 8 := by simp
      rw [l8] at l1 e1 g1
      step with fitsPrime_spec as ⟨c, hc⟩
      have eb : bytes (b.from_slice y).val = read t a 8 := by rw [Array.from_slice_val _ _ l1, e1]
      rw [u64_from_le, eb] at hc
      have far := (belowWide_far h2).2
      cases c
      · rw [belowWide_later (mt hc.2 (by simp))] at h2
        exact .inl ⟨_, j - (a + 8) + 1, rfl, by omega, a + 8, rfl, g1, h2⟩
      · rw [belowWide_now (hc.1 rfl)] at h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
        exact .inl ⟨_, 0, rfl, by omega, rfl, g1, by rw [eb]⟩
    · exact (spec_ok _).2 (.inr ⟨_, rfl, hI.2⟩)
  · rintro ⟨s, b⟩ ⟨h1, h2⟩
    simp only [lift, bind_tc_ok]
    have e : (UScalar.cast .U128 (core.num.U64.from_le_bytes b)).val = number (bytes b.val) := by rw [U64.cast_U128_val_eq, u64_from_le]
    have : (core.num.U64.from_le_bytes b).val < 2 ^ 64 := (core.num.U64.from_le_bytes b).hBounds
    step with reduceP_spec (UScalar.cast .U128 (core.num.U64.from_le_bytes b)) (by rw [U64.cast_U128_val_eq]; omega) as ⟨r, hr⟩
    exact ⟨by rw [hr, e, h2], h1⟩
theorem manyWide_lt {t n i l j} (e : manyBelowWide t n i = some (l, j)) : ∀ x ∈ l, x < wideP := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    obtain ⟨x, k, l', rfl, e1, e2⟩ := manyWide_cons e
    exact List.forall_mem_cons.2 ⟨(belowWide_far e1).1, ih e2⟩
theorem drawSix_spec {t i l j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : manyBelowWide t 6 i = some (l, j)) :
    prime.Six.draw st ⦃ r st' => nats r.val = l ∧ RedP r.val ∧ Gives st' t j ⦄ := by
  have lt := manyWide_lt e
  obtain ⟨x0, k0, _, rfl, a0, e⟩ := manyWide_cons e
  obtain ⟨x1, k1, _, rfl, a1, e⟩ := manyWide_cons e
  obtain ⟨x2, k2, _, rfl, a2, e⟩ := manyWide_cons e
  obtain ⟨x3, k3, _, rfl, a3, e⟩ := manyWide_cons e
  obtain ⟨x4, k4, _, rfl, a4, e⟩ := manyWide_cons e
  obtain ⟨x5, k5, _, rfl, a5, e⟩ := manyWide_cons e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  unfold prime.Six.draw
  step with drawP_spec st h a0 as ⟨y0, s0, e0, g0⟩
  step with drawP_spec s0 g0 a1 as ⟨y1, s1, e1, g1⟩
  step with drawP_spec s1 g1 a2 as ⟨y2, s2, e2, g2⟩
  step with drawP_spec s2 g2 a3 as ⟨y3, s3, e3, g3⟩
  step with drawP_spec s3 g3 a4 as ⟨y4, s4, e4, g4⟩
  step with drawP_spec s4 g4 a5 as ⟨y5, s5, e5, g5⟩
  have e : nats (Array.make 6#usize [y0, y1, y2, y3, y4, y5]).val = [x0, x1, x2, x3, x4, x5] := by
    simp [nats, Array.make, e0, e1, e2, e3, e4, e5]
  exact ⟨e, redP_of_nats (e ▸ lt), g5⟩
/-- The same, read as an element. -/
theorem drawSix {t i l j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : manyBelowWide t 6 i = some (l, j)) :
    prime.Six.draw st ⦃ r st' => IsSix r (sixFrom l) ∧ Gives st' t j ⦄ :=
  spec_mono (drawSix_spec st h e) fun ⟨r, _⟩ ⟨a, b, c⟩ => ⟨⟨b, by rw [elSix_eq, a]⟩, c⟩
theorem drawsP_holds : DrawsP := fun st _ _ h => ⟨fun _ _ => drawP_spec st h, fun _ _ => drawSix_spec st h⟩

@[step] theorem ofSix_spec (v : Slice U64) (h : 6 ≤ v.val.length) : prime.Six.of v ⦃ r => r.val = v.val.take 6 ⦄ := by
  unfold prime.Six.of
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨a5, e5⟩
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < 6 := by simpa using h1
  interval_cases i <;> simp [Array.make, *]
@[step] theorem elementsP_spec (v : Slice U64) :
    prime.elements v ⦃ r => r.val.map (·.val) = (List.range (v.val.length / 6)).map fun i => (v.val.drop (6 * i)).take 6 ⦄ := by
  unfold prime.elements
  have := v.property
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  have hm : m.val = v.val.length / 6 := by simpa using hm
  unfold prime.elements_loop
  refine index_loop _ (fun k r => r.val.map (·.val) = (List.range k).map fun i => (v.val.drop (6 * i)).take 6) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s hi e hs
    have ls : s.val.length = i.val := by simpa using congrArg List.length hs
    simp only [prime.elements_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨t, ht, ht'⟩
    step with ofSix_spec t (by rw [ht, List.length_drop]; omega) as ⟨x, hx⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, List.map_append, hs, List.range_succ, List.map_append]; simp [hx, ht, ha]⟩
  · intro it it' s e hs
    simp [prime.elements_loop.body, e, hs, hm]

theorem bytesSix_val : prime.Six.BYTES.val = 37 := by simp [prime.Six.BYTES]
theorem unpackP_length {n b l} (h : unpackP n b = some l) : l.length = n := unpack_length (Option.filter_eq_some_iff.1 h).1
theorem unpackP_lt {n b l} (h : unpackP n b = some l) : ∀ x ∈ l, x < wideP := by simpa using (Option.filter_eq_some_iff.1 h).2
theorem map_mod_P {l : List U64} (h : RedP l) : (nats l).map (· % 2 ^ (49#usize).val) = nats l := by
  conv_rhs => rw [← List.map_id (nats l)]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt ((natsP_lt h x hx).trans (by decide))

variable (W : Words64)
include W
@[step] theorem takeP_spec (b : Slice U8) (count : Usize) (h : count.val < 2 ^ 56) :
    prime.take b count ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP count.val (bytes b.val))) ⦄ := by
  unfold prime.take
  step with take_wide_spec W b count 49#usize h (by simp) as ⟨r, hr⟩
  have hr : Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpack 49 count.val (bytes b.val))) := hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
    refine (spec_ok _).2 (refuse ?_)
    rw [unpackP, e]; rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hl : v.val.length = count.val := by rw [← unpack_length e, ← hv, nats_length]
    apply spec_bind (Pₘ := fun o => o = true ↔ ∀ x ∈ l, x < wideP)
    · unfold prime.take_loop
      refine spec_mono (all_loop _ (fun i => (v.val[i]!).val < wideP) _ _ _ (by simp) ?_ ?_) fun o ho => ?_
      · intro i it it' x _ hi e
        simp only [prime.take_loop.body, e, bind_tc_ok]
        step as ⟨y, hy⟩
        step with primeP_spec as ⟨p, hp⟩
        refine ⟨_, rfl, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_iff, getElem!_pos v.val i.val (by omega), ← hy, ← hp]; rfl
      · intro it it' x e
        simp [prime.take_loop.body, e]
      · rw [ho, ← hv]
        exact ⟨fun c => natsP_lt (redP_of fun i hi => c.2 i (by simp) (hl ▸ hi)), fun c => ⟨rfl, fun i _ _ => redP_get (redP_of_nats c) i⟩⟩
    intro o ho
    split
    · refine (spec_ok _).2 (accept ?_ hv)
      rw [unpackP, e, Option.filter_some, if_pos]
      simp_all
    · refine (spec_ok _).2 (refuse ?_)
      rw [unpackP, e, Option.filter_some, if_neg]
      simp_all
@[step] theorem decodeSix_spec (b : Slice U8) :
    prime.Six.decode b ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackP 6 (bytes b.val))) ⦄ := by
  unfold prime.Six.decode
  step with takeP_spec W b 6#usize (by simp) as ⟨r, hr⟩
  have hr : Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP 6 (bytes b.val))) := hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (refuse e)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hl : v.val.length = 6 := by rw [← unpackP_length e, ← hv, nats_length]
    step with ofSix_spec v.deref (by simp [hl]) as ⟨a, ha⟩
    refine accept e ?_
    rw [ha, deref_val, List.take_of_length_le hl.le, hv]
@[step] theorem take_ringP_spec (b : Slice U8) (whole : Bool) (count : Usize) (h : count.val < 2 ^ 56) :
    prime.take_ring b whole count ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackPrimes whole count.val (bytes b.val))) ⦄ := by
  unfold prime.take_ring unpackPrimes
  have := usize_max W
  have hd := bytesSix_val
  split
  swap
  · exact takeP_spec W b count h
  step as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (refuse (if_neg fun c => by simp only [bytes_length] at c; scalar_tac))
  have hl : b.val.length = 37 * count.val := by scalar_tac
  step as ⟨m, hm⟩
  rw [if_pos (by simpa using hl)]
  unfold prime.take_ring_loop
  refine span_loop stepsSize _ (fun i v => v.val.length = 6 * i ∧ ∃ ls,
    ((List.range i).mapM fun i => unpackP 6 (((bytes b.val).drop (37 * i)).take 37)) = some ls ∧ nats v.val = ls.flatten) _ _ _ _
    ⟨by simp [alloc.vec.Vec.with_capacity], [], rfl, by simp [alloc.vec.Vec.with_capacity, nats]⟩ ?_ ?_
  · rintro i it it' v - hi e ⟨h1, ls, h2, h3⟩
    simp only [prime.take_ring_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨z, hz⟩
    rw [hd] at ha hz
    step as ⟨s, hs⟩
    step with takeP_spec W s 6#usize (by simp) as ⟨r, hr⟩
    have hr : Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP 6 (bytes s.val))) := hr
    rw [hs, List.slice, bytes_take, bytes_drop, ha, show z.val - 37 * i.val = 37 by omega] at hr
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, l, rfl, e, hw⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, refuse ?_⟩)
      rw [mapM_none _ _ (List.mem_range.2 hi) e]; rfl
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have hwl : w.val.length = 6 := by rw [← unpackP_length e, ← hw, nats_length]
      step with extend_spec' core.clone.CloneU64 (fun _ => rfl) v (alloc.vec.Vec.deref w) (by rw [deref_val]; omega) as ⟨v1, hv1⟩
      refine .inl ⟨_, rfl, by rw [hv1, List.length_append, deref_val]; omega, ls ++ [l], ?_, ?_⟩
      · rw [List.range_succ, List.mapM_append, h2]; simp [e]
      · rw [hv1, nats_append, deref_val, h3, hw]; simp
  · rintro it it' v e ⟨-, ls, h2, h3⟩
    simp only [prime.take_ring_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, accept (b := ls.flatten) ?_ h3⟩
    rw [show max (0#usize).val count.val = count.val by simp] at h2
    rw [h2]; rfl
/-- put_wide on residues. -/
theorem putP_spec (out : alloc.vec.Vec U8) (values : Slice U64) (ho : out.val.length < 2 ^ 60) (h : values.val.length < 2 ^ 56)
    (hv : RedP values.val) : wire.put_wide out values 49#usize ⦃ r => bytes r.val = bytes out.val ++ pack 49 (nats values.val) ⦄ :=
  spec_mono (put_wide_spec W out values 49#usize ho h (by simp)) fun r hr => by rwa [map_mod_P hv] at hr
@[step] theorem encodeSix_spec (a : prime.Six) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) (ha : RedP a.val) :
    prime.Six.encode a out ⦃ r => bytes r.val = bytes out.val ++ sixBytes (elSix a) ⦄ := by
  unfold prime.Six.encode
  simp only [lift, bind_tc_ok]
  refine spec_mono (putP_spec W out a.to_slice ho (by simp) (by simpa using ha)) fun r hr => ?_
  rw [hr, sixBytes, sixCoeffs_elSix a ha]; simp
@[step] theorem put_ringP_spec (out : alloc.vec.Vec U8) (values : Slice U64) (whole : Bool) (ho : out.val.length < 2 ^ 59)
    (h : values.val.length < 2 ^ 56) (hv : RedP values.val) :
    prime.put_ring out values whole ⦃ r => bytes r.val = bytes out.val ++ packPrimes whole (nats values.val) ⦄ := by
  have M := usize_max W
  unfold prime.put_ring packPrimes
  split
  · step as ⟨n, hn⟩
    have hn' : n.val = values.val.length / 6 := by simpa using hn
    unfold prime.put_ring_loop
    refine index_loop _ (fun k r => r.val.length = out.val.length + 37 * k ∧ bytes r.val = bytes out.val ++
      (List.range k).flatMap fun i => pack 49 (((nats values.val).drop (6 * i)).take 6)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨hl, hs⟩
      simp only [prime.put_ring_loop.body, e, bind_tc_ok]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨t, ht, ht'⟩
      have et : t.val = (values.val.drop (6 * i.val)).take 6 := by
        rw [ht, List.slice, h1, h3, h2, show 6 * (i.val + 1) - 6 * i.val = 6 by omega]
      have lt : t.val.length = 6 := by rw [et, List.length_take, List.length_drop]; omega
      step with putP_spec W s t (by omega) (by omega) (fun y hy => hv y (by
        rw [et] at hy; exact List.mem_of_mem_drop (List.mem_of_mem_take hy))) as ⟨o, ho⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · have := congrArg List.length ho
        simp [pack, lt] at this; omega
      · rw [ho, hs, List.range_succ, List.flatMap_append, List.append_assoc, et]
        simp [nats, List.map_take, List.map_drop]
    · rintro it it' s e ⟨-, hs⟩
      simp [prime.put_ring_loop.body, e, hs, hn']
  · exact putP_spec W out values (by omega) h hv
omit W
theorem bytesP_holds : BytesP := fun W => ⟨bytesSix_val, fun b count whole h =>
  ⟨takeP_spec W b count h, take_ringP_spec W b whole count h, decodeSix_spec W b⟩,
  fun out ho => ⟨fun a => encodeSix_spec W a out (by omega), fun v w => put_ringP_spec W out v w ho⟩⟩

end Refine.SeedEngine.Proof
