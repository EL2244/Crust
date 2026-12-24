import Refine.SeedEngine.Proof.Large.Words
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Hash
/-! # Draws and byte forms modulo P -/
noncomputable section
namespace Refine.SeedEngine.Large
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Take ControlFlow
open Refine.Mldsa (Gives read)

/-- The string of eight bytes from place i on. -/
abbrev eight (t : Tape) (i : ℕ) : ℕ := number (read t i 8)
theorem belowP_now {t i} (h : eight t i < room P) : belowP t i = some (eight t i % P, i + 8) := by
  have e : ∃ k, number (read t (i + 8 * k) 8) < room P := ⟨0, h⟩
  rw [belowP, dif_pos e, (Nat.find_eq_zero e).2 h]; rfl
theorem belowP_later {t i} (h : ¬ eight t i < room P) : belowP t i = belowP t (i + 8) := by
  have a : ∀ k, i + 8 * (k + 1) = i + 8 + 8 * k := fun k => by omega
  by_cases e : ∃ k, number (read t (i + 8 + 8 * k) 8) < room P
  · have e' : ∃ k, number (read t (i + 8 * k) 8) < room P := let ⟨k, hk⟩ := e; ⟨k + 1, a k ▸ hk⟩
    have f : Nat.find e' = Nat.find e + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨a _ ▸ Nat.find_spec e, fun k hk => ?_⟩
      cases k with
      | zero => exact h
      | succ k => rw [a]; exact Nat.find_min e (by omega)
    rw [belowP, belowP, dif_pos e, dif_pos e', f, a]
  · rw [belowP, belowP, dif_neg e, dif_neg]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact h hk
    | succ k => exact e ⟨k, a k ▸ hk⟩
theorem belowP_far {t i x j} (e : belowP t i = some (x, j)) : x < P ∧ i + 8 ≤ j := by
  unfold belowP at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨Nat.mod_lt _ (by rw [P_eq]; norm_num), by omega⟩
  · cases e
theorem manyWide_cons {t n i l j} (e : manyBelowP t (n + 1) i = some (l, j)) :
    ∃ x k l', l = x :: l' ∧ belowP t i = some (x, k) ∧ manyBelowP t n k = some (l', j) := by
  rw [manyBelowP, Option.bind_eq_some_iff] at e
  obtain ⟨⟨x, k⟩, e1, e2⟩ := e
  obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  exact ⟨x, k, l', rfl, e1, e3⟩
theorem manyWide_far {t n i l j} (e : manyBelowP t n i = some (l, j)) : l.length = n ∧ i ≤ j := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    obtain ⟨x, k, l', rfl, e1, e2⟩ := manyWide_cons e
    have := (belowP_far e1).2
    exact ⟨by simp [(ih e2).1], by have := (ih e2).2; omega⟩
theorem drawP_spec {t i x j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : belowP t i = some (x, j)) :
    large.draw st ⦃ r st' => r.val = x ∧ Gives st' t j ⦄ := by
  unfold large.draw large.draw_loop
  refine spec_bind (ghost_loop _ (fun g (z : mldsa.keccak.Stream × Array U8 8#usize × Bool) =>
      if z.2.2 then g = 0 ∧ Gives z.1 t j ∧ number (bytes z.2.1.val) % P = x
      else ∃ a, g = j - a + 1 ∧ Gives z.1 t a ∧ belowP t a = some (x, j))
    (fun r => Gives r.1 t j ∧ number (bytes r.2.val) % P = x) ?_ (j - i + 1) _ ⟨i, rfl, h, e⟩) ?_
  · rintro g ⟨s, b, good⟩ hI
    unfold large.draw_loop.body
    cases good
    · obtain ⟨a, rfl, h1, h2⟩ := hI
      dsimp only at h1
      simp only [Bool.false_eq_true, if_false, Array.to_slice_mut, lift, bind_tc_ok]
      step as ⟨s2, y, l1, e1, g1⟩
      have l8 : b.to_slice.val.length = 8 := by simp
      rw [l8] at l1 e1 g1
      step with room_spec as ⟨m, hm⟩
      step as ⟨c, hc⟩
      have hc : c = true ↔ (core.num.U64.from_le_bytes (b.from_slice y)).val < room P := by rw [hc, ← hm, decide_eq_true_iff]; rfl
      have eb : bytes (b.from_slice y).val = read t a 8 := by rw [Array.from_slice_val _ _ l1, e1]
      rw [u64_from_le, eb] at hc
      have far := (belowP_far h2).2
      cases c
      · rw [belowP_later (mt hc.2 (by simp))] at h2
        exact .inl ⟨_, j - (a + 8) + 1, rfl, by omega, a + 8, rfl, g1, h2⟩
      · rw [belowP_now (hc.1 rfl)] at h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
        exact .inl ⟨_, 0, rfl, by omega, rfl, g1, by rw [eb]⟩
    · exact (spec_ok _).2 (.inr ⟨_, rfl, hI.2⟩)
  · rintro ⟨s, b⟩ ⟨h1, h2⟩
    simp only [lift, bind_tc_ok]
    have e : (UScalar.cast .U128 (core.num.U64.from_le_bytes b)).val = number (bytes b.val) := by rw [U64.cast_U128_val_eq, u64_from_le]
    have : (core.num.U64.from_le_bytes b).val < 2 ^ 64 := (core.num.U64.from_le_bytes b).hBounds
    step with reduceP_spec (UScalar.cast .U128 (core.num.U64.from_le_bytes b)) (by rw [U64.cast_U128_val_eq]; omega) as ⟨r, hr⟩
    exact ⟨by rw [hr, e, h2], h1⟩
theorem manyWide_lt {t n i l j} (e : manyBelowP t n i = some (l, j)) : ∀ x ∈ l, x < P := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    obtain ⟨x, k, l', rfl, e1, e2⟩ := manyWide_cons e
    exact List.forall_mem_cons.2 ⟨(belowP_far e1).1, ih e2⟩
theorem drawSix_spec {t i l j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : manyBelowP t 6 i = some (l, j)) :
    large.Six.draw st ⦃ r st' => nats r.val = l ∧ RedP r.val ∧ Gives st' t j ⦄ := by
  have lt := manyWide_lt e
  obtain ⟨x0, k0, _, rfl, a0, e⟩ := manyWide_cons e
  obtain ⟨x1, k1, _, rfl, a1, e⟩ := manyWide_cons e
  obtain ⟨x2, k2, _, rfl, a2, e⟩ := manyWide_cons e
  obtain ⟨x3, k3, _, rfl, a3, e⟩ := manyWide_cons e
  obtain ⟨x4, k4, _, rfl, a4, e⟩ := manyWide_cons e
  obtain ⟨x5, k5, _, rfl, a5, e⟩ := manyWide_cons e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  unfold large.Six.draw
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
theorem drawSix {t i l j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : manyBelowP t 6 i = some (l, j)) :
    large.Six.draw st ⦃ r st' => IsSix r (sixFrom l) ∧ Gives st' t j ⦄ :=
  spec_mono (drawSix_spec st h e) fun ⟨r, _⟩ ⟨a, b, c⟩ => ⟨⟨b, by rw [elSix_eq, a]⟩, c⟩
theorem draws_holds : Draws := fun st _ _ h => ⟨fun _ _ => drawP_spec st h, fun _ _ => drawSix_spec st h⟩

@[step] theorem ofSix_spec (v : Slice U64) (h : 6 ≤ v.val.length) : large.Six.of v ⦃ r => r.val = v.val.take 6 ⦄ := by
  unfold large.Six.of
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
    large.elements v ⦃ r => r.val.map (·.val) = (List.range (v.val.length / 6)).map fun i => (v.val.drop (6 * i)).take 6 ⦄ := by
  unfold large.elements
  have := v.property
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  have hm : m.val = v.val.length / 6 := by simpa using hm
  unfold large.elements_loop
  refine index_loop _ (fun k r => r.val.map (·.val) = (List.range k).map fun i => (v.val.drop (6 * i)).take 6) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s hi e hs
    have ls : s.val.length = i.val := by simpa using congrArg List.length hs
    simp only [large.elements_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨t, ht, ht'⟩
    step with ofSix_spec t (by rw [ht, List.length_drop]; omega) as ⟨x, hx⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, List.map_append, hs, List.range_succ, List.map_append]; simp [hx, ht, ha]⟩
  · intro it it' s e hs
    simp [large.elements_loop.body, e, hs, hm]

theorem bytesSix_val : large.Six.BYTES.val = 37 := by simp [large.Six.BYTES]
theorem unpackP_length {n b l} (h : unpackP n b = some l) : l.length = n := unpack_length (Option.filter_eq_some_iff.1 h).1
theorem unpackP_lt {n b l} (h : unpackP n b = some l) : ∀ x ∈ l, x < P := by simpa using (Option.filter_eq_some_iff.1 h).2
theorem map_mod_P {l : List U64} (h : RedP l) : (nats l).map (· % 2 ^ (49#usize).val) = nats l := by
  conv_rhs => rw [← List.map_id (nats l)]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt ((natsP_lt h x hx).trans (by decide))

variable (W : Words64)
include W
@[step] theorem takeP_spec (b : Slice U8) (count : Usize) (h : count.val < 2 ^ 56) :
    large.take b count ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP count.val (bytes b.val))) ⦄ := by
  unfold large.take
  step with take_wide_spec W b count 49#usize h (by simp) as ⟨r, hr⟩
  have hr : Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpack 49 count.val (bytes b.val))) := hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
    refine (spec_ok _).2 (refuse ?_)
    rw [unpackP, e]; rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hl : v.val.length = count.val := by rw [← unpack_length e, ← hv, nats_length]
    apply spec_bind (Pₘ := fun o => o = true ↔ ∀ x ∈ l, x < P)
    · unfold large.take_loop
      refine spec_mono (all_loop _ (fun i => (v.val[i]!).val < P) _ _ _ (by simp) ?_ ?_) fun o ho => ?_
      · intro i it it' x _ hi e
        simp only [large.take_loop.body, e, bind_tc_ok]
        step as ⟨y, hy⟩
        step with primeP_spec as ⟨p, hp⟩
        refine ⟨_, rfl, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_iff, getElem!_pos v.val i.val (by omega), ← hy, ← hp]; rfl
      · intro it it' x e
        simp [large.take_loop.body, e]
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
    large.Six.decode b ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackP 6 (bytes b.val))) ⦄ := by
  unfold large.Six.decode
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
/-- put_wide on residues. -/
theorem putP_spec (out : alloc.vec.Vec U8) (values : Slice U64) (ho : out.val.length < 2 ^ 60) (h : values.val.length < 2 ^ 56)
    (hv : RedP values.val) : wire.put_wide out values 49#usize ⦃ r => bytes r.val = bytes out.val ++ pack 49 (nats values.val) ⦄ :=
  spec_mono (put_wide_spec W out values 49#usize ho h (by simp)) fun r hr => by rwa [map_mod_P hv] at hr
@[step] theorem encodeSix_spec (a : large.Six) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) (ha : RedP a.val) :
    large.Six.encode a out ⦃ r => bytes r.val = bytes out.val ++ sixBytes (elSix a) ⦄ := by
  unfold large.Six.encode
  simp only [lift, bind_tc_ok]
  refine spec_mono (putP_spec W out a.to_slice ho (by simp) (by simpa using ha)) fun r hr => ?_
  rw [hr, sixBytes, sixCoeffs_elSix a ha]; simp
omit W
theorem onBytes_holds : OnBytes := fun W => ⟨bytesSix_val, fun b count h => ⟨takeP_spec W b count h, decodeSix_spec W b⟩,
  fun out a => encodeSix_spec W a out⟩

end Refine.SeedEngine.Large
