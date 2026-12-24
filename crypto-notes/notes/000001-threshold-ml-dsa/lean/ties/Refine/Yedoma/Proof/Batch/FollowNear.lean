import Refine.Yedoma.Proof.Batch.FollowHot
/-! # The code forms the slots of a part -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

omit X in
theorem shape_small (k : profile.Kind) : (shape k).slots ≤ 26 ∧ (shape k).inner ≤ 6 ∧ (shape k).places ≤ 1536 := by cases k <;> simp [shape]
omit X in
theorem entries_length {t a l c s m} (h : entries t a l c s = some m) : m.length = s := by simpa using (all_some h).length_eq.symm
theorem still_near (b : Mind) (s l x a hot zeta) : Still (b.near s l x a hot zeta) :=
  still_terms.bind fun _ => Still.shown.bind fun _ => (Still.need _).bind fun _ =>
    (Still.elim (.pure _) (fun _ => (still_bits _).bind fun _ => .may _) _).bind fun _ => (Still.mapM still_bits _).bind fun _ =>
      (Still.mapM still_bits _).bind fun _ => .may _
theorem still_top (b : Mind) (r a) : Still (b.top r a) := still_terms.bind fun _ => (Still.need _).bind fun _ =>
  .mapM (fun _ => (Still.mapM (fun _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind still_bits) _).bind fun _ => .may _) _

variable (B : Below) {c : batch.Batch} {b : Mind} (h : Has c b)
include B h
theorem vectors_follows {v} (x : layout.Sort) (a side size : Usize) (hot : Slice Deal.Secrets) (hx : x.first.val + x.count.val ≤ 64)
    (ha : a.val < x.count.val) (hs : size.val ≤ 1536)
    (e : b.vectors (replies c.run) (.of x) a.val side.val size.val (hot.val.map Deal.secret) = some v) :
    batch.Batch.vectors c x a side size hot ⦃ r => nats r.val = v ⦄ := by
  have M := B.max
  obtain ⟨z, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨m, em, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨hz, -⟩ := given_eq.1 e2
  obtain ⟨hl, hm⟩ := at_range (all_some em)
  simp only [Lot.of, List.getElem?_map, Option.map_eq_some_iff] at e1
  obtain ⟨d, ed, rfl⟩ := e1
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 ed
  have ⟨k1, _, _⟩ := shape_small x.kind
  have hv := slots_le h.valid
  have W : System.Platform.numBits = 64 := B.words
  unfold batch.Batch.vectors
  refine spec_bind (B.shapes x.kind) fun s ⟨hsh, _⟩ => ?_
  have hsl : s.slots.val = (shape x.kind).slots := congrArg (·.slots) hsh
  have : s.slots.val * size.val ≤ 26 * 1536 := Nat.mul_le_mul (by omega) hs
  step as ⟨d, hd'⟩
  subst hd'
  step as ⟨n, hn⟩
  refine spec_mono (appends _ (nats ·.val) m (fun i (y : alloc.vec.Vec U32) => y.val.length = i * size.val) _ _ (by rw [hl, hsl]; rfl) (by simp)
    (fun j it it' y hj en hy => ?_) fun it it' y en => by simp [batch.Batch.vectors_loop.body, en]) fun r hr => by simpa [nats] using hr.1
  obtain ⟨t, e1, e⟩ := Option.bind_eq_some_iff.1 (hm j hj)
  obtain ⟨θ, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨k, e3, e⟩ := Option.bind_eq_some_iff.1 e
  have hj' : j.val < 26 := by simp only [Lot.of] at hl; omega
  have : j.val * x.count.val ≤ 26 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have : j.val * size.val ≤ 26 * 1536 := Nat.mul_le_mul (by omega) hs
  simp only [Digits.of] at hz
  simp only [batch.Batch.vectors_loop.body, en, bind_tc_ok]
  step as ⟨i3, h3⟩
  step as ⟨lane, hlane⟩
  have hlane' : j.val * (Lot.of x).count + a.val = lane.val := by simp only [Lot.of]; omega
  rw [hlane'] at e1 e2 e3
  refine spec_bind (((B.replies B.words).2.2.2.2.1 x (by omega)).2 _ _ lane h.valid h.small (by omega) (by omega)
    (by simp only [lanes]; omega)) fun r hr => ?_
  have : r.val < 13 := by rw [hr]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hv.2
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i, hi⟩
  refine spec_bind ((B.pieces B.words).2.2.2 _ seed_engine.run.Run.Insts.YedomaSignShown c.run _ lane θ (by rw [deref_val]; exact e2))
    fun u ⟨hu, _⟩ => ?_
  have hi' : b.vectorOf (.of x) (.of x.digits.val[side.val]) lane.val = i.val := by
    rw [Mind.vectorOf, h.p, h.o, ← hr]; simp only [Digits.of]; omega
  rw [hi', List.getElem?_map, Option.map_eq_some_iff] at e1
  obtain ⟨w, ew, rfl⟩ := e1
  obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 ew
  simp only [Digits.of, nats, List.getElem?_map, Option.map_eq_some_iff] at e3
  obtain ⟨k, ek, rfl⟩ := e3
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ek
  step as ⟨θ', hθ⟩
  step as ⟨w, hw⟩
  step as ⟨w1, hw1⟩
  step as ⟨k, hk⟩
  step as ⟨w2, hw2⟩
  step as ⟨w3, hw3⟩
  step as ⟨n, hn⟩
  refine spec_bind (entries_spec (l := m[j.val]) _ _ _ _ size y ?_ (by omega)) fun o ho => ?_
  · rw [← e, deref_val, hw1, hw, hk, hn, hw3, hw2, hθ, ← hu]
    simp [Deal.secret, Nat.shiftRight_eq_div_pow, Digits.of]
  · have := congrArg List.length ho
    simp only [nats_length, List.length_append, entries_length e] at this
    rw [spec_ok]
    exact ⟨o, rfl, ho, by rw [this, hy]; ring⟩
theorem masks_follows {v} (l : layout.Slot) (x : layout.Sort) (a : Usize) (zeta : Slice U32) (hx : x.count.val ≤ 64) (ha : a.val < x.count.val)
    (hf : x.from.val < lanes) (hz : Under 1021 (nats zeta.val))
    (e : (List.range (shape x.kind).slots).mapM (fun j => do
      pure ((1021 - ((← (nats zeta.val)[← (nats l.mask_of.val)[x.from.val + j * x.count.val + a.val]?]?) +
        (b.p.codeOf.shortConstant + maskConstant x.kind) % 1021) % 1021) % 1021)) = some v) :
    batch.Batch.masks c l x a zeta ⦃ r => nats r.val = v ⦄ := by
  have M := B.max
  obtain ⟨hl, hm⟩ := at_range (all_some e)
  have ⟨k1, _, _⟩ := shape_small x.kind
  simp only [lanes] at hf
  unfold batch.Batch.masks
  refine spec_bind (B.shapes x.kind) fun s ⟨hsh, _⟩ => ?_
  have hsl : s.slots.val = (shape x.kind).slots := congrArg (·.slots) hsh
  refine spec_bind (((B.profiles B.words).2.2 _).2.2.2 h.valid).1 fun code ⟨hc, hk⟩ => ?_
  refine spec_bind (B.codes.2.2 _ _ hc hk).2.2.2.2.2.2.1 fun i hi => spec_bind (B.codes.2.1 x.kind) fun i1 hi1 => ?_
  have : i.val < 1021 := by rw [hi]; exact Nat.mod_lt _ (by simp)
  have : i1.val ≤ 513 := by rw [hi1]; cases x.kind <;> simp [maskConstant]
  have hp : seed_engine.fp.MOD.val = 1021 := by simp [seed_engine.fp.MOD]
  step as ⟨i2, hi2⟩
  step as ⟨k, hk⟩
  refine spec_mono (pushes _ (·.val) v _ _ (by rw [hl, hsl]) (fun j it it' y hj en hy => ?_)
    fun it it' y en => by simp [batch.Batch.masks_loop.body, en]) fun r hr => by simpa [nats] using hr
  obtain ⟨t, e1, e⟩ := Option.bind_eq_some_iff.1 (hm j hj)
  obtain ⟨z, e2, e⟩ := Option.bind_eq_some_iff.1 e
  have : j.val * x.count.val ≤ 26 * 64 := Nat.mul_le_mul (by omega) hx
  have hz' := hz z (List.mem_of_getElem? e2)
  simp only [nats, List.getElem?_map, Option.map_eq_some_iff] at e1 e2
  obtain ⟨t, e1, rfl⟩ := e1
  obtain ⟨z, e2, rfl⟩ := e2
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 e1
  obtain ⟨hz2, rfl⟩ := List.getElem?_eq_some_iff.1 e2
  simp at hy
  simp only [batch.Batch.masks_loop.body, en, bind_tc_ok]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have h5' : i5 = l.mask_of.val[x.from.val + j.val * x.count.val + a.val] := by simp [h5, h4, h3, h2]
  step as ⟨line, hline⟩
  have hline' : line.val = i5.val := by simp [hline]
  step as ⟨i6, h6⟩
  have h6' : i6 = zeta.val[(l.mask_of.val[x.from.val + j.val * x.count.val + a.val]).val] := by simp [h6, hline', h5']
  have hk' : k.val < 1021 := by rw [hk, hp]; exact Nat.mod_lt _ (by simp)
  refine spec_bind (B.short.2.1 i6 k (h6' ▸ hz') hk').1 fun i7 h7 => ?_
  refine spec_bind (B.short.2.1 0#u32 i7 (by simp) (by rw [h7]; exact Nat.mod_lt _ (by simp))).2.1 fun i8 h8 => ?_
  step as ⟨o, ho⟩
  refine ⟨o, i8, rfl, ho, ?_⟩
  rw [← Option.some.inj e, h8, h7, h6', hk, hi2, hi, hi1, hp, h.p]; simp
theorem top_follows {v t} (r : layout.Rounding) (a : Usize) (ha : a.val < lanes) (e : b.top (.of r) a.val c.run = some (v, t)) :
    batch.Batch.top c r a ⦃ o => o.val.map (·.val) = v ⦄ := by
  have M := B.max
  obtain ⟨tm, e1, e⟩ := still_terms.run e
  obtain ⟨_, e2, e⟩ := (Still.need _).run e
  obtain ⟨p, e3, e4⟩ := terms_eq e1
  have hs := slots_le h.valid
  obtain ⟨hl, hm⟩ := at_range (Still.all (fun _ => (Still.mapM (fun _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind still_bits) _).bind
    fun _ => .may _) e)
  simp only [batch.Batch.top, yedoma.seed_engine.run.Run.impl.plan, yedoma.seed_engine.program.Plan.impl.terms, e3, e4, bind_tc_ok]
  refine spec_bind (Refine.SeedEngine.Proof.small_spec tm (run_need.1 e2).1) fun sm hsm => ?_
  refine spec_mono (pushes _ (·.val) v _ _ (by rw [hl, h.p]; rfl) (fun s it it' y hj en hy => ?_)
    fun it it' y en => by simp [batch.Batch.top_loop.body, en]) fun r hr => by simpa using hr
  obtain ⟨all, e5, e⟩ := (Still.mapM (fun _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind still_bits) _).run (hm s hj)
  have hall := Still.all (fun _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind still_bits) e5
  rw [hl, h.p] at hj
  simp only [batch.Batch.top_loop.body, en, bind_tc_ok]
  refine spec_bind ((((B.profiles B.words).2.2 _).2.2.2 h.valid).2.2.1 s hj) fun ⟨f, n⟩ hn => ?_
  have hn' : n.val = (b.p.top s.val).2 := by rw [h.p]; exact congrArg Prod.snd hn
  refine spec_bind (top_in_spec (all := all) (l := v[s.val]) B.words _ r sm.m s a n (hall.imp fun d w e => ?_)
    (by rw [hsm.2.1, hn']; exact (run_may.1 e).1) ha) fun o ho => ?_
  · obtain ⟨row, e1, e⟩ := (Still.entry _ _).run e
    obtain ⟨u, e2, e⟩ := (Still.entry _ _).run e
    obtain ⟨h1, e1⟩ := run_entry.1 e1
    obtain ⟨h2, e2⟩ := run_entry.1 e2
    cases e1; cases e2
    simp only [Rounding.of, columnsOf, List.length_map, List.getElem_map] at h1 h2 e
    exact ⟨_, List.getElem?_eq_getElem h1, _, List.getElem?_eq_getElem h2, bits_eq e⟩
  · simp at hy
    step as ⟨z, hz⟩
    exact ⟨z, o, rfl, hz, ho⟩
theorem near_follows {v t} (s : Usize) (l : layout.Slot) (x : layout.Sort) (a : Usize) (hot : Slice Deal.Secrets) (zeta : Slice U32)
    (hx : x.first.val + x.count.val ≤ 64) (ha : a.val < x.count.val)
    (e : b.near s.val (.of l) (.of x) a.val (hot.val.map Deal.secret) (nats zeta.val) c.run = some (v, t)) :
    batch.Batch.near c (s, l) x a hot zeta ⦃ o => Near.of o = v ⦄ := by
  have M := B.max
  obtain ⟨tm, e1, e⟩ := still_terms.run e
  obtain ⟨y, e0, e⟩ := Still.shown.run e
  cases e0
  obtain ⟨_, e2, e⟩ := (Still.need _).run e
  obtain ⟨lam, e5, e⟩ := (Still.elim (.pure _) (fun _ => (still_bits _).bind fun _ => .may _) _).run e
  obtain ⟨high, e6, e⟩ := (Still.mapM still_bits _).run e
  obtain ⟨low, e7, e⟩ := (Still.mapM still_bits _).run e
  obtain ⟨va, ea, e⟩ := Option.bind_eq_some_iff.1 (run_may.1 e).1
  obtain ⟨vb, eb, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨vz, ez, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨vh, eh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨vl, el, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨p, e3, e4⟩ := terms_eq e1
  obtain ⟨hv, hz, hf⟩ := (run_need.1 e2).1
  have ⟨k1, k2, k3⟩ := shape_small x.kind
  simp only [Lot.of, lanes] at hf
  unfold batch.Batch.near
  refine spec_bind (B.shapes x.kind) fun sh ⟨hsh, _⟩ => ?_
  have hsl : sh.slots.val = (shape x.kind).slots := congrArg (·.slots) hsh
  have hsi : sh.inner.val = (shape x.kind).inner := congrArg (·.inner) hsh
  have hsp : sh.places.val = (shape x.kind).places := congrArg (·.places) hsh
  simp only [yedoma.seed_engine.run.Run.impl.plan, yedoma.seed_engine.program.Plan.impl.terms, e3, e4, bind_tc_ok]
  refine spec_bind (Refine.SeedEngine.Proof.small_spec tm hv) fun sm ⟨hdeg, hm, _⟩ => ?_
  have hm8 : sm.m.val ≤ 8 := by rcases hdeg with e | e | e <;> omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have : sm.m.val * i1.val ≤ 8 * 1 := Nat.mul_le_mul hm8 (by omega)
  step as ⟨i2, hi2⟩
  step as ⟨z, hz0⟩
  have hz1 : z.val = .replicate (sm.m.val * upTo sh.slots.val 64) 0#u64 := by rw [hz0, hi2, hi1]; rfl
  refine spec_bind (Pₘ := fun r => r.1 = x.lambda ∧ r.2.val = lam) ?_ ?_
  · cases hlam : x.lambda with
    | none =>
      simp only [Lot.of, hlam] at e5
      cases e5
      simp [hz1, zeros_planar, hm, hsl]
    | some w =>
      simp only [Lot.of, hlam] at e5
      obtain ⟨u, e8, e9⟩ := (still_bits _).run e5
      obtain ⟨u', e10, rfl, hu⟩ := bits_eq e8
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, yedoma.seed_engine.run.Run.bits, e10]
      refine spec_bind (strided_spec (l := lam) B.words _ u' sm.m a x.count sh.slots hu hz1 (by rw [hm, hsl]; exact (run_may.1 e9).1)) fun o ho => ?_
      simp [ho]
  rintro ⟨_, lam'⟩ ⟨rfl, hlam⟩
  have two : 2 ^ (shape x.kind).inner ≤ 2 ^ 6 := Nat.pow_le_pow_right (by simp) k2
  have W : System.Platform.numBits = 64 := B.words
  dsimp only [profile.Shape.rows]
  step as ⟨i3, hi3⟩
  have h3 : i3.val = (shape x.kind).places / 2 ^ (shape x.kind).inner := by rw [hi3, Nat.shiftRight_eq_div_pow, hsp, hsi]
  refine spec_bind (vectors_follows B h x a 1#usize i3 hot hx ha (h3 ▸ (Nat.div_le_self _ _).trans k3) (h3 ▸ ea)) fun oa hoa => ?_
  step as ⟨i4, hi4⟩
  have h4 : i4.val = 2 ^ (shape x.kind).inner := by
    rw [hi4, Nat.one_shiftLeft, hsi, Nat.mod_eq_of_lt]; simp only [Usize.size, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from B.words]; omega
  refine spec_bind (vectors_follows B h x a 0#usize i4 hot hx ha (by omega) (h4 ▸ eb)) fun ob hob => ?_
  refine spec_bind (masks_follows B h l x a zeta (by omega) ha hf hz ez) fun oz hoz => ?_
  refine spec_bind (table_spec (l := vh) B.words _ _ sm.m i x.count sh.slots (by rw [deref_val]; exact (Still.all still_bits e6).imp fun _ _ => bits_eq)
    (by rw [hm, hsl, hi]; exact eh)) fun oh hoh => ?_
  refine spec_bind (table_spec (l := vl) B.words _ _ sm.m i x.count sh.slots (by rw [deref_val]; exact (Still.all still_bits e7).imp fun _ _ => bits_eq)
    (by rw [hm, hsl, hi]; exact el)) fun ol hol => ?_
  rw [spec_ok, Near.of, hoa, hob, hoz, hoh, hol, show lam'.val = lam from hlam]
  exact Option.some.inj e

end Refine.Yedoma.Proof.Batch
