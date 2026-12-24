import Refine.SeedEngineFirm.Proof.Dispute.Carrier
/-! # Spots, and the values of keys at them -/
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

def IsSpot (a : asks.Spot) (s : Site) : Prop := a.«class» = s.kind ∧ a.at.val = s.first ∧ a.count.val = s.count ∧ a.step.val = s.step
theorem packed_spec {a l} (h : IsLoad a l) : asks.packed a ⦃ r => (r = true ↔ l.Packed) ⦄ := by
  unfold asks.packed Load.Packed
  rw [h.2]
  cases a.carry <;> simp [carryOf]
/-- The values of a stream for one value of a ring. -/
def unitCount : Ring → ℕ
  | .L n => 256 * units n.val
  | .K => 256
  | .F => 11
  | .P26 => 26
  | _ => 1
theorem unitCount_spec (W : Words64) (ring : Ring) (h : RingOk ring) : asks.units ring ⦃ r => r.val = unitCount ring ⦄ := by
  have M := umax W
  unfold asks.units
  cases ring <;> simp only [spec_ok, unitCount] <;> try rfl
  have := RingOk.bits (.inr h)
  refine spec_bind (units_spec _) fun x e => ?_
  have : x.val ≤ 41 := by rw [e, units, upto]; omega
  step as ⟨y, ey⟩
  rw [ey, e]
theorem offsets_other {P : Plan} {c : Carrier} {i B : ℕ} (h : ∀ n, c.load.ring ≠ .Z n) : offsets P c i B =
    if c.load.Packed ∧ classOf c.load.ring = 0 then ((c.first + i) % c.load.count, deg P, c.load.count) else
      ((if c.load.Packed then c.first else padAt c.loads c.i B) * (if classOf c.load.ring = 0 then 8 else 1) + i * unitCount c.load.ring,
        unitCount c.load.ring, 1) := by
  unfold offsets
  dsimp only
  generalize c.load.ring = r at h
  cases r <;> first | rfl | exact (h _ rfl).elim
theorem first_lt {len} (h : Facts b len) {p c} (hp : p < b.P.steps.val.length) (hc : carrier b.P p = some c) : c.first < cap := by
  rcases (carrier_kinds h hp hc).2.2 with ⟨s, most, k, B, m⟩ | ⟨-, -, e⟩
  · have := (B.places _ m).2.2.2.2.2
    have := B.full.2
    dsimp only at *; omega
  · rw [e, cap_eq]; omega
theorem spot_of (W : Words64) {len} (h : Facts b len) {p c a} (hc : carrier b.P p = some c) (ha : IsCarrier a c) (i : Usize) (B : U32)
    (hi : Padded b.P p i.val) :
    asks.Spot.of b.P a i B ⦃ r => IsSpot r (siteOf b.P b.rid b.views p c i.val B.val) ⦄ := by
  have M := umax W
  have cap := cap_eq
  have m := h.plan.1.toFramed.deg_bounds
  obtain ⟨e0, -, er, -, c0, -⟩ := carrier_facts h hi.1 hc
  obtain ⟨r1, r2⟩ := round_facts h hi.1
  have bd := (h.sites p i.val B.val hi c hc).2.2.2.2
  have bd : (offsets b.P c i.val B.val).1 < 2 ^ 26 := by
    refine (Nat.le_add_right _ _).trans_lt (bd.trans_le ?_); split <;> omega
  have f0 := first_lt h hi.1 hc
  have i0 := hi.2.1.trans (h.plan.1.toFramed.sized hi.1).count
  have ro : RingOk c.load.ring := er ▸ (h.plan.1.toFramed.sized hi.1).ring
  have load := ha.load
  obtain ⟨ls, k, f⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := ha
  dsimp only at h1 h2 h3 load
  obtain ⟨-, cover, pad⟩ := ((loads_holds W _ h.plan.1).2.2 _ r1 r2).2 ls.deref k (by rw [deref_val, ← e0]; exact h1)
    (by rw [deref_val, h1.length_eq]; omega)
  replace pad := pad (by rw [deref_val, h1.length_eq]; omega) B
  rw [← e0, h2] at cover pad
  obtain ⟨l, el, hl⟩ := spec_imp_exists load
  have en : l.ask.count.val = c.load.count := by rw [hl.2]
  have eq : l.ring = c.load.ring := by rw [hl.2]
  unfold asks.Spot.of
  replace el : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.firm.Load) ls k = ok l := el
  simp only [uncurry_apply_pair, el, bind_tc_ok, class_of_eq, Proof.Vectors.class_eq, eq]
  refine spec_bind (packed_spec hl) fun pk hp => ?_
  simp only [IsSpot, siteOf]
  by_cases z : ∃ n, c.load.ring = .Z n
  · obtain ⟨n, z⟩ := z
    have := RingOk.bits (.inl (z ▸ ro))
    unfold offsets at bd ⊢
    simp only [z, field.width, bind_tc_ok, classAt_bits, classOf, ← hp] at bd ⊢
    have u0 : 0 < units n.val ∧ units n.val ≤ 41 := by rw [units, upto]; omega
    cases pk <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true, OfNat.ofNat_ne_zero,
      decide_false] at bd ⊢
    · refine spec_bind pad fun x ex => ?_
      step as ⟨y, ey⟩
      refine spec_bind (units_spec _) fun w ew => ?_
      step as ⟨d, ed⟩
      exact ⟨by rw [ey, ex], ew, by rw [ed, ew, en]⟩
    · refine spec_bind (units_spec _) fun w ew => spec_bind (small_deg h.plan.1.terms) fun s es => ?_
      have : w.val * s.m.val ≤ 41 * 8 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨y, ey⟩
      refine spec_bind cover fun x ex => ?_
      step as ⟨j, ej⟩
      step as ⟨j', ej'⟩
      rw [ej, h3, en] at ej'
      step as ⟨d, ed⟩
      exact ⟨by rw [ed, ex, ej'], by rw [ey, ew, es], en⟩
  · have z : ∀ n, c.load.ring ≠ .Z n := fun n e => z ⟨n, e⟩
    have wd : field.width c.load.ring = ok none := by
      generalize c.load.ring = r at z; cases r <;> first | rfl | exact (z _ rfl).elim
    rw [offsets_other z] at bd ⊢
    simp only [wd, bind_tc_ok, classAt_bits, ← hp] at bd ⊢
    have eight : (if decide (classOf c.load.ring = 0) = true then ok 8#usize else ok 1#usize : Result Usize) ⦃ r =>
        r.val = if classOf c.load.ring = 0 then 8 else 1 ⦄ := by split <;> simp_all
    by_cases k0 : pk = true ∧ classOf c.load.ring = 0
    · rw [if_pos k0] at bd ⊢
      rw [if_pos (by simpa using k0)]
      step as ⟨j, ej⟩
      step as ⟨j', ej'⟩
      exact spec_bind (small_deg h.plan.1.terms) fun s es => (spec_ok _).2 ⟨rfl, by rw [ej', ej, h3, en], es, en⟩
    rw [if_neg k0] at bd ⊢
    rw [if_neg (by simpa using k0)]
    cases pk <;> simp only [Bool.false_eq_true, if_false, if_true] at bd ⊢
    · refine spec_bind (unitCount_spec W _ ro) fun w ew => spec_bind pad fun x ex => spec_bind eight fun g eg => ?_
      rw [← ex, ← eg, ← ew] at bd ⊢
      step*
    · refine spec_bind (unitCount_spec W _ ro) fun w ew => spec_bind eight fun g eg => ?_
      rw [← h3, ← eg, ← ew] at bd ⊢
      step*
theorem width_spec {a : asks.Spot} {s} (h : a.«class» = s.kind) (hs : s.kind ≠ .Large) : asks.Spot.width a ⦃ r => r.val = valueBits s ⦄ := by
  unfold asks.Spot.width valueBits
  have e : (IScalar.hcast .Usize (read_discriminant s.kind)).val = classNo s.kind := by
    rw [IScalar.hcast_val_eq]
    cases s.kind <;> rcases System.Platform.numBits_eq with k | k <;>
      simp [read_discriminant, firm.pads.Class.read_discriminant, classNo, UScalarTy.numBits, k]
  have : classNo s.kind < 4 := by generalize s.kind = k at hs; cases k <;> first | exact (hs rfl).elim | simp [classNo]
  simp only [h, lift, bind_tc_ok]
  step as ⟨r, er⟩
  rw [er, ← nats_get, e]; rfl
theorem valueBits_le (s : Site) : valueBits s ≤ 23 := by unfold valueBits; cases s.kind <;> simp [classNo]
theorem spot_bytes (W : Words64) {a s} (h : IsSpot a s) (hs : Bounded s) : asks.Spot.bytes a ⦃ r => r.val = valueBytes s ⦄ := by
  unfold asks.Spot.bytes
  have := valueBits_le s
  have : s.count ≤ 512 := hs.2.2.1.trans (by split <;> omega)
  refine spec_bind (width_spec h.1 hs.1) fun w e => spec_mono (bytes_spec W _ _ (by rw [h.2.2.1]; omega) (by omega)) fun r k => ?_
  rw [k, e, h.2.2.1, valueBytes]

/-- A run of values inside a stream. -/
def Inside (s : Site) : Prop := 1 ≤ s.count ∧ s.count < 2 ^ 32 ∧ s.first + (s.count - 1) * s.step < 2 ^ 32
/-- The bytes or residues of a stream that a spot needs. -/
def reachOf (s : Site) : ℕ := let last := s.first + (s.count - 1) * s.step; if s.kind = .Bits then last / 8 + 1 else last + 1
theorem reach_spec (W : Words64) {a s} (h : IsSpot a s) (hs : Inside s) : asks.Spot.reach a ⦃ r => r.val = reachOf s ⦄ := by
  have M := umax W
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2, b3⟩ := hs
  unfold asks.Spot.reach reachOf
  rw [← h1, ← h2, ← h3, ← h4] at *
  step as ⟨x, ex⟩
  rw [← ex] at b3 ⊢
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  simp only [Proof.Vectors.class_eq, bind_tc_ok, decide_eq_true_eq]
  split <;> step*
theorem furthest_spec (W : Words64) (spots : Slice asks.Spot) {sites} (hs : List.Forall₂ IsSpot spots.val sites) (h : ∀ s ∈ sites, Inside s) :
    asks.furthest spots ⦃ r => r.val ≤ 2 ^ 32 ∧ ∀ s ∈ sites, reachOf s ≤ r.val ⦄ := by
  unfold asks.furthest asks.furthest_loop
  have hl := hs.length_eq
  refine index_loop _ (fun k (r : Usize) => r.val ≤ 2 ^ 32 ∧ ∀ s ∈ sites.take k, reachOf s ≤ r.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    have hi : i.val < spots.val.length := by simpa using hi
    simp only [asks.furthest_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ins := h _ (List.getElem_mem (hl ▸ hi))
    refine spec_bind (reach_spec W (s := sites[i.val]'(hl ▸ hi)) (ea ▸ (List.forall₂_iff_get.1 hs).2 _ hi (hl ▸ hi)) ins) fun x ex => ?_
    have : x.val ≤ 2 ^ 32 := by have := ins.2.2; rw [ex, reachOf]; split <;> omega
    rw [List.take_succ_eq_append_getElem (hl ▸ hi)]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← ex]
    split
    · next c => exact (spec_ok _).2 ⟨_, rfl, this, fun s m => (g2 s m).trans (le_of_lt c), le_rfl⟩
    · next c => exact (spec_ok _).2 ⟨_, rfl, g1, g2, not_lt.1 c⟩
  · rintro it it' r e ⟨g1, g2⟩
    simp only [asks.furthest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, by rwa [List.take_of_length_le (by simp [hl])] at g2⟩
theorem padSpare_lt (key x : Bytes) (short : Bool) (i : ℕ) : padSpare key x short i < if short then 1021 else SeedEngine.q := by
  unfold padSpare firstGood
  cases e : List.find? _ _ with
  | none => cases short <;> simp [SeedEngine.q]
  | some y => simpa using List.find?_some e
theorem padValue_long (key x : Bytes) (i : ℕ) : padValue key x .Long i < SeedEngine.q := by
  unfold padValue; dsimp only; split
  exacts [‹_›, padSpare_lt key x false i]
theorem padValue_lt (key x : Bytes) {s : Site} (h : s.kind ≠ .Large) (h' : s.kind ≠ .Bits) (i : ℕ) : padValue key x s.kind i < 2 ^ valueBits s := by
  unfold valueBits
  generalize s.kind = k at h h'
  cases k
  · exact (h' rfl).elim
  · exact (padValue_long ..).trans (by simp [SeedEngine.q, classNo])
  · unfold padValue; dsimp only; split
    exacts [lt_trans ‹_› (by simp [classNo]), (padSpare_lt key x true i).trans (by simp [classNo])]
  · exact (number_lt _).trans_le (by simp [Refine.Mldsa.read, classNo])
  · exact (h rfl).elim
/-- The values of a stream x at a spot. -/
def picked (s : Site) (x : ℕ → ℕ) : List ℕ := (List.range s.count).map fun i => let a := s.first + i * s.step
  if s.kind = .Bits then ((x (a / 8)).testBit (a % 8)).toNat else x a
theorem spot_read (W : Words64) {a s} (h : IsSpot a s) (hs : Inside s) (hk : s.kind ≠ .Large) (y : Slice U8) (z : Slice U32) (out : alloc.vec.Vec U8)
    (x : ℕ → ℕ) {n} (hn : reachOf s ≤ n) (hx : if s.kind = .Bits then nats y.val = (List.range n).map x else nats z.val = (List.range n).map x)
    (hb : s.kind ≠ .Bits → ∀ i, x i < 2 ^ valueBits s) (ho : out.val.length < 2 ^ 60) :
    asks.Spot.read a y z out ⦃ r => bytes r.val = bytes out.val ++ pack (valueBits s) (picked s x) ⦄ := by
  have M := umax W
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2, b3⟩ := hs
  unfold asks.Spot.read asks.Spot.read_loop
  refine spec_bind (Proof.list_loop _ (·.val) (fun i => let a := s.first + i * s.step
    if s.kind = .Bits then ((x (a / 8)).testBit (a % 8)).toNat else x a) (·.val < 2 ^ valueBits s) _ _ rfl ?_ ?_) ?_
  · intro i it it' o hi e lo
    simp only [asks.Spot.read_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r.val = (let a := s.first + i.val * s.step
      if s.kind = .Bits then ((x (a / 8)).testBit (a % 8)).toNat else x a) ∧ r.val < 2 ^ valueBits s) ?_ fun w ew => ?_
    · have : i.val * s.step ≤ (s.count - 1) * s.step := Nat.mul_le_mul_right _ (by omega)
      unfold asks.Spot.value
      step as ⟨j, ej⟩
      step as ⟨t, et⟩
      rw [ej, h2, h4] at et
      simp only [Proof.Vectors.class_eq, bind_tc_ok, decide_eq_true_eq, h1, ← et]
      unfold reachOf at hn
      split
      · next c =>
        simp only [c, if_true] at hn hx
        have ly : y.val.length = n := by rw [← nats_length, hx]; simp
        step as ⟨d, ed⟩
        step as ⟨g, eg⟩
        step as ⟨g', eg'⟩
        step as ⟨k, ek⟩
        step as ⟨f, ef⟩
        have : g'.val = x (t.val / 8) := by
          rw [← ed, eg', U8.cast_U32_val_eq, eg, ← nats_get (by omega), hx, getElem!_pos _ _ (by simp; omega)]; simp
        have e := bit_one (U := g') (b := f &&& 1#u32) ef rfl
        rw [this, ek] at e
        refine ⟨e, ?_⟩
        rw [e, valueBits, c]
        cases Nat.testBit _ _ <;> simp [classNo]
      · next c =>
        simp only [c, if_false] at hn hx
        have ly : z.val.length = n := by rw [← nats_length, hx]; simp
        step as ⟨g, eg⟩
        have : g.val = x t.val := by rw [eg, ← nats_get (by omega), hx, getElem!_pos _ _ (by simp; omega)]; simp
        exact ⟨this, this ▸ hb c _⟩
    · step as ⟨o', eo⟩
      exact ⟨_, _, rfl, eo, ew⟩
  · intro it it' o e
    simp only [asks.Spot.read_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rintro l ⟨e1, e2⟩
  have := valueBits_le s
  have ll : l.val.length = s.count := by simpa [h3] using congrArg List.length e1
  refine spec_bind (width_spec h1 hk) fun w ew => ?_
  refine spec_bind (put_values_spec W out _ w ho (by rw [deref_val]; omega) (by omega) (by rw [deref_val, ew]; exact e2)) fun o eo => ?_
  refine spec_bind (wipes32.vec _) fun _ _ => (spec_ok _).2 ?_
  rw [eo, ew, deref_val, nats, e1, h3]; rfl
theorem spotValue_length (setup key : Bytes) (s : Site) : (spotValue setup key s).length = valueBytes s := by simp [spotValue, pack, valueBytes]
/-- The values of some keys, each at its spot under one label. -/
theorem values_inside (W : Words64) (L : firm.pads.Label) (keys : Slice (Array U8 32#usize)) (sets : Slice U32) (spots : Slice asks.Spot)
    (sites : List Site) (out : alloc.vec.Vec U8) (hs : List.Forall₂ IsSpot spots.val sites) (hk : keys.val.length = sites.length)
    (hB : nats sets.val = sites.map (·.set)) (hl : sites.length < cap) (ho : out.val.length + (sites.map valueBytes).sum < 2 ^ 60)
    (hL : L.«class» ≠ .Large) (h : ∀ s ∈ sites, Inside s ∧ s.kind = L.«class» ∧ s.round = L.round.val ∧ s.view = bytes L.view.val) :
    asks.values L keys sets spots out ⦃ r => bytes r.val = bytes out.val ++
      ((keys.val.zip sites).flatMap fun a => spotValue (bytes L.setup.val) (bytes a.1.val) a.2) ⦄ := by
  have cap := cap_eq
  have ls := hs.length_eq
  have lB : sets.val.length = sites.length := by simpa using congrArg List.length hB
  unfold asks.values asks.values_loop
  refine spec_bind (furthest_spec W spots hs fun s m => (h s m).1) fun n ⟨n1, n2⟩ => ?_
  refine spec_bind (Proof.padStreams_holds W L keys sets n hL (by omega) (by omega) (by omega)) ?_
  rintro ⟨y, z⟩ hy
  have rows : ∀ k (hi : k < sites.length), (padRows L keys.val sets.val n.val)[k]? = some ((List.range n.val).map
      (padValue (bytes (keys.val[k]'(hk ▸ hi)).val) (padInput (bytes L.setup.val) sites[k].round sites[k].view sites[k].kind sites[k].set)
        sites[k].kind)) := fun k hi => by
    obtain ⟨-, e1, e2, e3⟩ := h _ (List.getElem_mem hi)
    rw [padRows, List.getElem?_zipWith, List.getElem?_eq_getElem (hk ▸ hi), hB, List.getElem?_map, List.getElem?_eq_getElem hi, e1, e2, e3]
    rfl
  simp only [uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++
    ((keys.val.zip sites).take k).flatMap (fun a => spotValue (bytes L.setup.val) (bytes a.1.val) a.2) ∧
    o.val.length = out.val.length + ((sites.take k).map valueBytes).sum) (fun o => bytes o.val = bytes out.val ++
    ((keys.val.zip sites).flatMap fun a => spotValue (bytes L.setup.val) (bytes a.1.val) a.2)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' o hi e ⟨g1, g2⟩
    have hi : i.val < sites.length := by simpa [ls] using hi
    obtain ⟨q1, q2, -⟩ := h _ (List.getElem_mem hi)
    have sp : IsSpot (spots.val[i.val]'(ls ▸ hi)) sites[i.val] := (List.forall₂_iff_get.1 hs).2 _ (ls ▸ hi) hi
    have lo : o.val.length < 2 ^ 60 := by
      have := ((List.take_sublist i.val sites).map valueBytes).sum_le_sum fun _ _ => Nat.zero_le _
      omega
    have fin : ∀ r : alloc.vec.Vec U8, bytes r.val = bytes o.val ++ spotValue (bytes L.setup.val) (bytes (keys.val[i.val]'(hk ▸ hi)).val) sites[i.val] →
        bytes r.val = bytes out.val ++ ((keys.val.zip sites).take (i.val + 1)).flatMap (fun a => spotValue (bytes L.setup.val) (bytes a.1.val) a.2) ∧
        r.val.length = out.val.length + ((sites.take (i.val + 1)).map valueBytes).sum := fun r er => by
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_succ_eq_append_getElem hi, List.flatMap_append, ← List.append_assoc, ← g1,
        List.map_append, List.sum_append, ← Nat.add_assoc, ← g2, ← bytes_length r.val, er]
      simp [spotValue_length]
    have rd := fun u w hx => spot_read W sp q1 (q2 ▸ hL) u w o _ (n2 _ (List.getElem_mem hi)) hx
      (fun c => padValue_lt (bytes (keys.val[i.val]'(hk ▸ hi)).val)
        (padInput (bytes L.setup.val) sites[i.val].round sites[i.val].view sites[i.val].kind sites[i.val].set) (q2 ▸ hL) c) lo
    have row := rows _ hi
    simp only [asks.values_loop.body, e, bind_tc_ok, Proof.Vectors.class_eq, decide_eq_true_eq, uncurry_apply_pair, lift]
    split
    · next c =>
      simp only [c, if_true] at hy
      rw [← hy.1, List.getElem?_map] at row
      obtain ⟨u, eu, row⟩ := Option.map_eq_some_iff.1 row
      obtain ⟨lu, eu⟩ := List.getElem?_eq_some_iff.1 eu
      step as ⟨a, ea⟩
      step as ⟨w, ew⟩
      subst ea
      refine spec_bind (rd w.deref _ (by rw [if_pos (q2.trans c), deref_val, ew, eu]; exact row)) fun r er => ?_
      exact (spec_ok _).2 ⟨_, rfl, fin r er⟩
    · next c =>
      simp only [c, if_false] at hy
      rw [← hy.2, List.getElem?_map] at row
      obtain ⟨u, eu, row⟩ := Option.map_eq_some_iff.1 row
      obtain ⟨lu, eu⟩ := List.getElem?_eq_some_iff.1 eu
      step as ⟨a, ea⟩
      step as ⟨w, ew⟩
      subst ea
      refine spec_bind (rd _ w.deref (by rw [if_neg (q2 ▸ c), deref_val, ew, eu]; exact row)) fun r er => ?_
      exact (spec_ok _).2 ⟨_, rfl, fin r er⟩
  · rintro it it' o e ⟨g1, -⟩
    simp only [asks.values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls])] at g1⟩
  intro o eo
  have : out.val.length ≤ o.val.length := by rw [← bytes_length o.val, eo]; simp
  step
  step
  exact spec_bind ((wipes_vec wipes8).vec _) fun _ _ => spec_bind ((wipes_vec wipes32).vec _) fun _ _ => (spec_ok _).2 eo
theorem _root_.Refine.SeedEngineFirm.Bounded.inside {s} (h : Bounded s) : Inside s ∧ valueBytes s ≤ 1472 := by
  obtain ⟨-, h1, h2, -, h3⟩ := h
  have : s.count ≤ 512 := h2.trans (by split <;> omega)
  have := Nat.mul_le_mul this (valueBits_le s)
  exact ⟨⟨h1, by omega, h3.trans_le (by split <;> omega)⟩, by unfold valueBytes; omega⟩
theorem values_spec (W : Words64) (L : firm.pads.Label) (keys : Slice (Array U8 32#usize)) (sets : Slice U32) (spots : Slice asks.Spot)
    (sites : List Site) (out : alloc.vec.Vec U8) (hs : List.Forall₂ IsSpot spots.val sites) (hk : keys.val.length = sites.length)
    (hB : nats sets.val = sites.map (·.set)) (hl : sites.length < cap) (ho : out.val.length < 2 ^ 56) (hL : L.«class» ≠ .Large)
    (h : ∀ s ∈ sites, Bounded s ∧ s.kind = L.«class» ∧ s.round = L.round.val ∧ s.view = bytes L.view.val) :
    asks.values L keys sets spots out ⦃ r => bytes r.val = bytes out.val ++
      ((keys.val.zip sites).flatMap fun a => spotValue (bytes L.setup.val) (bytes a.1.val) a.2) ⦄ := by
  refine values_inside W L keys sets spots sites out hs hk hB hl ?_ hL fun s m => ⟨(h s m).1.inside.1, (h s m).2⟩
  have := List.sum_le_card_nsmul (sites.map valueBytes) 1472 fun x m => by
    obtain ⟨s, k, rfl⟩ := List.mem_map.1 m
    exact (h s k).1.inside.2
  rw [List.length_map, smul_eq_mul] at this
  rw [cap_eq] at hl
  omega

end Refine.SeedEngineFirm.Dispute
