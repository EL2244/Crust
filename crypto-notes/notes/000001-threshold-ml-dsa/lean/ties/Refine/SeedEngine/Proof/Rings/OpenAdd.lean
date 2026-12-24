import Refine.SeedEngine.Proof.Rings.Sizes
import Refine.SeedEngine.Proof.Rings.Lanes
import Refine.SeedEngine.Proof.Relay.Base
/-! # The coordinator: weighted sums of bundles modulo 2^n -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngine.Batch.Proof.Codes Classical
open Common (Bytes)
variable {P : Plan} {r m n κ count : ℕ}

/-- The weight of holder j at slot s stands at j κ + s. -/
def Weights (P : Plan) (w : List Eight) : Prop := w.length = P.terms.n.val * P.terms.slots.val ∧
  ∀ j < P.terms.n.val, ∀ s < P.terms.slots.val, G (degreeOf P.terms) w[j * P.terms.slots.val + s]! fun n =>
    weight (pointG (degreeOf P.terms) n) (slotG P.terms n s) (preparers P) j
theorem weights_spec (W : Words64) (h : RoundOk P r) : bundle.ring_weights P ⦃ w => Weights P w.val ⦄ := by
  have M := umax W
  obtain ⟨b1, b2, b3, -, -⟩ := valid_bounds h.terms
  have big := Nat.mul_le_mul b1 b3
  have fit := points_fit h.terms
  unfold bundle.ring_weights
  refine spec_bind (small_spec _ h.terms) fun e he => ?_
  step as ⟨t, ht⟩
  unfold bundle.ring_weights_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec Eight) => w.val.length = k ∧ ∀ i < k, G (degreeOf P.terms) w.val[i]! fun n =>
    weight (pointG (degreeOf P.terms) n) (slotG P.terms n (i % P.terms.slots.val)) (preparers P) (i / P.terms.slots.val))
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' w hi nx ⟨l, g⟩
    simp only [bundle.ring_weights_loop.body, nx, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    have sl : s.val < P.terms.slots.val := hs ▸ Nat.mod_lt _ b2
    have jl : j.val < P.terms.n.val := by rw [hj]; exact (Nat.div_lt_iff_lt_mul b2).2 (ht ▸ hi)
    refine spec_bind (slot_val P.terms s h.terms sl) fun a ha => ?_
    refine spec_bind (g_lagrange he P.parties.preparers j a fit h.parties (ha ▸ slotNum_lt h.terms sl) jl (by omega)) fun y hy => ?_
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by simp [ho, l], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · have : o.val[k]! = w.val[k]! := by rw [ho]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l ▸ c)]
      exact this ▸ g k c
    · have : o.val[i.val]! = y := by rw [ho, ← l]; simp
      rw [this, ← hj, ← hs]
      intro n hn
      rw [hy n hn]; beta_reduce; rw [slotG_eq, ha]; rfl
  · rintro it it' w nx ⟨l, g⟩
    simp only [bundle.ring_weights_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l.trans ht, fun j hj s hs => ?_⟩
    have := g (j * P.terms.slots.val + s) (ht ▸ plane_lt hj hs)
    rwa [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div b2, Nat.div_eq_of_lt hs, add_zero, Nat.mul_comm] at this

/-- Each of κ slots holds count points y. -/
def OnSlots (κ m n count : ℕ) (v : List (alloc.vec.Vec U64)) (y : ℕ → ℕ → GR m n) : Prop :=
  v.length = κ ∧ ∀ s < κ, (v[s]!).val.length = m * count ∧ ∀ i < count, laneG m n count (v[s]!).val i = y s i
theorem OnSlots.congr {v} {y z : ℕ → ℕ → GR m n} (h : OnSlots κ m n count v y) (e : ∀ s < κ, ∀ i < count, y s i = z s i) :
    OnSlots κ m n count v z := ⟨h.1, fun s hs => ⟨(h.2 s hs).1, fun i hi => ((h.2 s hs).2 i hi).trans (e s hs i hi)⟩⟩

theorem add_planes_spec {e : small.Small} (he : IsSmall e m) (n : Usize) (hn : n.val ≤ 64) (weights : Slice Eight)
    (slots : Slice (alloc.vec.Vec U64)) (planes : alloc.vec.Vec U64) {w : ℕ → (n : ℕ) → GR m n} {y} (lw : κ ≤ weights.val.length)
    (hw : ∀ s < κ, G m weights.val[s]! (w s)) (hs : OnSlots κ m n.val count slots.val y) (lp : planes.val.length = m * count) :
    bundle.add_ring_loop ⟨0#usize, slots.len⟩ e.m e.low n weights slots planes ⦃ x =>
      OnSlots κ m n.val count x.val fun s i => y s i + w s n.val * laneG m n.val count planes.val i ⦄ := by
  unfold bundle.add_ring_loop
  refine index_loop _ (fun k (x : Slice (alloc.vec.Vec U64)) => OnSlots κ m n.val count x.val fun s i =>
    y s i + if s < k then w s n.val * laneG m n.val count planes.val i else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · rintro s it it' x hk nx ⟨l, g⟩
    have hk : s.val < κ := by simpa [hs.1] using hk
    obtain ⟨a1, a2⟩ := g s.val hk
    simp only [bundle.add_ring_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨v, back, ev, hb⟩
    have ev : v = x.val[s.val]! := by rw [ev, getElem!_pos]
    refine spec_bind (Residue.slice_at_spec weights s (by omega)) ?_
    rintro _ rfl
    refine spec_bind (g_scaled he (count := count) v.slice (alloc.vec.Vec.deref planes) (hw s.val hk) n hn (by simpa using lp)
      (by show v.val.length = _; rw [ev, a1])) fun u ⟨u1, u2⟩ => (spec_ok _).2 ⟨_, rfl, by simp [hb, l], fun t ht => ?_⟩
    rw [hb, Slice.set_val_eq, set_get _ (by omega)]
    split
    · subst t
      refine ⟨u1, fun i hi => ?_⟩
      have e2 := a2 i hi
      beta_reduce at e2 ⊢
      rw [← ev, if_neg (lt_irrefl _), add_zero] at e2
      have := u2 i hi
      rw [deref_val] at this
      rw [if_pos (by omega), ← e2]
      exact this
    · refine ⟨(g t ht).1, fun i hi => ((g t ht).2 i hi).trans ?_⟩
      simp [show t < s.val + 1 ↔ t < s.val by omega]
  · rintro it it' x nx g
    simp only [bundle.add_ring_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, g.congr fun s h i _ => by rw [if_pos (by simpa [hs.1] using h)]⟩

theorem add_ring_spec (W : Words64) {e : small.Small} (he : IsSmall e m) (part : Slice U8) (n points : Usize) (hn : n.val ≤ 56)
    (hp : m * points.val < 2 ^ 56) (weights : Slice Eight) (slots : Slice (alloc.vec.Vec U64)) {w : ℕ → (n : ℕ) → GR m n} {y}
    (lw : κ ≤ weights.val.length) (hw : ∀ s < κ, G m weights.val[s]! (w s)) (hs : OnSlots κ m n.val points.val slots.val y) :
    bundle.add_ring e part (n, points) weights slots ⦃ o x =>
      (o = .Err .Malformed ∧ unpack n.val (m * points.val) (bytes part.val) = none) ∨
      (o = .Ok () ∧ (unpack n.val (m * points.val) (bytes part.val)).isSome ∧ OnSlots κ m n.val points.val x.val fun s i =>
        y s i + w s n.val * planesAt m n.val points.val ((unpack n.val (m * points.val) (bytes part.val)).getD []) i) ⦄ := by
  have M := umax W
  have hm := he.2.1
  simp only [bundle.add_ring]
  refine spec_bind (Usize.mul_spec (x := e.m) (y := points) (by rw [hm]; omega)) fun c hc => ?_
  rw [hm] at hc
  refine spec_bind (take_wide_spec W part c n (by omega) hn) fun o ho => ?_
  rw [hc] at ho
  rcases Take.cases ho with ⟨rfl, e'⟩ | ⟨v, l, rfl, e', hv⟩
  · simp only [Relay.branch_err, bind_tc_ok, Relay.passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e'⟩)
  simp only [Relay.branch_ok, bind_tc_ok]
  have hv : nats v.val = l := hv
  have lv : v.val.length = m * points.val := by rw [← nats_length, hv, (unpack_some e').2.1]
  refine spec_bind (add_planes_spec he n (by omega) weights slots v lw hw hs lv) fun x hx => (spec_ok _).2 (.inr ⟨rfl, by simp [e'], ?_⟩)
  rw [e', Option.getD_some, ← hv]
  exact hx

theorem add_rings_spec (W : Words64) (h : RoundOk P r) (msg : Messages) (a n points : Usize) (hn : n.val ≤ 56)
    (hp : degreeOf P.terms * points.val < 2 ^ 56) (weights : Slice Eight) (hw : Weights P weights.val) (slots : Slice (alloc.vec.Vec U64))
    (hs : OnSlots P.terms.slots.val (degreeOf P.terms) n.val points.val slots.val fun _ _ => 0) (lm : P.terms.n.val ≤ msg.val.length)
    (hm : ∀ j < P.terms.n.val, a.val + (degreeOf P.terms * points.val * n.val + 7) / 8 ≤ (owned msg.val)[j]!.length) :
    bundle.add_rings P.terms msg a (n, points) weights slots ⦃ o x =>
      (o = .Err .Malformed ∧ ¬ ∀ j < P.terms.n.val, (ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j]!).isSome) ∨
      (o = .Ok () ∧ (∀ j < P.terms.n.val, (ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j]!).isSome) ∧
        OnSlots P.terms.slots.val (degreeOf P.terms) n.val points.val x.val (onSlotG P (owned msg.val) a.val n.val points.val)) ⦄ := by
  have M := umax W
  obtain ⟨b1, b2, b3, -, -⟩ := valid_bounds h.terms
  have big := Nat.mul_le_mul b1 b3
  simp only [bundle.add_rings]
  refine spec_bind (small_spec _ h.terms) fun e he => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := points) (by rw [he.2.1]; omega)) fun c hc => ?_
  rw [he.2.1] at hc
  refine spec_bind (Wide.bytes_spec W c n (by omega) hn) fun len hl => ?_
  rw [hc] at hl
  unfold bundle.add_rings_loop
  refine span_loop stepsSize _ (fun k (x : Slice (alloc.vec.Vec U64)) =>
    (∀ j < k, (ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j]!).isSome) ∧
    OnSlots P.terms.slots.val (degreeOf P.terms) n.val points.val x.val fun s i => ∑ j ∈ range k,
      weight (pointG (degreeOf P.terms) n.val) (slotG P.terms n.val s) (preparers P) j * planesAt (degreeOf P.terms) n.val points.val
        ((ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j]!).getD []) i) _ _ _ _ ⟨by simp, by simpa using hs⟩ ?_ ?_
  · rintro j it it' x - hj nx ⟨g1, g2⟩
    have room := hm j.val hj
    have next := Nat.mul_le_mul_right P.terms.slots.val (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at next
    simp only [bundle.add_rings_loop.body, nx, bind_tc_ok]
    step as ⟨v, hv⟩
    have ev : bytes v.val = (owned msg.val)[j.val]! := by rw [owned_at (by omega), hv]
    rw [← ev, bytes_length] at room
    have vb : v.val.length ≤ Usize.max := v.property
    step as ⟨b, hb⟩
    refine spec_bind (range_spec v a b hb (by omega)) fun part ⟨ep, _⟩ => ?_
    step as ⟨c', hc'⟩
    have lw := hw.1
    step as ⟨u, u1, u2⟩
    have lu : u.val.length = weights.val.length - c'.val := u2
    refine spec_bind (add_ring_spec W he part n points hn hp u x (κ := P.terms.slots.val) (by omega) (fun s hs' => by
      have : u.val[s]! = weights.val[j.val * P.terms.slots.val + s]! := by
        rw [u1, hc']; simp [List.getElem!_eq_getElem?_getD]
      exact this ▸ hw.2 j.val hj s hs') g2) ?_
    rintro ⟨o, z⟩ ho
    have er : unpack n.val (degreeOf P.terms * points.val) (bytes part.val) =
        ringValues (degreeOf P.terms) a.val n.val points.val (owned msg.val)[j.val]! := by rw [ep, ev, hl, ringValues]
    rw [er] at ho
    rcases ho with ⟨rfl, e'⟩ | ⟨rfl, e', g⟩
    · show (core.result.Result.Insts.CoreOpsTry.branch _ >>= _) ⦃ _ ⦄
      simp only [Relay.branch_err, bind_tc_ok, Relay.passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, .inl ⟨rfl, fun c => ?_⟩⟩)
      have := c j.val hj
      rw [e'] at this
      cases this
    · show (core.result.Result.Insts.CoreOpsTry.branch _ >>= _) ⦃ _ ⦄
      simp only [Relay.branch_ok, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, fun i hi => ?_, by simpa only [sum_range_succ] using g⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      exacts [g1 i c, e']
  · rintro it it' x nx ⟨g1, g2⟩
    simp only [bundle.add_rings_loop.body, nx, bind_tc_ok]
    rw [show max (0#usize).val P.terms.n.val = P.terms.n.val by simp] at g1 g2
    exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, g1, g2⟩⟩

end Refine.SeedEngine.Batch.Words.Rings
