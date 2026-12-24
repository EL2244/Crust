import Refine.Serac.Proof.Dealer.Calls
/-! # Points modulo 2^17 -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)

theorem or_three {a b c : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) : a ||| b * 2 ^ 8 ||| c * 2 ^ 16 = a + b * 2 ^ 8 + c * 2 ^ 16 := by
  have e1 := Nat.two_pow_add_eq_or_of_lt ha b
  have e2 := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := a + b * 2 ^ 8) (by omega) c
  rw [Nat.lor_comm a, Nat.mul_comm b, ← e1, Nat.lor_comm, Nat.mul_comm c, show 2 ^ 8 * b + a = a + b * 2 ^ 8 by ring, ← e2]; ring
theorem coordinates_spec (b : Slice U8) (next : Slice U64) (hb : b.val.length = 3 * next.val.length) :
    dealer.coordinates b next ⦃ r => r.val.length = next.val.length ∧ ∀ k < next.val.length,
      (r.val[k]!).val = (b.val[3 * k]!).val + (b.val[3 * k + 1]!).val * 2 ^ 8 + (b.val[3 * k + 2]!).val % 2 * 2 ^ 16 ⦄ := by
  unfold dealer.coordinates dealer.coordinates_loop
  have := b.property
  refine index_loop _ (fun j (r : Slice U64) => r.val.length = next.val.length ∧ ∀ k < j,
    (r.val[k]!).val = (b.val[3 * k]!).val + (b.val[3 * k + 1]!).val * 2 ^ 8 + (b.val[3 * k + 2]!).val % 2 * 2 ^ 16) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < next.val.length := by simpa using hj
    simp only [dealer.coordinates_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step with Residue.slice_at_spec b i1 (by omega) as ⟨x, hx⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with Residue.slice_at_spec b i5 (by omega) as ⟨y, hy⟩
    step as ⟨i8, e8⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step with Residue.slice_at_spec b i11 (by omega) as ⟨z, hz⟩
    step as ⟨i15, e15⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun k hk => ?_⟩
    rw [hr, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i c
      have bx : x.val < 2 ^ 8 := x.hBounds
      have by' : y.val < 2 ^ 8 := y.hBounds
      have one : z.val &&& 1 = z.val % 2 := Nat.and_one_is_mod _
      rw [U8.cast_U64_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)] at e8
      rw [UScalar.val_and, U8.cast_U64_val_eq, show (1#u64).val = 1 from rfl, one, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)] at e15
      rw [UScalar.val_or, UScalar.val_or, U8.cast_U64_val_eq, e8, e15, or_three bx by', hx, hy, hz, c, e1, e5, e4, e11, e10]
    · exact h2 k (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [dealer.coordinates_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun k hk => h2 k (by simpa using hk)⟩

theorem cast_low (m x : ℕ) : ((x % 2 ^ 17 : ℕ) : GR m 17) = x := by
  rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_mod, map_natCast]
theorem lane_cut {m : ℕ} {r v : List U64} (h : nats r = (nats v).map (· % 2 ^ 17)) (l : ℕ) : laneG m 17 1280 r l = laneG m 17 1280 v l := by
  unfold laneG along
  refine Finset.sum_congr rfl fun c _ => ?_
  beta_reduce
  have : (nats r)[c * 1280 + l]! = (nats v)[c * 1280 + l]! % 2 ^ 17 := by
    rw [h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases (nats v)[c * 1280 + l]? <;> rfl
  rw [this, cast_low]

/-- n vectors of m planes hold these points. -/
def Planes (m n : ℕ) (out : List (alloc.vec.Vec U64)) (a : ℕ → ℕ → GR m 17) : Prop := out.length = n ∧ ∀ k < n,
  (out[k]!).val.length = m * 1280 ∧ Under 17 (out[k]!).val ∧ ∀ l < 1280, laneG m 17 1280 (out[k]!).val l = a k l
theorem horner_ring_spec {e m n a} (out : Slice (alloc.vec.Vec U64)) (slot : U8) (next : Slice U64) (he : IsSmall e m) (hn : n < 2 ^ m)
    (hn' : n ≤ 31) (hs : slot.val < 2 ^ m) (h : Planes m n out.val a) (hl : next.val.length = m * 1280) :
    dealer.horner_ring out e slot next ⦃ r => Planes m n r.val fun k l =>
      a k l * (pointG m 17 k - inG m 17 slot.val) + laneG m 17 1280 next.val l ⦄ := by
  unfold dealer.horner_ring dealer.horner_ring_loop
  have hm : m ≤ 8 := by rcases he.1 with c | c | c <;> omega
  have len : (Slice.len out).val = n := by simp [h.1]
  refine index_loop _ (fun j (r : Slice (alloc.vec.Vec U64)) => Planes m n r.val fun k l =>
    if k < j then a k l * (pointG m 17 k - inG m 17 slot.val) + laneG m 17 1280 next.val l else a k l) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · rintro j it it' r hj e' ⟨h1, h2⟩
    rw [len] at hj
    simp only [dealer.horner_ring_loop.body, e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with to_vec' core.clone.CloneU64 (fun _ => rfl) next as ⟨sum, hsum⟩
    have e1 : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨y, hy⟩
    step with g_lift he y (by omega) as ⟨u, hu⟩
    step with g_lift he slot hs as ⟨w, hw⟩
    step with g_sub u w as ⟨x, hx⟩
    step with Residue.slice_at_spec r j (by omega) as ⟨v, hv⟩
    obtain ⟨a1, -, a3⟩ := h2 _ hj
    rw [← hv] at a1 a3
    simp only [lt_irrefl, if_false] at a3
    step with g_scaled he 1280 sum.slice v.deref x 17#usize (by rw [deref_val]; exact a1) (by simp) ((congrArg List.length hsum).trans hl) as ⟨s2, l2, q2⟩
    step with g_cut (alloc.vec.Vec.slice ⟨s2⟩) 17#usize (by simp) as ⟨s4, q4⟩
    have q4 : nats s4.val = (nats s2.val).map (· % 2 ^ 17) := q4
    step as ⟨v1, back, hv1, hb⟩
    step with wipe (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) v1 as ⟨v2⟩
    have l1 : (back v2).val.length = n := by simp [hb, h1]
    step as ⟨v3, back1, hv3, hb1⟩
    have l3 : (back1 v3).val.length = n := by simp [hb1, l1]
    step as ⟨s5, h5⟩
    refine ⟨_, rfl, by simp [h5, l3], fun k hk => ?_⟩
    rw [h5, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i c
      simp only [c, Nat.lt_succ_self, if_true]
      refine ⟨?_, fun z hz => ?_, fun l hl' => ?_⟩
      · show s4.val.length = _
        rw [← nats_length, q4, List.length_map, nats_length, l2]
      · have : z.val ∈ nats s4.val := List.mem_map_of_mem hz
        rw [q4] at this
        obtain ⟨o, -, eo⟩ := List.mem_map.1 this
        rw [← eo]; exact Nat.mod_lt _ (by norm_num)
      · show laneG m 17 1280 s4.val l = _
        have sv : sum.slice.val = next.val := hsum
        rw [lane_cut q4, q2 17 (by simp) l hl', deref_val, a3 l hl', sv, hx m hm 17 (by norm_num), hu.2 17 (by norm_num), hw.2 17 (by norm_num),
          hy, e1, pointG]
        ring
    · rename_i c
      rw [hb1, Slice.set_val_eq, get_set _ _ _ _ (by omega), if_neg c, hb, Slice.set_val_eq, get_set _ _ _ _ (by omega), if_neg c]
      simp only [show k < j.val + 1 ↔ k < j.val by omega]
      exact h2 k hk
  · rintro it it' r e' ⟨h1, h2⟩
    simp only [dealer.horner_ring_loop.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    have := h2 k hk
    simpa only [len, hk, if_true] using this

theorem slot_val {p : Profile} (hp : Row p) (a : Usize) (ha : a.val < slots p) : nunatak_cores.profile.Profile.slot p.cores a ⦃ r =>
    r.val < 2 ^ deg p.cores ∧ inG (deg p.cores) 17 r.val = slotRing p a.val ⦄ := by
  have hd := hp.cores.degree.2
  have := hp.sizes
  unfold nunatak_cores.profile.Profile.slot slotRing N slots f at *
  split
  · rename_i c
    exact (spec_ok _).2 ⟨by simp, by simp [c, inG, digits]⟩
  · rename_i c
    have c' : a.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
    step as ⟨x, hx⟩
    have : (UScalar.cast .U8 x).val = p.cores.n.val + a.val := by rw [UScalar.cast_val_eq, hx]; simp; omega
    rw [this, if_neg c']
    exact ⟨by omega, rfl⟩
theorem three_bytes (t : Tape) (i : ℕ) : number (read t i 3) % 2 ^ 17 = (t i).val + (t (i + 1)).val * 2 ^ 8 + (t (i + 2)).val % 2 * 2 ^ 16 := by
  have : read t i 3 = [t i, t (i + 1), t (i + 2)] := by simp [Refine.Mldsa.read, List.ofFn_succ]
  rw [this, number_cons, number_cons, number_cons]
  have := (t i).isLt; have := (t (i + 1)).isLt; have := (t (i + 2)).isLt
  simp only [number]
  simp; omega
theorem byte_at {y : List U8} {t : Tape} {i n k : ℕ} (h : bytes y = read t i n) (hk : k < n) : (y[k]!).val = (t (i + k)).val := by
  have l : y.length = n := by simpa [Refine.Mldsa.read] using congrArg List.length h
  have := congrArg (·[k]?) h
  simp only [bytes, Refine.Mldsa.read, List.getElem?_map, List.getElem?_eq_getElem (l ▸ hk : k < y.length), List.getElem?_ofFn, hk, _root_.dite_true,
    Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos y k (by omega), ← this]; rfl

theorem lane_drawn {m d i : ℕ} {t : Tape} {y : List U64} {b : List U8} (hb : bytes b = read t (i + 3 * (d * (m * 1280))) (3 * (m * 1280)))
    (hy : ∀ k < m * 1280, (y[k]!).val = (b[3 * k]!).val + (b[3 * k + 1]!).val * 2 ^ 8 + (b[3 * k + 2]!).val % 2 * 2 ^ 16) {l : ℕ} (hl : l < 1280) :
    laneG m 17 1280 y l = drawnRing m t i d l := by
  unfold laneG drawnRing along
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.1 hc
  have inside : c * 1280 + l < m * 1280 := by omega
  beta_reduce
  rw [Residue.nats_get, hy _ inside, byte_at hb (by omega), byte_at hb (by omega), byte_at hb (by omega), three_bytes,
    show i + 3 * ((d * m + c) * 1280 + l) = i + 3 * (d * (m * 1280)) + 3 * (c * 1280 + l) by ring]
  simp only [Nat.add_assoc]
theorem lane_first {m : ℕ} (hm : 1 ≤ m) {v : List U64} (hv : v.length = 1280) (n : ℕ) {l : ℕ} (hl : l < 1280) :
    laneG m 17 1280 (v ++ List.replicate n 0#u64) l = (((v[l]!).val : ℕ) : GR m 17) := by
  unfold laneG along
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hm) fun c _ hc => ?_]
  · beta_reduce
    rw [Residue.nats_get, pow_zero, mul_one, Nat.zero_mul, Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getElem!_eq_getElem?_getD]
  · beta_reduce
    rw [Residue.nats_get, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD,
      Residue.replicate_zero rfl, Nat.cast_zero, zero_mul]
theorem planes_zero {m n : ℕ} {z : alloc.vec.Vec U64} (hz : z.val = List.replicate (m * 1280) 0#u64) : Planes m n (List.replicate n z) fun _ _ => 0 :=
  ⟨by simp, fun k hk => by
    rw [show (List.replicate n z)[k]! = z by simp [hk], hz]
    refine ⟨by simp, fun u hu => by rw [List.eq_of_mem_replicate hu]; simp, fun l _ => ?_⟩
    unfold laneG along
    refine Finset.sum_eq_zero fun c _ => ?_
    beta_reduce
    rw [Residue.nats_get, Residue.replicate_zero rfl, Nat.cast_zero, zero_mul]⟩

theorem ring_loop {t i m} (c : nunatak_cores.profile.Profile) (v : Slice U64) (a top : Usize) (s : mldsa.keccak.Stream) (e : seed_engine.small.Small)
    (out : alloc.vec.Vec (alloc.vec.Vec U64)) (next : alloc.vec.Vec U64) (room : alloc.vec.Vec U8) (z : GR m 17) (he : IsSmall e m)
    (hn : c.n.val ≤ 31 ∧ c.n.val < 2 ^ m) (slot : nunatak_cores.profile.Profile.slot c a ⦃ r => r.val < 2 ^ m ∧ inG m 17 r.val = z ⦄)
    (hv : v.val.length = 1280) (h : Gives s t i) (htop : top.val = c.f.val + 1) (ho : Planes m c.n.val out.val fun _ _ => 0)
    (hx : next.val.length = m * 1280) (hy : room.val.length = 3 * (m * 1280)) (co : ℕ → ℕ → GR m 17)
    (c1 : ∀ l, ∀ d < c.f.val, co l d = drawnRing m t i d l) (c2 : ∀ l, co l c.f.val = (((v.val[l]!).val : ℕ) : GR m 17)) :
    dealer.share_ring_loop ⟨0#usize, top⟩ v c.form c.n c.f c.stages c.nonce_digits c.block_digits c.middle c.cell_bits c.masks c.slots
      c.approvers c.sealed a s e.m e.low v.len out next room ⦃ s' r _ _ => Gives s' t (i + 3 * (c.f.val * (m * 1280))) ∧
      Planes m c.n.val r.val fun k l => steps (co l) (pointG m 17 k - z) (c.f.val + 1) ⦄ := by
  have hm : 1 ≤ m := by rcases he.1 with c | c | c <;> omega
  unfold dealer.share_ring_loop
  refine index_loop _ (fun d (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U64) × alloc.vec.Vec U64 × alloc.vec.Vec U8) =>
    x.2.2.1.val.length = m * 1280 ∧ x.2.2.2.val.length = 3 * (m * 1280) ∧
    (Planes m c.n.val x.2.1.val fun k l => steps (co l) (pointG m 17 k - z) d) ∧
    Gives x.1 t (i + 3 * (min d c.f.val * (m * 1280)))) _ _ _ _ (by simp) ⟨hx, hy, ho, by simpa using h⟩ ?_ ?_
  · rintro d it it' ⟨st, r, y, b⟩ hd e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have h1' : y.slice.val.length = m * 1280 := h1
    have h2' : b.slice.val.length = 3 * (m * 1280) := h2
    simp only [dealer.share_ring_loop.body, e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    apply WP.spec_bind (Pₘ := fun x : mldsa.keccak.Stream × alloc.vec.Vec U64 × alloc.vec.Vec U8 => x.2.1.val.length = m * 1280 ∧
      x.2.2.val.length = 3 * (m * 1280) ∧ (∀ l < 1280, laneG m 17 1280 x.2.1.val l = co l d.val) ∧
      Gives x.1 t (i + 3 * (min (d.val + 1) c.f.val * (m * 1280))))
    · split
      · have hd' : d.val < c.f.val := by scalar_tac
        step with Mldsa.squeeze_spec st b.slice h4 as ⟨st', b', q1, q2, q3⟩
        rw [h2'] at q1 q2 q3
        rw [Nat.min_eq_left hd'.le] at q2 q3
        step with coordinates_spec (alloc.vec.Vec.deref ⟨b'⟩) y.slice (by rw [deref_val, h1']; exact q1) as ⟨y', p1, p2⟩
        rw [h1'] at p1 p2
        rw [deref_val] at p2
        refine ⟨p1, q1, fun l hl => (lane_drawn q2 p2 hl).trans (c1 l _ hd').symm, ?_⟩
        rwa [Nat.min_eq_left hd', show i + 3 * ((d.val + 1) * (m * 1280)) = i + 3 * (d.val * (m * 1280)) + 3 * (m * 1280) by ring]
      · have hd' : d.val = c.f.val := by scalar_tac
        step as ⟨y1, f1, f2⟩
        have l1 : (⟨y1⟩ : alloc.vec.Vec U64).val.length = m * 1280 := f1.trans h1'
        have lv : (Slice.len v).val = 1280 := by simp [hv]
        step as ⟨y2, back, g1, g2, g3⟩
        step as ⟨y3, g4⟩
        have big : 1280 ≤ m * 1280 := Nat.le_mul_of_pos_left _ hm
        have ey : (back y3).val = v.val ++ List.replicate (m * 1280 - 1280) 0#u64 := by
          rw [g3, g4, show (⟨y1⟩ : alloc.vec.Vec U64).val = y1.val from rfl, f2, Slice.length, h1']
          simp [List.setSlice!, hv, big]
        refine ⟨by rw [ey]; simp [hv]; omega, h2, fun l hl => by rw [ey, lane_first hm hv _ hl, hd', c2], ?_⟩
        rwa [show min (d.val + 1) c.f.val = min d.val c.f.val by omega]
    · rintro ⟨st', y', b'⟩ ⟨l1, l2, l3, l4⟩
      dsimp only at l1 l2 l3 l4
      simp only [uncurry_apply_pair]
      step with slot as ⟨u, u1, u2⟩
      step with horner_ring_spec r.slice u y'.deref he hn.2 hn.1 u1 h3 (by rw [deref_val]; exact l1) as ⟨s4, hq⟩
      obtain ⟨q1, q2⟩ := hq
      refine ⟨_, rfl, l1, l2, ⟨q1, fun k hk => ⟨(q2 k hk).1, (q2 k hk).2.1, fun l hl => ((q2 k hk).2.2 l hl).trans ?_⟩⟩, l4⟩
      simp only [deref_val, l3 l hl, u2, steps]
  · rintro it it' ⟨st, r, y, b⟩ e' ⟨_, _, h3, h4⟩
    dsimp only at h3 h4
    simp only [dealer.share_ring_loop.body, e', bind_tc_ok]
    rw [htop] at h3 h4
    rw [Nat.min_eq_right (Nat.le_succ _)] at h4
    exact (spec_ok _).2 ⟨_, rfl, h4, h3⟩

theorem share_ring_spec (W : Words64) {t i} (v : Slice U64) (p : Profile) (a : Usize) (s : mldsa.keccak.Stream) (hp : Row p) (ha : a.val < slots p)
    (hv : v.val.length = 1280) (h : Gives s t i) :
    dealer.share_ring v p a s ⦃ r s' => r.val.length = N p ∧ Gives s' t (i + 3 * (f p * (deg p.cores * 1280))) ∧ ∀ k < N p,
      (r.val[k]!).val.length = deg p.cores * 1280 ∧ Under 17 (r.val[k]!).val ∧ ∀ l < 1280, laneG (deg p.cores) 17 1280 (r.val[k]!).val l =
        valueAt (f p) (((v.val[l]!).val : ℕ) : GR (deg p.cores) 17) (fun d => drawnRing (deg p.cores) t i d l)
          (pointG (deg p.cores) 17 k - slotRing p a.val) ⦄ := by
  unfold dealer.share_ring
  have := umax W
  have sz := hp.cores.f_le
  have hn : p.cores.n.val ≤ 31 ∧ p.cores.n.val < 2 ^ deg p.cores := by
    have := hp.cores.degree.2; have := hp.cores.n_le; have := hp.cores.slots_le; omega
  step with NunatakCores.Proof.small_spec' hp.cores as ⟨e, he⟩
  have em := he.2.1
  have hm : deg p.cores ≤ 8 := by rcases he.1 with c | c | c <;> omega
  have lv : (Slice.len v).val = 1280 := by simp [hv]
  step with Usize.mul_spec (x := e.m) (y := v.len) (by rw [em, lv]; omega) as ⟨n1, e1⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n1 rfl as ⟨z, hz, _⟩
  step with alloc.vec.from_elem_spec _ z p.cores.n (clone_vec core.clone.CloneU64 (fun _ => rfl) z) as ⟨out, ho, _⟩
  step with Usize.mul_spec (x := e.m) (y := v.len) (by rw [em, lv]; omega) as ⟨n2, e2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n2 rfl as ⟨next, _, hx⟩
  rw [em, lv] at e1 e2
  have hx : next.val.length = deg p.cores * 1280 := hx.trans e2
  step with Usize.mul_spec (x := 3#usize) (y := next.len) (by simp; omega) as ⟨n3, e3⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n3 rfl as ⟨room, _, hy⟩
  step as ⟨top, htop⟩
  step with ring_loop p.cores v a top s e out next room _ he hn (slot_val hp a ha) hv h htop (ho ▸ planes_zero (e1 ▸ hz)) hx
    (hy.trans (by rw [e3]; simp [hx])) (fun l d => if d < f p then drawnRing (deg p.cores) t i d l else (((v.val[l]!).val : ℕ) : GR _ 17))
    (fun _ _ hd => if_pos hd) (fun _ => if_neg (lt_irrefl _)) as ⟨s', r, y, b, h1, hq⟩
  obtain ⟨h2, h3⟩ := hq
  step with wipe (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) y
  step with wipe (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
  exact ⟨h2, h1, fun k hk => ⟨(h3 k hk).1, (h3 k hk).2.1, fun l hl => ((h3 k hk).2.2 l hl).trans (steps_all ..)⟩⟩

end Refine.Serac.Proof.Dealer
