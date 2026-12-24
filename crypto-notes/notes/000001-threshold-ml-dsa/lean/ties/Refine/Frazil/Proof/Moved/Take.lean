import Refine.Frazil.Proof.Moved.Weights
/-! # The points of the key from the opened sums -/
noncomputable section
namespace Refine.Frazil.Moved
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Refine.SeedEngine.Large (P IsP pointP Fp RedP resP)
open Refine.Frazil.Sources (get_set)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Residue (at_spec slice_at_spec)
open _root_.MoulinTables (unwrapped)
variable {σ : Source} {p : Profile}

theorem residues_iff {m n : ℕ} {l : List ℕ} {f : ℕ → ZMod m} : l = residues n f ↔ l.length = n ∧ ∀ i < n, l[i]! = (f i).val := by
  refine ⟨by rintro rfl; exact ⟨by simp [residues], fun i hi => by simp [residues, hi]⟩, fun ⟨h1, h2⟩ => ?_⟩
  refine List.ext_getElem (by simp [residues, h1]) fun i a b => ?_
  rw [← getElem!_pos l i a, h2 i (h1 ▸ a)]; simp [residues]
theorem grid_eq (m count : ℕ) (g : ℕ → ℕ → ℕ) : ((List.range m).flatMap fun c => (List.range count).map (g c)) =
    (List.range (count * m)).map fun j => g (j / count) (j % count) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_cancel_left_eq]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp, Nat.mul_add_div (show 0 < count by omega), Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.add_zero]
theorem planes_iff {m n : ℕ} {l : List ℕ} {g : ℕ → GR m n} :
    l = planes 2816 g ↔ l.length = 2816 * m ∧ ∀ c < m, ∀ i < 2816, l[2816 * c + i]! = (coordsG m n (g i))[c]! := by
  rw [planes, grid_eq m 2816 fun c i => (coordsG m n (g i))[c]!]
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro rfl
    refine ⟨by simp, fun c hc i hi => ?_⟩
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, show (2816 * c + i) / 2816 = c by omega,
      show (2816 * c + i) % 2816 = i by omega]
  · refine List.ext_getElem (by simp [h1]) fun j a b => ?_
    rw [List.getElem_map, List.getElem_range, ← h2 _ (by omega) _ (by omega), Nat.div_add_mod, getElem!_pos l j a]
/-- The point of the mask is read from the sums of pieces times coordinates, at each width. -/
def sumG (σ : Source) (p : Profile) (s i c : ℕ) : ℕ :=
  ∑ b ∈ Finset.range σ.keys.sets.val.length, σ.moving i b * weight σ p (3 + movedLanes p + (σ.deg * s + c)) (σ.set b)
theorem giving_zero (σ : Source) : σ.giving 0 = Finset.range σ.keys.sets.val.length := by simp [Source.giving]
theorem overG_along (G : Good σ p) {s : ℕ} (hs : s < p.slots.val) (i : ℕ) {n : ℕ} (hn : n ≤ 32) :
    σ.overG n s (σ.moving i) = along (genG σ.deg n) σ.deg (sumG σ p s i) := by
  have := G.listed.sizes
  have := usize_big
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Draw.ringWeights_holds G.words _ G.fit ⟨BitVec.ofNat _ s⟩ (by rw [usize_mk_val _ (by omega), G.slots]; exact hs))
  rw [usize_mk_val _ (by omega)] at ho
  unfold Source.overG Source.form
  rw [giving_zero, along]
  simp only [sumG, Nat.cast_sum, Finset.sum_mul, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨x, -, -, hx⟩ := spec_imp_exists (WeighsG.narrow G ho σ.keys.sets.val[b]! ((Sources.sets_facts G.fit).2 b (Finset.mem_range.1 hb)))
  have e := hx n hn
  rw [← Gr.nats_at] at e
  rw [show phi (pointG σ.deg n) (slotG σ.keys.terms n s) (σ.set b) σ.me = onG σ n s (nats σ.keys.sets.val)[b]! from rfl, ← e, along, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => (mul_assoc ..).symm

theorem unwrapped_spec (x : U64) (h : x.val < P) : keygen.moved.unwrapped x ⦃ r => r.val = unwrapped (x.val : ℕ) ⦄ := by
  have e := Large.P_eq
  have u : unwrapped (x.val : ℕ) = if P - 4 ≤ x.val then (x.val : ℤ) - P else x.val := by
    have : ((x.val : ℕ) + 4 : MoulinTables.Fp) = ((x.val + 4 : ℕ) : MoulinTables.Fp) := by push_cast; rfl
    rw [unwrapped, this, ZMod.val_natCast, show MoulinTables.prime = 506115506930881 by decide, e]
    split <;> omega
  unfold keygen.moved.unwrapped
  refine spec_bind Large.primeP_spec fun a ha => ?_
  step as ⟨b, hb⟩
  have hx : (UScalar.hcast .I64 x).val = x.val := by
    rw [UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [u]
  split
  · simp only [lift, bind_tc_ok]
    refine spec_bind Large.primeP_spec fun c hc => ?_
    have hc' : (UScalar.hcast .I64 c).val = c.val := by
      rw [UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact Int.bmod_eq_of_le (by omega) (by omega)
    step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac), hr, hx, hc', hc]
  · rw [spec_ok, if_neg (by scalar_tac), hx]
theorem unwrapped_range (e : MoulinTables.Fp) : -4 ≤ unwrapped e ∧ unwrapped e < 2 ^ 49 := by
  have : (e + 4).val < 506115506930881 := (show MoulinTables.prime = 506115506930881 by decide) ▸ ZMod.val_lt _
  unfold unwrapped; omega
/-- The opened value of place i. -/
abbrev opening (o : Slice U64) (i : ℕ) : ℤ := unwrapped ((nats o.val)[i]! : ℕ)
theorem take_long_spec (x : Slice U32) (o : Slice U64) {n : ℕ} {f : ℕ → Fq} (hx : nats x.val = residues n f) (hn : n ≤ o.val.length) (ho : RedP o.val) :
    keygen.moved.take_long x o ⦃ r => nats r.val = residues n fun i => (opening o i : Fq) - f i ⦄ := by
  obtain ⟨l, hx⟩ := residues_iff.1 hx
  rw [nats_length] at l
  unfold keygen.moved.take_long keygen.moved.take_long_loop
  refine spec_mono (Gaps.slice_loop _ (fun j (v : U32) => IsQ v ((opening o j : Fq) - f j)) x ?_ ?_) fun r ⟨lr, pr⟩ =>
    residues_iff.2 ⟨by rw [nats_length, lr, l], fun i hi => ?_⟩
  · intro i it it' y hi e ly hy
    simp only [keygen.moved.take_long_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec o i (by omega)) fun a ha => ?_
    refine spec_bind (unwrapped_spec a (ha ▸ Large.redP_get ho _)) fun b hb => ?_
    have hq : (UScalar.hcast .I64 mldsa.ring.Q).val = 8380417 := by unfold mldsa.ring.Q; rfl
    have m1 := Int.emod_nonneg b.val (show (8380417 : ℤ) ≠ 0 by norm_num)
    have m2 := Int.emod_lt_of_pos b.val (show (0 : ℤ) < 8380417 by norm_num)
    refine spec_bind (Pₘ := fun c : I64 => c.val = b.val % 8380417) ?_ fun c hc => ?_
    · unfold core.num.I64.rem_euclid
      rw [if_neg (by rw [hq]; omega), hq]
      have e := IScalar.tryMkOpt_eq .I64 (b.val % 8380417)
      unfold IScalar.tryMk
      cases o : IScalar.tryMkOpt .I64 (b.val % 8380417) with
      | some r => rw [o] at e; exact (spec_ok _).2 e.1
      | none => rw [o] at e; exact absurd (by scalar_tac) e
    refine spec_bind (slice_at_spec y i (by omega)) fun d hd => ?_
    have h1 : IsQ (IScalar.hcast .U32 c) (opening o i.val) := by
      have : (IScalar.hcast .U32 c).val = (b.val % 8380417).toNat := by
        rw [IScalar.hcast_val_eq, hc]; simp only [UScalarTy.numBits]; omega
      refine ⟨by rw [this]; show _ < 8380417; omega, ?_⟩
      rw [res, this, ← Int.cast_natCast, Int.toNat_of_nonneg m1, opening, Gr.nats_at, ← ha, ← hb]
      exact ZMod.intCast_mod b.val 8380417
    have h2 : IsQ d (f i.val) := by
      have := hx i.val (by omega)
      rw [Gr.nats_at, ← hy, ← hd] at this
      exact ⟨this ▸ ZMod.val_lt _, by rw [res, this, ZMod.natCast_zmod_val]⟩
    refine spec_bind (subQ_spec _ d h1 h2) fun v hv => ?_
    step as ⟨z, hz⟩
    exact ⟨v, hv, by rw [hz]⟩
  · intro it it' y e
    simp [keygen.moved.take_long_loop.body, e]
  · have := pr i (by omega)
    rw [Gr.nats_at, ← this.2, res, ZMod.val_natCast, Nat.mod_eq_of_lt this.1]
theorem take_ring_spec {R : Type} [CommRing R] (two : (2 : R) ^ 64 = 0) (x o : Slice U64) (bits : Usize) (hb : bits.val < 64) (h2 : (2 : R) ^ bits.val = 0)
    (hx : 2816 ≤ x.val.length) (hn : 2816 ≤ o.val.length) (ho : RedP o.val) :
    keygen.moved.take_ring x o bits ⦃ r => r.val.length = x.val.length ∧ ∀ j < x.val.length, (r.val[j]!).val < 2 ^ bits.val ∧
      ((r.val[j]!).val : R) = (if j < 2816 then (opening o j : R) else 0) - (x.val[j]!).val ⦄ := by
  unfold keygen.moved.take_ring keygen.moved.take_ring_loop0 keygen.moved.take_ring_loop1
  refine spec_bind (index_loop _ (fun k (r : Slice U64) => r.val.length = x.val.length ∧ ∀ j,
      ((r.val[j]!).val : R) = (x.val[j]!).val - (if j < k then (opening o j : R) else 0))
    (fun r => r.val.length = x.val.length ∧ ∀ j, ((r.val[j]!).val : R) = (x.val[j]!).val - (if j < 2816 then (opening o j : R) else 0))
    _ _ _ (by simp) (by simp) ?_ ?_) fun y ⟨ly, py⟩ => ?_
  · rintro i it it' r hi e ⟨l, h⟩
    rw [BOTH_val] at hi
    simp only [keygen.moved.take_ring_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec r i (by omega)) fun a ha => ?_
    refine spec_bind (slice_at_spec o i (by omega)) fun b hb => ?_
    refine spec_bind (unwrapped_spec b (hb ▸ Large.redP_get ho _)) fun c hc => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, l], fun j => ?_⟩
    rw [hz, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j
      have e1 : ((IScalar.hcast .U64 c).val : R) = (c.val : R) := by
        rw [IScalar.hcast_val_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_def]
        simp only [UScalarTy.numBits]; push_cast; rw [show (18446744073709551616 : R) = 2 ^ 64 by norm_num, two]; ring
      rw [Gr.sub64 two, ha, h, if_neg (by omega), if_pos (by omega), e1, hc, opening, Gr.nats_at, hb, sub_zero]
    · rw [h]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' r e h
    simp only [keygen.moved.take_ring_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  refine spec_bind (Gaps.slice_loop _ (fun j (v : U64) => (v.val : R) = -((y.val[j]!).val : R)) y ?_ ?_) fun z ⟨lz, pz⟩ => ?_
  · intro i it it' w hi e lw hw
    simp only [keygen.moved.take_ring_loop1.body, e, bind_tc_ok]
    refine spec_bind (slice_at_spec w i (by omega)) fun a ha => ?_
    refine spec_bind (core.num.U64.wrapping_neg_spec a) fun b hb => ?_
    step as ⟨u, hu⟩
    refine ⟨b, ?_, by rw [hu]⟩
    rw [hb, Gr.cast_mod two, Nat.cast_sub (show a.val ≤ 2 ^ 64 from a.hBounds.le), ha, hw]; push_cast
    rw [show (18446744073709551616 : R) = 2 ^ 64 by norm_num, two, zero_sub]
  · intro it it' w e
    simp [keygen.moved.take_ring_loop1.body, e]
  refine spec_mono (Gr.cut_spec z bits hb) fun r hr => ⟨by rw [← nats_length, hr, List.length_map, nats_length, lz, ly], fun j hj => ?_⟩
  rw [← Gr.nats_at, hr, getElem!_pos _ _ (by simp; omega), List.getElem_map, ← getElem!_pos (nats z.val), Gr.nats_at]
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by rw [Gr.cast_mod h2, pz j (by omega), py, neg_sub]⟩
theorem ring_moved (G : Good σ p) {s : ℕ} (hs : s < p.slots.val) (x o : Slice U64) (bits : Usize) (hb : bits.val = heldBits p)
    (hx : nats x.val = planes 2816 fun i => σ.overG 32 s (σ.moving i)) (hn : 2816 ≤ o.val.length) (ho : RedP o.val) :
    keygen.moved.take_ring x o bits ⦃ r => nats r.val = planes 2816 fun i => (opening o i : GR σ.deg (heldBits p)) - σ.overG (heldBits p) s (σ.moving i) ⦄ := by
  have := heldBits_le p
  have := ringBits_le p
  have hd := G.degree.bounds
  obtain ⟨l, hx⟩ := planes_iff.1 hx
  rw [nats_length] at l
  refine spec_mono (take_ring_spec (R := GR σ.deg (heldBits p)) (two_pow_G _ (by omega)) x o bits (by omega) (two_pow_G _ (by omega)) (by omega) hn ho)
    fun r ⟨lr, pr⟩ => planes_iff.2 ⟨by rw [nats_length, lr, l], fun c hc i hi => ?_⟩
  have e : along (genG σ.deg (heldBits p)) σ.deg (fun d => (r.val[2816 * d + i]!).val) = (opening o i : GR σ.deg (heldBits p)) - σ.overG (heldBits p) s (σ.moving i) := by
    rw [overG_along G hs i (by omega), along, along, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_eq_single 0]
    · rw [(pr _ (by omega)).2, ← Gr.nats_at, hx 0 (by omega) i hi, overG_along G hs i le_rfl, coords_along G.degree (by norm_num) _ (by omega),
        Gr.cast_mod (two_pow_G _ (by omega)), if_pos (by omega)]
      simp
    · intro d hd' h0
      have hd' := Finset.mem_range.1 hd'
      rw [(pr _ (by omega)).2, ← Gr.nats_at, hx d hd' i hi, overG_along G hs i le_rfl, coords_along G.degree (by norm_num) _ hd',
        Gr.cast_mod (two_pow_G _ (by omega)), if_neg (by omega)]
      ring
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [← e, coords_along G.degree (by omega) _ hc, Gr.nats_at, Nat.mod_eq_of_lt (hb ▸ (pr _ (by omega)).1)]

/-- A loop that turns each vector of a list. -/
theorem each_loop {T : Type} {f g : ℕ → List ℕ} (abs : T → List ℕ) (v : alloc.vec.Vec T) {n : ℕ} (hv : v.val.map abs = (List.range n).map f)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T) (h : i.val < x.val.length), i.val < n → nextOf it = ok (some i, it') → abs x.val[i.val] = f i.val →
      body (it, x) ⦃ r => ∃ y, abs y = g i.val ∧ r = .cont (it', x.set i y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, v.len⟩, v) ⦃ r => r.val.map abs = (List.range n).map g ⦄ := by
  have l : v.val.length = n := by simpa using congrArg List.length hv
  refine index_loop _ (fun k (x : alloc.vec.Vec T) => x.val.map abs = (List.range n).map fun j => if j < k then g j else f j) _ _ _ _ (by simp)
    (by simpa using hv) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < n := by simpa [l] using hi
    have lx : x.val.length = n := by simpa using congrArg List.length h
    have at' : ∀ j (hj : j < x.val.length), abs x.val[j] = if j < i.val then g j else f j := fun j hj => by
      have := List.getElem_of_eq h (i := j) (by simpa using hj)
      simpa using this
    refine spec_mono (hs i it it' x (by omega) hi e (by rw [at', if_neg (by omega)])) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, rfl, List.ext_getElem (by simp [lx]) fun j a b => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_set, List.getElem_range]
    split
    · subst j; rw [hy, if_pos (by omega)]
    · rw [at']; exact if_congr (by omega) rfl rfl
  · intro it it' x e h
    refine spec_mono (hd it it' x e) fun _ hr => ⟨x, hr, h.trans (List.map_congr_left fun j hj => if_pos (by simpa [l] using hj))⟩
theorem take_from_spec (G : Good σ p) (x : Masks) (o : Slice U64) (hx : σ.Masked p x) (hn : 2816 ≤ o.val.length) (ho : RedP o.val) :
    Masks.take_from x p o ⦃ y => y.large = x.large ∧ σ.Moved p (opening o) y ⦄ := by
  unfold Masks.take_from Masks.take_from_loop0 Masks.take_from_loop1
  refine spec_bind (each_loop (g := fun s => residues (reach s) fun i => (opening o i : Fq) - σ.overQ s (σ.moving i)) (nats ·.val) x.long hx.long _ ?_ ?_)
    fun a ha => ?_
  · intro i it it' v h hi e hv
    simp only [Masks.take_from_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, back, hu, hback⟩
    refine spec_bind (take_long_spec u.slice o (hu ▸ hv) (by unfold reach; split <;> omega) ho) fun r hr => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, hr, by rw [hback]⟩
  · intro it it' v e
    simp [Masks.take_from_loop0.body, e]
  refine spec_bind (each_loop (g := fun s => planes 2816 fun i => (opening o i : GR σ.deg (heldBits p)) - σ.overG (heldBits p) s (σ.moving i)) (nats ·.val) x.ring hx.ring _ ?_ ?_)
    fun b hb => (spec_ok _).2 ⟨rfl, ha, hb⟩
  · intro i it it' v h hi e hv
    simp only [Masks.take_from_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, back, hu, hback⟩
    refine spec_bind (held_on G.listed) fun bits hbits => ?_
    refine spec_bind (ring_moved G hi u.slice o bits hbits (hu ▸ hv) hn ho) fun r hr => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, hr, by rw [hback]⟩
  · intro it it' v e
    simp [Masks.take_from_loop1.body, e]

end Refine.Frazil.Moved
