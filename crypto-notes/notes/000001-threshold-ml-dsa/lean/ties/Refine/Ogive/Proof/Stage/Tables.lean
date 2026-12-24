import Refine.Ogive.Proof.Bytes.Bits
import Refine.Ogive.Proof.Bytes.Lists
import Refine.Ogive.Proof.Stage.Streams
import Refine.Ogive.Proof.Stage.Public
import Refine.Ogive.Proof.Stage.Claim
import Refine.Ogive.Proof.Stage.Coin
/-! # The reply to Score -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

namespace Reply
abbrev Words := alloc.vec.Vec U64
/-- v holds the n words f 0 to f (n - 1). -/
def Has (v : Words) (n : ℕ) (f : ℕ → ℕ) : Prop := v.val.length = n ∧ ∀ i < n, (v.val[i]!).val = f i
theorem Has.at {v n f} (h : Has v n f) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i ⦃ x => x.val = f i.val ⦄ :=
  spec_mono (vec_at v i (h.1 ▸ hi)) fun _ hx => hx ▸ h.2 _ hi
theorem low_mod (w x : ℕ) : lowBits w (x % 2 ^ w) = lowBits w x :=
  List.map_congr_left fun e he => by rw [Nat.testBit_mod_two_pow]; simp [List.mem_range.1 he]
theorem flat_succ (F : ℕ → List Bool) (k : ℕ) : (List.range (k + 1)).flatMap F = (List.range k).flatMap F ++ F k := by
  simp [List.range_succ]
theorem flat_length (w : ℕ) (f : ℕ → ℕ) (k : ℕ) : ((List.range k).flatMap fun j => lowBits w (f j)).length = k * w := by
  induction k with
  | zero => simp
  | succ k ih => rw [flat_succ, List.length_append, ih, lowBits_length]; ring
theorem flat_le (F : ℕ → List Bool) {k s : ℕ} (h : k ≤ s) : ((List.range k).flatMap F).length ≤ ((List.range s).flatMap F).length := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => rw [flat_succ, List.length_append]; omega
theorem flat_total (F : ℕ → List Bool) (c s : ℕ) (h : ∀ k, (F k).length = c * (s - k)) :
    ∀ k ≤ s, 2 * ((List.range k).flatMap F).length = c * k * (2 * s + 1 - k) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, s = k + 1 + m := ⟨s - (k + 1), by omega⟩
    rw [flat_succ, List.length_append, Nat.mul_add, ih (by omega), h, show 2 * (k + 1 + m) + 1 - k = k + 3 + 2 * m by omega,
      show k + 1 + m - k = 1 + m by omega, show 2 * (k + 1 + m) + 1 - (k + 1) = k + 2 + 2 * m by omega]
    ring

variable {n s : ℕ} {P : List Bool} {out : pack.Bits} {x : link.Link} {G : Link}
/-- The byte of a veil. -/
def veilOf (φ : Fns) (G : Link) (d : Bytes) (places : List ℕ) (kit k : ℕ) : ℕ := number (G.H φ "veil" [d, le 2 places[k]!, le 2 (kit + k)] 1)
theorem veil_at (hX : Computes φ) (h : IsLink x G) (d : Array U8 64#usize) (kit : Usize) (v : alloc.vec.Vec Usize) {places : List ℕ}
    (hv : nats v.val = places) (small : ∀ k ∈ places, k < 64) (hk : kit.val + places.length ≤ 4096) (k : Usize) (hs : k.val < places.length)
    {β : Type} {next : U64 → Result β} {post : β → Prop}
    (rest : ∀ u : U64, u.val = veilOf φ G (bytes d.val) places kit.val k.val → u.val < 256 → next u ⦃ post ⦄) :
    (do let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v k
        let j ← kit + k
        let u ← stage.veil x d i j
        next u) ⦃ post ⦄ := by
  have l : v.val.length = places.length := by rw [← hv, nats_length]
  refine spec_bind (vec_at v k (by omega)) fun i hi => spec_bind (size_add _ _ (by omega)) fun j hj => ?_
  have ei : i.val = places[k.val]! := by rw [hi, ← nats_at, hv]
  have := small _ (ei ▸ Rime.Tie.get_mem hs)
  refine spec_bind (veil_spec hX h d i j (by omega) (by omega)) fun u hu => rest u ?_ hu.2
  rw [hu.1, veilOf, ei, hj]
theorem opened_spec (hX : Computes φ) (h : IsLink x G) (d : Array U8 64#usize) (kit : Usize) (v : alloc.vec.Vec Usize) {places : List ℕ}
    (hv : nats v.val = places) (small : ∀ k ∈ places, k < 64) (hk : kit.val + places.length ≤ 4096) (e : Usize) (he : e.val = places.length)
    (w : alloc.vec.Vec (Array U8 2#usize)) {o : List (ℕ × ℕ)} (hw : List.Forall₂ (fun a y => nats a.val = [y.1, y.2]) w.val o)
    (ho : o.length = places.length) (width : Usize) (h7 : width.val ≤ 7) (hb : IsBits out n P) (hn : P.length + places.length * width.val ≤ n) :
    stage.tables_loop0 ⟨0#usize, e⟩ d kit v w width x out ⦃ w' y => w' = w ∧ IsBits y n (P ++ (List.range places.length).flatMap fun k =>
      lowBits width.val ((o[k]!).1 + veilOf φ G (bytes d.val) places kit.val k)) ⦄ := by
  unfold stage.tables_loop0
  refine index_loop _ (fun i (z : alloc.vec.Vec (Array U8 2#usize) × pack.Bits) => z.1 = w ∧ IsBits z.2 n (P ++ (List.range i).flatMap
    fun k => lowBits width.val ((o[k]!).1 + veilOf φ G (bytes d.val) places kit.val k))) _ _ _ _ (by simp) ⟨rfl, by simpa using hb⟩ ?_ ?_
  · rintro k it it' ⟨_, y⟩ hi e' inv
    dsimp only at inv
    obtain ⟨rfl, hy⟩ := inv
    unfold stage.tables_loop0.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (vec_rel hw k rfl (by omega)) fun a ha => spec_bind (array_at _ _ (by simp)) fun b hb' => ?_
    have eb : b.val = (o[k.val]!).1 := by rw [hb']; exact (two_at ha).1
    have := b.hBounds
    refine veil_at hX h d kit v hv small hk k (by omega) fun u hu h256 => ?_
    have : (k.val + 1) * width.val ≤ places.length * width.val := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (put_spec hy _ width (by omega) (by rw [List.length_append, flat_length]; nlinarith)) fun y' hy' =>
      (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [core.num.U64.wrapping_add_val_eq, core.convert.num.FromU64U8.from_val_eq, size_eq, Nat.mod_eq_of_lt (by
      simp only [UScalarTy.numBits] at *; omega), eb, hu] at hy'
    rwa [flat_succ, ← List.append_assoc]
  · rintro it it' ⟨_, y⟩ e' inv
    dsimp only at inv
    obtain ⟨rfl, hy⟩ := inv
    unfold stage.tables_loop0.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, he ▸ hy⟩
theorem veils_spec (hX : Computes φ) (h : IsLink x G) (d : Array U8 64#usize) (kit : Usize) (v : alloc.vec.Vec Usize) {places : List ℕ}
    (hv : nats v.val = places) (small : ∀ k ∈ places, k < 64) (hk : kit.val + places.length ≤ 4096) (e : Usize) (he : e.val = places.length)
    (width : Usize) (h7 : width.val ≤ 7) (hb : IsBits out n P) (hn : P.length + places.length * width.val ≤ n) :
    stage.tables_loop1 ⟨0#usize, e⟩ d kit v width x out ⦃ y => IsBits y n (P ++ (List.range places.length).flatMap fun k =>
      lowBits width.val (veilOf φ G (bytes d.val) places kit.val k)) ⦄ := by
  unfold stage.tables_loop1
  refine index_loop _ (fun i (z : pack.Bits) => IsBits z n (P ++ (List.range i).flatMap
    fun k => lowBits width.val (veilOf φ G (bytes d.val) places kit.val k))) _ _ _ _ (by simp) (by simpa using hb) ?_ ?_
  · rintro k it it' y hi e' hy
    unfold stage.tables_loop1.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    refine veil_at hX h d kit v hv small hk k (by omega) fun u hu h256 => ?_
    have : (k.val + 1) * width.val ≤ places.length * width.val := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (put_spec hy _ width (by omega) (by rw [List.length_append, flat_length]; nlinarith)) fun y' hy' =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu] at hy'
    rwa [flat_succ, ← List.append_assoc]
  · rintro it it' y e' hy
    unfold stage.tables_loop1.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ hy⟩
theorem both_spec {a b : Words} {m f g} (ha : Has a m f) (hb : Has b m g) :
    stage.tables_loop2 ⟨0#usize, a.len⟩ a b ⦃ r => Has r m fun i => f i ^^^ g i ⦄ := by
  have la := ha.1
  unfold stage.tables_loop2
  refine index_loop _ (fun i (z : Words × Words) => z.2 = b ∧ Has z.1 m fun j => if j < i then f j ^^^ g j else f j) _ _ _ _ (by simp)
    ⟨rfl, by simpa using ha⟩ ?_ ?_
  · rintro k it it' ⟨y, _⟩ hi e inv
    dsimp only at inv
    obtain ⟨rfl, hy⟩ := inv
    have hi : k.val < m := by simpa [la] using hi
    have ly := hy.1
    unfold stage.tables_loop2.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (hb.at k hi) fun u hu => spec_bind (vec_put y k (by omega)) fun ⟨c, back⟩ ⟨hc, hback⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hback] using ly, fun j hj => ?_⟩
    dsimp only at hc hback ⊢
    rw [hback, set_at _ _ _ (by omega)]
    split
    · rename_i c'; subst c'
      rw [UScalar.val_xor, hu, hc, hy.2 _ hi]; simp
    · rw [hy.2 _ hj]; simp only [show j < k.val + 1 ↔ j < k.val by omega]
  · rintro it it' ⟨y, _⟩ e inv
    dsimp only at inv
    obtain ⟨rfl, hy⟩ := inv
    unfold stage.tables_loop2.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy.1, fun j hj => by rw [hy.2 j hj]; simp [la, hj]⟩

variable {size k : Usize} {c : ℕ} {e0 e1 zero own far cancel terms : Words} {f0 f1 eta psi psi' chi : ℕ → ℕ}
theorem spread_bit (w : U128) (v : Usize) (hv : v.val < 128) {β : Type} {next : U64 → Result β} {post : β → Prop}
    (rest : ∀ m : U64, Mask m (w.val.testBit v.val = true) → next m ⦃ post ⦄) :
    (do let i ← w >>> v
        let m ← stage.spread (UScalar.cast .U64 i)
        next m) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  refine spec_bind (stage_spread_spec _) fun m hm => rest m (hm.congr ?_)
  rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow, hi, Nat.testBit_shiftRight]; simp [UScalarTy.numBits]
theorem terms_spec (hc : size.val = c) (h128 : c ≤ 128) (hs : s ≤ 64) (hk : k.val < s) (h0 : Has e0 s f0) (h1 : Has e1 s f1)
    (hz : Has zero (s * (c + 1)) eta) (ht : terms.val.length = c) (bits : Array U128 2#usize) {b0 b1 : ℕ} (hb : nats bits.val = [b0, b1]) :
    stage.tables_loop3_loop0 ⟨0#usize, size⟩ size e0 e1 zero terms k bits ⦃ a b t => a = e0 ∧ b = e1 ∧ Has t c fun v =>
      (if b0.testBit v then f0 k.val ^^^ f1 k.val else 0) ^^^ (if b1.testBit v then f0 k.val else 0) ^^^ eta ((c + 1) * k.val + v) ⦄ := by
  unfold stage.tables_loop3_loop0
  refine index_loop _ (fun i (z : Words × Words × Words) => z.1 = e0 ∧ z.2.1 = e1 ∧ z.2.2.val.length = c ∧ ∀ v < i, (z.2.2.val[v]!).val =
    (if b0.testBit v then f0 k.val ^^^ f1 k.val else 0) ^^^ (if b1.testBit v then f0 k.val else 0) ^^^ eta ((c + 1) * k.val + v))
    _ _ _ _ (by simp) ⟨rfl, rfl, ht, by simp⟩ ?_ ?_
  · rintro v it it' ⟨_, _, t⟩ hi e inv
    dsimp only at inv
    obtain ⟨rfl, rfl, lt, ih⟩ := inv
    unfold stage.tables_loop3_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (array_at _ _ (by simp)) fun w0 hw0 => spread_bit w0 v (by omega) fun m0 hm0 => ?_
    refine spec_bind (array_at _ _ (by simp)) fun w1 hw1 => spread_bit w1 v (by omega) fun m1 hm1 => ?_
    refine spec_bind (h0.at k hk) fun p hp => spec_bind (h1.at k hk) fun q hq => spec_bind (h0.at k hk) fun r hr => ?_
    have big : (c + 1) * (k.val + 1) ≤ (c + 1) * s := Nat.mul_le_mul_left _ hk
    have big' : (c + 1) * s ≤ 129 * 64 := Nat.mul_le_mul (by omega) hs
    rw [Nat.mul_add, Nat.mul_one] at big
    refine spec_bind (size_add _ _ (by simp; omega)) fun i1 g1 => ?_
    replace g1 : i1.val = c + 1 := by simpa [hc] using g1
    refine spec_bind (size_mul _ _ (by rw [g1]; omega)) fun i2 g2 => ?_
    rw [g1] at g2
    refine spec_bind (size_add _ _ (by omega)) fun i3 g3 => spec_bind (hz.at i3 (by rw [Nat.mul_comm s]; omega)) fun u hu => ?_
    refine spec_bind (vec_put t v (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ => (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simpa [hback] using lt, fun j hj => ?_⟩
    dsimp only at hback ⊢
    rw [hback, set_at _ _ _ (by omega)]
    split
    · rename_i c'; subst c'
      rw [UScalar.val_xor, UScalar.val_xor, hm0.and_left, hm1.and_left, UScalar.val_xor, hp, hq, hr, hu, g3, g2, hw0, hw1]
      rw [show (bits.val[(0#usize).val]!).val = b0 from (two_at hb).1, show (bits.val[(1#usize).val]!).val = b1 from (two_at hb).2]
    · exact ih j (by omega)
  · rintro it it' ⟨_, _, t⟩ e inv
    dsimp only at inv
    obtain ⟨rfl, rfl, lt, ih⟩ := inv
    unfold stage.tables_loop3_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, lt, hc ▸ ih⟩
theorem rows_spec {t : ℕ → ℕ} (e : Usize) (he : e.val = s) (hc : size.val = c) (h128 : c ≤ 128) (hs : s ≤ 64) (hk : k.val < s)
    (ho : Has own (s * c) psi) (hx : Has cancel s chi) (ht : Has terms c t) (hb : IsBits out n P) (hn : P.length + c * (s - k.val) ≤ n) :
    stage.tables_loop3_loop1 ⟨0#usize, size⟩ size e out own cancel terms k ⦃ y a b => a = own ∧ b = cancel ∧
      IsBits y n (P ++ (List.range c).flatMap fun v => lowBits (s - k.val) ((t v ^^^ chi k.val ^^^ psi (c * k.val + v)) >>> k.val)) ⦄ := by
  unfold stage.tables_loop3_loop1
  refine index_loop _ (fun i (z : pack.Bits × Words × Words) => z.2.1 = own ∧ z.2.2 = cancel ∧ IsBits z.1 n (P ++ (List.range i).flatMap
    fun v => lowBits (s - k.val) ((t v ^^^ chi k.val ^^^ psi (c * k.val + v)) >>> k.val))) _ _ _ _ (by simp) ⟨rfl, rfl, by simpa using hb⟩ ?_ ?_
  · rintro v it it' ⟨y, _, _⟩ hi e' inv
    dsimp only at inv
    obtain ⟨rfl, rfl, hy⟩ := inv
    unfold stage.tables_loop3_loop1.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair, lift, under_eq, and_ones]
    have big : c * (k.val + 1) ≤ c * s := Nat.mul_le_mul_left _ hk
    have big' : c * s ≤ 128 * 64 := Nat.mul_le_mul h128 hs
    rw [Nat.mul_add, Nat.mul_one] at big
    refine spec_bind (ht.at v (by omega)) fun p hp => spec_bind (hx.at k hk) fun q hq => ?_
    refine spec_bind (size_mul _ _ (by rw [hc]; omega)) fun i2 g2 => ?_
    rw [hc] at g2
    refine spec_bind (size_add _ _ (by omega)) fun i3 g3 => spec_bind (ho.at i3 (by rw [Nat.mul_comm s]; omega)) fun u hu => ?_
    step as ⟨w, hw⟩
    refine spec_bind (size_sub _ _ (by omega)) fun r hr => ?_
    have : (v.val + 1) * (s - k.val) ≤ c * (s - k.val) := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (put_spec hy w r (by omega) (by rw [List.length_append, flat_length, hr, he]; nlinarith)) fun y' hy' =>
      (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_⟩
    rw [hr, he, hw, UScalar.val_xor, UScalar.val_xor, hp, hq, hu, g3, g2] at hy'
    rwa [flat_succ, ← List.append_assoc]
  · rintro it it' ⟨y, _, _⟩ e' inv
    dsimp only at inv
    obtain ⟨rfl, rfl, hy⟩ := inv
    unfold stage.tables_loop3_loop1.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hc ▸ hy⟩
/-- The bits of place k. -/
def placeBits (c s lo : ℕ) (kits : List Kit) (o : List (ℕ × ℕ)) (f0 f1 eta psi psi' chi : ℕ → ℕ) (k : ℕ) : List Bool :=
  (upTo c (fun y => let v := ((o[k]!).1 + (o[k]!).2 + y + lo) % c
      (if (kits[k]!).bits.1.testBit v then f0 k ^^^ f1 k else 0) ^^^ (if (kits[k]!).bits.2.testBit v then f0 k else 0) ^^^
        eta ((c + 1) * k + v) ^^^ chi k ^^^ psi (c * k + y)) ++
    [psi' (c * k + (o[k]!).1) ^^^ eta ((c + 1) * k + c)]).flatMap fun w => lowBits (s - k) (w >>> k)
theorem placeBits_length (c s lo kits o k) : (placeBits c s lo kits o f0 f1 eta psi psi' chi k).length = (c + 1) * (s - k) := by
  rw [placeBits, List.flatMap_append, upTo, List.flatMap_map, List.length_append, flat_length]; simp; ring
theorem places_spec {r : params.Row} {ρ : Row} (hr : IsRow r ρ) (e : Usize) (he : e.val = s) (hc : size.val = ρ.G) (hs : s ≤ 64)
    (w : alloc.vec.Vec pool.Kit) {kits : List Kit} (hw : List.Forall₂ IsKit w.val kits) (lk : kits.length = s)
    (w1 : alloc.vec.Vec (Array U8 2#usize)) {o : List (ℕ × ℕ)} (hw1 : List.Forall₂ (fun a y => nats a.val = [y.1, y.2]) w1.val o)
    (lo : o.length = s) (ro : ∀ y ∈ o, y.1 < ρ.G ∧ y.2 < ρ.G) (h0 : Has e0 s f0) (h1 : Has e1 s f1) (hz : Has zero (s * (ρ.G + 1)) eta)
    (ho : Has own (s * ρ.G) psi) (hf : Has far (s * ρ.G) psi') (hx : Has cancel s chi) (ht : terms.val.length = ρ.G) (hb : IsBits out n P)
    (hn : P.length + ((List.range s).flatMap (placeBits ρ.G s ρ.lo kits o f0 f1 eta psi psi' chi)).length ≤ n) :
    stage.tables_loop3 ⟨0#usize, e⟩ r.number r.n r.pieces r.piece r.v r.hid r.grid r.g r.bits r.a r.bnd r.level r.ln_mz r.nom r.tilt r.off r.nb
      w w1 size e out e0 e1 zero own far cancel terms ⦃ y =>
        IsBits y n (P ++ (List.range s).flatMap (placeBits ρ.G s ρ.lo kits o f0 f1 eta psi psi' chi)) ⦄ := by
  obtain ⟨-, g128, b7, l32⟩ := Row.G_le hr.1
  unfold stage.tables_loop3
  refine index_loop _ (fun i (z : alloc.vec.Vec pool.Kit × alloc.vec.Vec (Array U8 2#usize) × pack.Bits × Words × Words × Words × Words × Words × Words) =>
    z.1 = w ∧ z.2.1 = w1 ∧ z.2.2.2.1 = e0 ∧ z.2.2.2.2.1 = e1 ∧ z.2.2.2.2.2.1 = own ∧ z.2.2.2.2.2.2.1 = far ∧ z.2.2.2.2.2.2.2.1 = cancel ∧
    z.2.2.2.2.2.2.2.2.val.length = ρ.G ∧ IsBits z.2.2.1 n (P ++ (List.range i).flatMap (placeBits ρ.G s ρ.lo kits o f0 f1 eta psi psi' chi)))
    _ _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ht, by simpa using hb⟩ ?_ ?_
  · rintro k it it' ⟨_, _, y, _, _, _, _, _, t⟩ hi e' inv
    dsimp only at inv
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, lt, hy⟩ := inv
    have hk : k.val < s := by omega
    have room := flat_le (placeBits ρ.G s ρ.lo kits o f0 f1 eta psi psi' chi) (show k.val + 1 ≤ s from hk)
    rw [flat_succ, List.length_append, placeBits_length, Nat.add_mul, Nat.one_mul] at room
    unfold stage.tables_loop3.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair, lift, under_eq, and_ones, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_rel hw k rfl (by omega)) fun kit hkit => spec_bind (vec_rel hw1 k rfl (by omega)) fun a ha => ?_
    refine spec_bind (terms_spec hc g128 hs hk h0 h1 hz lt kit.bits hkit.2) ?_
    rintro ⟨_, _, t1⟩ inv
    simp only [uncurry'_pair] at inv
    obtain ⟨rfl, rfl, ht1⟩ := inv
    simp only [Std.uncurry_apply_pair]
    have oo := ro _ (Rime.Tie.get_mem (show k.val < o.length by omega))
    refine spec_bind (array_at _ _ (by simp)) fun p hp => spec_bind (array_at _ _ (by simp)) fun q hq => ?_
    replace hp : p.val = (o[k.val]!).1 := by rw [hp]; exact (two_at ha).1
    replace hq : q.val = (o[k.val]!).2 := by rw [hq]; exact (two_at ha).2
    refine spec_bind (lo_spec hr) fun z hz' => spec_bind (turn_spec t1.slice _ (e := ρ.bits) ht1.1 b7) fun t2 ⟨lt2, ht2⟩ => ?_
    have by' : (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.convert.num.FromU32U8.from p)
        (core.convert.num.FromU32U8.from q)) z).val = (o[k.val]!).1 + (o[k.val]!).2 + ρ.lo := by
      simp only [core.num.U32.wrapping_add_val_eq, core.convert.num.FromU32U8.from_val_eq, size_eq, hp, hq, hz', UScalarTy.numBits]
      omega
    rw [by'] at ht2
    have turned : Has ⟨t2⟩ ρ.G fun y => let v := ((o[k.val]!).1 + (o[k.val]!).2 + y + ρ.lo) % ρ.G
        (if (kits[k.val]!).bits.1.testBit v then f0 k.val ^^^ f1 k.val else 0) ^^^
          (if (kits[k.val]!).bits.2.testBit v then f0 k.val else 0) ^^^ eta ((ρ.G + 1) * k.val + v) := by
      refine ⟨lt2.trans ht1.1, fun i hi => ?_⟩
      rw [vec_mk_val, ht2 i hi, show i + ((o[k.val]!).1 + (o[k.val]!).2 + ρ.lo) = (o[k.val]!).1 + (o[k.val]!).2 + i + ρ.lo by ring]
      exact ht1.2 _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    refine spec_bind (rows_spec e he hc g128 hs hk ho hx turned hy (by rw [List.length_append]; omega)) ?_
    rintro ⟨y1, _, _⟩ inv
    simp only [uncurry'_pair] at inv
    obtain ⟨rfl, rfl, hy1⟩ := inv
    simp only [Std.uncurry_apply_pair]
    have big : ρ.G * (k.val + 1) ≤ ρ.G * s := Nat.mul_le_mul_left _ hk
    have big' : ρ.G * s ≤ 128 * 64 := Nat.mul_le_mul g128 hs
    have split : ρ.G * (k.val + 1) = ρ.G * k.val + ρ.G := by ring
    refine spec_bind (size_mul _ _ (by rw [hc]; omega)) fun i2 g2 => spec_bind (size_add _ _ (by simp; omega)) fun i3 g3 => ?_
    replace g3 : i3.val = k.val + 1 := by simpa using g3
    refine spec_bind (size_mul _ _ (by rw [hc, g3]; omega)) fun i4 g4 => ?_
    rw [hc] at g2; rw [hc, g3] at g4
    have lf := hf.1
    rw [Nat.mul_comm] at lf
    refine spec_bind (Tools.vec_range_spec _ i2 i4 (by omega) (by omega)) fun cut hcut => ?_
    have lc : cut.val.length = ρ.G := by rw [hcut, part_length _ (by omega)]; omega
    refine spec_bind (array_at _ _ (by simp)) fun p' hp' => ?_
    replace hp' : p'.val = (o[k.val]!).1 := by rw [hp']; exact (two_at ha).1
    refine spec_bind (entry_spec cut _ (by omega) (by simp; omega)) fun u hu => ?_
    replace hu : u.val = psi' (ρ.G * k.val + (o[k.val]!).1) := by
      rw [← hf.2 _ (by rw [Nat.mul_comm s]; omega), hu, core.convert.num.FromU32U8.from_val_eq, hp', hcut, part, ← g2]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
      rw [if_pos (by rw [← List.getElem!_eq_getElem?_getD]; omega)]
    refine spec_bind (size_add _ _ (by simp; omega)) fun i5 g5 => ?_
    replace g5 : i5.val = ρ.G + 1 := by simpa [hc] using g5
    have split' : (ρ.G + 1) * k.val = ρ.G * k.val + k.val := by ring
    have split'' : s * (ρ.G + 1) = ρ.G * s + s := by ring
    refine spec_bind (size_mul _ _ (by rw [g5]; omega)) fun i6 g6 => ?_
    rw [g5] at g6
    refine spec_bind (size_add _ _ (by omega)) fun i7 g7 => spec_bind (hz.at i7 (by omega)) fun v hv => ?_
    step as ⟨m, hm⟩
    refine spec_bind (size_sub _ _ (by omega)) fun j hj => ?_
    refine spec_bind (put_spec hy1 m j (by omega) (by
      rw [List.length_append, List.length_append, flat_length, hj, he]; omega)) fun y2 hy2 =>
      (spec_ok _).2 ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, turned.1, ?_⟩
    rw [hj, he, hm, UScalar.val_xor, hu, hv, g7, g6, hc] at hy2
    rw [flat_succ, placeBits, List.flatMap_append, upTo, List.flatMap_map, List.flatMap_singleton]
    simpa only [List.append_assoc] using hy2
  · rintro it it' ⟨_, _, y, _, _, _, _, _, t⟩ e' inv
    dsimp only at inv
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, lt, hy⟩ := inv
    unfold stage.tables_loop3.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ hy⟩
end Reply
open Reply

theorem tables_spec (hX : Computes φ) {τ : Terms} {r y a x l} (hf : τ.form = .three) (hr : IsRow r τ.row) (ha : IsPool τ y a)
    (hl : IsListing τ x l) (kit : Usize) (hk : kit.val + l.stage.places.length ≤ 4096) :
    stage.tables r y x kit ⦃ out => Same out (tables φ τ.row a l kit.val) ⦄ := by
  obtain ⟨-, g128, b7, -⟩ := Row.G_le hr.1
  obtain ⟨-, p3, l2, -⟩ := ha.three hf
  obtain ⟨st, below, -⟩ := hl.stage
  have small : ∀ k ∈ l.stage.places, k < 64 := fun k h => by have := below k h; have := hl.done.2; have := hl.attempts.2; omega
  have s64 := st.places.2
  have es : x.stage.places.len.val = l.stage.places.length := by rw [← st.places.1]; simp
  have ew : (UScalar.cast .Usize r.bits).val = τ.row.bits := by
    have : r.bits.val = τ.row.bits := by have := hr.2.2.2; rw [this]
    scalar_tac
  have big : l.stage.places.length * (τ.row.G + 1) ≤ 64 * 129 := Nat.mul_le_mul s64 (by omega)
  have big' : l.stage.places.length * τ.row.G ≤ 64 * 128 := Nat.mul_le_mul s64 g128
  unfold stage.tables tables
  simp only [lift, bind_tc_ok, wiped_new]
  generalize UScalar.cast .Usize r.bits = width at ew
  generalize x.stage.places.len = e at es
  refine spec_bind (circle_spec hr) fun size hc => ?_
  refine spec_bind (vec_rel ha.links.1 _ (n := 0) rfl (by omega)) fun led hled => spec_bind (vec_rel ha.links.1 _ (n := 1) rfl (by omega)) fun held hheld => ?_
  refine spec_bind (reply_bits_spec hr e (by omega)) fun n hn => spec_bind (bits_new_spec n) fun out hout => ?_
  set s := l.stage.places.length with hs
  set F := placeBits τ.row.G s τ.row.lo l.stage.kits l.stage.o (hidden φ a.links[0]! l.stage.d a.p)
    (hidden φ a.links[1]! l.stage.d ((a.p + 2) % 3))
    (fun m => (a.links[0]!).word φ "zero" l.stage.d m ^^^ (a.links[1]!).word φ "zero" l.stage.d m)
    ((a.links[0]!).word φ "row" l.stage.d) ((a.links[1]!).word φ "row" l.stage.d) (cancelling φ a.links[0]! l.stage.d) with hF
  have total : n.val = s * τ.row.bits + s * τ.row.bits + ((List.range s).flatMap F).length := by
    have := flat_total F (τ.row.G + 1) s (placeBits_length _ _ _ _ _) s le_rfl
    rw [show 2 * s + 1 - s = s + 1 by omega] at this
    rw [hn, es, Row.replyBits, ← this, Nat.mul_assoc 2]; omega
  refine spec_bind (Reply.opened_spec hX hled _ kit _ st.places.1 small hk e es _ st.o_rel st.o.2.1 width (by omega) hout
    (by rw [ew, ← hs]; simp; omega)) ?_
  rintro ⟨_, o1⟩ inv
  simp only [uncurry'_pair] at inv
  obtain ⟨rfl, h1⟩ := inv
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Reply.veils_spec hX hheld _ kit _ st.places.1 small hk e es width (by omega) h1
    (by rw [List.nil_append, flat_length, ew, ← hs]; omega)) fun o2 h2 => ?_
  have ed := st.names.1
  have ep := ha.places.2.2.1
  refine spec_bind (vectors_spec hX hled _ _ e (by omega)) fun e0 h0 => spec_bind (size_add _ _ (by simp; omega)) fun i1 g1 => ?_
  refine spec_bind (size_mod _ _ (by simp)) fun i2 g2 => spec_bind (vectors_spec hX hheld _ _ e (by omega)) fun e1 k1 => ?_
  replace g2 : i2.val = (a.p + 2) % 3 := by rw [g2, g1, ep]; rfl
  have words {u : link.Link} {U : Link} (hu : IsLink u U) (tag : String) {g : frame.Framed}
      (hg : IsFrame g (U.form.head ++ tag) ([U.key, U.pid, le 2 U.set] ++ [bytes x.stage.d.to_slice.val])) (m : Usize) {c : ℕ} (hm : m.val = c)
      (hc : c ≤ 64 * 129) : stage.words g m ⦃ v => Has v c (U.word φ tag l.stage.d) ⦄ := by
    rw [to_slice_val, ed] at hg
    exact spec_mono (words_spec hX hg m (by omega)) fun v hv => hm ▸ of_upTo hv
  refine spec_bind (stream_lit hX hled "zero") fun f hf => spec_bind (part_spec hX hf _) fun f hf => ?_
  refine spec_bind (size_add _ _ (by simp; omega)) fun j1 c1 => ?_
  replace c1 : j1.val = τ.row.G + 1 := by simpa [hc] using c1
  refine spec_bind (size_mul _ _ (by rw [es, c1]; omega)) fun m1 d1 => spec_bind (words hled _ hf m1 (by rw [d1, es, c1]) big) fun z0 hz0 => ?_
  refine spec_bind (stream_lit hX hheld "zero") fun f hf => spec_bind (part_spec hX hf _) fun f hf => ?_
  refine spec_bind (size_add _ _ (by simp; omega)) fun j1 c1 => ?_
  replace c1 : j1.val = τ.row.G + 1 := by simpa [hc] using c1
  refine spec_bind (size_mul _ _ (by rw [es, c1]; omega)) fun m1 d1 => spec_bind (words hheld _ hf m1 (by rw [d1, es, c1]) big) fun z1 hz1 => ?_
  refine spec_bind (stream_lit hX hled "row") fun f hf => spec_bind (part_spec hX hf _) fun f hf => ?_
  refine spec_bind (size_mul _ _ (by rw [es, hc]; omega)) fun m1 d1 =>
    spec_bind (words hled _ hf m1 (c := s * τ.row.G) (by rw [d1, es, hc]) (by omega)) fun own hown => ?_
  refine spec_bind (stream_lit hX hheld "row") fun f hf => spec_bind (part_spec hX hf _) fun f hf => ?_
  refine spec_bind (size_mul _ _ (by rw [es, hc]; omega)) fun m1 d1 =>
    spec_bind (words hheld _ hf m1 (c := s * τ.row.G) (by rw [d1, es, hc]) (by omega)) fun far hfar => ?_
  refine spec_bind (cancelling_spec hX hled _ e (by omega)) fun cancel hx => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun t ⟨_, lt⟩ => spec_bind (Reply.both_spec hz0 hz1) fun zero hz => ?_
  rw [ed, es] at h0 k1 hx
  rw [ep] at h0; rw [g2] at k1
  refine spec_bind (Reply.places_spec hr e es hc s64 _ st.kits.1 st.kits.2 _ st.o_rel st.o.2.1 st.o.2.2 (of_upTo h0) (of_upTo k1)
    hz hown hfar (of_upTo hx) (hc ▸ lt) h2 (by rw [List.length_append, List.nil_append, flat_length, flat_length, ew, ← hs, total])) fun o3 h3 => ?_
  refine spec_mono (to_vec_spec _) fun v hv => ?_
  rw [Same, hv, deref_val, h3.full (by
    rw [List.length_append, List.length_append, List.nil_append, flat_length, flat_length, ew, ← hs, total]), ew, hl.names.2.2.2.2.2.1]
  refine congrArg bitString (congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl) <;> refine List.flatMap_congr fun k _ => ?_
  · rw [← low_mod, Row.G, Nat.add_mod_mod]; rfl
  · rw [← low_mod, Row.G]; rfl
end Refine.Ogive
