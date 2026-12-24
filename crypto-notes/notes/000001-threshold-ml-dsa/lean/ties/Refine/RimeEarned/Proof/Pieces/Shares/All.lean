import Refine.RimeEarned.Proof.Pieces.Shares.Fill
/-! # The draws of all vectors, and the digest of the memory -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
variable {i : ℕ} {sx : shares.Shares} {salt seeds : Bytes}
namespace Sh
/-- The words of the coefficients of a vector. -/
def words (n : ℕ) (X : ℕ → ℤ) : Bytes := (List.range n).flatMap fun p => le 4 (X p % 2 ^ 32).toNat
theorem words_spec (v : Slice SignedPoly) {n X} (hv : Holds n v.val X) (hn : n ≤ 2 ^ 11) :
    shares.words v ⦃ r => bytes r.val = words (256 * n) X ∧ r.val.length = 1024 * n ⦄ := by
  have := @usize_big
  have lv := hv.1
  unfold shares.words shares.words_loop
  step as ⟨c, hc⟩
  step as ⟨out, ho⟩
  step as ⟨m, hm⟩
  have hm : m.val = 256 * n := by simpa [lv] using hm
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = words k X ∧ y.val.length = 4 * k)
    _ _ _ _ (by simp) (by simp [words, ho]) ?_ ?_
  · rintro p it it' y hp e ⟨hy, ly⟩
    simp only [shares.words_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_read v a (by omega)) fun u hu => spec_bind (array_index u b (by show _ < 256; omega)) fun c hc => ?_
    have e1 : (IScalar.hcast .U32 c).val = (X p.val % 2 ^ 32).toNat := by
      rw [IScalar.hcast_val_eq, hc, hu, ha, hb, hv.2 _ (by omega)]; rfl
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr]; simp; omega⟩
    rw [hr, bytes_append, hy, Array.val_to_slice, u32_to_le, e1, words, words, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' y e ⟨hy, ly⟩
    simp only [shares.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hy, by omega⟩
/-- The digest of a vector. -/
def digestOf (φ : Fns) (ρ : Row) (X : ℕ → ℤ) : Bytes := φ.H "vector" [words (256 * (ρ.l + ρ.k)) X] 32
omit [rime_earned.Ext] in
theorem digestOf_congr {X Y : ℕ → ℤ} (h : ∀ p < 256 * (ρ.l + ρ.k), X p = Y p) : digestOf φ ρ X = digestOf φ ρ Y := by
  rw [digestOf, digestOf, words, words, List.flatMap_congr fun p hp => by rw [h p (List.mem_range.1 hp)]]
theorem put_digest_spec (C : Computes φ) (hρ : ρ.Sizes) (v : Slice SignedPoly) {X} (hv : Holds (ρ.l + ρ.k) v.val X) (out : alloc.vec.Vec U8)
    (ho : out.val.length ≤ 2 ^ 21) : shares.put_digest v out
      ⦃ r => bytes r.val = bytes out.val ++ digestOf φ ρ X ∧ r.val.length = out.val.length + 32 ⦄ := by
  have := @usize_big
  have := hρ.k
  unfold shares.put_digest
  simp only [lift, bind_tc_ok, index_full]
  refine spec_bind (h_spec _ "vector" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (words_spec v hv (by omega)) fun w ⟨hw, lw⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0, Slice.length]; omega)) fun f1 ⟨k1, _⟩ => spec_bind (secret_spec C k1 _) fun d hd => ?_
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun r hr => ⟨?_, by rw [hr]; simp⟩
  rw [hr, bytes_append, Array.val_to_slice, hd, deref_val, hw]; rfl
/-- The lists, seeds, keys and samplers from which all vectors are drawn. -/
structure Laid (φ : Fns) (sx : shares.Shares) (ρ : Row) (i : ℕ) (salt seeds : Bytes) : Prop where
  (sets : AreSets sx.sets.val (setsOf ρ i) ∧ sx.held.val = (ρ.held i).length) (places : nats sx.places.val = ρ.held i ++ ρ.own i)
  (keys : bytes sx.seeds.val = seeds ++ keysOf φ ρ i seeds (ρ.own i) ∧ seeds.length = 32 * (ρ.held i).length)
  (salted : bytes sx.salt.val = salt) (shapes : List.Forall₂ (Shaped · ρ ·) sx.shapes.val (ρ.gam :: ρ.sizes.map (·.v)))
/-- The draw of vector number a, and its range. -/
def drawOf (φ : Fns) (ρ : Row) (i : ℕ) (salt seeds : Bytes) (a : ℕ) : Option (ℕ → ℤ) :=
  if a < (ρ.held i).length then piece φ ρ (seedAt ρ i seeds (ρ.held i)[a]!) salt (ρ.held i)[a]!
  else noise φ ρ (seedAt ρ i seeds) salt (ρ.own i)[a - (ρ.held i).length]!
def boundOf (ρ : Row) (i a : ℕ) : ℕ := if a < (ρ.held i).length then 1024 * units ρ else 2 ^ 19
theorem Laid.length (h : Laid φ sx ρ i salt seeds) : sx.sets.val.length = (setsOf ρ i).length ∧
    sx.places.val.length = (setsOf ρ i).length ∧ sx.seeds.val.length = 32 * (setsOf ρ i).length := by
  refine ⟨h.sets.1.length_eq, by rw [← nats_length, h.places, setsOf_length, List.length_append], ?_⟩
  rw [← Rust.bytes_length, h.keys.1, List.length_append, h.keys.2, keysOf, flat_length fun _ => key_length _ _, setsOf_length]; omega
theorem draw_spec (C : Computes φ) (hx : IsRow x ρ) (h : Laid φ sx ρ i salt seeds) (a : Usize) (ha : a.val < (setsOf ρ i).length)
    (out : Slice SignedPoly) (ho : out.val.length = ρ.l + ρ.k) : shares.Shares.draw sx x a out ⦃ b w =>
      (b = true ↔ (drawOf φ ρ i salt seeds a.val).isSome) ∧ Drew ρ w.val (boundOf ρ i a.val) (drawOf φ ρ i salt seeds a.val) ⦄ := by
  have := @usize_big
  obtain ⟨l1, l2, l3⟩ := h.length
  have b := (setsOf_le (i := i) hx.1).1
  have ls := h.shapes.length_eq
  have ha' := setsOf_length (ρ := ρ) (i := i) ▸ ha
  have ep : (sx.places.val[a.val]!).val = if a.val < (ρ.held i).length then (ρ.held i)[a.val]! else (ρ.own i)[a.val - (ρ.held i).length]! := by
    rw [(place_at h.places).2]; simpa using both_at (ρ.held i) (ρ.own i) id id ha'
  unfold shares.Shares.draw drawOf boundOf
  by_cases c : a.val < (ρ.held i).length
  · rw [if_pos (show a < sx.held from show a.val < sx.held.val from h.sets.2 ▸ c), if_pos c, if_pos c]
    rw [if_pos c] at ep
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨z, z1, _⟩
    have z1 : bytes z.val = seedAt ρ i seeds (ρ.held i)[a.val]! := by
      rw [z1, seedAt, Row.held, idxOf_at c, ← part_left seeds (keysOf φ ρ i seeds (ρ.own i)) (by have := h.keys.2; omega), ← h.keys.1,
        ← bytes_part, List.slice, part, h1, h3, h2, Nat.add_sub_cancel_left]
    step as ⟨sh, hsh⟩
    have S : IsPieceShape sh ρ := by rw [hsh]; exact h.shapes.get (by simp [ls]) (by simp)
    refine spec_bind (vec_read _ a (by omega)) fun m hm => ?_
    have := piece_spec C hx S z sx.salt m out ho
    rwa [z1, h.salted, hm, ep, ← hm] at this
  · rw [if_neg (show ¬ a < sx.held from show ¬ a.val < sx.held.val from h.sets.2 ▸ c), if_neg c, if_neg c]
    rw [if_neg c] at ep
    have hm := of_own (get_mem (l := ρ.own i) (j := a.val - (ρ.held i).length) (by omega))
    refine spec_bind (vec_read _ a (by omega)) fun u hu => ?_
    have su := h.sets.1.at ha
    rw [← hu, setsOf, both_at _ _ _ _ ha', if_neg c] at su
    obtain ⟨z, z0, z1, -⟩ := group_size hx.1 hm.1
    refine spec_bind (size_spec su) fun k ek => spec_bind (shape_of_spec hx k ⟨z, z0, ek.trans z1⟩) fun j ⟨t, ht, ej, et⟩ => ?_
    have lj : j.val < sx.shapes.val.length := by simp [ls]; omega
    step as ⟨sh, hsh⟩
    obtain ⟨dr, rv⟩ := (rows_draw ρ hx.1).2 _ (List.getElem_mem ht)
    rw [← rv, et, ek] at dr
    have S : Shaped sh ρ (ρ.v ρ.groups[(ρ.own i)[a.val - (ρ.held i).length]!]!.length) := by
      have := h.shapes.get (i := t + 1) (by simp [ls]; omega) (by simp; omega)
      simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map] at this
      rw [← ek, ← et, rv, hsh]; simpa only [ej] using this
    step as ⟨i3, h3⟩
    refine spec_bind (cut_spec _ _ _ (by simp [Slice.length, l3]; omega)) fun key hkey => ?_
    have ekey : bytes key.val = groupKey φ ρ (seedAt ρ i seeds) ρ.groups[(ρ.own i)[a.val - (ρ.held i).length]!]! := by
      rw [hkey, bytes_part, deref_val, h.keys.1, h3, ← part_flat (f := fun n => groupKey φ ρ (seedAt ρ i seeds) ρ.groups[n]!)
        (fun _ => key_length _ _) (by omega), part, part, List.drop_append, List.drop_of_length_le (by have := h.keys.2; omega), h.keys.2,
        List.nil_append, Nat.mul_sub]
      rfl
    refine spec_bind (vec_read _ a (by omega)) fun m hm => ?_
    simp only [lift, bind_tc_ok]
    have := hx.sizes.k
    refine spec_bind (Gauss.blocks_spec S) fun nb hnb => spec_bind (C.noise key sx.salt _ nb (by omega)) fun B hB => ?_
    exact gaussian_spec hx dr S _ (by rw [deref_val, hB, hnb, usize_cast_u64, hm, ep, ekey, h.salted]; rfl) out ho
/-- Vector number a of a list of vectors of n polynomials. -/
def nthVector (n : ℕ) (v : List SignedPoly) (a : ℕ) : List SignedPoly := List.slice (n * a) (n * (a + 1)) v
omit [rime_earned.Ext] in
theorem nth_append {n k a : ℕ} {v w : List SignedPoly} (hv : v.length = n * k) (hw : w.length = n) (ha : a ≤ k) :
    nthVector n (v ++ w) a = if a = k then w else nthVector n v a := by
  unfold nthVector List.slice
  rw [Nat.mul_succ, Nat.add_sub_cancel_left]
  split_ifs with c
  · rw [c, List.drop_left' hv, List.take_of_length_le hw.le]
  · have : n * (a + 1) ≤ n * k := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    exact part_left v w (by omega)
/-- All draws are good, and d and v hold their digests and, on a row with a check, the vectors. -/
def AllDrawn (φ : Fns) (ρ : Row) (i : ℕ) (salt seeds : Bytes) (k : ℕ) (d : List U8) (v : List SignedPoly) : Prop :=
  bytes d = (List.range k).flatMap (fun a => digestOf φ ρ ((drawOf φ ρ i salt seeds a).getD 0)) ∧ ∀ a < k,
    Within (256 * (ρ.l + ρ.k)) (boundOf ρ i a) ((drawOf φ ρ i salt seeds a).getD 0) ∧
    (ρ.nc ≠ 0 → Holds (ρ.l + ρ.k) (nthVector (ρ.l + ρ.k) v a) ((drawOf φ ρ i salt seeds a).getD 0))
/-- v is empty on a row with no check, and else holds what the first k draws wrote. -/
def Kept (φ : Fns) (ρ : Row) (i : ℕ) (salt seeds : Bytes) (k : ℕ) (v : List SignedPoly) : Prop :=
  v.length = (if ρ.nc = 0 then 0 else (ρ.l + ρ.k) * k) ∧
    (ρ.nc ≠ 0 → ∀ a < k, Drew ρ (nthVector (ρ.l + ρ.k) v a) (boundOf ρ i a) (drawOf φ ρ i salt seeds a))
theorem keep_all_spec (C : Computes φ) (hx : IsRow x ρ) (h : Laid φ sx ρ i salt seeds) : shares.Shares.keep_all sx x ⦃ good y =>
    ∃ v, y = { sx with kept := v } ∧ Kept φ ρ i salt seeds (setsOf ρ i).length v.val ∧
      (good = true ↔ ρ.nc ≠ 0 → ∀ a < (setsOf ρ i).length, (drawOf φ ρ i salt seeds a).isSome) ⦄ := by
  have := @usize_big
  obtain ⟨l1, -⟩ := h.length
  obtain ⟨b, b'⟩ := setsOf_le (i := i) hx.1
  have hk := hx.sizes.k
  have nc : x.nc > 0#u64 ↔ ρ.nc ≠ 0 := by rw [← hx.nc]; exact Nat.pos_iff_ne_zero
  have m (k : ℕ) (hk : k ≤ (setsOf ρ i).length) : (ρ.l + ρ.k) * k ≤ 15 * 31180 := Nat.mul_le_mul (by omega) (by omega)
  unfold shares.Shares.keep_all
  refine spec_bind (Pₘ := fun p => p.1 = sx ∧ p.2.val = if ρ.nc = 0 then 0 else (setsOf ρ i).length) ?_ ?_
  · split_ifs with c z z
    · exact absurd z (nc.1 c)
    · exact (spec_ok _).2 ⟨rfl, by simp [l1]⟩
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
    · exact absurd (nc.2 z) c
  rintro ⟨_, count⟩ ⟨rfl, hc⟩
  dsimp only at hc
  have hc' : count.val ≤ (setsOf ρ i).length := by rw [hc]; split_ifs <;> omega
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (both_spec hx.first) fun n hn => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun z lz => ?_
  refine spec_bind (both_spec hx.first) fun n' hn' => spec_bind (Usize.mul_spec (by have := m _ hc'; rw [hn']; omega)) fun c _ => ?_
  unfold shares.Shares.keep_all_loop
  refine spec_bind (index_loop _ (fun k (y : Bool × alloc.vec.Vec SignedPoly × alloc.vec.Vec SignedPoly) =>
    y.2.1.val.length = ρ.l + ρ.k ∧ y.2.2.val.length = (ρ.l + ρ.k) * k ∧ (y.1 = true ↔ ∀ a < k, (drawOf φ ρ i salt seeds a).isSome) ∧
      ∀ a < k, Drew ρ (nthVector (ρ.l + ρ.k) y.2.2.val a) (boundOf ρ i a) (drawOf φ ρ i salt seeds a))
    (fun y : Bool × alloc.vec.Vec SignedPoly => y.2.val.length = (ρ.l + ρ.k) * count.val ∧
      (y.1 = true ↔ ∀ a < count.val, (drawOf φ ρ i salt seeds a).isSome) ∧
      ∀ a < count.val, Drew ρ (nthVector (ρ.l + ρ.k) y.2.val a) (boundOf ρ i a) (drawOf φ ρ i salt seeds a))
    _ _ _ (by simp) ⟨lz.trans hn, by simp, by simp, by simp⟩ ?_ ?_) fun ⟨good, v⟩ ⟨r1, r2, r3⟩ => ?_
  · rintro a it it' ⟨good, y, kept⟩ ha e ⟨ly, lk, hg, hA⟩
    have ha : a.val < (setsOf ρ i).length := lt_of_lt_of_le (by simpa using ha) hc'
    dsimp only at ly lk hg hA
    simp only [shares.Shares.keep_all_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (draw_spec C hx h a ha y.slice ly) fun ⟨b, w⟩ ⟨w1, w2⟩ => ?_
    dsimp only at w1 w2 ⊢
    have lw : w.val.length = ρ.l + ρ.k := let ⟨_, q, _⟩ := w2; q.1
    have := m a.val ha.le
    refine spec_bind (extend_spec' _ (clone_poly _ fun _ => rfl) _ _ (by simp [lw]; omega)) fun v hv => (spec_ok _).2 ?_
    rw [deref_val] at hv
    refine ⟨_, rfl, lw, by dsimp only; rw [hv, List.length_append, lk, Nat.mul_succ]; exact congrArg _ lw,
      by rw [Bool.and_eq_true, hg, w1, Nat.forall_lt_succ_right], fun a' ha' => ?_⟩
    dsimp only
    rw [hv, show (alloc.vec.Vec.mk w).val = w.val from rfl, nth_append lk lw (by omega)]
    split_ifs with q
    exacts [q ▸ w2, hA a' (by omega)]
  · rintro it it' ⟨good, y, kept⟩ e ⟨-, hy⟩
    simp only [shares.Shares.keep_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  dsimp only at r1 r2 r3 ⊢
  refine (spec_ok _).2 ⟨v, rfl, ⟨?_, fun z => ?_⟩, ?_⟩
  · rw [r1, hc]; split_ifs <;> simp
  · rwa [hc, if_neg z] at r3
  · rw [r2, hc]; split_ifs with z <;> simp [z]
/-- A vector comes from memory, or by a new draw where nothing is kept. -/
theorem vector_drew (C : Computes φ) (hx : IsRow x ρ) (h : Laid φ sx ρ i salt seeds)
    (K : Kept φ ρ i salt seeds (setsOf ρ i).length sx.kept.val) (a : Usize) (out : Slice SignedPoly)
    (ha : a.val < (setsOf ρ i).length) (ho : out.val.length = ρ.l + ρ.k) : shares.Shares.vector sx x a out ⦃ b w =>
      (b = true ↔ ρ.nc = 0 → (drawOf φ ρ i salt seeds a.val).isSome) ∧ Drew ρ w.val (boundOf ρ i a.val) (drawOf φ ρ i salt seeds a.val) ⦄ := by
  have := @usize_big
  have hk := hx.sizes.k
  obtain ⟨b1, b2⟩ := setsOf_le (i := i) hx.1
  obtain ⟨lk, K⟩ := K
  have m1 : (ρ.l + ρ.k) * (a.val + 1) ≤ (ρ.l + ρ.k) * (setsOf ρ i).length := Nat.mul_le_mul_left _ ha
  have m3 := Nat.mul_add_one (ρ.l + ρ.k) a.val
  unfold shares.Shares.vector
  step as ⟨e, he⟩
  split_ifs with c
  · have z : ρ.nc = 0 := by
      by_contra z
      rw [if_neg z, show sx.kept.val = [] by simpa [c] using he, List.length_nil] at lk
      omega
    exact spec_mono (draw_spec C hx h a ha out ho) fun ⟨b, w⟩ ⟨w1, w2⟩ => ⟨by simpa [z] using w1, w2⟩
  · have z : ρ.nc ≠ 0 := fun z => c (by rw [if_pos z, List.length_eq_zero_iff] at lk; simp [he, lk])
    rw [if_neg z] at lk
    have m2 : (ρ.l + ρ.k) * (setsOf ρ i).length ≤ 15 * 31180 := Nat.mul_le_mul (by omega) b1
    have el : out.len.val = ρ.l + ρ.k := by simp [ho]
    refine spec_bind (Usize.mul_spec (by rw [el]; omega)) fun i1 h1 => ?_
    step as ⟨i3, h3⟩
    refine spec_bind (Usize.mul_spec (by rw [el, h3]; omega)) fun i4 h4 => ?_
    rw [el] at h1 h4
    rw [h3] at h4
    refine spec_bind (vec_slice _ i1 i4 (ρ.l + ρ.k) (by omega) (by omega)) fun s1 e1 => ?_
    have H := K z _ ha
    rw [nthVector, Nat.mul_succ, ← h1, ← e1] at H
    have : s1.val.length = ρ.l + ρ.k := let ⟨_, q, _⟩ := H; q.1
    step as ⟨w, hw⟩
    exact ⟨by simp [z], hw ▸ H⟩
theorem digests_spec (C : Computes φ) (hx : IsRow x ρ) (h : Laid φ sx ρ i salt seeds)
    (K : Kept φ ρ i salt seeds (setsOf ρ i).length sx.kept.val) : shares.Shares.digests sx x ⦃ d good =>
      d.val.length = 32 * (setsOf ρ i).length ∧ (good = true ↔ ρ.nc = 0 → ∀ a < (setsOf ρ i).length, (drawOf φ ρ i salt seeds a).isSome) ∧
      ((∀ a < (setsOf ρ i).length, (drawOf φ ρ i salt seeds a).isSome) →
        AllDrawn φ ρ i salt seeds (setsOf ρ i).length d.val sx.kept.val) ⦄ := by
  have := @usize_big
  obtain ⟨l1, -⟩ := h.length
  obtain ⟨b, b'⟩ := setsOf_le (i := i) hx.1
  unfold shares.Shares.digests
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (both_spec hx.first) fun n hn => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun z lz => ?_
  refine spec_bind (Usize.mul_spec (by simp [l1]; omega)) fun c _ => ?_
  unfold shares.Shares.digests_loop
  refine index_loop _ (fun k (y : Bool × alloc.vec.Vec SignedPoly × alloc.vec.Vec U8) =>
    y.2.1.val.length = ρ.l + ρ.k ∧ y.2.2.val.length = 32 * k ∧ (y.1 = true ↔ ρ.nc = 0 → ∀ a < k, (drawOf φ ρ i salt seeds a).isSome) ∧
      ((∀ a < k, (drawOf φ ρ i salt seeds a).isSome) → AllDrawn φ ρ i salt seeds k y.2.2.val sx.kept.val))
    _ _ _ _ (by simp) ⟨lz.trans hn, by simp, by simp, fun _ => ⟨by simp, by simp⟩⟩ ?_ ?_
  · rintro a it it' ⟨good, y, d⟩ ha e ⟨ly, ld, hg, hA⟩
    have ha : a.val < (setsOf ρ i).length := by simpa [l1] using ha
    dsimp only at ly ld hg hA
    simp only [shares.Shares.digests_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vector_drew C hx h K a y.slice ha ly) fun ⟨b, w⟩ ⟨w1, X, w2, w3, w4⟩ => ?_
    dsimp only at w1 w2 ⊢
    refine spec_bind (put_digest_spec C hx.sizes _ (X := X) (by rw [deref_val]; exact w2) d (by omega)) fun d' ⟨hd, ld'⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, w2.1, by dsimp only; omega, ?_, fun c => ?_⟩
    · rw [Bool.and_eq_true, hg, w1, Nat.forall_lt_succ_right, imp_and]
    · obtain ⟨A1, A2⟩ := hA fun a' ha' => c a' (by omega)
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 (c a.val (by omega))
      have eX := w4 Y hY
      refine ⟨?_, fun a' ha' => ?_⟩
      · rw [hd, A1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hY, digestOf_congr eX]; rfl
      · by_cases q : a' = a.val
        · rw [q, hY, Option.getD_some]
          refine ⟨fun p hp => eX p hp ▸ w3 p hp, fun z => ?_⟩
          obtain ⟨X', v1, -, v3⟩ := K.2 z _ ha
          exact v1.congr (v3 Y hY)
        · exact A2 a' (by omega)
  · rintro it it' ⟨good, y, d⟩ e ⟨-, hy⟩
    simp only [shares.Shares.digests_loop.body, e, bind_tc_ok]
    rw [show sx.sets.len.val = (setsOf ρ i).length by simp [l1]] at hy
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem lists_spec (sx : shares.Shares) (h : sx.places.val.length = sx.sets.val.length) (hl : sx.sets.val.length ≤ 2 ^ 16) :
    shares.Shares.lists sx ⦃ r => r.val.length ≤ 2 ^ 21 ⦄ := by
  have := @usize_big
  unfold shares.Shares.lists shares.Shares.lists_loop
  simp only [lift, bind_tc_ok]
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length = 8 + 16 * k) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · intro a it it' y ha e ly
    have ha : a.val < sx.sets.val.length := by simpa using ha
    simp only [shares.Shares.lists_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_read _ a ha) fun u _ => spec_bind (extend_spec _ _ (by simp; omega)) fun y1 h1 => ?_
    refine spec_bind (vec_read _ a (by omega)) fun u' _ => spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun y2 h2 => ?_
    exact (spec_ok _).2 ⟨_, rfl, by simp [h2, h1]; omega⟩
  · intro it it' y e ly
    simp only [shares.Shares.lists_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at ly; omega⟩
theorem held_returns (C : Computes φ) (sx : shares.Shares) (hx : RimeEarned.IsRow gx.row ρ) (kept : Slice SignedPoly)
    (h : sx.places.val.length = sx.sets.val.length)
    (hl : sx.sets.val.length ≤ 2 ^ 16) (hp : sx.pairs.val.length ≤ 2 ^ 10) (hs : sx.seeds.val.length ≤ 2 ^ 21)
    (hk : kept.val.length ≤ 2 ^ 11) : shares.Shares.impl.held sx gx kept ⦃ _ => True ⦄ := by
  have := @usize_big
  unfold shares.Shares.impl.held
  simp only [lift, bind_tc_ok, index_full]
  refine spec_bind (h_spec _ "held" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => ?_
  refine spec_bind (part_spec k2 _ (by rw [l2, l1]; simp; omega)) fun f3 ⟨k3, l3⟩ => ?_
  have l3 : f3.input.length = 154 := by rw [l3, l2, l1]; simp
  refine spec_bind (part_spec k3 _ (by rw [l3]; simp; omega)) fun f4 ⟨k4, l4⟩ => ?_
  have l4 : f4.input.length = 194 := by rw [l4, l3]; simp
  refine spec_bind (part_spec k4 _ (by rw [l4]; simp [Slice.length]; omega)) fun f5 ⟨k5, l5⟩ => ?_
  have l5 : f5.input.length ≤ 2 ^ 11 := by rw [l5, l4]; simp [Slice.length]; omega
  refine spec_bind (part_spec k5 _ (by simp only [Slice.length, deref_val]; omega)) fun f6 ⟨k6, l6⟩ => ?_
  have l6 : f6.input.length ≤ 2 ^ 22 := by rw [l6]; simp only [Slice.length, deref_val]; omega
  refine spec_bind (words_spec _ (n := kept.val.length) ⟨rfl, fun _ _ => rfl⟩ hk) fun w ⟨_, lw⟩ => ?_
  refine spec_bind (part_spec k6 _ (by simp only [Slice.length, deref_val]; omega)) fun f7 ⟨k7, l7⟩ => ?_
  have l7 : f7.input.length ≤ 2 ^ 23 := by rw [l7]; simp only [Slice.length, deref_val]; omega
  refine spec_bind (lists_spec sx h hl) fun v lv => spec_bind (part_spec k7 _ (by simp only [Slice.length, deref_val]; omega)) fun f8 ⟨k8, l8⟩ => ?_
  have l8 : f8.input.length ≤ 2 ^ 24 := by rw [l8]; simp only [Slice.length, deref_val]; omega
  refine spec_bind (record_spec hx) fun r ⟨_, lr⟩ => ?_
  have lr : r.val.length ≤ 2 ^ 10 := lr
  refine spec_bind (part_spec k8 _ (by simp only [Slice.length, deref_val]; omega)) fun f9 ⟨k9, _⟩ => ?_
  exact spec_mono (secret_spec C k9 _) fun _ _ => trivial
theorem brief_any (C : Computes φ) (sx : shares.Shares) (g : group.Group) (r : alloc.vec.Vec U8) (hp : sx.pairs.val.length ≤ 2 ^ 10)
    (er : g.row.record = ok r) (lr : r.val.length ≤ 2 ^ 10) : shares.Shares.brief sx g
    ⦃ (bytes ·.val = φ.H "paired" [bytes g.gid.val, le 2 sx.i.val, bytes sx.pairs.val, bytes r.val] 32) ⦄ := by
  have := @usize_big
  unfold shares.Shares.brief
  simp only [lift, bind_tc_ok, er]
  refine spec_bind (h_spec _ "paired" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => ?_
  refine spec_bind (part_spec k2 _ (by rw [l2, l1]; simp [Slice.length]; omega)) fun f3 ⟨k3, l3⟩ => ?_
  have l3 : f3.input.length ≤ 2 ^ 11 := by rw [l3, l2, l1]; simp [Slice.length]; omega
  refine spec_bind (part_spec k3 _ (by simp only [Slice.length, deref_val]; omega)) fun f4 ⟨k4, _⟩ => ?_
  refine spec_mono (secret_spec C k4 _) fun a e => ?_
  simp only [deref_val, Array.val_to_slice] at e
  rw [e]; rfl
theorem brief_returns (C : Computes φ) (sx : shares.Shares) (hx : RimeEarned.IsRow gx.row ρ) (hp : sx.pairs.val.length ≤ 2 ^ 10) :
    ∃ k, shares.Shares.brief sx gx = ok k := by
  obtain ⟨r, er, -, lr⟩ := spec_imp_exists (record_spec hx)
  obtain ⟨k, e, -⟩ := spec_imp_exists (brief_any C sx gx r hp er lr)
  exact ⟨k, e⟩
end Sh
end Refine.RimeEarned.Pieces
