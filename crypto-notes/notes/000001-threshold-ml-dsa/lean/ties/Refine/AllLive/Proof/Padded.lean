import Refine.AllLive.Proof.Ranges
/-! # padded.rs: cells, their sums and the opening of a sum -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open Refine.Mldsa (Under read_spec)

/-! ## One polynomial -/
theorem add_poly_spec (sign : U32) (x : Poly) (bits : U32) (sum : Poly) (hb : bits.val ≤ 11) :
    padded.add_poly sign x bits sum ⦃ y => ∀ j < 256,
      (y.val[j]!).val = ((sum.val[j]!).val + sign.val * (x.val[j]!).val) % 2 ^ bits.val ⦄ := by
  unfold padded.add_poly padded.add_poly_loop
  refine spec_mono (fill_loop _ (fun j (u : U32) => u.val = ((sum.val[j]!).val + sign.val * (x.val[j]!).val) % 2 ^ bits.val)
    _ _ sum (by simp) (by simp) ?_ ?_) fun y h j hj => h.1 j (by simp) hj
  · intro i it it' s _ hi e _ h2
    unfold padded.add_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (read_spec s i hi) fun a ha => spec_bind (read_spec x i hi) fun b hb' => ?_
    have p : 2 ^ bits.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hb
    have p0 : 0 < 2 ^ bits.val := by positivity
    step as ⟨m, hm⟩
    have hm' : m.val = 2 ^ bits.val := by rw [hm, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
    step as ⟨n, hn⟩
    step as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    have d : 2 ^ bits.val ∣ 2 ^ 32 := pow_dvd_pow 2 (by omega)
    have z : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [UScalar.val_and, hn, hm', Nat.and_two_pow_sub_one_eq_mod, core.num.U32.wrapping_add_val_eq,
      core.num.U32.wrapping_mul_val_eq, z, Nat.mod_mod_of_dvd _ d, Nat.add_mod, Nat.mod_mod_of_dvd _ d, ← Nat.add_mod, ha, hb',
      h2 _ (.inr le_rfl)]
  · intro it it' s e
    simp [padded.add_poly_loop.body, e]
theorem high_spec (bits : U32) (w : Poly) (hb : 10 ≤ bits.val ∧ bits.val ≤ 11) (hw : Red w) :
    padded.high bits w ⦃ y => ∀ j < 256, (y.val[j]!).val = ((w.val[j]!).val + (w.val[j]!).val / 2 ^ 10) / 2 ^ (23 - bits.val) ⦄ := by
  unfold padded.high padded.high_loop
  refine spec_mono (fill_loop _ (fun j (u : U32) => u.val = ((w.val[j]!).val + (w.val[j]!).val / 2 ^ 10) / 2 ^ (23 - bits.val))
    _ _ w (by simp) (by simp) ?_ ?_) fun y h j hj => h.1 j (by simp) hj
  · intro i it it' s _ hi e _ h2
    unfold padded.high_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (read_spec s i hi) fun a ha => spec_bind (read_spec s i hi) fun b hb' => ?_
    rw [h2 _ (.inr le_rfl)] at ha hb'
    have lt : (w.val[i.val]!).val < 8380417 := hw _ hi
    step as ⟨c, hc⟩
    step as ⟨n, hn⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    have z : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [hd, Nat.shiftRight_eq_div_pow, core.num.U32.wrapping_add_val_eq, hc, Nat.shiftRight_eq_div_pow, ha, hb', hn, z,
      Nat.mod_eq_of_lt (by omega)]
  · intro it it' s e
    simp [padded.high_loop.body, e]
theorem middle_spec (bits : U32) (n : U64) (x : Poly) (hb : bits.val ≤ 11) (hn : n.val ≤ 25) (hx : Under (2 ^ 11) x) :
    padded.middle bits n x ⦃ y => ∀ j < 256,
      (y.val[j]!).val = (2 * (x.val[j]!).val + n.val) * q / 2 ^ (bits.val + 1) % q ⦄ := by
  unfold padded.middle padded.middle_loop
  refine spec_mono (fill_loop _ (fun j (u : U32) => u.val = (2 * (x.val[j]!).val + n.val) * q / 2 ^ (bits.val + 1) % q)
    _ _ x (by simp) (by simp) ?_ ?_) fun y h j hj => h.1 j (by simp) hj
  · intro i it it' s _ hi e _ h2
    unfold padded.middle_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (read_spec s i hi) fun a ha => ?_
    rw [h2 _ (.inr le_rfl)] at ha
    have lt : a.val < 2 ^ 11 := ha ▸ hx _ hi
    have ea : (core.convert.num.FromU64U32.from a).val = a.val := by simp
    have eq : (core.convert.num.FromU64U32.from mldsa.ring.Q).val = 8380417 := by unfold mldsa.ring.Q; rfl
    generalize core.convert.num.FromU64U32.from a = a' at ea ⊢
    generalize core.convert.num.FromU64U32.from mldsa.ring.Q = Q at eq ⊢
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨k, hk⟩
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    have : (UScalar.cast .U32 m).val = m.val := by scalar_tac
    rw [this, hm, hk, Nat.shiftRight_eq_div_pow, hf, hd, hc, hg, ea, eq, ha]
  · intro it it' s e
    simp [padded.middle_loop.body, e]

/-! ## Runs of polynomials -/
theorem padded_add_spec (x : Slice Poly) (bits : U32) (sum : Slice Poly) (hb : bits.val ≤ 11) (hl : x.length = sum.length) :
    padded.add x bits sum ⦃ y => y.length = sum.length ∧ AllUnder (2 ^ bits.val) y.val y.length ∧
      ∀ p < 256 * sum.length, word y.val p = (word sum.val p + word x.val p) % 2 ^ bits.val ⦄ := by
  unfold padded.add padded.add_loop
  have hl' : x.val.length = sum.val.length := hl
  refine spec_mono (fill_list (·.val) _ (fun l (a : Poly) => ∀ j < 256,
    (a.val[j]!).val = (((sum.val[l]!).val[j]!).val + ((x.val[l]!).val[j]!).val) % 2 ^ bits.val) _ _ sum (by simp) (by simp [hl']) ?_ ?_) ?_
  · intro l it it' s _ hi e hs _ h2
    have hi' : l.val < x.val.length := by simpa using hi
    unfold padded.add_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index x l hi') fun a ha => ?_
    step as ⟨u, back, hu, hback⟩
    refine spec_bind (add_poly_spec _ a bits u hb) fun y hy => (spec_ok _).2 ⟨_, y, fun j hj => ?_, by rw [hback]; simp, rfl⟩
    rw [hy j hj, ha, hu, ← getElem!_pos s.val l.val, h2 _ (.inr le_rfl)]; simp
  · intro it it' s e
    simp [padded.add_loop.body, e]
  · rintro y ⟨h1, h2, -⟩
    have h1' : y.val.length = sum.val.length := h1
    refine ⟨h1, ⟨le_rfl, fun l hl j hj => ?_⟩, fun p hp => ?_⟩
    · rw [h2 l (by simp) (by simpa [hl', ← h1'] using hl) j hj]; exact Nat.mod_lt _ (by positivity)
    · have : p / 256 < sum.val.length := by have : p < 256 * sum.val.length := hp; omega
      exact h2 _ (by simp) (by simpa [hl'] using this) _ (by omega)
theorem subtract_spec (x : Slice Poly) (bits : U32) (sum : Slice Poly) (hb : bits.val ≤ 11) (hl : x.val.length = sum.val.length) :
    padded.subtract x bits sum ⦃ y => y.val.length = sum.val.length ∧ AllUnder (2 ^ bits.val) y.val y.val.length ∧
      ∀ p < 256 * sum.val.length, (word y.val p : ZMod (2 ^ bits.val)) = word sum.val p - word x.val p ⦄ := by
  unfold padded.subtract padded.subtract_loop
  refine spec_mono (fill_list (·.val) _ (fun l (a : Poly) => ∀ j < 256, (a.val[j]!).val =
    (((sum.val[l]!).val[j]!).val + (2 ^ 32 - 1) * ((x.val[l]!).val[j]!).val) % 2 ^ bits.val) _ _ sum (by simp) (by simp [hl]) ?_ ?_) ?_
  · intro l it it' s _ hi e hs _ h2
    have hi' : l.val < x.val.length := by simpa using hi
    unfold padded.subtract_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index x l hi') fun a ha => ?_
    step as ⟨u, back, hu, hback⟩
    refine spec_bind (add_poly_spec _ a bits u hb) fun y hy => (spec_ok _).2 ⟨_, y, fun j hj => ?_, by rw [hback]; simp, rfl⟩
    rw [hy j hj, ha, hu, ← getElem!_pos s.val l.val, h2 _ (.inr le_rfl)]; rfl
  · intro it it' s e
    simp [padded.subtract_loop.body, e]
  · rintro y ⟨h1, h2, -⟩
    refine ⟨h1, ⟨le_rfl, fun l hl' j hj => ?_⟩, fun p hp => ?_⟩
    · rw [h2 l (by simp) (by simpa [hl, ← h1] using hl') j hj]; exact Nat.mod_lt _ (by positivity)
    · have z : ((2 ^ 32 : ℕ) : ZMod (2 ^ bits.val)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow 2 (by omega))
      rw [word, h2 _ (by simp) (by simp [hl]; omega) _ (by omega), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (by norm_num), z, word, word]
      ring

/-! ## The digest and the pads of a seed -/
theorem dig_bytes (a : Array U8 64#usize) : bs (dig a) = bytes a.val := ofFn_fixed _ _ (by simp)
theorem seed_bytes (a : Array U8 48#usize) : bs (seed a) = bytes a.val := ofFn_fixed _ _ (by simp)
theorem fixed_first {n : ℕ} {l : List U8} {o : Stream} (h : bytes l = first o n) : fixed n l = o.cut 0 n := by
  rw [Rust.fixed, h, first, fix_ofFn]
theorem each_range {n m : ℕ} {l : List U8} {f : Fin n → B m} (h : bytes l = each f) (j : Fin n) :
    bytes ((l.drop (m * j.val)).take m) = bs (f j) := by
  have e := part_each f [] j
  have hl : (each f).length = m * n := each_length f
  have : m * j.val + m ≤ m * n := by have := j.isLt; nlinarith
  rw [List.append_nil] at e
  rw [bytes_take, bytes_drop, h, ← e, bs_part _ _ _ (by omega)]
theorem find_finRange {n : ℕ} {p : Fin n → Bool} {j : Fin n} (h : p j) (hm : ∀ m < j, ¬ p m) :
    (List.finRange n).find? p = some j :=
  List.find?_eq_some_iff_getElem.2 ⟨h, j.val, by simp, by simp, fun m hj => by simpa using hm ⟨m, hj.trans j.isLt⟩ hj⟩
theorem word_six (v : List Poly) (m p : ℕ) : word v (1536 * m + p) = ((v[6 * m + p / 256]!).val[p % 256]!).val := by
  rw [word, show (1536 * m + p) / 256 = 6 * m + p / 256 by omega, show (1536 * m + p) % 256 = p % 256 by omega]
theorem cast16 (j : Usize) (h : j.val < 65535) : UScalar.cast .U16 j + 1#u16 ⦃ i => i.val = j.val + 1 ⦄ := by
  have c : (UScalar.cast .U16 j).val = j.val := by scalar_tac
  exact spec_mono (U16.add_spec (by rw [c]; scalar_tac)) fun i e => by rw [e, c]; rfl
theorem cells_len_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) :
    params.Row.padded_len x ⦃ n => n.val = 192 * r.bits ⦄ := by
  have := (tame hr).bits
  have := h.bits
  unfold params.Row.padded_len
  rw [K_val]
  have e : (UScalar.cast .Usize x.bits).val = x.bits.val := by simp
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast .Usize x.bits = b at e ⊢
  step*
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O)
include hX
theorem commit_spec {r : Row} (gid : Array U8 64#usize) (i : U16) (j : r.Party) (hi : i.val = j.val + 1) (s : Slice U8) {sd : Seed}
    (hs : bytes s.val = bs sd) : hash.commit gid i s ⦃ d =>
      dig d = run (κ := φ) O (H (.commit (dig gid) j sd) : AllLive.Code r φ.kem Dig) ⦄ := by
  have hl : s.val.length = 48 := by rw [← bytes_length, hs, List.length_ofFn]
  refine spec_mono (hX.commit gid i s (by show s.val.length ≤ _; omega)) fun d h => ?_
  rw [hi, hs, ← dig_bytes gid] at h
  exact fixed_first h
theorem commit_pad_spec {r : Row} (hr : r ∈ rows) (gid : Array U8 64#usize) (i : U16) (j : r.Party) (hi : i.val = j.val + 1)
    (s : Slice U8) {sd : Seed} (hs : bytes s.val = bs sd) (k : U16) (n : Fin r.K) (hk : k.val = n.val) (len : Usize)
    (hlen : len.val = 192 * r.bits) (bits : U32) (hb : bits.val = r.bits) :
    hash.commit_pad gid i s k len ⦃ pad => pack.take pad.deref bits params.K ⦃ v => v.val.length = 6 ∧
      AllUnder (2 ^ r.bits) v.val 6 ∧ ∀ p : Fin (6 * 256), (word v.val p.val : ZMod (2 ^ r.bits)) =
        run (κ := φ) O (H (.commitPad (dig gid) j sd n) : AllLive.Code r φ.kem _) p ⦄ ⦄ := by
  have := (tame hr).bits
  have hl : s.val.length = 48 := by rw [← bytes_length, hs, List.length_ofFn]
  refine spec_mono (hX.commit_pad gid i s k len (by show s.val.length ≤ _; omega) (by omega)) fun pad h => ?_
  rw [hi, hs, hk, ← dig_bytes gid] at h
  have lp : pad.val.length = len.val := by rw [← bytes_length, h, first, List.length_ofFn]
  rw [K_val]
  refine spec_mono (take_spec pad.deref bits 6#usize (by omega) (by omega) (by simp [lp]; omega)) fun v ⟨h1, h2, h3⟩ => ?_
  refine ⟨h1, hb ▸ h2, fun p => ?_⟩
  have : r.bits * (p.val + 1) ≤ r.bits * 1536 := Nat.mul_le_mul_left _ p.isLt
  rw [h3 p.val p.isLt, deref_val, h, hb, unpackAt_first _ _ _ _ (by omega)]
  rfl

variable {r : Row} (hr : r ∈ rows) {g : group.Group} {rec : Record r} (hg : IsGroup φ O g rec)
include hr
/-- The inner loop takes the pads of party j off each attempt. -/
theorem open_inner (hrow : IsRow g.row r) (seeds : Slice U8) {sds : r.Party → Seed} (hd : bytes seeds.val = seedsBytes sds)
    (first count len j : Usize) (h : first.val + count.val ≤ r.K) (hlen : len.val = 192 * r.bits) (i : r.Party) (hj : j.val = i.val)
    (w : alloc.vec.Vec Poly) (hw : w.val.length = 6 * count.val) (hu : AllUnder (2 ^ r.bits) w.val w.val.length) :
    padded.open_loop0_loop0 g ⟨0#usize, count⟩ g.gid seeds first len w j ⦃ y => y.val.length = 6 * count.val ∧
      AllUnder (2 ^ r.bits) y.val y.val.length ∧ ∀ k : Fin r.K, ∀ m < count.val, k.val = first.val + m → ∀ p : Fin (6 * 256),
        (word y.val (1536 * m + p.val) : ZMod (2 ^ r.bits)) = word w.val (1536 * m + p.val) -
          run (κ := φ) O (H (.commitPad (dig g.gid) i (sds i) k) : AllLive.Code r φ.kem _) p ⦄ := by
  have ⟨_, _, hN⟩ := (tame hr).sizes
  have ⟨_, hK⟩ := (tame hr).K
  have hb := (tame hr).bits
  have hi := i.isLt
  have ls : seeds.val.length = 48 * r.N := by rw [← bytes_length, hd, seedsBytes, each_length]
  unfold padded.open_loop0_loop0
  refine index_loop _ (fun n (y : alloc.vec.Vec Poly) => y.val.length = 6 * count.val ∧ AllUnder (2 ^ r.bits) y.val y.val.length ∧
    (∀ l, 6 * n ≤ l → y.val[l]! = w.val[l]!) ∧ ∀ k : Fin r.K, ∀ m < n, k.val = first.val + m → ∀ p : Fin (6 * 256),
      (word y.val (1536 * m + p.val) : ZMod (2 ^ r.bits)) = word w.val (1536 * m + p.val) -
        run (κ := φ) O (H (.commitPad (dig g.gid) i (sds i) k) : AllLive.Code r φ.kem _) p) _ _ _ w (by simp)
    ⟨hw, hu, fun _ _ => rfl, fun _ _ hm => absurd hm (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro m it it' y hm e ⟨l1, l2, l3, l4⟩
    unfold padded.open_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (cast16 j (by omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (slice_range seeds i2 i4 (by omega) (by omega)) fun s hs => ?_
    rw [show i4.val - i2.val = 48 by omega, e2, hj] at hs
    step as ⟨i5, e5⟩
    refine spec_bind (commit_pad_spec hX hr g.gid i1 i (by omega) s (hs ▸ each_range hd i) (UScalar.cast .U16 i5)
      ⟨first.val + m.val, by omega⟩ (by scalar_tac) len hlen g.row.bits hrow.bits) fun pad hp => spec_bind hp fun v ⟨v1, v2, v3⟩ => ?_
    rw [K_val]
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    refine spec_bind (vec_range_mut y i7 i9 (by omega) (by omega)) ?_
    rintro ⟨s3, back⟩ ⟨b1, b2⟩
    have six : i9.val - i7.val = 6 := by omega
    rw [six] at b1 b2
    have l3' : s3.val.length = 6 := by rw [b1, List.length_take, List.length_drop]; omega
    refine spec_bind (subtract_spec v.deref g.row.bits s3 (by rw [hrow.bits]; omega) (by simp [v1, l3'])) fun z ⟨z1, z2, z3⟩ => ?_
    rw [hrow.bits] at z2 z3
    rw [l3'] at z1 z3
    have get (l : ℕ) : (back z).val[l]! = if i7.val ≤ l ∧ l < i9.val then z.val[l - i7.val]! else y.val[l]! := by
      rw [b2 z z1]; exact splice_get _ _ (by omega) (by omega) l
    have len' : (back z).val.length = 6 * count.val := by
      rw [b2 z z1]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    refine (spec_ok _).2 ⟨_, rfl, len', ⟨le_rfl, fun l hl => ?_⟩, fun l hl => ?_, fun k n hn hk p => ?_⟩
    · rw [get]; split_ifs
      exacts [z2.2 _ (by omega), l2.2 _ (by omega)]
    · rw [get, if_neg (by omega), l3 l (by omega)]
    · have hp := p.isLt
      by_cases c : n = m.val
      · subst c
        have ek : (⟨first.val + m.val, by omega⟩ : Fin r.K) = k := Fin.ext hk.symm
        have a1 : word (back z).val (1536 * m.val + p.val) = word z.val p.val := by
          rw [word_six, word, get, if_pos (by omega), show 6 * m.val + p.val / 256 - i7.val = p.val / 256 by omega]
        have a2 : word s3.val p.val = word w.val (1536 * m.val + p.val) := by
          rw [word_six, word, b1, range_get _ _ _ _ (by omega), l3 _ (by omega), e7]
        rw [a1, z3 _ (by omega), a2, deref_val, v3, ek]
      · rw [← l4 k n (by omega) hk p, word, word, get, if_neg (by omega)]
  · rintro it it' y e ⟨l1, l2, -, l4⟩
    unfold padded.open_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, l4⟩
include hg
theorem open_spec (sum seeds : Slice U8) {x : r.Wraps} {sds : r.Party → Seed} (hs : bytes sum.val = wrapsBytes r x)
    (hd : bytes seeds.val = seedsBytes sds) (first count : Usize) (h : first.val + count.val ≤ r.K) :
    padded.open g sum seeds first count ⦃ w => w.length = 6 * count.val ∧ AllRed w.val (6 * count.val) ∧
      ∀ k : Fin r.K, ∀ m < count.val, k.val = first.val + m → fqs 6 (w.val.drop (6 * m)) =
        r.opened (x k - ∑ j, run (κ := φ) O (H (.commitPad (dig g.gid) j (sds j) k) : AllLive.Code r φ.kem _)) ⦄ := by
  have ⟨_, _, hN⟩ := (tame hr).sizes
  have ⟨_, hK⟩ := (tame hr).K
  have hb := (tame hr).bits
  have eb := hg.row.bits
  have en := hg.row.n
  have ls : sum.val.length = 192 * r.bits * r.K := by rw [← bytes_length, hs, wrapsBytes_length]
  generalize hP : (fun (j : r.Party) (k : Fin r.K) =>
    run (κ := φ) O (H (.commitPad (dig g.gid) j (sds j) k) : AllLive.Code r φ.kem (Pad r.bits))) = P
  unfold padded.open
  refine spec_bind (cells_len_spec hg.row hr) fun len hlen => ?_
  have m1 : len.val * first.val ≤ 2112 * 805 := Nat.mul_le_mul (by omega) (by omega)
  have m2 : len.val * (first.val + count.val) ≤ 2112 * 805 := Nat.mul_le_mul (by omega) (by omega)
  have m3 : len.val * (first.val + count.val) ≤ len.val * r.K := Nat.mul_le_mul_left _ h
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e1] at e2
  have m4 : i2.val - i.val = 32 * r.bits * (6 * count.val) := by rw [e2, ei, hlen, mul_add, Nat.add_sub_cancel_left]; ring
  refine spec_bind (slice_range sum i i2 (by rw [ei, e2, mul_add]; omega) (by rw [ls, e2, ← hlen]; exact m3)) fun s hs' => ?_
  have lsl : s.val.length = i2.val - i.val := by rw [hs', List.length_take, List.length_drop, ls, ← hlen]; omega
  rw [K_val]
  step as ⟨i3, e3⟩
  refine spec_bind (take_spec s g.row.bits i3 (by omega) (by omega) (by rw [lsl, m4, eb, e3])) fun w ⟨w1, w2, w3⟩ => ?_
  rw [eb] at w2 w3
  have w0 (k : Fin r.K) (m : ℕ) (hm : m < count.val) (hk : k.val = first.val + m) (p : Fin (6 * 256)) :
      (word w.val (1536 * m + p.val) : ZMod (2 ^ r.bits)) = x k p := by
    have hp := p.isLt
    have u := wrapsAt_val r (wrapsBytes r x) 0 k p
    have v := wrapsAt_wrapsBytes r x [] []
    simp only [List.nil_append, List.append_nil, List.length_nil] at v
    have : r.bits * (1536 * m + p.val + 1) ≤ r.bits * (1536 * count.val) := Nat.mul_le_mul_left _ (by omega)
    rw [w3 _ (by omega), hs', bytes_take, bytes_drop, unpackAt_take _ _ _ _ _ (by rw [m4]; nlinarith), unpackAt_drop, hs,
      show i.val + 0 = 0 + r.bits * (192 * first.val) by rw [ei, hlen]; ring, ← unpackAt_add,
      show 8 * (192 * first.val) + (1536 * m + p.val) = 1536 * k.val + p.val by omega, ← u, v, ZMod.natCast_zmod_val]
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec Poly => y.val.length = 6 * count.val ∧ AllUnder (2 ^ r.bits) y.val y.val.length ∧
    ∀ k : Fin r.K, ∀ m < count.val, k.val = first.val + m → ∀ p : Fin (6 * 256),
      (word y.val (1536 * m + p.val) : ZMod (2 ^ r.bits)) = (x k - ∑ j, P j k) p) ?_ fun y ⟨y1, y2, y3⟩ => ?_
  · unfold padded.open_loop0
    refine index_loop _ (fun t (y : alloc.vec.Vec Poly) => y.val.length = 6 * count.val ∧ AllUnder (2 ^ r.bits) y.val y.val.length ∧
      ∀ k : Fin r.K, ∀ m < count.val, k.val = first.val + m → ∀ p : Fin (6 * 256),
        (word y.val (1536 * m + p.val) : ZMod (2 ^ r.bits)) = x k p - ∑ j : r.Party with j.val < t, P j k p) _ _ _ w (by simp)
      ⟨by omega, by rw [w1]; exact w2, fun k m hm hk p => by simp [w0 k m hm hk p]⟩ ?_ ?_
    · rintro j it it' y hj e ⟨l1, l2, l3⟩
      unfold padded.open_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (open_inner hX hr hg.row seeds hd first count len j h hlen ⟨j.val, by omega⟩ rfl y l1 l2) fun z ⟨z1, z2, z3⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, z1, z2, fun k m hm hk p => ?_⟩
      have f : (Finset.univ.filter fun i : r.Party => i.val < j.val + 1) =
          insert ⟨j.val, by omega⟩ (Finset.univ.filter fun i : r.Party => i.val < j.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [z3 k m hm hk p, l3 k m hm hk p, f, Finset.sum_insert (by simp), ← hP]
      ring
    · rintro it it' y e ⟨l1, l2, l3⟩
      unfold padded.open_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, l1, l2, fun k m hm hk p => ?_⟩
      rw [l3 k m hm hk p, Finset.filter_true_of_mem fun j _ => by have := j.isLt; omega, Pi.sub_apply, Finset.sum_apply]
  · unfold padded.open_loop1
    refine spec_mono (fill_list (·.val) _ (fun l (a : Poly) => ∀ j < 256,
      (a.val[j]!).val = (2 * ((y.val[l]!).val[j]!).val + r.N) * q / 2 ^ (r.bits + 1) % q) _ _ y (by simp) (by simp) ?_ ?_) ?_
    · intro l it it' s _ hl e hs _ h2
      have hl' : l.val < y.val.length := by simpa using hl
      unfold padded.open_loop1.body
      simp only [e, bind_tc_ok, core.convert.IntoFrom.into]
      refine spec_bind (Steer.vec_put s l (by omega)) ?_
      rintro ⟨a, back⟩ ⟨ha, hback⟩
      rw [← getElem!_pos s.val l.val, h2 _ (.inr le_rfl)] at ha
      have nn : (core.convert.num.FromU64U16.from g.row.n).val = r.N := by simp [en]
      refine spec_bind (middle_spec g.row.bits _ a (by omega) (by omega) fun j hj =>
        (ha ▸ y2.2 _ hl' j hj).trans_le (Nat.pow_le_pow_right (by omega) hb.2)) fun z hz => ?_
      exact (spec_ok _).2 ⟨_, z, fun j hj => by rw [hz j hj, nn, eb, ha], hback z, rfl⟩
    · intro it it' s e
      simp [padded.open_loop1.body, e]
    · rintro z ⟨z1, z2, -⟩
      refine ⟨z1.trans y1, ⟨(z1.trans y1).ge, fun l hl j hj => ?_⟩, fun k m hm hk => funext fun p => ?_⟩
      · rw [z2 l (by simp) (by simp; omega) j hj]; exact Nat.mod_lt _ (by norm_num)
      · have hp := p.isLt
        have a : word y.val (1536 * m + p.val) = ((x k - ∑ j, P j k) p).val := by
          rw [← y3 k m hm hk p, ZMod.val_natCast_of_lt (word_lt y2 (by omega))]
        have b : ((y.val[6 * m + p.val / 256]!).val[p.val % 256]!).val = word y.val (1536 * m + p.val) := (word_six _ _ _).symm
        rw [fqs, word, drop_get, z2 _ (by simp) (by simp; omega) _ (by omega), b, a, ZMod.natCast_mod, ← hP]
        rfl
theorem unopened_spec (digests seeds : Slice U8) {cms : r.Party → Dig} {sds : r.Party → Seed}
    (hc : bytes digests.val = each cms) (hd : bytes seeds.val = seedsBytes sds) :
    padded.unopened g digests seeds ⦃ j => j.val = (firstFalseSeed φ O (dig g.gid) sds cms).elim 0 (·.val + 1) ⦄ := by
  have ⟨_, _, hN⟩ := (tame hr).sizes
  have en := hg.row.n
  have ls : seeds.val.length = 48 * r.N := by rw [← bytes_length, hd, seedsBytes, each_length]
  have lc : digests.val.length = 64 * r.N := by rw [← bytes_length, hc, each_length]
  unfold firstFalseSeed
  generalize hB : (fun j : r.Party => decide (run (κ := φ) O
    (H (.commit (dig g.gid) j (sds j)) : AllLive.Code r φ.kem Dig) ≠ cms j)) = bad
  unfold padded.unopened padded.unopened_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun t (f : U16) => (f.val = 0 ∧ ∀ j : r.Party, j.val < t → ¬ bad j) ∨
    ∃ j : r.Party, f.val = j.val + 1 ∧ bad j ∧ ∀ m < j, ¬ bad m) _ _ _ _ (by simp)
    (.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_ ?_
  · intro j it it' f hj e I
    unfold padded.unopened_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (cast16 j (by omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (slice_range seeds i2 i4 (by omega) (by omega)) fun s hs => ?_
    rw [show i4.val - i2.val = 48 by omega, e2] at hs
    have hjN : j.val < r.N := by omega
    refine spec_bind (commit_spec hX g.gid i1 (⟨j.val, hjN⟩ : r.Party) e1 s (hs ▸ each_range hd ⟨j.val, hjN⟩)) fun d hd' => ?_
    split
    · rename_i z
      have I' := I.resolve_right fun ⟨_, a, _⟩ => by rw [z] at a; simp at a
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      refine spec_bind (slice_range digests i5 i7 (by omega) (by omega)) fun s2 hs2 => ?_
      rw [show i7.val - i5.val = 64 by omega, e5] at hs2
      have e2' : bytes s2.val = bs (cms ⟨j.val, hjN⟩) := hs2 ▸ each_range hc ⟨j.val, hjN⟩
      have iff : d.to_slice.val = s2.val ↔ ¬ bad ⟨j.val, hjN⟩ := by
        rw [← hB, ← bytes_inj, to_slice_val, ← dig_bytes, e2', hd', List.ofFn_injective.eq_iff]; simp
      rw [ne_of_eq _ (slice_eq _ _)]
      simp only [bind_tc_ok]
      split
      · rename_i c
        refine spec_bind (cast16 j (by omega)) fun f1 ef => (spec_ok _).2 ⟨_, rfl, .inr ⟨⟨j.val, hjN⟩, ef, ?_, fun m hm => I'.2 m hm⟩⟩
        by_contra nb
        simp [iff.2 nb] at c
      · rename_i c
        refine (spec_ok _).2 ⟨_, rfl, .inl ⟨I'.1, fun m hm => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | a
        · exact I'.2 m a
        · obtain rfl : m = ⟨j.val, hjN⟩ := Fin.ext a
          exact iff.1 (by simpa using c)
    · rename_i z
      exact (spec_ok _).2 ⟨_, rfl, .inr (I.resolve_left fun a => z (UScalar.eq_of_val_eq a.1))⟩
  · intro it it' f e I
    unfold padded.unopened_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rcases I with ⟨a, b⟩ | ⟨j, a, b, c⟩
    · rw [List.find?_eq_none.2 fun j _ => b j (by have := j.isLt; omega)]; exact a
    · rw [find_finRange b c]; exact a
end AllLive.Tie
