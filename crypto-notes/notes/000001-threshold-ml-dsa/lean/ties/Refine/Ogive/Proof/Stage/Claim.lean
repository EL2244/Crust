import Refine.Ogive.Proof.Stage.Streams
/-! # Claim -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

omit X in
theorem wordOf_succ (n : ℕ) (f : ℕ → Bool) : wordOf (n + 1) f = wordOf n f + (f n).toNat * 2 ^ n := by
  rw [wordOf, Finset.sum_range_succ]; cases f n <;> simp [wordOf]
omit X in
theorem wordOf_lt (n : ℕ) (f : ℕ → Bool) : wordOf n f < 2 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih => rw [wordOf_succ, pow_succ]; cases f n <;> simp <;> omega
omit X in
theorem wordOf_or (n : ℕ) (f : ℕ → Bool) : wordOf n f ||| (f n).toNat * 2 ^ n = wordOf (n + 1) f := by
  rw [wordOf_succ, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (wordOf_lt n f), Nat.add_comm]
omit X in
theorem place_inj {s g g' j k : ℕ} (hg : g < 3) (hg' : g' < 3) (hj : j < s) (hk : k < s) : s * g + j = s * g' + k ↔ g = g' ∧ j = k := by
  interval_cases g <;> interval_cases g' <;> omega
omit X in
theorem bytes_flat (l : List U8) : bytes l = (nats l).flatMap (le 1) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [bytes_cons, ih]; simp [nats, le_one]
theorem IsStage.o_rel {τ x s} (h : IsStage τ x s) : List.Forall₂ (fun a y => nats a.val = [y.1, y.2]) x.o.val s.o := by
  have := h.o.1
  rwa [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
omit X in
theorem two_at {ty} {a : Array (UScalar ty) 2#usize} {u v : ℕ} (h : nats a.val = [u, v]) : (a.val[0]!).val = u ∧ (a.val[1]!).val = v := by
  rw [← nats_at, ← nats_at, h]; exact ⟨rfl, rfl⟩
theorem long_spec (hX : Computes φ) {f head parts} (hf : IsFrame f head parts) (w : U64) :
    stage.long f w ⦃ g => IsFrame g head (parts ++ [le 8 w.val]) ⦄ := by
  unfold stage.long
  simp only [lift, bind_tc_ok]
  exact spec_mono (part_spec hX hf _) fun g hg => by rwa [to_slice_val, u64_to_le] at hg

variable {τ : Terms} {x : stage.Stage} {s : Stage}
/-- The values o of the three groups. -/
theorem claim_values (hx : IsStage τ x s) (p n w held lacked : Usize) (hp : p.val < 3) (hn : n.val = s.places.length) (hw : w.val ≤ 7)
    (hh : held.val = (p.val + 2) % 3) (hl : lacked.val = (p.val + 1) % 3) (told : Slice U8) (ht : n.val * w.val ≤ 8 * told.length)
    (o : alloc.vec.Vec U8) (ho : o.val.length = 3 * n.val) :
    stage.claim_loop0 ⟨0#usize, n⟩ p x.o told n w held lacked o ⦃ a r => a = x.o ∧ r.val.length = 3 * n.val ∧ ∀ g < 3, ∀ k < n.val,
      (r.val[n.val * g + k]!).val = if g = p.val then (s.o[k]!).1 else if g = (p.val + 2) % 3 then (s.o[k]!).2
        else field (bytes told.val) (w.val * k) w.val ⦄ := by
  have n64 : n.val ≤ 64 := hn ▸ hx.places.2
  have lo : s.o.length = n.val := hn ▸ hx.o.2.1
  have bound (g k : ℕ) (hg : g < 3) (hk : k < n.val) : n.val * g + k < 3 * n.val ∧ n.val * g ≤ 128 := by
    interval_cases g <;> omega
  unfold stage.claim_loop0
  refine index_loop _ (fun i (y : alloc.vec.Vec (Array U8 2#usize) × alloc.vec.Vec U8) => y.1 = x.o ∧ y.2.val.length = 3 * n.val ∧
    ∀ g < 3, ∀ k < i, (y.2.val[n.val * g + k]!).val = if g = p.val then (s.o[k]!).1 else if g = (p.val + 2) % 3 then (s.o[k]!).2
      else field (bytes told.val) (w.val * k) w.val) _ _ _ _ (by simp) ⟨rfl, ho, by simp⟩ ?_ ?_
  · rintro k it it' ⟨_, v⟩ hk e ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    have b0 := bound p.val k.val hp hk
    have b1 := bound held.val k.val (by omega) hk
    have b2 := bound lacked.val k.val (by omega) hk
    have m : w.val * k.val + w.val ≤ n.val * w.val := by rw [Nat.mul_comm n.val, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
    have m' : n.val * w.val ≤ 64 * 7 := Nat.mul_le_mul n64 hw
    have := usize_big
    simp only [stage.claim_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_rel hx.o_rel _ rfl (by omega)) fun a ha => spec_bind (array_at _ _ (by simp)) fun u hu => ?_
    refine spec_bind (size_mul _ _ (by omega)) fun i1 e1 => spec_bind (size_add _ _ (by omega)) fun i2 e2 => ?_
    refine spec_bind (vec_put _ _ (by omega)) fun ⟨_, k1⟩ ⟨_, hk1⟩ => ?_
    refine spec_bind (vec_rel hx.o_rel _ rfl (by omega)) fun a' ha' => spec_bind (array_at _ _ (by simp)) fun u' hu' => ?_
    refine spec_bind (size_mul _ _ (by omega)) fun i4 e4 => spec_bind (size_add _ _ (by omega)) fun i5 e5 => ?_
    refine spec_bind (vec_put _ _ (by rw [hk1]; simp; omega)) fun ⟨_, k2⟩ ⟨_, hk2⟩ => ?_
    refine spec_bind (size_mul _ _ (by omega)) fun i6 e6 => spec_bind (bits_at_spec _ _ _ (by omega) (by omega) (by omega)) fun z hz => ?_
    refine spec_bind (size_mul _ _ (by omega)) fun i8 e8 => spec_bind (size_add _ _ (by omega)) fun i9 e9 => ?_
    refine spec_bind (vec_put _ _ (by rw [hk2, hk1]; simp; omega)) fun ⟨_, k3⟩ ⟨_, hk3⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hk1, hk2, hk3, h1], fun g hg j hj => ?_⟩
    have ez : (UScalar.cast .U8 z).val = field (bytes told.val) (w.val * k.val) w.val := by
      rw [UScalar.cast_val_eq, hz, e6]
      exact Nat.mod_eq_of_lt ((field_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (by simp [UScalarTy.numBits]; omega)))
    dsimp only
    rw [hk3, hk2, hk1, set_at _ _ _ (by simp; omega), set_at _ _ _ (by simp; omega), set_at _ _ _ (by omega), e9, e8, e5, e4, e2, e1]
    have j' : j < n.val := by omega
    simp only [place_inj hg hp j' hk, place_inj hg (show held.val < 3 by omega) j' hk, place_inj hg (show lacked.val < 3 by omega) j' hk]
    by_cases c : j = k.val
    · subst c
      by_cases c0 : g = p.val
      · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨c0, rfl⟩, if_pos c0, hu]; exact (two_at ha).1
      by_cases c1 : g = (p.val + 2) % 3
      · rw [if_neg (by omega), if_pos ⟨by omega, rfl⟩, if_neg c0, if_pos c1, hu']; exact (two_at ha').2
      · rw [if_pos ⟨by omega, rfl⟩, if_neg c0, if_neg c1, ez]
    · simp only [c, and_false, if_false]
      exact h2 g hg j (by omega)
  · rintro it it' ⟨_, v⟩ e ⟨rfl, h1, h2⟩
    simp only [stage.claim_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2⟩
/-- The own pieces of the verdict bits at the sums. -/
theorem claim_pieces {r : params.Row} (hr : IsRow r τ.row) (hx : IsStage τ x s) (p n size held count : Usize) (hp : p.val < 3)
    (hn : n.val = s.places.length) (hs : size.val = τ.row.G) (hh : held.val = (p.val + 2) % 3) (hc : count.val ≤ n.val)
    (o : alloc.vec.Vec U8) (ho : o.val.length = 3 * n.val) (O : ℕ → ℕ → ℕ) (hO : ∀ g < 3, ∀ k < n.val, (o.val[n.val * g + k]!).val = O g k) :
    stage.claim_loop1 ⟨0#usize, count⟩ r.number r.n r.pieces r.piece r.v r.hid r.grid r.g r.bits r.a r.bnd r.level r.ln_mz r.nom r.tilt
      r.off r.nb p x.kits n size held o (Array.repeat 3#usize 0#u64) ⦃ a b pc => a = x.kits ∧ b = o ∧
      (pc.val[p.val]!).val = wordOf count.val (fun k => (s.kits[k]!).bits.1.testBit ((O 0 k + O 1 k + O 2 k + τ.row.lo) % τ.row.G)) ∧
      (pc.val[held.val]!).val = wordOf count.val fun k => (s.kits[k]!).bits.2.testBit ((O 0 k + O 1 k + O 2 k + τ.row.lo) % τ.row.G) ⦄ := by
  have n64 : n.val ≤ 64 := hn ▸ hx.places.2
  have lk : s.kits.length = n.val := hn ▸ hx.kits.2
  have ⟨g1, g2, g3, g4⟩ := Row.G_le hr.1
  have zero : ∀ i < 3, ((Array.repeat 3#usize 0#u64).val[i]!).val = 0 := by decide
  unfold stage.claim_loop1
  refine index_loop _ (fun i (y : alloc.vec.Vec pool.Kit × alloc.vec.Vec U8 × Array U64 3#usize) => y.1 = x.kits ∧ y.2.1 = o ∧
    (y.2.2.val[p.val]!).val = wordOf i (fun k => (s.kits[k]!).bits.1.testBit ((O 0 k + O 1 k + O 2 k + τ.row.lo) % τ.row.G)) ∧
    (y.2.2.val[held.val]!).val = wordOf i fun k => (s.kits[k]!).bits.2.testBit ((O 0 k + O 1 k + O 2 k + τ.row.lo) % τ.row.G))
    _ _ _ _ (by simp) ⟨rfl, rfl, zero _ hp, zero _ (by omega)⟩ ?_ ?_
  · rintro k it it' ⟨_, _, pc⟩ hk e ⟨rfl, rfl, h1, h2⟩
    dsimp only at h1 h2 ho hO
    have o0 := hO 0 (by decide) k.val (by omega)
    have o1 := hO 1 (by decide) k.val (by omega)
    have o2 := hO 2 (by decide) k.val (by omega)
    simp only [stage.claim_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_at _ _ (by omega)) fun a ha => spec_bind (size_add _ _ (by omega)) fun i1 e1 => ?_
    refine spec_bind (vec_at _ _ (by omega)) fun b hb => spec_bind (size_mul _ _ (by simp; omega)) fun i2 e2 => ?_
    have e2 : i2.val = n.val * 2 := by rw [e2, Nat.mul_comm]; rfl
    refine spec_bind (size_add _ _ (by omega)) fun i3 e3 => spec_bind (vec_at _ _ (by omega)) fun c hc' => spec_bind (lo_spec hr) fun lo hlo => ?_
    have cs : (UScalar.cast .U32 size).val = 2 ^ τ.row.bits := by
      rw [UScalar.cast_val_eq, hs]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨m, hm⟩
    rw [cs] at hm
    have ea : a.val = O 0 k.val := by rw [ha, ← o0]; simp
    have eb : b.val = O 1 k.val := by rw [hb, ← o1, e1]; simp
    have ec : c.val = O 2 k.val := by rw [hc', ← o2, e3, e2]
    have la := a.hBounds; have lb := b.hBounds; have lc := c.hBounds
    generalize hv : core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.convert.num.FromU32U8.from a)
      (core.convert.num.FromU32U8.from b)) (core.convert.num.FromU32U8.from c)) lo &&& m = v
    have ev : v.val = (O 0 k.val + O 1 k.val + O 2 k.val + τ.row.lo) % τ.row.G := by
      rw [← hv, and_low hm, ← ea, ← eb, ← ec, ← hlo]
      simp only [core.num.U32.wrapping_add_val_eq, size_eq, UScalarTy.numBits, core.convert.num.FromU32U8.from_val_eq] at la lb lc ⊢
      rw [Nat.mod_eq_of_lt (a := a.val + b.val) (by omega), Nat.mod_eq_of_lt (a := a.val + b.val + c.val) (by omega),
        Nat.mod_eq_of_lt (a := a.val + b.val + c.val + lo.val) (by omega)]; rfl
    have lv : v.val < size.val := by rw [ev, hs]; exact Nat.mod_lt _ g1
    refine spec_bind (vec_rel hx.kits.1 _ rfl (by omega)) fun t ht => spec_bind (array_at _ _ (by simp)) fun w0 hw0 => ?_
    refine spec_bind (bit_spec _ _ _ (by omega) lv) fun b0 hb0 => spec_bind (shl_spec _ _ (by omega) (by rw [hb0]; exact Bool.toNat_le _)) fun c0 hc0 => ?_
    refine spec_bind (array_at _ _ (by simpa using hp)) fun d0 hd0 => spec_bind (array_put _ _ _ (by simpa using hp)) fun a1 ha1 => ?_
    refine spec_bind (vec_rel hx.kits.1 _ rfl (by omega)) fun t' ht' => spec_bind (array_at _ _ (by simp)) fun w1 hw1 => ?_
    refine spec_bind (bit_spec _ _ _ (by omega) lv) fun b1 hb1 => spec_bind (shl_spec _ _ (by omega) (by rw [hb1]; exact Bool.toNat_le _)) fun c1 hc1 => ?_
    refine spec_bind (array_at _ _ (by simp; omega)) fun d1 hd1 => spec_bind (array_put _ _ _ (by simp; omega)) fun a2 ha2 => ?_
    have l3 : pc.val.length = 3 := pc.property
    have l3' : a1.val.length = 3 := a1.property
    refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only
      rw [ha2, set_at _ _ _ (by omega), if_neg (by omega), ha1, set_at _ _ _ (by omega), if_pos rfl, ← wordOf_or, ← h1, ← hd0, ← ev,
        ← (two_at ht.2).1, ← show w0 = t.bits.val[0]! from hw0, ← hb0, ← hc0]
      simp
    · dsimp only
      rw [ha1, set_at _ _ _ (by omega), if_neg (by omega)] at hd1
      rw [ha2, set_at _ _ _ (by omega), if_pos rfl, ← wordOf_or, ← h2, ← hd1, ← ev, ← (two_at ht'.2).2,
        ← show w1 = t'.bits.val[1]! from hw1, ← hb1, ← hc1]
      simp
  · rintro it it' ⟨_, _, pc⟩ e ⟨rfl, rfl, h1, h2⟩
    simp only [stage.claim_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h1, h2⟩
/-- The three strings of values enter the hash. -/
theorem claim_strings (hX : Computes φ) (n : Usize) (hn : n.val ≤ 64) (o : alloc.vec.Vec U8) (ho : o.val.length = 3 * n.val) (O : ℕ → ℕ → ℕ)
    (hO : ∀ g < 3, ∀ k < n.val, (o.val[n.val * g + k]!).val = O g k) {f head parts} (hf : IsFrame f head parts) :
    stage.claim_loop2 ⟨0#usize, 3#usize⟩ n o f ⦃ g => IsFrame g head (parts ++ upTo 3 fun g => (List.range n.val).flatMap fun k => le 1 (O g k)) ⦄ := by
  unfold stage.claim_loop2
  refine index_loop _ (fun i (y : alloc.vec.Vec U8 × frame.Framed) => y.1 = o ∧
    IsFrame y.2 head (parts ++ upTo i fun g => (List.range n.val).flatMap fun k => le 1 (O g k))) _ _ _ _ (by simp)
    ⟨rfl, by simpa [upTo] using hf⟩ ?_ ?_
  · rintro m it it' ⟨_, d⟩ hm e ⟨rfl, h1⟩
    have hm : m.val < 3 := hm
    dsimp only at h1 ho hO
    have b : n.val * m.val + n.val ≤ 3 * n.val := by interval_cases m.val <;> omega
    simp only [stage.claim_loop2.body, e, bind_tc_ok, lift, kept_eq]
    refine spec_bind (size_mul _ _ (by omega)) fun i hi => spec_bind (size_add _ _ (by simp [core.convert.num.FromUsizeBool.from]; omega)) fun j hj => ?_
    have hj : j.val = m.val + 1 := hj
    refine spec_bind (size_mul _ _ (by rw [hj, Nat.mul_succ]; omega)) fun l hl => ?_
    rw [hj, Nat.mul_succ] at hl
    step as ⟨z, hz, hz'⟩
    refine spec_bind (part_spec hX h1 _) fun d' hd' => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    have : nats z.val = upTo n.val (O m.val) := nats_upTo (by rw [hz]; simp [List.slice]; omega) fun k hk => by
      rw [← hO _ hm k hk, hz, hi]
      simp [List.slice, List.getElem!_eq_getElem?_getD, hl, hk]
    rw [bytes_flat, this, show upTo n.val (O m.val) = (List.range n.val).map (O m.val) from rfl, List.flatMap_map] at hd'
    rw [upTo_succ, ← List.append_assoc]; exact hd'
  · rintro it it' ⟨_, d⟩ e ⟨rfl, h1⟩
    simp only [stage.claim_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem claim_spec (hX : Computes φ) {r} (hr : IsRow r τ.row) (p : Usize) (hp : p.val < 3)
    (hx : IsStage τ x s) (told : Slice U8) (claimed : U64) (count : Usize) (hc : count.val ≤ s.places.length) :
    stage.claim r p x told claimed count ⦃ res x' =>
      Gave (fun _ s' => IsStage τ x' s') res (s.claim φ τ.row p.val (bytes told.val) claimed.val count.val) ⦄ := by
  have ⟨g1, g2, g3, g4⟩ := Row.G_le hr.1
  have hn : (alloc.vec.Vec.len x.places).val = s.places.length := by rw [← hx.places.1]; simp
  have n64 := hx.places.2
  have ew : (UScalar.cast .Usize r.bits).val = τ.row.bits := by rw [← hr.fields.2.2.2.2.2.2.2.2.1]; simp
  have m : s.places.length * τ.row.bits ≤ 64 * 7 := Nat.mul_le_mul n64 g3
  unfold stage.claim Stage.claim
  simp only [lift, bind_tc_ok, wiped_new, under_eq, full_at]
  refine spec_bind (circle_spec hr) fun size hs => spec_bind (size_mul _ _ (by rw [hn, ew]; omega)) fun i hi => ?_
  rw [hn, ew] at hi
  refine spec_bind (holds_bits_spec _ _) fun b hb => ?_
  rw [hi] at hb
  split
  · rename_i c
    have c : HoldsBits (bytes told.val) (s.places.length * τ.row.bits) := by simpa [hb] using c
    rw [need_pos c]
    refine spec_bind (size_add _ _ (by simp; omega)) fun i1 e1 => spec_bind (size_mod _ _ (by simp)) fun held hh => ?_
    refine spec_bind (size_add _ _ (by simp; omega)) fun i2 e2 => spec_bind (size_mod _ _ (by simp)) fun lacked hl => ?_
    have hh : held.val = (p.val + 2) % 3 := by rw [hh, e1]; rfl
    have hl : lacked.val = (p.val + 1) % 3 := by rw [hl, e2]; rfl
    refine spec_bind (size_mul _ _ (by rw [hn]; simp; omega)) fun i3 e3 => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
    have lz : z.val.length = 3 * (alloc.vec.Vec.len x.places).val := Eq.trans lz e3
    have lt : told.length = (s.places.length * τ.row.bits + 7) / 8 := by rw [← c.1, bytes_length]
    refine spec_bind (claim_values hx p _ _ held lacked hp hn (by omega) hh hl told (by rw [hn, ew]; omega) z lz) fun ⟨_, o⟩ ⟨ew', lo, hO⟩ => ?_
    subst ew'
    refine spec_bind (claim_pieces hr hx p _ size held count hp hn hs hh (by omega) o lo _ hO) fun ⟨_, _, pc⟩ ⟨e1, e2, p1, p2⟩ => ?_
    subst e1 e2
    refine spec_bind (array_at _ _ (by simpa using hp)) fun u hu => spec_bind (array_at _ _ (by simp; omega)) fun v hv => ?_
    refine spec_bind (array_put _ _ _ (by simp; omega)) fun a ha => ?_
    have ones : (⟨BitVec.allOnes 64⟩ : U64) &&& (⟨BitVec.allOnes 64⟩ ||| claimed) = ⟨BitVec.allOnes 64⟩ := ueq (by
      show BitVec.allOnes 64 &&& (BitVec.allOnes 64 ||| claimed.bv) = _
      rw [BitVec.allOnes_or, BitVec.and_self])
    simp only [ones, and_ones]
    refine spec_bind (h_lit hX .Three "claim") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 => ?_
    refine spec_bind (claim_strings hX _ (by omega) _ lo _ hO h1) fun f2 h2 => spec_bind (word_spec hX h2 _) fun f3 h3 => ?_
    refine spec_bind (long_spec hX h3 _) fun f4 h4 => spec_bind (array_at _ _ (by simp)) fun a0 e0 => spec_bind (long_spec hX h4 _) fun f5 h5 => ?_
    refine spec_bind (array_at _ _ (by simp)) fun a1 e1 => spec_bind (long_spec hX h5 _) fun f6 h6 => ?_
    refine spec_bind (array_at _ _ (by simp)) fun a2 e2 => spec_bind (long_spec hX h6 _) fun f7 h7 => spec_bind (secret_spec hX h7 _) fun d hd => ?_
    refine (spec_ok _).2 ⟨⟨?_, hx.names.2⟩, hx.places, hx.picks, hx.kits, hx.o⟩
    have l3 : pc.val.length = 3 := pc.property
    have pcs (g : ℕ) (hg : g < 3) : (a.val[g]!).val = if g = p.val then (pc.val[p.val]!).val else if g = (p.val + 2) % 3 then
        (pc.val[held.val]!).val else (pc.val[p.val]!).val ^^^ (pc.val[held.val]!).val ^^^ claimed.val := by
      rw [ha, set_at _ _ _ (by omega)]
      by_cases c0 : g = p.val
      · rw [if_neg (by omega), if_pos c0, c0]
      by_cases c1 : g = (p.val + 2) % 3
      · rw [if_neg (by omega), if_neg c0, if_pos c1, c1, hh]
      · rw [if_pos (by omega), if_neg c0, if_neg c1, ← hu, ← hv]; simp
    rw [e0, e1, e2, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, pcs 0 (by decide),
      pcs 1 (by decide), pcs 2 (by decide), p1, p2, word_cast _ (by omega), to_slice_val, hx.names.1, hn, ew] at hd
    exact hd
  · rename_i c
    have c : ¬ HoldsBits (bytes told.val) (s.places.length * τ.row.bits) := by simpa [hb] using c
    rw [need_neg c]
    exact (spec_ok _).2 rfl
omit X in
/-- A claim changes d alone. -/
theorem claim_same {ρ p told claimed count s'} (e : s.claim φ ρ p told claimed count = .ok s') : s' = { s with d := s'.d } := by
  unfold Stage.claim at e
  by_cases c : HoldsBits told (s.places.length * ρ.bits)
  · simp only [need_pos c, step_ok, step_pure] at e
    rw [← Except.ok.inj e]
  · simp only [need_neg c, step_err] at e; cases e
end Refine.Ogive
