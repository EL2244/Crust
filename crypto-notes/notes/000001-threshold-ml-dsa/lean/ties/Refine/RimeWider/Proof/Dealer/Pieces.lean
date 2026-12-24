import Refine.RimeWider.Proof.Dealer.Keys
/-! # The dealer's pieces, their sum and its split, and the seeds of a parcel -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_index vec_index slice_range vec_range vec_range_mut get_set)
namespace Dealer

theorem coef_add (a b : Pair) (p : ℕ) : coef (a + b) p = coef a p + coef b p := by
  unfold coef; split_ifs <;> simp
theorem coef_zero (p : ℕ) : coef 0 p = 0 := by unfold coef; split_ifs <;> simp
theorem coef_onEach (f : ℤ → ℤ) (x : Pair) {p : ℕ} (h : p < 2816) : coef (onEach f x) p = f (coef x p) := by
  unfold coef onEach; split_ifs <;> first | rfl | omega
theorem small_add {A B : ℤ} {a b : Pair} (ha : Small A a) (hb : Small B b) : Small (A + B) (a + b) := fun p => by
  rw [coef_add]; exact (abs_add_le _ _).trans (add_le_add (ha p) (hb p))
theorem small_mono {A B : ℤ} {a : Pair} (ha : Small A a) (h : A ≤ B) : Small B a := fun p => (ha p).trans h
theorem flatMap_length (f : ℕ → Bytes) (hf : ∀ m, (f m).length = 32) (l : List ℕ) : (l.flatMap f).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons]; omega
/-- String m of strings of 32 bytes. -/
theorem part_flatMap (f : ℕ → Bytes) (hf : ∀ m, (f m).length = 32) {n m : ℕ} (h : m < n) :
    (((List.range n).flatMap f).drop (32 * m)).take 32 = f m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show m + k + 1 = m + (k + 1) by omega, List.range_add, List.flatMap_append,
    List.drop_left' (by rw [flatMap_length f hf, List.length_range]), List.range_succ_eq_map, List.map_cons, List.flatMap_cons,
    List.take_left' (hf _), Nat.add_zero]
/-- On a signed word of 64 bits, a mask of the k low bits keeps the remainder mod 2^k, for any sign. -/
theorem and_low64 (x m : I64) {k : ℕ} (hk : k < 64) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ 64 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ 64 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 64 : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl

/-- The words below place k hold the fraction and the whole part of the coefficients of y. -/
def Parted (g : ℕ) (y : Pair) (k : ℕ) (s : alloc.vec.Vec Poly × alloc.vec.Vec Poly) : Prop :=
  s.1.val.length = 11 ∧ s.2.val.length = 11 ∧ ∀ p < k, (word s.1.val p : ℤ) = coef y p % 2 ^ g ∧ (word s.2.val p : ℤ) = coef y p / 2 ^ g % q
theorem split_spec (grid : U32) (hg : grid.val ≤ 10) (total : alloc.vec.Vec Long) {y : Pair} (hy : IsVec total.val y)
    (hs : Small (2 ^ 49) y) : dealer.split grid total ⦃ phi key => Parted grid.val y 2816 (phi, key) ⦄ := by
  have inner (l : Usize) (hl : l.val < 11) (phi key : alloc.vec.Vec Poly) (h : Parted grid.val y (256 * l.val) (phi, key)) :
      dealer.split_loop0_loop0 ⟨0#usize, 256#usize⟩ grid total phi key l ⦃ s => Parted grid.val y (256 * (l.val + 1)) s ⦄ := by
    unfold dealer.split_loop0_loop0
    refine index_loop _ (fun j s => Parted grid.val y (256 * l.val + j) s) _ _ _ _ (by simp) h ?_ ?_
    · rintro j it it' ⟨phi, key⟩ hj e ⟨l1, l2, hp⟩
      have hj : j.val < 256 := by simpa using hj
      dsimp only at l1 l2 hp
      unfold dealer.split_loop0_loop0.body
      simp only [e, bind_tc_ok, lift]
      have ex : ((total.val[l.val]!).val[j.val]!).val = coef y (256 * l.val + j.val) := by
        rw [← hy.2 _ (by omega), co, show (256 * l.val + j.val) / 256 = l.val by omega, show (256 * l.val + j.val) % 256 = j.val by omega]
      have bx := abs_le.1 (hs (256 * l.val + j.val))
      have p0 : (0 : ℤ) < 2 ^ grid.val := by positivity
      have p1 : (2 : ℤ) ^ grid.val ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) hg
      refine spec_bind (vec_index total l (by rw [hy.1]; exact hl)) fun a ha => ?_
      refine spec_bind (Refine.Mldsa.read_spec a j hj) fun u hu => ?_
      rw [ha] at hu; rw [← hu] at ex
      refine spec_bind (I64.ShiftLeft_spec _ grid (by omega)) fun i1 ⟨e1, _⟩ => ?_
      have e1 : i1.val = 2 ^ grid.val := by
        rw [e1, Int.shiftLeft_eq, show (1#i64).val = 1 from rfl, one_mul]
        exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
      step as ⟨i2, e2⟩
      have e3 := and_low64 u i2 (k := grid.val) (by omega) (by rw [e2, e1])
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      refine spec_bind (vec_index total l (by rw [hy.1]; exact hl)) fun a3 ha3 => ?_
      refine spec_bind (Refine.Mldsa.read_spec a3 j hj) fun u' hu' => ?_
      obtain rfl : u = u' := by rw [hu, hu', ha3]
      refine spec_bind (I64.ShiftRight_spec u grid (by omega)) fun i6 ⟨e6, _⟩ => ?_
      rw [shr_eq] at e6
      have b6 : i6.val.natAbs < 2 ^ 50 := by
        have := Int.natAbs_ediv_le_natAbs u.val (2 ^ grid.val); rw [e6]; omega
      refine spec_bind (Refine.Mldsa.reduce_signed_spec i6 b6) fun i7 e7 => ?_
      step as ⟨a4, back1, ha4, hback1⟩
      step as ⟨a5, ha5⟩
      have m0 := Int.emod_nonneg u.val p0.ne'
      have m1 := Int.emod_lt_of_pos u.val p0
      have e4 : ((IScalar.hcast .U32 (u &&& i2)).val : ℤ) = u.val % 2 ^ grid.val := by
        rw [IScalar.hcast_val_eq, e3, show UScalarTy.U32.numBits = 32 from rfl]; omega
      have c1 : a1 = phi.val[l.val]! := by rw [ha1, getElem!_pos phi.val l.val (by omega)]
      have c4 : a4 = key.val[l.val]! := by rw [ha4, getElem!_pos key.val l.val (by omega)]
      refine ⟨_, rfl, by simp [hback, l1], by simp [hback1, l2], fun p hp' => ?_⟩
      simp only [hback, hback1, alloc.vec.Vec.set_val_eq, ha2, ha5, c1, c4]
      rw [AllLive.Tie.word_set _ _ _ _ (by omega) hj, AllLive.Tie.word_set _ _ _ _ (by omega) hj]
      split_ifs with c
      · rw [c, ← ex, e4, e7, e6]; exact ⟨rfl, rfl⟩
      · exact hp p (by omega)
    · rintro it it' ⟨phi, key⟩ e h
      simp only [dealer.split_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  unfold dealer.split dealer.split_loop0
  rw [L_val, K_val]
  step as ⟨n, hn⟩
  refine spec_bind (AllLive.Tie.copies_spec _ (fun _ => rfl) _ n) fun phi hphi => ?_
  step as ⟨n1, hn1⟩
  refine spec_bind (AllLive.Tie.copies_spec _ (fun _ => rfl) _ n1) fun v hv => spec_bind (wiped_new_spec _ v) fun key ek => ?_
  subst ek
  step as ⟨n2, hn2⟩
  refine index_loop _ (fun l s => Parted grid.val y (256 * l) s) _ _ _ _ (by simp)
    ⟨by simp [hphi, hn], by simp [hv, hn1], by simp⟩ ?_ ?_
  · rintro l it it' ⟨phi, key⟩ hl e h
    unfold dealer.split_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (inner l (by omega) phi key h) ?_
    rintro ⟨phi1, key1⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, h'⟩
  · rintro it it' ⟨phi, key⟩ e h
    simp only [dealer.split_loop0.body, e, bind_tc_ok]
    rw [hn2] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem pieces_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) (dk salt : Array U8 64#usize) (n : Usize) (hn : n.val ≤ 2042975) :
    dealer.pieces x dk salt n ⦃ seeds total drawn =>
      let D (m : ℕ) := φ.H "deal" [bytes dk.val, le 1 1, le 8 m] 32
      let f (m : ℕ) := RimeWider.piece φ ρ (D m) (bytes salt.val) m
      bytes seeds.val = (List.range n.val).flatMap D ∧ (drawn = true ↔ ∀ m < n.val, (f m).isSome) ∧
        ∃ y, IsVec total.val y ∧ Small (2 ^ 40) y ∧ (drawn = true → y = ((List.range n.val).map fun m => (f m).getD 0).sum) ⦄ := by
  have big := usize_big
  have r16 := (tame h.listed).reach.1
  unfold dealer.pieces dealer.pieces_loop
  refine spec_bind (piece_shape_spec h) fun s hs => spec_bind zero_long_spec fun t ht => ?_
  step as ⟨k, hk⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ k rfl) fun v ⟨hv, _⟩ => spec_bind (wiped_new_spec _ v) fun w ew => ?_
  subst ew
  generalize eD : (fun m => φ.H "deal" [bytes dk.val, le 1 1, le 8 m] 32) = D
  have lD (m) : (D m).length = 32 := by rw [← eD]; exact H_length ..
  generalize ef : (fun m => RimeWider.piece φ ρ (D m) (bytes salt.val) m) = f
  refine spec_mono (index_loop _ (fun j (z : alloc.vec.Vec Long × alloc.vec.Vec U8 × Bool) => z.2.1.val.length = 32 * n.val ∧
      bytes (z.2.1.val.take (32 * j)) = (List.range j).flatMap D ∧ (z.2.2 = true ↔ ∀ m < j, (f m).isSome) ∧
      ∃ y, IsVec z.1.val y ∧ Small (j * 2 ^ 16) y ∧ (z.2.2 = true → y = ((List.range j).map fun m => (f m).getD 0).sum))
    (fun (z : alloc.vec.Vec U8 × alloc.vec.Vec Long × Bool) => bytes z.1.val = (List.range n.val).flatMap D ∧
      (z.2.2 = true ↔ ∀ m < n.val, (f m).isSome) ∧
      ∃ y, IsVec z.2.1.val y ∧ Small (2 ^ 40) y ∧ (z.2.2 = true → y = ((List.range n.val).map fun m => (f m).getD 0).sum))
    _ _ _ (by simp) ⟨by simp [hv, hk], by simp, by simp, 0, ht, fun p => by simp [coef_zero], by simp⟩ ?_ ?_) ?_
  · rintro m it it' ⟨total, seeds, drawn⟩ hm e ⟨ls, es, ed, y, hy, sy, ey⟩
    dsimp only at ls es ed hy ey
    unfold dealer.pieces_loop.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    refine spec_bind (vec_range_mut seeds i i2 (by omega) (by omega)) ?_
    rintro ⟨s0, back⟩ ⟨h0, hback⟩
    have l0 : s0.val.length = 32 := by rw [h0, List.length_take, List.length_drop]; omega
    refine spec_bind (hX.deal dk _ _ _ (by simp)) fun w hw => ?_
    have ew : bytes w.val = D m.val := by rw [hw, ← eD, usize_cast_u64]; rfl
    have lw : w.val.length = 32 := by rw [← bytes_length, ew, lD]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s0 _ (by simp [l0, lw])) fun s2 e2 => ?_
    have eb := hback s2 (by rw [e2, deref_val]; omega)
    generalize back s2 = v at eb ⊢
    rw [e2, deref_val] at eb
    have lt : (seeds.val.take i.val).length = i.val := by rw [List.length_take]; omega
    have lv : v.val.length = 32 * n.val := by rw [eb]; simp only [List.length_append, lt, List.length_drop]; omega
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    refine spec_bind (vec_range v i4 i6 (by omega) (by omega)) fun s3 e3 => ?_
    have e3 : bytes s3.val = D m.val := by
      rw [e3, eb, List.append_assoc, List.drop_left' (by omega), List.take_left' (by omega), ew]
    refine spec_bind (piece_spec hX hs s3 salt m) ?_
    rintro ⟨z, good⟩ ⟨u, hu, su, eu⟩
    rw [e3, show RimeWider.piece φ ρ (D m.val) (bytes salt.val) m.val = f m.val by rw [← ef]] at eu
    refine spec_bind (ct.open_spec _ good) fun b eb' => ?_
    subst eb'
    refine spec_bind (add_small_spec total.slice _ hy (by rw [deref_val]; exact hu) sy su (by omega)) fun t' ht' => ?_
    refine (spec_ok _).2 ⟨_, rfl, lv, ?_, ?_, y + u, ht', small_mono (small_add sy su) (by push_cast; omega), ?_⟩
    · rw [eb, List.take_left' (by rw [List.length_append]; omega), bytes_append, show i.val = 32 * m.val by omega, es, ew,
        List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · rw [Bool.and_eq_true, ed, Nat.forall_lt_succ_right, eu]
      cases b <;> simp
    · intro c
      rw [Bool.and_eq_true] at c
      rw [List.range_succ, List.map_append, List.sum_append, ← ey c.1, List.map_singleton, eu, if_pos c.2]; simp
  · rintro it it' ⟨total, seeds, drawn⟩ e ⟨ls, es, ed, y, hy, sy, ey⟩
    simp only [dealer.pieces_loop.body, e, bind_tc_ok]
    dsimp only at ls es
    rw [List.take_of_length_le ls.le] at es
    exact (spec_ok _).2 ⟨_, rfl, es, ed, y, hy, small_mono sy (by omega), ey⟩
  · rintro ⟨seeds, total, drawn⟩ k
    subst eD ef
    exact k

theorem held_by_spec (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ 64) (holders : Slice U64) {l : List Parties} (hh : IsSets holders.val l)
    (hl : ∀ S ∈ l, S ⊆ Finset.Icc 1 64) (hn : l.length ≤ 2042975) (seeds : Slice U8) (D : ℕ → Bytes) (lD : ∀ m, (D m).length = 32)
    (hs : bytes seeds.val = (List.range l.length).flatMap D) (head : Array U8 64#usize) :
    dealer.held_by i holders seeds head ⦃ v => let held := (holding l {i.val}).flatMap D
      bytes v.val = held ++ φ.H "seeds" [bytes head.val, le 2 i.val, held] ⦄ := by
  have big := usize_big
  have ls : seeds.val.length = 32 * l.length := by rw [← bytes_length, hs, flatMap_length D lD, List.length_range]
  unfold dealer.held_by dealer.held_by_loop
  refine spec_bind (one_spec i hi) fun s es => spec_bind (holding_spec holders s hh hl) fun mine em => ?_
  rw [es] at em
  have below : ∀ m ∈ holding l {i.val}, m < l.length := fun m hm => (mem_holding.1 hm).1
  have few : (holding l {i.val}).length ≤ l.length := (List.length_filter_le _ _).trans (by simp)
  generalize holding l {i.val} = H at em below few ⊢
  have lm : mine.val.length = H.length := by rw [← em, nats_length]
  have gm (a : ℕ) (ha : a < H.length) : (mine.val[a]!).val = H[a] := by
    subst em; simp [nats, show a < mine.val.length by omega]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  simp only [vec_len_val, lm] at h3
  refine spec_bind (alloc.vec.from_elem_spec _ _ i4 rfl) fun v ⟨hv, _⟩ => spec_bind (wiped_new_spec _ v) fun w ew => ?_
  subst ew
  refine spec_bind (index_loop _ (fun a (u : alloc.vec.Vec U8) => u.val.length = 32 * H.length + 64 ∧
      bytes (u.val.take (32 * a)) = (H.take a).flatMap D)
    (fun u => u.val.length = 32 * H.length + 64 ∧ bytes (u.val.take (32 * H.length)) = H.flatMap D) _ _ _ (by simp)
    ⟨by simp [hv]; omega, by simp⟩ ?_ ?_) fun u ⟨lu, eu⟩ => ?_
  · rintro a it it' u ha e ⟨lu, eu⟩
    have ha : a.val < H.length := by simpa [lm] using ha
    have hb := below _ (List.getElem_mem ha)
    unfold dealer.held_by_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    refine spec_bind (vec_range_mut u j j2 (by omega) (by omega)) ?_
    rintro ⟨s0, back⟩ ⟨h0, hback⟩
    have l0 : s0.val.length = 32 := by rw [h0, List.length_take, List.length_drop]; omega
    refine spec_bind (vec_index mine a (by omega)) fun j3 hj3 => ?_
    have hj3 : j3.val = H[a.val] := by rw [hj3, gm _ ha]
    step as ⟨j4, hj4⟩
    refine spec_bind (vec_index mine a (by omega)) fun j5 hj5 => ?_
    have hj5 : j5.val = H[a.val] := by rw [hj5, gm _ ha]
    step as ⟨j6, hj6⟩
    step as ⟨j7, hj7⟩
    refine spec_bind (slice_range seeds j4 j7 (by omega) (by omega)) fun s1 e1 => ?_
    have e1' : bytes s1.val = D H[a.val] := by
      rw [e1, bytes_take, bytes_drop, hs, show j7.val - j4.val = 32 by omega, show j4.val = 32 * H[a.val] by omega,
        part_flatMap D lD hb]
    have l1 : s1.val.length = 32 := by rw [← bytes_length, e1', lD]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s0 _ (by simp [l0, l1])) fun s2 e2 => ?_
    subst e2
    have eb := hback s2 (by omega)
    have lt : (u.val.take j.val).length = j.val := by rw [List.length_take]; omega
    refine (spec_ok _).2 ⟨_, rfl, by rw [eb]; simp only [List.length_append, lt, List.length_drop]; omega, ?_⟩
    rw [eb, List.take_left' (by rw [List.length_append]; omega), bytes_append, show j.val = 32 * a.val by omega, eu, e1',
      List.take_succ_eq_append_getElem ha, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' u e ⟨lu, eu⟩
    simp only [dealer.held_by_loop.body, e, bind_tc_ok]
    rw [vec_len_val, lm, List.take_length] at eu
    exact (spec_ok _).2 ⟨_, rfl, lu, eu⟩
  · step as ⟨i7, h7⟩
    simp only [vec_len_val, lm] at h7
    refine spec_bind (vec_to u i7 (by omega)) fun s' es' => spec_bind (hX.seedsTag head i s') fun tag et => ?_
    step as ⟨i9, h9⟩
    simp only [vec_len_val, lm] at h9
    refine spec_bind (vec_from_mut u i9 (by omega)) ?_
    rintro ⟨s1, back⟩ ⟨l1, hback⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s1 _ (by simp; omega)) fun s3 e3 => (spec_ok _).2 ?_
    rw [hback s3 (by simp [e3]; omega), bytes_append, h9, eu, e3, to_slice_val, et, es', h7, eu]
    rfl
end Dealer
end Refine.RimeWider
