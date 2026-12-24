import Refine.GlazeLasting.Proof.Trees.Grown.Grower
/-! # The path of a holder -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Classical
open Common (Bytes)
open Glaze (Words64 strs)
open GlazeJoined (zeros)

/-- The side of the missing node below level l. -/
def away (b c : ℕ) (e : Bytes) (l : ℕ) : ℕ := 1 - choice b c e l
theorem away_le (b c e l) : away b c e l ≤ 1 := Nat.sub_le ..
theorem choice_le (b c e l) : choice b c e l ≤ 1 := by unfold choice; omega
theorem digit_eq (b c e) : digit b c e = ix (away b c e) b 0 := by
  suffices h : ∀ l, (List.range l).foldl (fun d l => 2 * d + (1 - choice b c e l)) 0 = ix (away b c e) l 0 from h b
  intro l
  induction l with
  | zero => rfl
  | succ l ih => rw [List.range_succ, List.foldl_concat, ih, ix_low (by positivity)]; rfl
theorem ix_top {bit : ℕ → ℕ} (hb : ∀ l, bit l ≤ 1) (l k) : ix bit (l + k) 0 / 2 ^ k = ix bit l 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hb (l + k)
    rw [← add_assoc, ix_low (by positivity), pow_succ', ← Nat.div_div_eq_div_mul, ← ih]; congr 1; omega
theorem digit_top (b c e) {l} (h : l ≤ b) : digit b c e / 2 ^ (b - l) = ix (away b c e) l 0 := by
  rw [digit_eq, ← ix_top (away_le b c e) l (b - l), show l + (b - l) = b by omega]
theorem known_append (N c b d) (P Q : Bytes) {l} (h : 32 * l ≤ P.length) (i) : known N c b d (P ++ Q) l i = known N c b d P l i := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    simp only [known, ih (by omega)]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem path_length (N b c m e s) {l} (h : 64 * l ≤ m.length) : (path N b c m e s l).length = 32 * l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have := choice_le b c e l
    simp only [path, List.length_append, ih (by omega), xor_length, pad, read_length, List.length_take, List.length_drop]
    rw [xorAll_length fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; simp [child, read_length]]; omega
theorem rest_perm {bit : ℕ → ℕ} (hb : ∀ l, bit l ≤ 1) (l) : ((List.range' 1 (2 ^ l - 1)).map (ix bit l)).Perm ((List.range (2 ^ l)).erase (ix bit l 0)) := by
  have := ix_perm hb l
  rw [List.range_eq_range' (n := 2 ^ l), show 2 ^ l = 2 ^ l - 1 + 1 by have := Nat.one_le_two_pow (n := l); omega, List.range'_succ, List.map_cons] at this
  have := (List.cons_perm_iff_perm_erase.1 this).2
  rwa [← List.range'_succ, ← List.range_eq_range', show 2 ^ l - 1 + 1 = 2 ^ l by have := Nat.one_le_two_pow (n := l); omega] at this
theorem take_push {α : Type} (l : List α) {i} (h : i < l.length) (x) : (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa), List.take_set_of_le le_rfl, List.getElem_set_self]

theorem node_loop (p : alloc.vec.Vec U8) (m : Slice U8) (l k : Usize) (a b : zeroize.Zeroizing (Std.Array U8 32#usize)) {s : U8} {e : ℕ} (he : e ≤ 1)
    (hs : Mask s (e = 1)) (hm : 64 * l.val + 64 ≤ m.val.length) (hp : 32 * k.val + 32 ≤ p.val.length) :
    trees.puncture_loop0_loop0_loop0 ⟨0#usize, 32#usize⟩ p m l k a b s ⦃ r => r.val.length = p.val.length ∧ bytes (r.val.take (32 * k.val + 32)) =
      bytes (p.val.take (32 * k.val)) ++ xor (xor (((bytes m.val).drop (64 * l.val + 32 * e)).take 32) (bytes b.val.val)) (bytes a.val.val) ⦄ := by
  unfold trees.puncture_loop0_loop0_loop0
  generalize hX : xor (xor (((bytes m.val).drop (64 * l.val + 32 * e)).take 32) (bytes b.val.val)) (bytes a.val.val) = X
  have lx : X.length = 32 := by subst hX; simp [xor_length]; omega
  have mm : m.val.length ≤ Usize.max := m.property
  have mp : p.val.length ≤ Usize.max := p.property
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => o.val.length = p.val.length ∧ bytes (o.val.take (32 * k.val + j)) = bytes (p.val.take (32 * k.val)) ++ X.take j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi x ⟨g1, g2⟩
    have hi : i.val < 32 := hi
    simp only [trees.puncture_loop0_loop0_loop0.body, x, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, sec_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i13, e13⟩
    step as ⟨i15, e15⟩
    step as ⟨i16, e16⟩
    step as ⟨i17, e17⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simpa [hb] using g1, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, e17, e16, ← add_assoc, take_push _ (by omega), bytes_append, g2, List.take_succ_eq_append_getElem (by omega), List.append_assoc]
    congr 3
    subst hX
    refine congrArg (· :: []) (Fin.ext ?_)
    simp only [xor, bytes, List.getElem_zipWith, List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [byte_xor, byte_xor]
    simp only [byte_val, UScalar.val_xor, hs.and_left, ← e13, ← e15]
    congr 2
    have : i6 = i3 := by rw [e6, e3]; congr 1; omega
    split
    · rw [this, Nat.xor_xor_cancel_left, e10]; congr 2; omega
    · rw [Nat.xor_zero, e3]; congr 2; omega
  · rintro it it' o x ⟨g1, g2⟩
    simp only [trees.puncture_loop0_loop0_loop0.body, x, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, by rwa [List.take_of_length_le (l := X) (by simp [lx])] at g2⟩

theorem path_loop [S : Sponges.Laws] (w : Words64) {n N} (hn : IsNames n N) (b t : Usize) (e : Slice U8) (s : Slice (Std.Array U8 32#usize)) (m : Slice U8) (M : Bytes)
    (hb : b.val ≤ 11) (ht : t.val < 31) (he : b.val * t.val + b.val ≤ e.val.length) (hs : b.val * t.val + b.val ≤ s.val.length)
    (hm : bytes m.val = M.take (64 * b.val + 128)) (hM : 64 * b.val + 128 ≤ M.length) {lv sz} (hz : 2 ^ b.val ≤ sz)
    (h : LevelAt lv sz t.val 0 (fun _ => 0) fun _ => zeros 32) (f) (p : alloc.vec.Vec U8) (hp : 32 * (b.val * t.val + b.val) ≤ p.val.length) :
    trees.puncture_loop0_loop0 ⟨0#usize, b⟩ n b e s lv f p t m 0#u64 ⦃ r =>
      let E := bytes e.val; let P := path N b.val t.val M E (strs s.val) b.val
      LevelAt r.1 sz t.val b.val (ix (away b.val t.val E) b.val) (fun q => known N t.val b.val (digit b.val t.val E) P b.val (ix (away b.val t.val E) b.val q)) ∧
      r.2.2.1.val.length = p.val.length ∧ bytes (r.2.2.1.val.take (32 * (b.val * t.val + b.val))) = bytes (p.val.take (32 * (b.val * t.val))) ++ P ∧
      r.2.2.2.val = digit b.val t.val E ⦄ := by
  unfold trees.puncture_loop0_loop0
  obtain ⟨w1, w2, w3⟩ := big64 w
  generalize hE : bytes e.val = E
  generalize hP : path N b.val t.val M E (strs s.val) = P
  generalize hB : away b.val t.val E = B
  have Ble : ∀ l, B l ≤ 1 := hB ▸ away_le _ _ _
  have z : bytes (Array.repeat 32#usize 0#u8).to_slice.val = zeros 32 := by simp [zeros, bytes]; rfl
  have zl : 32 ≤ (Array.repeat 32#usize 0#u8).to_slice.val.length := by simp
  have zt : (zeros 32).take 32 = zeros 32 := by simp [zeros]
  have lm : m.val.length = 64 * b.val + 128 := by have := congrArg List.length hm; simp at this; omega
  have bt : b.val * t.val ≤ 11 * 31 := Nat.mul_le_mul hb ht.le
  refine index_loop _ (fun l (r : trees.Level × lanes.Sponges 4#usize × alloc.vec.Vec U8 × U64) =>
    LevelAt r.1 sz t.val l (ix B l) (fun q => known N t.val b.val (digit b.val t.val E) (P l) l (ix B l q)) ∧ r.2.2.1.val.length = p.val.length ∧
      bytes (r.2.2.1.val.take (32 * (b.val * t.val + l))) = bytes (p.val.take (32 * (b.val * t.val))) ++ P l ∧ r.2.2.2.val = ix B l 0) _ _ _ _ (by simp)
    ⟨h, rfl, by subst hP; simp [path], rfl⟩ ?_ ?_
  · rintro l it it' ⟨v, g, o, d⟩ hl x ⟨k1, k2, k3, k4⟩
    dsimp only at k1 k2 k3 k4
    obtain ⟨z1, z2⟩ := ix_small Ble hl hz k1.high
    simp only [trees.puncture_loop0_loop0.body, x, bind_tc_ok, lift, sec_deref]
    step as ⟨i, e0⟩
    step as ⟨k, ek⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    generalize hside : UScalar.cast .U64 i3 &&& 1#u64 = side
    have sv : side.val = choice b.val t.val E l.val := by
      rw [← hside, and_low (k := 1) rfl, choice, ← hE, getElem!_pos _ _ (by simp; omega), e3]; simp [bytes, e2, e1]
    have cl := choice_le b.val t.val E l.val
    have bv : (side ^^^ 1#u64).val = B l.val := by
      have := xor_one 0 _ cl
      rw [UScalar.val_xor, sv, ← hB, away]; simpa using this
    refine spec_bind (grow_spec' w k1 g hn _ (bv ▸ Ble _) (by omega) z1 z2) ?_
    rintro ⟨v1, g1⟩ h1
    rw [bv] at h1
    have pw : 0 < 2 ^ l.val := by positivity
    have pl := z1; rw [pow_succ] at pl
    simp only [uncurry_apply_pair]
    step with one_shl w l (by omega) as ⟨i6, e6⟩
    have := h1.high
    step as ⟨i7, e7⟩
    step with shl_spec w 2#usize l (by simp) (by omega) as ⟨i8, e8⟩
    step with sum_spec v1 (by rw [h1.len, h1.size]) i7 i8 (by omega) (by rw [h1.size]; omega) as ⟨kn, hk⟩
    step as ⟨i9, e9⟩
    step as ⟨a, ha⟩
    refine spec_bind (pad_spec w hn t i9 (by omega) (by omega) side (by omega) a) fun cv hc => ?_
    step as ⟨sec, hsec⟩
    have ms : Mask sec (side.val = 1) := hsec ▸ mask_of_neg (ty := .U8) rfl (by rw [UScalar.cast_val_eq]; split <;> simp <;> omega)
    step with node_loop o m l k kn cv (e := side.val) (by omega) ms (by omega) (by omega) as ⟨o1, o1l, o1b⟩
    have next : P (l.val + 1) = P l.val ++ xor (xor (((bytes m.val).drop (64 * l.val + 32 * side.val)).take 32) (bytes cv.val.val)) (bytes kn.val.val) := by
      rw [← hP, path, hP, hc, hk, hm, List.drop_take, List.take_take, min_eq_left (by omega), e9, sv, digit_top _ _ _ hl.le, hB, ha]
      refine congrArg (_ ++ ·) (congrArg₂ xor (congrArg (xor _) (congrArg _ ?_)) ?_)
      · rw [getElem!_pos _ _ (by simp [strs]; omega)]; simp [strs, ek, e0]
      · refine Eq.trans (xorAll_perm ((rest_perm Ble l.val).map _)).symm (congrArg _ ?_)
        rw [show i8.val - i7.val = 2 ^ l.val - 1 by omega, List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map, List.map_map]
        refine List.map_congr_left fun q hq => ?_
        have hq := List.mem_range.1 hq
        simp only [Function.comp]
        rw [h1.held (by rw [pow_succ]; omega), if_neg (by omega), show i7.val + q - 2 ^ l.val = 1 + q by omega, ← hB, away]
        congr 2; omega
    have lP : (P l.val).length = 32 * l.val := hP ▸ path_length _ _ _ _ _ _ (by omega)
    generalize xor (xor _ _) _ = Y at next o1b
    have lY : Y.length = 32 := by
      have := congrArg List.length o1b
      simp only [bytes_length, List.length_append, List.length_take] at this; omega
    step with put_spec h1.toRoom 0#usize (by show 0 < sz; omega) _ zl as ⟨r2, a1, a2, a3, a4, a5, a6⟩
    step with one_shl w l (by omega) as ⟨i12, hm12⟩
    step as ⟨i13, e13⟩
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    step with alloc.vec.Vec.index_Range_spec o1 ⟨i13, i15⟩ (by show i13.val ≤ i15.val; omega) (by show i15.val ≤ o1.val.length; omega) as ⟨s2, s1, l2⟩
    have l2 : s2.val.length = i15.val - i13.val := l2
    have sY : bytes s2.val = Y := by
      have := congrArg (List.drop (32 * k.val)) o1b
      rw [List.drop_left' (by simp; omega), ← bytes_drop, List.drop_take] at this
      rw [s1, ← this, List.slice, e13]; congr 2; omega
    step with put_spec a1 i12 (by omega) s2 (by omega) as ⟨r3, b1, b2, b3, b4, b5, b6⟩
    step as ⟨i16, e16, _⟩
    have dl := z2 0 pw
    have s64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    rw [Nat.shiftLeft_eq, s64, k4, Nat.mod_eq_of_lt (by omega)] at e16
    refine ⟨_, rfl, ⟨b1, by rw [b2, a2]; exact h1.tree, by rw [b3, a3]; exact h1.level, fun q hq => ?_⟩, o1l.trans k2, ?_, ?_⟩
    · have hq' := hq; rw [pow_succ] at hq'
      obtain ⟨u1, u2⟩ := h1.holds q hq
      refine ⟨by rw [b6 q (by omega), a6 q (by omega), u1]; rfl, ?_⟩
      have on := digit_top b.val t.val E (l := l.val + 1) hl
      rw [hB] at on
      have side' : ix B (l.val + 1) (2 ^ l.val) = ix B (l.val + 1) 0 ^^^ 1 := by rw [ix_low pw, xor_one _ _ (Ble _), ← ix_high, zero_add]
      have inj {q'} (hq' : q' < 2 ^ (l.val + 1)) : ix B (l.val + 1) q = ix B (l.val + 1) q' ↔ q = q' := ⟨ix_inj Ble hq hq', fun e => by rw [e]⟩
      dsimp only
      rw [known, on, ← side', next, known_append _ _ _ _ _ _ lP.ge]
      simp only [inj (show 0 < _ by positivity), inj (show 2 ^ l.val < 2 ^ (l.val + 1) by rw [pow_succ]; omega)]
      split
      · subst q; rw [b5 0 (by omega) (by omega)]; exact a4.trans (by rw [z, zt])
      split
      · subst q; rw [← hm12, b4, sY, List.drop_left' lP]
      · rw [b5 q (by omega) (by omega), a5 q (by omega) (by simpa), u2]
        have := Ble l.val
        simp only [ix]
        split <;> congr 2 <;> omega
    · dsimp only
      rw [show 32 * (b.val * t.val + (l.val + 1)) = 32 * k.val + 32 by omega, o1b, show 32 * k.val = 32 * (b.val * t.val + l.val) by omega, k3, next, List.append_assoc]
    · dsimp only
      rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 1) (by have := Ble l.val; omega) e16, bv, ix_low pw]; ring
  · rintro it it' ⟨v, g, o, d⟩ x ⟨k1, k2, k3, k4⟩
    simp only [trees.puncture_loop0_loop0.body, x, bind_tc_ok]
    subst hP hB
    exact (spec_ok _).2 ⟨_, rfl, k1, k2, k3, by rw [digit_eq]; exact k4⟩
end Refine.GlazeLasting.Trees
