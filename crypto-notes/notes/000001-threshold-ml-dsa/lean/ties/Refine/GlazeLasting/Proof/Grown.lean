import Refine.GlazeLasting.Proof.Trees.Grown.Path
/-! # A holder punctures its trees -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Classical
open Common (Bytes)
open Glaze (Words64 strs)
open GlazeJoined (zeros)

theorem xor_perm {b d : ℕ} (hd : d < 2 ^ b) : ((List.range (2 ^ b)).map (· ^^^ d)).Perm (List.range (2 ^ b)) :=
  (List.subperm_of_subset ((List.nodup_range).map_on fun p _ q _ h => Nat.xor_left_inj.1 h)
    fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (Nat.xor_lt_two_pow (List.mem_range.1 hp) hd)).perm_of_length_le (by simp)
theorem others_eq {b d : ℕ} (hd : d < 2 ^ b) (g : ℕ → Bytes) : xorAll 64 ((List.range' 1 (2 ^ b - 1)).map fun y => g (y ^^^ d)) =
    xorAll 64 ((List.range (2 ^ b)).map fun x => if x = d then zeros 64 else g x) := by
  refine Eq.trans ?_ (xorAll_perm ((xor_perm hd).map _))
  rw [List.map_map, List.range_eq_range', show List.range' 0 (2 ^ b) = 0 :: List.range' 1 (2 ^ b - 1) by
    conv_lhs => rw [show 2 ^ b = 2 ^ b - 1 + 1 by omega, List.range'_succ], List.map_cons]
  simp only [Function.comp, Nat.zero_xor, if_true, xorAll_zeros]
  refine congrArg _ (List.map_congr_left fun y hy => (if_neg fun e => ?_).symm)
  have := congrArg (· ^^^ d) e
  simp only [Nat.xor_xor_cancel_right, Nat.xor_self] at this
  simp [this] at hy

theorem missing_loop [S : Sponges.Laws] (b : Usize) (hb : b.val ≤ 11) (m : Slice U8) (hm : 64 * b.val + 64 ≤ m.val.length) (k : alloc.vec.Vec U64) (hk : 8 ≤ k.val.length)
    (a : Std.Array U64 8#usize) : trees.puncture_loop0_loop1 ⟨0#usize, 8#usize⟩ b m k a ⦃ r => r.val.length = k.val.length ∧
      eight r.val 0 = xor (((bytes m.val).drop (64 * b.val)).take 64) (ws 8 fun w => a.val[w]!.val) ∧ ∀ y, y ≠ 0 → eight r.val y = eight k.val y ⦄ := by
  unfold trees.puncture_loop0_loop1
  have := usize_big
  refine index_loop _ (fun j (o : alloc.vec.Vec U64) => o.val.length = k.val.length ∧ ∀ i, o.val[i]!.val =
    if i < j then number ((((bytes m.val).drop (64 * b.val)).drop (8 * i)).take 8) ^^^ a.val[i]!.val else k.val[i]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi x ⟨g1, g2⟩
    have hi : i.val < 8 := hi
    simp only [trees.puncture_loop0_loop1.body, x, bind_tc_ok, lift, sec_mut]
    step as ⟨i0, e0⟩
    step as ⟨s, hs, ls⟩
    step with S.word s i (by simp only [Slice.length] at *; omega) as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simpa [hb] using g1, fun j => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j; rw [if_pos (by omega), UScalar.val_xor, e1, hs, bytes_drop, e0, e2, getElem!_pos]
    · rw [g2]; exact if_congr (by omega) rfl rfl
  · rintro it it' o x ⟨g1, g2⟩
    simp only [trees.puncture_loop0_loop1.body, x, bind_tc_ok]
    have e8 : (8#usize).val = 8 := rfl
    refine (spec_ok _).2 ⟨_, rfl, g1, ?_, fun y hy => ws_congr fun w hw => by rw [g2, if_neg (by omega)]⟩
    rw [← ws_bytes 8 _ (by simp; omega), ← ws_xor]
    exact ws_congr fun w hw => by rw [g2, if_pos (by omega)]; simp

theorem off_loop (b : Usize) (hb : b.val ≤ 11) (off : U64) (m : Slice U8) (hm : 64 * b.val + 128 ≤ m.val.length) (h : Std.Array U8 64#usize) :
    trees.puncture_loop0_loop2 ⟨0#usize, 64#usize⟩ b off m h ⦃ r => r.val = 0 ↔ off.val = 0 ∧ bytes h.val = ((bytes m.val).drop (64 * b.val + 64)).take 64 ⦄ := by
  unfold trees.puncture_loop0_loop2
  have := usize_big
  refine index_loop _ (fun j (o : U64) => o.val = 0 ↔ off.val = 0 ∧ h.val.take j = (m.val.drop (64 * b.val + 64)).take j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi x g
    have hi : i.val < 64 := hi
    simp only [trees.puncture_loop0_loop2.body, x, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine ⟨_, rfl, ?_⟩
    have c : (UScalar.cast .U64 (i1 ^^^ i5)).val = (i1 ^^^ i5).val := by simp
    have e6 : (m.val.drop (64 * b.val + 64))[i.val]'(by simp; omega) = i5 := by rw [List.getElem_drop, e5]; congr 1; omega
    rw [UScalar.val_or, Nat.or_eq_zero_iff, g, c, UScalar.val_xor, Nat.xor_eq_zero_iff, List.take_succ_eq_append_getElem (by simp; omega),
      List.take_succ_eq_append_getElem (by simp; omega), ← e1, e6, and_assoc]
    exact and_congr_right fun _ => ⟨fun ⟨p, q⟩ => by rw [p, UScalar.eq_of_val_eq q], fun p => by
      obtain ⟨p1, p2⟩ := List.append_inj' p rfl
      exact ⟨p1, by cases p2; rfl⟩⟩
  · intro it it' o x g
    simp only [trees.puncture_loop0_loop2.body, x, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← bytes_drop, ← bytes_take, bytes_inj]
    rwa [List.take_of_length_le (l := h.val) (by simp)] at g

theorem puncture_holds [S : Sponges.Laws] (w : Words64) {n N} (hn : IsNames n N) (b : Usize) (m e : Slice U8) (s : Slice (Std.Array U8 32#usize)) (k : ℕ)
    (h2 : 2 ≤ b.val) (hb : b.val ≤ 11) (hk : k ≤ 31) (he : e.length = b.val * k) (hm : m.length = k * (64 * b.val + 128)) (hs : b.val * k ≤ s.length) :
    trees.puncture n b m e s ⦃ r => let M := bytes m.val; let E := bytes e.val
      nats r.1.digits.val = grown.digits b.val E ∧ r.1.digits.val.length = k ∧ (∀ x ∈ r.1.digits.val, x.val < 2 ^ b.val) ∧
      bytes r.1.paths.val = grown.paths N b.val M E (strs s.val) ∧ r.1.paths.val.length = 32 * b.val * k ∧ (r.2.val = 0 ↔ grown.Passes N b.val M E (strs s.val)) ⦄ := by
  unfold trees.puncture
  obtain ⟨w1, w2, w3⟩ := big64 w
  simp only [Slice.length] at he hm hs
  have ek : e.val.length / b.val = k := by rw [he, Nat.mul_div_cancel_left _ (by omega)]
  have bk : b.val * k ≤ 11 * 31 := Nat.mul_le_mul hb hk
  step as ⟨cnt, hc⟩
  have hc : cnt.val = k := by simpa [ek] using hc
  step with size_spec w hn b hb as ⟨sz, hsz⟩
  step with new_spec w b hb as ⟨lv, hl⟩
  step as ⟨f⟩
  step as ⟨v, hv, _⟩
  simp only [sec_new, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  · rw [e1, hc, mul_assoc]; omega
  step as ⟨v1, hv1, _⟩
  have pw : 2 ^ b.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hb
  have z : (bytes (Array.repeat 32#usize 0#u8).to_slice.val).take 32 = zeros 32 := by simp [zeros, bytes]; rfl
  generalize hE : bytes e.val = E
  have lE : E.length / b.val = k := by rw [← hE, bytes_length, ek]
  refine spec_bind (Pₘ := fun (r : U64 × alloc.vec.Vec U16 × alloc.vec.Vec U8) => nats r.2.1.val = (List.range k).map (digit b.val · E) ∧
    r.2.2.val.length = 32 * b.val * k ∧ bytes r.2.2.val = (List.range k).flatMap (fun c => path N b.val c ((bytes m.val).drop ((64 * b.val + 128) * c)) E (strs s.val) b.val) ∧
    (r.1.val = 0 ↔ ∀ c < k, Fits N b.val c ((bytes m.val).drop ((64 * b.val + 128) * c)) E (strs s.val))) ?_ ?_
  swap
  · rintro ⟨off, d, p⟩ ⟨r1, r2, r3, r4⟩
    refine (spec_ok _).2 ⟨by simpa only [grown, lE] using r1, by simpa using congrArg List.length r1, fun x hx => ?_, by simpa only [grown, lE] using r3, r2,
      by simpa only [grown, lE] using r4⟩
    have : x.val ∈ nats d.val := List.mem_map_of_mem hx
    rw [show nats d.val = _ from r1] at this
    obtain ⟨c, -, e⟩ := List.mem_map.1 this
    rw [← e, digit_eq]; exact ix_lt (away_le _ _ _) _ _
  unfold trees.puncture_loop0
  refine index_loop _ (fun t (r : trees.Level × lanes.Sponges 4#usize × U64 × alloc.vec.Vec U16 × alloc.vec.Vec U8) => Room r.1 (max 16 (2 ^ b.val)) ∧
    r.2.2.2.1.val.length = k ∧ nats (r.2.2.2.1.val.take t) = (List.range t).map (digit b.val · E) ∧ r.2.2.2.2.val.length = 32 * b.val * k ∧
    bytes (r.2.2.2.2.val.take (32 * (b.val * t))) = (List.range t).flatMap (fun c => path N b.val c ((bytes m.val).drop ((64 * b.val + 128) * c)) E (strs s.val) b.val) ∧
    (r.2.2.1.val = 0 ↔ ∀ c < t, Fits N b.val c ((bytes m.val).drop ((64 * b.val + 128) * c)) E (strs s.val))) _ _ _ _ (by simp)
    ⟨hl, by simp [hv, hc], rfl, by simp [hv1, e2, e1, hc], rfl, by simp⟩ ?_ ?_
  · rintro t it it' ⟨u, g, off, d, p⟩ ht x ⟨g1, g2, g3, g4, g5, g6⟩
    dsimp only at g1 g2 g3 g4 g5 g6
    rw [hc] at ht
    have mt : sz.val * t.val + sz.val ≤ m.val.length := by rw [hm, ← hsz]; nlinarith
    have mm : m.val.length ≤ Usize.max := m.property
    have bt : b.val * t.val + b.val ≤ b.val * k := by nlinarith
    simp only [trees.puncture_loop0.body, x, bind_tc_ok, lift, sec_deref, sec_mut, alloc.vec.Vec.deref_mut]
    step as ⟨i, e0⟩
    step as ⟨j, ej⟩
    step as ⟨j2, ej2⟩
    rw [ej, Nat.mul_succ] at ej2
    step as ⟨q, hq, lq⟩
    generalize hM : (bytes m.val).drop ((64 * b.val + 128) * t.val) = M
    have qM : bytes q.val = M.take (64 * b.val + 128) := by
      rw [hq, List.slice, bytes_take, bytes_drop, ← hM, show j2.val - i.val = sz.val by omega, e0, hsz]
    have lM : 64 * b.val + 128 ≤ M.length := by rw [← hM, ← hsz]; simp; omega
    have lq : q.val.length = 64 * b.val + 128 := by simp only [Slice.length] at lq; omega
    step with restart_spec g1 t (Array.repeat 32#usize 0#u8).to_slice (by simp) as ⟨u1, h1⟩
    rw [z] at h1
    refine spec_bind (path_loop w hn b t e s q M hb (by omega) (by omega) (by omega) qM lM room_ok h1 g p (by rw [g4, mul_assoc]; omega)) ?_
    rintro ⟨u2, g', p1, dg⟩ ⟨k1, k2, k3, k4⟩
    simp only [hE] at k1 k2 k3 k4
    simp only [uncurry_apply_pair]
    have dl : digit b.val t.val E < 2 ^ b.val := by rw [digit_eq]; exact ix_lt (away_le _ _ _) _ _
    step with marks_spec w k1 g' hn (by omega) h2 hb room_ok (fun p _ => by have := ix_lt (away_le b.val t.val E) b.val p; omega) as ⟨mk, g2', m1, m2⟩
    generalize hG : (fun x => mark N b.val t.val x (known N t.val b.val (digit b.val t.val E) (path N b.val t.val M E (strs s.val) b.val) b.val x)) = G
    have em (y) (hy : y < 2 ^ b.val) : eight mk.val y = G (y ^^^ digit b.val t.val E) := by
      have := m2 _ (rev_lt b.val y)
      rwa [rev_rev hy, ix_rev (away_le _ _ _) (rev_lt ..), rev_rev hy, ← digit_eq, show mark _ _ _ _ _ = G _ from congrFun hG _] at this
    have p1' : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
    refine spec_bind (folded_spec (alloc.vec.Vec.deref mk) (2 ^ b.val) (by simpa using m1) 1#usize p1') fun ot ho => ?_
    rw [deref_val, show (1#usize).val = 1 from rfl, List.map_congr_left fun y hy => em y (by simp at hy; omega), others_eq dl] at ho
    step with missing_loop b hb q (by omega) mk (by omega) ot as ⟨m1', n1, n2, n3⟩
    refine spec_bind (turn_spec w m1'.slice b hb (n1.trans m1) dg (by omega)) ?_
    rintro s4 ⟨t1, t2⟩
    refine spec_bind (check_holds w hn b t (by omega) (by omega) _) fun hs' h4 => ?_
    step with off_loop b hb off q (by omega) hs' as ⟨off1, ho1⟩
    step as ⟨_, back, _, hb'⟩
    refine ⟨_, rfl, k1.toRoom, by simpa [hb'] using g2, ?_, k2.trans g4, ?_, ?_⟩
    · dsimp only
      rw [hb', alloc.vec.Vec.set_val_eq, take_push _ (by omega), nats_append, g3, List.range_succ, List.map_append]
      simp only [nats, List.map_cons, List.map_nil, UScalar.cast_val_eq, k4]
      rw [Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]
    · dsimp only
      rw [Nat.mul_succ, k3, g5, List.range_succ, List.flatMap_append, ← hM]; simp
    · dsimp only
      have l4 : s4.val.length = 8 * 2 ^ b.val := t1.trans (n1.trans m1)
      have all : (List.range (2 ^ b.val)).map (eight s4.val) = ((List.range (2 ^ b.val)).map fun x => if x = digit b.val t.val E then zeros 64 else G x).set (digit b.val t.val E)
          (xor ((M.drop (64 * b.val)).take 64) (xorAll 64 ((List.range (2 ^ b.val)).map fun x => if x = digit b.val t.val E then zeros 64 else G x))) := by
        apply List.ext_getElem (by simp)
        intro y y1 y2
        have y3 : y < 2 ^ b.val := by simpa using y1
        rw [List.getElem_map, List.getElem_range, t2 y y3, k4, List.getElem_set]
        split
        · subst y
          rw [Nat.xor_self, show eight m1'.slice.val 0 = _ from n2, ho, qM, List.drop_take, List.take_take, min_eq_left (by omega)]
        · next c =>
          have c' : y ^^^ digit b.val t.val E ≠ 0 := fun e => c (Nat.xor_eq_zero_iff.1 e).symm
          rw [show eight m1'.slice.val _ = _ from n3 _ c', em _ (Nat.xor_lt_two_pow y3 dl), Nat.xor_xor_cancel_right, List.getElem_map, List.getElem_range, if_neg (Ne.symm c)]
      rw [Slice.length, deref_val, vec_mk_val, l4, Nat.mul_div_cancel_left _ (by norm_num), all] at h4
      rw [ho1, g6, h4, qM, List.drop_take, List.take_take, min_eq_left (by omega), Nat.forall_lt_succ_right, hM, Fits, ← hG]
  · rintro it it' ⟨u, g, off, d, p⟩ x ⟨g1, g2, g3, g4, g5, g6⟩
    simp only [trees.puncture_loop0.body, x, bind_tc_ok]
    dsimp only at g2 g3 g4 g5 g6
    rw [hc] at g3 g5 g6
    rw [List.take_of_length_le (by omega)] at g3
    rw [List.take_of_length_le (by rw [g4, mul_assoc])] at g5
    exact (spec_ok _).2 ⟨_, rfl, g3, g4, g5, g6⟩

theorem punctures : Punctures := fun w _ =>
  ⟨fun b hb => by unfold trees.message_bytes; have := usize_big; step*, fun _ _ b r s hn => grow_holds w hn b r s,
    fun _ _ b m e s k hn => puncture_holds w hn b m e s k, fun _ _ b c r hn _ => leaves_spec w hn b c r, fun _ _ b c h hn _ => turned_spec w hn b c h⟩
end Refine.GlazeLasting.Trees
