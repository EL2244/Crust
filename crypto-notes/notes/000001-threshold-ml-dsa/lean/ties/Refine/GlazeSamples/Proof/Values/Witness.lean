import Refine.GlazeSamples.Proof.Values.Text
/-! # The witness -/
noncomputable section
namespace Refine.GlazeSamples.Score.Val
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F fp fourOf ip Canon roundedUp)
open GlazeJoined (Words adjoined residues low high)
open GlazeJoined.Prover hiding equal_spec
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce fp_centred fp_zero secret_new secret_deref)
open Rust.Scalar

theorem put {w : alloc.vec.Vec U64} {A B C : List F} (h : Holding w.val (A ++ B ++ C)) (p : Usize) (i : ℕ) (hi : i < B.length) (hp : p.val = A.length + i) {f : U64} {u : F}
    (hf : Word f u) {β : Type} (k : U64 × (U64 → alloc.vec.Vec U64) → Result β) {P : β → Prop}
    (hk : ∀ y back, Holding (back f).val (A ++ B.set i u ++ C) → k (y, back) ⦃ r => P r ⦄) :
    (alloc.vec.Vec.index_mut_usize w p >>= k) ⦃ r => P r ⦄ := by
  have l := held_len h
  simp only [List.length_append] at l
  step as ⟨y, ey, eb⟩
  exact hk y.1 y.2 (by rw [eb, alloc.vec.Vec.set_val_eq, ← set_mid _ _ _ _ hi, hp]; exact held_set h _ hf)
theorem look {w : alloc.vec.Vec U64} {v : List F} (h : Holding w.val v) (p : Usize) (hp : p.val < v.length) :
    alloc.vec.Vec.index_usize w p ⦃ f => Word f v[p.val]! ⦄ := by
  have l := held_len h
  step as ⟨f, ef⟩
  exact ef ▸ held_get h _ _
theorem rounded_eq (x : I64) (c : I64) (k : ℕ) (hc : c.val = 2 ^ (k - 1)) (h : |x.val + c.val| < 2 ^ 63) : (core.num.I64.wrapping_add x c).val >>> k = roundedUp x.val k := by
  rw [add64 _ _ h, shr_eq, hc]; rfl

theorem eleven {i24 i25 r i26 i28 i29 i30 i31 bit na first i35 n1 all i38 i40 : I64} {a b lo c rest pad f t sl : ℤ} (e24 : i24.val = a) (e25 : i25.val = b) (e26 : i26.val = lo)
    (e28 : i28.val = c) (e29 : i29.val = rest / 2) (e30 : i30.val = pad) (e31 : i31.val = rest / 2) (eb : bit.val = rest % 2) (ea : na.val = roundedUp f 16) (ef : first.val = f)
    (e35 : i35.val = (na.val <<< (16 : ℕ)).bmod I64.size) (en : n1.val = roundedUp t 20) (et : all.val = t) (e38 : i38.val = (n1.val <<< (20 : ℕ)).bmod I64.size) (e40 : i40.val = sl)
    (ba : |a| ≤ 2 ^ 40) (bb : |b| ≤ 2 ^ 40) (bc : |c| ≤ 2 ^ 40) (br : 0 ≤ r.val ∧ r.val < 2 ^ 15) (bl : 0 ≤ lo ∧ lo < 2 ^ 15) (bt : |rest| ≤ 2 ^ 51) (bp : 0 ≤ pad ∧ pad ≤ 2 ^ 21)
    (bf : |f| ≤ 257 * 2 ^ 50) (bt' : |t| ≤ 17 * 257 * 2 ^ 50) (bs : |sl| < 2 ^ 60) :
    let v := [a, b, r.val - lo, c, rest / 2, pad - rest / 2 - rest % 2, roundedUp f 16, f - 2 ^ 16 * roundedUp f 16, roundedUp t 20 - roundedUp f 16, t - 2 ^ 20 * roundedUp t 20, sl]
    ints [i24, i25, core.num.I64.wrapping_sub r i26, i28, i29, core.num.I64.wrapping_sub (core.num.I64.wrapping_sub i30 i31) bit, na, core.num.I64.wrapping_sub first i35,
      core.num.I64.wrapping_sub n1 na, core.num.I64.wrapping_sub all i38, i40] = v ∧ ∀ x ∈ v, |x| < 2 ^ 60 := by
  rw [abs_le] at ba bb bc bt bf bt'
  have ra : roundedUp f 16 = (f + 2 ^ 15) / 2 ^ 16 := rfl
  have rb : roundedUp t 20 = (t + 2 ^ 19) / 2 ^ 20 := rfl
  have qa : -2 ^ 43 ≤ roundedUp f 16 ∧ roundedUp f 16 ≤ 2 ^ 43 ∧ -2 ^ 15 ≤ f - 2 ^ 16 * roundedUp f 16 ∧ f - 2 ^ 16 * roundedUp f 16 ≤ 2 ^ 15 := by omega
  have qb : -2 ^ 43 ≤ roundedUp t 20 ∧ roundedUp t 20 ≤ 2 ^ 43 ∧ -2 ^ 19 ≤ t - 2 ^ 20 * roundedUp t 20 ∧ t - 2 ^ 20 * roundedUp t 20 ≤ 2 ^ 19 := by omega
  clear ra rb
  generalize roundedUp f 16 = x at *
  generalize roundedUp t 20 = y at *
  have qr : -2 ^ 51 ≤ rest / 2 ∧ rest / 2 ≤ 2 ^ 51 ∧ 0 ≤ rest % 2 ∧ rest % 2 ≤ 1 := by omega
  generalize rest / 2 = h at *
  generalize rest % 2 = o at *
  rw [shl64 _ _ (by rw [abs_lt]; omega)] at e35
  rw [shl64 _ _ (by rw [abs_lt]; omega)] at e38
  have d := sub64 i30 i31 (by rw [abs_lt]; omega)
  refine ⟨?_, fun v m => ?_⟩
  · simp only [ints, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [sub64 r i26 (by rw [abs_lt]; omega), sub64 _ bit (by rw [abs_lt]; omega), sub64 first i35 (by rw [abs_lt]; omega), sub64 n1 na (by rw [abs_lt]; omega),
      sub64 all i38 (by rw [abs_lt]; omega)]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact bs | (rw [abs_lt]; omega)
theorem root_le (n : ℕ) {v : ℤ} (h : -2 ^ 40 ≤ v ∧ v ≤ 2 ^ 40) : |(roots n v).2| ≤ 2 ^ 40 := by have := roots_facts n v; rw [abs_le]; omega
theorem rounded_le {t : ℤ} (h : |t| ≤ 17 * 257 * 2 ^ 50) : |roundedUp t 20| < 2 ^ 61 := by
  have rb : roundedUp t 20 = (t + 2 ^ 19) / 2 ^ 20 := rfl
  rw [abs_le] at h; rw [abs_lt]; omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem witness_spec (s : relation.Statement) (p : Std.Array (alloc.vec.Vec I16) 2#usize) (O : List ℤ × List ℤ) (kappa : Std.Array I32 128#usize)
    (x : glaze_lasting.relation.Pre) (r : I64) (hs : InputOk s) (hf : (input s).Formed) (hp : PartsAre p O) (hx : LeafOk x) :
    relation.values.witness s p kappa x r ⦃ w off => (off.val = 0 ↔ Meets (input s) O (ints kappa.val) (leafOf x) r.val) ∧ (off.val = 0 →
      Holding w.values.val (front (input s) (ints kappa.val) (leafOf x) r.val ++
        residues (((ranges s.numbers.slack.val).zip (vals (input s) O (ints kappa.val) (leafOf x) r.val)).flatMap fun p => p.1.limbs p.2)) ∧
      ints w.x.val = ints x.a.val ++ ints kappa.val ++ gs (input s) (ints kappa.val) (leafOf x) r.val) ⦄ := by
  have big := usize_big
  have D := dim
  have tk : (numbersOf s.numbers).Taken := hf.2.2.2.1
  obtain ⟨m0, m0', m1, m1', b0, b1, tau, cc, sl⟩ := id tk
  simp only [numbersOf] at m0 m0' m1 m1' b0 b1 tau cc sl
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = ints kappa.val := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S, S = input s := ⟨_, rfl⟩
  obtain ⟨X, eX⟩ : ∃ X, X = leafOf x := ⟨_, rfl⟩
  have ia : ints (x.a.val ++ kappa.val) = X.a ++ κ := by rw [eX, eκ]; exact List.map_append
  have ll : (leafValues κ X).length = 400 := by rw [eκ, eX]; exact leaf_len _ _
  rw [← eκ, ← eS, ← eX]
  unfold relation.values.witness
  simp only [wraps, lift, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  refine spec_bind (ranges_spec _ tk) fun rs hrs => spec_bind (count_spec _ tk) fun n ⟨en, n0, n1⟩ => ?_
  step with alloc.vec.from_elem_spec moulin_core.field.Fp.Insts.CoreCloneClone _ n rfl as ⟨v, ev, lv⟩
  have h0 : Holding v.val (.replicate n.val (0 : F)) := by rw [ev]; unfold moulin_core.field.Fp.ZERO; simp [Holding, nats]
  have T : relation.values.TESTED ⦃ t => t.val = 391 ⦄ := by unfold relation.values.TESTED; step*
  step with T as ⟨t, et⟩
  step with alloc.vec.from_elem_spec core.clone.CloneI32 _ t rfl as ⟨xs, exs, lxs⟩
  have lxs : xs.val.length = 391 := lxs.trans et
  refine spec_bind (leaf_spec kappa x v.slice _ hx h0 (by simp; omega)) fun w1 h1 => ?_
  rw [← eκ, ← eX, List.drop_replicate, show n.val - 400 = 60 + (n.val - 460) by omega, List.replicate_add, ← List.append_assoc] at h1
  step as ⟨j0, ej0⟩
  step as ⟨j1, ej1⟩
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  have N : relation.values.NORM.val = 4101 := by simp [relation.values.NORM]
  have bb : 0 ≤ s.numbers.b.val * s.numbers.b.val ∧ s.numbers.b.val * s.numbers.b.val ≤ 45200 * 45200 := ⟨by positivity, by nlinarith⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have t0 : s.numbers.tau.val ≠ 0 := by omega
  have t1 : ¬ (i10.val = I64.min ∧ s.numbers.tau.val = -1) := by omega
  step as ⟨i11, e11⟩
  clear t0 t1
  have v11 : i11.val = S.row.b ^ 2 / S.row.tau := by rw [e11, e10, eS, pow_two]; exact Int.tdiv_eq_ediv_of_nonneg bb.1
  have b11 : 0 ≤ i11.val ∧ i11.val ≤ 2 ^ 31 := by rw [e11, e10, Int.tdiv_eq_ediv_of_nonneg bb.1]; rcases tau with e | e <;> rw [e] <;> omega
  step as ⟨i12, e12⟩
  refine spec_bind (entries_loop i12 (by omega) kappa x.a xs (by omega) _ _ (4101 ^ 2) i11.val 0 (by simp [ints, e9, N]) (by simp only [abs_le]; omega)) ?_
  rintro ⟨x1, off1, ⟨left1⟩⟩ ⟨ex1, o1, hl1⟩
  have o1 : off1.val = 0 ↔ Base κ X r.val := by
    have a : (UScalar.cast .U64 i5).val = 0 ↔ j0.val < 32 ∧ j1.val < 32 := by
      have b0 : j0.val < 2 ^ 8 := j0.hBounds
      rw [show (UScalar.cast .U64 i5).val = i5.val by simp, e5, UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]; simp
    have c : i7.val = 0 ↔ 0 ≤ r.val ∧ r.val < 2 ^ 15 := by rw [e7, shr_eq]; omega
    rw [o1, or_zero, a, hcast_zero, c, ia, Base, and_assoc, ej0, ej1, eX]; simp [leafOf]
  rw [ia, (offA_eq _ _ (by simp [eX, leafOf, ints]) (by simp [eκ, ints])).1, (offA_eq _ _ (by simp [eX, leafOf, ints]) (by simp [eκ, ints])).2, v11] at hl1
  simp only [uncurry_apply_pair]
  refine spec_bind (wide_loop kappa off1 _) ?_
  rintro ⟨wide⟩ hw
  refine spec_bind (shell_spec s x) fun ends he => ?_
  rw [← eS, ← eX] at he
  obtain ⟨top, lo, hi, ee⟩ := List.length_eq_three.1 ends.property
  simp only [ints, ee, List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
  obtain ⟨vt, vlo, vhi⟩ := he
  have tl := table_le.1 _ (shell_lt S X); have th := table_le.2 _ (shell_lt S X)
  step as ⟨i13, e13⟩
  step as ⟨left2, el2⟩
  have g2 : off1.val = 0 → ints left2.val = [leftA X, leftK S κ, leftR S X r.val] := fun g => by
    have g := o1.1 g
    have e13 : i13 = hi := by rw [e13]; simp [ee]
    rw [el2, Array.set_val_eq, ints, List.map_set, ← ints, hl1 g.2.2, e13, sub64 _ _ (by have := g.2.1; rw [abs_lt]; omega), vhi]; rfl
  refine spec_bind (roots_loop ⟨w1⟩ x1 ⟨left2⟩ _ _ h1 (by simp [ll]) (by simp; omega) (by rw [ex1]; simp; omega)) ?_
  rintro ⟨w2, x2, ⟨left3⟩⟩ ⟨hl3, G, lG, h2, hx2, hG⟩
  simp only [uncurry_apply_pair]
  have sizes : off1.val = 0 → (-2 ^ 40 ≤ leftA X ∧ leftA X ≤ 2 ^ 40) ∧ (-2 ^ 40 ≤ leftK S κ ∧ leftK S κ ≤ 2 ^ 40) ∧ -2 ^ 40 ≤ leftR S X r.val ∧ leftR S X r.val ≤ 2 ^ 40 := fun g => by
    obtain ⟨-, r0, g⟩ := o1.1 g
    have sa := sq_le X.a (2 ^ 13) fun v m => by have := g v (List.mem_append_left _ m); rw [abs_le]; omega
    have sk := sq_le κ (2 ^ 13) fun v m => by have := g v (List.mem_append_right _ m); rw [abs_le]; omega
    have k0 := g κ[0]! (List.mem_append_right _ (by rw [getElem!_pos κ 0 (by simp [eκ, ints])]; exact List.getElem_mem _))
    have : 0 ≤ κ[0]! ^ 2 ∧ κ[0]! ^ 2 ≤ 2 ^ 26 := ⟨sq_nonneg _, by nlinarith⟩
    rw [show X.a.length = 257 by simp [eX, leafOf, ints]] at sa; rw [show κ.length = 128 by simp [eκ, ints]] at sk
    rw [leftA, leftK, leftR, ← v11]; omega
  have eG : off1.val = 0 → G = gs S κ X r.val := fun g => by
    have := sizes g
    rw [hG (by rw [g2 g]; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl) <;> omega), g2 g, turns_six]; rfl
  refine spec_bind (Pₘ := fun y => y = wide.to_slice) ((spec_ok _).2 rfl) fun s2 es2 => ?_
  have bw : ∀ v ∈ ints wide.val, |v| ≤ 2 ^ 13 := fun v m => by
    rw [hw] at m; split at m
    · have := (o1.1 ‹_›).2.2 v (List.mem_append_right _ (eκ ▸ m)); rw [abs_le]; omega
    · rw [List.eq_of_mem_replicate m]; simp
  have vs2 : s2.val = wide.val := by simp [es2]
  refine spec_bind (whole_spec s2 (by simp [Slice.length, vs2]) fun y m => (bw _ (List.mem_map_of_mem (vs2 ▸ m))).trans_lt (by norm_num)) ?_
  rintro ⟨adj⟩ ea
  have c1 : ∀ v ∈ ip s.c, |v| ≤ 1 := hf.2.2.2.2.1
  have a13 : ∀ v ∈ ip adj, |v| ≤ 2 ^ 13 := by rw [ea, vs2]; exact adjoined_le bw
  refine spec_bind (Glaze.mul_sparse_small s.c adj 14 (by omega) (fun v m => by have := c1 v m; omega) fun v m => by have := a13 v m; omega) fun kc ⟨ek, _⟩ => ?_
  have bk : ∀ v ∈ ints kc.val, |v| ≤ 2 ^ 21 := by rw [← Glaze.ip_toList, ek]; exact product_le a13 c1
  have vk : off1.val = 0 → ints kc.val = kcT S κ := fun g => by rw [← Glaze.ip_toList, ek, ea, vs2, hw, if_pos g, eS, eκ]; rfl
  step with alloc.vec.from_elem_spec core.clone.CloneI64 _ relation.values.DIM rfl as ⟨k0, ek0, lk0⟩
  have lk0 : k0.val.length = 257 := lk0.trans D
  step as ⟨room0, er0⟩
  refine spec_bind (pad_loop kc k0 (by omega) room0 (by rw [abs_le]; omega) fun v m => (bk v m).trans (by norm_num)) ?_
  rintro ⟨k1, room1⟩ ⟨ek1, er1⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (root_spec room1) ?_
  rintro ⟨pad, room2⟩ ⟨epad, er2⟩
  simp only [uncurry_apply_pair]
  have sk := sq_le (ints kc.val) (2 ^ 21) bk
  rw [show (ints kc.val).length = 256 by simp [ints]] at sk
  have bp : 0 ≤ pad.val ∧ pad.val ≤ 2 ^ 21 := epad ▸ sqrt_le (by omega)
  have br2 : -2 ^ 51 ≤ room2.val ∧ room2.val ≤ 2 ^ 32 := by
    have := sqrt_sq room1.val
    have : 0 ≤ room1.val.sqrt ^ 2 := by positivity
    omega
  have lk1 : k1.val.length = 257 := by rw [ek1]; simp; omega
  step as ⟨y0, back, ey0, eb⟩
  subst eb
  have ik : ints (alloc.vec.Vec.set k1 256#usize pad).val = ints kc.val ++ [pad.val] := by
    rw [alloc.vec.Vec.set_val_eq, ek1, List.set_append_right _ _ (by simp), List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]; simp [ints]
  generalize alloc.vec.Vec.set k1 256#usize pad = k2 at ik ⊢
  have lk2 : k2.val.length = 257 := by simpa [ints] using congrArg List.length ik
  have bk2 : ∀ v ∈ ints k2.val, |v| ≤ 2 ^ 21 := fun v m => by
    rw [ik] at m; rcases List.mem_append.1 m with m | m
    · exact bk v m
    · rw [List.mem_singleton.1 m, abs_le]; omega
  obtain ⟨p0, p1, ep⟩ := List.length_eq_two.1 p.property
  obtain ⟨q, rows⟩ := hp
  simp only [ep, List.map_cons, List.map_nil, List.cons.injEq, and_true] at q
  obtain ⟨⟨l1, r1⟩, l2, r2⟩ := And.intro (rows O.1 (by simp)) (rows O.2 (by simp))
  step as ⟨v6, e6⟩
  obtain rfl : v6 = p0 := by rw [e6]; simp [ep]
  refine spec_bind (form_spec _ _ x.a (by simpa [← q.1, ints] using l1) (by simpa using lk2) (by simpa only [deref_val, q.1] using r1)) fun first hf1 => ?_
  step as ⟨v9, e9'⟩
  obtain rfl : v9 = p1 := by rw [e9']; simp [ep]
  refine spec_bind (form_spec _ _ x.a (by simpa [← q.2, ints] using l2) (by simpa using lk2) (by simpa only [deref_val, q.2] using r2)) fun second hf2 => ?_
  simp only [deref_val, q.1, q.2] at hf1 hf2
  rw [shl_lit 15#i32 32768#i64 (by simp) (by simp) (by simp), shl_lit 19#i32 524288#i64 (by simp) (by simp) (by simp)]
  step as ⟨i16, e16⟩
  step as ⟨na, ena⟩
  step as ⟨n1', en1⟩
  have good : off1.val = 0 → pad.val = (room S κ).sqrt ∧ room2.val = rest S κ ∧ first.val = f1 S O κ X ∧ |first.val| ≤ 257 * 2 ^ 50 ∧
      (core.num.I64.wrapping_add i16 second).val = both S O κ X ∧ |both S O κ X| ≤ 17 * 257 * 2 ^ 50 ∧ na.val = roundedUp (f1 S O κ X) 16 ∧ n1'.val = roundedUp (both S O κ X) 20 := fun g => by
    have a13 : ∀ v ∈ ints x.a.val, |v| ≤ 2 ^ 13 := fun v m => by have := (o1.1 g).2.2 v (List.mem_append_left _ (eX ▸ m)); rw [abs_le]; omega
    have vr : room1.val = room S κ := by rw [er1, er0, vk g, room, eS, pow_two]; rfl
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := And.intro (hf1 a13 bk2) (hf2 a13 bk2)
    rw [ik, vk g, epad, vr] at u1 u3
    have u2' := abs_le.1 u2; have u4' := abs_le.1 u4
    have v16 : i16.val = first.val * 2 ^ 4 := by rw [e16]; exact shl64 _ _ (by rw [abs_lt]; omega)
    have va := add64 i16 second (by rw [abs_lt]; omega)
    have f : first.val = f1 S O κ X := by rw [u1, eX]; rfl
    have vb : (core.num.I64.wrapping_add i16 second).val = both S O κ X := by rw [va, v16, both, ← f, u3, eX]; simp only [leafOf]; ring
    refine ⟨by rw [epad, vr], by rw [er2, vr]; rfl, f, u2, vb, by rw [← vb, va, abs_le]; omega, ?_, ?_⟩
    · rw [ena, ← f]; exact rounded_eq _ _ 16 rfl (by rw [abs_lt]; simp; omega)
    · rw [en1, ← vb]; exact rounded_eq _ _ 20 rfl (by rw [va, abs_lt]; simp; omega)
  generalize core.num.I64.wrapping_add i16 second = all at good ⊢
  step as ⟨i21, e21⟩
  obtain rfl : i21 = top := by rw [e21]; simp [ee]
  have beta : (room2 &&& 1#i64).val = room2.val % 2 := and_low' _ _ (k := 1) (by simp) rfl
  generalize room2 &&& 1#i64 = bit at beta ⊢
  refine spec_bind (residue_spec i21 (by rw [vt]; split <;> simp)) fun f hf0 => spec_bind (residue_any r) fun fr ⟨ur, hr, er⟩ =>
    spec_bind (residue_spec bit (by rw [abs_lt]; omega)) fun f2 hf2' => ?_
  rw [List.drop_replicate, show n.val - 460 - 6 = 6 + (n.val - 472) by omega, List.replicate_add, ← List.append_assoc] at h2
  obtain ⟨A, eA⟩ : ∃ A, A = leafValues κ X ++ .replicate 60 0 ++ residues G := ⟨_, rfl⟩
  have lA : A.length = 466 := by simp [eA, ll, residues, lG]
  rw [← eA] at h2
  refine put h2 relation.values.at.TOP 0 (by simp) (by simp [lA, relation.values.at.TOP]) hf0 _ fun _ c1 h3 => ?_
  simp only [uncurry_apply_pair]
  refine put h3 relation.values.at.RADIUS 4 (by simp) (by simp [lA, relation.values.at.RADIUS]) hr _ fun _ c2 h4 => ?_
  simp only [uncurry_apply_pair]
  refine put h4 relation.values.at.BETA 5 (by simp) (by simp [lA, relation.values.at.BETA]) hf2' _ fun _ c3 h5 => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (joins_loop _ (A ++ [(i21.val : F)]) ([0, 0, 0, ur, bit.val] ++ .replicate (n.val - 472) 0) (by simpa [List.replicate_succ] using h5) (by simp [lA]) (by simp))
    fun w6 h6 => ?_
  obtain ⟨A2, eA2⟩ : ∃ A2, A2 = A ++ [(i21.val : F)] ++ [385, 390, 392].map (fun b => (A ++ [(i21.val : F)])[b]! * (A ++ [(i21.val : F)])[b + 1]!) ++ [ur, (bit.val : F)] := ⟨_, rfl⟩
  replace h6 : Holding w6.val (A2 ++ .replicate (n.val - 472) 0) := by rw [eA2, List.append_assoc _ [_, _]]; exact h6
  have l2' : A2.length = 472 := by simp [eA2, lA]
  have RA : relation.values.at.RADIUS.val = 470 := by simp [relation.values.at.RADIUS]
  have EE : relation.values.at.E.val = 395 := by simp [relation.values.at.E]
  have atR := look h6 relation.values.at.RADIUS (by simp; omega)
  have atE := look h6 relation.values.at.E (by simp; omega)
  have gR : (A2 ++ List.replicate (n.val - 472) 0)[470]! = ur := by simp [eA2, List.getElem!_eq_getElem?_getD, List.getElem?_append, lA]
  have gE : (A2 ++ List.replicate (n.val - 472) 0)[395]! = X.e := by
    simp [eA2, eA, leafValues, List.getElem!_eq_getElem?_getD, List.getElem?_append, residues, bits, eX, eκ, leafOf, ints]
  rw [RA, gR] at atR; rw [EE, gE] at atE
  refine spec_bind (residue_spec _ (by rw [abs_lt]; omega)) fun f3 h3' => spec_bind (residue_any n1') fun f4 ⟨u4, h4', e4⟩ => spec_bind (fp_mul h3' h4') fun f5 h5' =>
    spec_bind (residue_spec _ (by rw [abs_lt]; omega)) fun f6 h6' => spec_bind atR fun f7 h7 => spec_bind (fp_mul h6' h7) fun f8 h8 => spec_bind (fp_add h5' h8) fun sc hsc =>
    lift_fp s.score (hs _ List.mem_cons_self) _ fun f9 h9 => spec_bind atE fun f10 h10 => spec_bind (fp_sub h9 h10) fun f11 h11 =>
    spec_bind (residue_spec _ (by omega)) fun f12 h12 => spec_bind (fp_sub h11 h12) fun f13 h13 => spec_bind atR fun f14 h14 => spec_bind (fp_mul h14 hsc) fun f15 h15 =>
    spec_bind (fp_add h13 h15) fun slack hslack => ?_
  step as ⟨i24, e24⟩
  step as ⟨i25, e25⟩
  step as ⟨i26, e26⟩
  step as ⟨i28, e28⟩
  step as ⟨i29, e29⟩
  step as ⟨i30, e30⟩
  step as ⟨i31, e31⟩
  step as ⟨i35, e35⟩
  step as ⟨i38, e38⟩
  refine spec_bind (fp_centred hslack) fun i40 e40 => ?_
  generalize hv : Array.make 11#usize _ _ = vs
  have ev : off1.val = 0 → ints vs.val = vals S O κ X r.val ∧ ∀ v ∈ vals S O κ X r.val, |v| < 2 ^ 60 := fun g => by
    obtain ⟨u1, u2, u3, u4', u5, u6, u7, u8⟩ := good g
    obtain ⟨-, r0, -⟩ := o1.1 g
    obtain ⟨z1, z2, z3⟩ := sizes g
    rw [g2 g, turns_six] at hl3
    obtain ⟨t0, t1, t2, et⟩ := List.length_eq_three.1 left3.property
    simp only [ints, et, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl3
    have y30 : i30.val = pad.val := by have := ints_get k2.val 256 (lk2 ▸ by decide); rw [ik] at this; rw [e30]; simpa [ints] using this.symm
    rw [shr_eq, u2] at e29 e31
    have y40 : i40.val = slackT S O κ X r.val := by
      rw [e40, e4 (u8 ▸ rounded_le u6), er (by clear * - r0; rw [abs_lt]; omega), slackT, ← u8, eS]; congr 1; simp only [input, numbersOf]; push_cast; ring
    have b40 : |slackT S O κ X r.val| < 2 ^ 60 := by
      have := ZMod.natAbs_valMinAbs_le (n := Moulin.P) (S.score - X.e - (S.row.C - r.val * (S.row.m0 * roundedUp (both S O κ X) 20 + S.row.m1 * r.val) : ℤ))
      rw [slackT, Int.abs_eq_natAbs]; simp only [Moulin.P] at this ⊢; clear * - this; omega
    rw [← hv]
    exact eleven ((congrArg IScalar.val (show i24 = t0 by rw [e24]; simp [et])).trans hl3.1) ((congrArg IScalar.val (show i25 = t1 by rw [e25]; simp [et])).trans hl3.2.1)
      ((congrArg IScalar.val (show i26 = lo by rw [e26]; simp [ee])).trans vlo) ((congrArg IScalar.val (show i28 = t2 by rw [e28]; simp [et])).trans hl3.2.2)
      e29 (y30.trans u1) e31 (u2 ▸ beta) u7 u3 e35 u8 u5 e38 y40 (root_le _ z1) (root_le _ z2) (root_le _ z3) r0 (by clear * - tl; omega)
      (by rw [← u2, abs_le]; clear * - br2; omega) (u1 ▸ bp) (u3 ▸ u4') u6 b40
  refine spec_bind (spell_loop sl rs hrs w6 off1 ⟨vs⟩ A2 _ h6 l2' (by simp; omega)) ?_
  rintro ⟨w7, off2⟩ ⟨z2, h7'⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (link_loop s.lambda s.link x.mu x.e (fun y m => hs y (by simp [m])) (fun y m => hs y (by simp [m])) (fun y m => hx y (List.mem_cons_of_mem _ m))
    (hx _ List.mem_cons_self) off2) fun off3 o3 => (spec_ok _).2 ?_
  have sS : S.row.slack = s.numbers.slack.val := by rw [eS]; rfl
  have link : (∀ i, fourOf x.mu i + fourOf s.lambda i * fp x.e = fourOf s.link i) ↔ ∀ i, X.mu i + S.lambda i * X.e = S.link i := by rw [eS, eX]; rfl
  have next (g : off1.val = 0) := h7' (by dsimp only; rw [(ev g).1]; exact (ev g).2)
  dsimp only at next
  refine ⟨⟨fun z => ?_, fun z => ?_⟩, fun z => ?_⟩
  · have g := z2 (o3.1 z).1
    exact ⟨o1.1 g, by rw [sS, ← (ev g).1]; exact ((next g).2.1 (o3.1 z).1).2, link.1 (o3.1 z).2⟩
  · have g := o1.2 z.1
    exact o3.2 ⟨(next g).2.2 ⟨g, by rw [(ev g).1, ← sS]; exact z.2.1⟩, link.2 z.2.2⟩
  · have g := z2 (o3.1 z).1
    have fr : A2 = front S κ X r.val := by
      have get (b : ℕ) (hb : b < 400) : (A ++ [(i21.val : F)])[b]! = (leafValues κ X)[b]! := by
        simp [eA, List.getElem!_eq_getElem?_getD, List.getElem?_append_left, ll, hb]
      rw [eA2, front, er (by have := (o1.1 g).2.1; rw [abs_lt]; omega), beta, (good g).2.1, ← eG g, ← eA, List.map_cons, List.map_cons, List.map_cons,
        get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega), vt]
      congr 4; split <;> simp
    refine ⟨by rw [← fr, ← (ev g).1]; exact (next g).1, ?_⟩
    show ints x2.val = _
    rw [hx2, ex1, eG g, ints, List.map_append, List.take_left' (by simp), ← ints, ia, eX]; rfl

end Refine.GlazeSamples.Score.Val
