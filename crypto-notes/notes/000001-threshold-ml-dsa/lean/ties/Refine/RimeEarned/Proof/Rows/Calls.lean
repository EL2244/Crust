import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Frame
/-! # The calls on a row -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics ControlFlow
namespace Tables
omit [rime_earned.Ext] in
theorem rows_small : ∀ ρ ∈ rows, ρ.sizes.length ≤ 6 ∧ ρ.counts.length ≤ 25 ∧ (∀ s ∈ ρ.sizes, s.w.length ≤ 6 ∧ ∀ w ∈ s.w, w < 2 ^ 11) ∧
    let n := Row.lcmTo (min ρ.T (ρ.N - ρ.T + 1)); let z := (List.range 64).findIdx n.testBit
    z < 64 ∧ n >>> z = ρ.odd ∧ ρ.odd < 2 ^ 20 := by decide +kernel
omit [rime_earned.Ext] in
theorem lcm_step : ∀ a < 25, let n := Row.lcmTo a
    0 < n.gcd (a + 1) ∧ n / n.gcd (a + 1) * (a + 1) = Row.lcmTo (a + 1) ∧ Row.lcmTo (a + 1) < 2 ^ 40 := by decide +kernel
theorem gcd_spec (a b : U64) : params.gcd a b ⦃ r => r.val = a.val.gcd b.val ⦄ := by
  induction hb : b.val using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst hb
    rw [params.gcd]
    split
    · next c => rw [c]; exact (spec_ok _).2 (by simp)
    · next c =>
      have c : b.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
      step as ⟨i, hi⟩
      refine spec_mono (ih i.val (hi ▸ Nat.mod_lt _ (by omega)) b i rfl) fun r hr => ?_
      rw [hr, hi, Nat.gcd_comm b.val, ← Nat.gcd_rec, Nat.gcd_comm]
theorem lcm_spec (n : Usize) (h : n.val ≤ 25) : params.lcm n ⦃ r => r.val = Row.lcmTo n.val ⦄ := by
  unfold params.lcm params.lcm_loop
  step as ⟨i, hi⟩
  have hi : i.val = n.val := by rw [hi]; simp
  step as ⟨i1, h1⟩
  refine span_loop (inst := core.iter.range.StepU64) core.iter.range.IteratorRange.next_U64_spec _
    (fun k (r : U64) => r.val = Row.lcmTo (k - 1)) _ _ _ _ rfl ?_ ?_
  · intro a it it' r a1 a2 e hr
    have a1 : 1 ≤ a.val := a1
    obtain ⟨g0, g1, g2⟩ := lcm_step (a.val - 1) (by omega)
    rw [show a.val - 1 + 1 = a.val by omega, ← hr] at g0 g1
    rw [show a.val - 1 + 1 = a.val by omega] at g2
    simp only [params.lcm_loop.body, e, bind_tc_ok]
    refine spec_bind (gcd_spec r a) fun c hc => ?_
    rw [← hc] at g0 g1
    step as ⟨d, hd⟩
    rw [← hd] at g1
    step as ⟨w, hw⟩
    exact .inl ⟨_, rfl, by rw [hw, g1]; rfl⟩
  · intro it it' r e hr
    simp only [params.lcm_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, show max (1#u64).val i1.val - 1 = n.val by show max 1 _ - 1 = _; omega]
theorem put_spec (out : alloc.vec.Vec U8) (v : Slice U64) (h : out.val.length + 8 * v.val.length ≤ 2 ^ 20) : params.put out v
    ⦃ r => bytes r.val = bytes out.val ++ (nats v.val).flatMap (le 8) ∧ r.val.length = out.val.length + 8 * v.val.length ⦄ := by
  have big := @usize_big
  unfold params.put params.put_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ ((nats v.val).take k).flatMap (le 8) ∧
    r.val.length = out.val.length + 8 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    unfold params.put_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index v i hi) fun u hu => ?_
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_, by simp [hw]; omega⟩
    rw [hw, bytes_append, h1, take_succ_get _ _ (by simpa using hi), List.flatMap_append, nats_get, ← hu, to_slice_val, u64_to_le]
    simp
  · rintro it it' r e ⟨h1, h2⟩
    unfold params.put_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], by simpa using h2⟩
theorem put_size_spec (out : alloc.vec.Vec U8) (y : params.Size) {s : RimeCappedAny.Size} (h : y.k.val = s.k ∧ y.v.val = s.v ∧ ints y.w.val = s.w.map (↑))
    (hs : s.w.length ≤ 6 ∧ ∀ w ∈ s.w, w < 2 ^ 11) (ho : out.val.length ≤ 2 ^ 10) : params.put_size out y
    ⦃ r => bytes r.val = bytes out.val ++ (s.k :: s.v :: s.w).flatMap (le 8) ∧ r.val.length ≤ out.val.length + 64 ⦄ := by
  have l : y.w.val.length = s.w.length := by simpa using congrArg List.length h.2.2
  unfold params.put_size
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_spec _ _ (by simp; omega)) fun o ⟨o1, o2⟩ => ?_
  have ek : (UScalar.cast .U64 y.k).val = s.k := by rw [← h.1]; simp
  replace o1 : bytes o.val = bytes out.val ++ [s.k, s.v].flatMap (le 8) := by rw [o1, ← ek, ← h.2.1]; rfl
  replace o2 : o.val.length = out.val.length + 16 := o2
  unfold params.put_size_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes o.val ++ (s.w.take k).flatMap (le 8) ∧
    r.val.length = o.val.length + 8 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < y.w.val.length := by simpa using hi
    unfold params.put_size_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (vec_index y.w i hi) fun u hu => spec_bind (put_spec _ _ (by simp; omega)) fun w ⟨w1, w2⟩ => ?_
    have g := congrArg (·[i.val]?) h.2.2
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l ▸ hi), Option.map_some,
      Option.some.injEq] at g
    have b := hs.2 _ (List.getElem_mem (l ▸ hi))
    have eu : (IScalar.hcast .U64 u).val = s.w[i.val]! := by
      rw [IScalar.hcast_val_eq, hu, getElem!_pos y.w.val _ hi, g, getElem!_pos s.w _ (l ▸ hi), UScalarTy.U64_numBits_eq]; omega
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [w2, h2]; simp; omega⟩
    rw [w1, h1, take_succ_get _ _ (l ▸ hi), List.flatMap_append, ← eu, List.append_assoc]; rfl
  · rintro it it' r e ⟨h1, h2⟩
    unfold params.put_size_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp at h2; omega⟩
    rw [h1, o1, List.take_of_length_le (by simp [l])]; simp
theorem put_sizes_spec (h : IsRow x ρ) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 600) : params.Row.put_sizes x out ⦃ r =>
    bytes r.val = bytes out.val ++ (ρ.sizes.flatMap fun s => s.k :: s.v :: s.w).flatMap (le 8) ∧ r.val.length ≤ out.val.length + 384 ⦄ := by
  obtain ⟨n6, -, hw, -⟩ := rows_small ρ h.1
  have hs := h.2.2
  have l := hs.length_eq
  unfold params.Row.put_sizes params.Row.put_sizes_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++
    ((ρ.sizes.take k).flatMap fun s => s.k :: s.v :: s.w).flatMap (le 8) ∧ r.val.length ≤ out.val.length + 64 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hx : i.val < x.sizes.val.length := by simpa using hi
    have hy : i.val < ρ.sizes.length := l ▸ hx
    have q := hw _ (List.getElem_mem hy)
    unfold params.Row.put_sizes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨s, es⟩
    refine spec_bind (put_size_spec r s (s := ρ.sizes[i.val]) (es ▸ hs.get hx hy) q (by omega)) fun w ⟨w1, w2⟩ =>
      (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [w1, h1, List.take_add_one, List.getElem?_eq_getElem hy, Option.toList_some, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
  · rintro it it' r e ⟨h1, h2⟩
    unfold params.Row.put_sizes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [l])], by simp at h2; omega⟩
end Tables
open Tables
theorem odd_spec (h : IsRow x ρ) : params.Row.odd x ⦃ r => r.val = ρ.odd ⦄ := by
  obtain ⟨-, -, -, z1, z2, -⟩ := rows_small ρ h.1
  have := h.sizes.T
  have ht := h.t
  unfold params.Row.odd
  refine spec_bind (holders_spec h) fun i hi => ?_
  refine spec_bind (Pₘ := fun r : Usize => r.val = min ρ.T (ρ.N - ρ.T + 1)) ?_ fun m hm => ?_
  · split
    · next c => have c : x.t.val < i.val := c
                exact (spec_ok _).2 (by omega)
    · next c => have c : ¬ x.t.val < i.val := c
                exact spec_mono (holders_spec h) fun r hr => by omega
  refine spec_bind (lcm_spec m (by omega)) fun w hw => ?_
  rw [← hm, ← hw] at z1 z2
  step as ⟨z, hz⟩
  rw [← hz] at z1 z2
  step as ⟨r, hr⟩
  rw [hr, z2]
theorem den_spec (h : IsRow x ρ) : params.Row.den x ⦃ r => r.val = ρ.den ⦄ := by
  obtain ⟨-, -, -, -, -, o⟩ := rows_small ρ h.1
  have := h.sizes.T
  have := h.sizes.N
  unfold params.Row.den Row.den
  rw [← h.kind]
  cases x.kind
  · exact (spec_ok _).2 rfl
  · refine spec_bind (odd_spec h) fun a ha => spec_mono (U64.ShiftLeft_IScalar_spec a 12#i32 (by decide) (by decide)) fun r hr => ?_
    rw [hr.1, ha, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    show ρ.odd * 2 ^ 12 % 2 ^ 64 = 2 ^ 12 * ρ.odd
    omega
  · exact spec_bind (holders_spec h) fun a ha => spec_mono (lcm_spec a (by omega)) fun r hr => by rw [hr, ha]; rfl
theorem everyone_spec (h : IsRow x ρ) : params.Row.everyone x ⦃ r => r.val = 2 ^ ρ.N - 1 ⦄ := by
  have := h.sizes.N
  have hn := h.n
  have b : 2 ^ ρ.N ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c : 0 < 2 ^ ρ.N := by positivity
  unfold params.Row.everyone
  step as ⟨i, hi⟩
  have e : i.val = 2 ^ ρ.N := by
    rw [hi, hn, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq, one_mul]; omega
  step as ⟨r, hr⟩
  omega
set_option maxHeartbeats 800000 in
theorem record_spec (h : IsRow x ρ) : params.Row.record x ⦃ r => bytes r.val = ρ.record ∧ r.length ≤ 2 ^ 10 ⦄ := by
  have big := @usize_big
  have lc : x.counts.val.length ≤ 25 := by rw [← nats_length, h.counts]; exact (rows_small ρ h.1).2.1
  unfold params.Row.record
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun p : mldsa.params.Set × U64 => p.1 = x.set ∧ p.2.val = if ρ.k = 6 then 65 else 87) ?_
    fun ⟨s, f⟩ ⟨hs, hf⟩ => ?_
  · have := h.sizes.format
    rw [Row.k, ← h.set] at *
    revert this
    cases x.set <;> simp [Mldsa.par]
  obtain rfl : s = x.set := hs
  dsimp only [uncurry_apply_pair] at hf ⊢
  refine spec_bind (Pₘ := fun f : U64 => f.val = match ρ.kind with | .fixed => 1 | .pieces => 2 | .groups => 3) ?_ fun k hk => ?_
  · rw [← h.kind]
    have e : (IScalar.hcast .U64 (read_discriminant x.kind)).val + 1 = match kind x.kind with | .fixed => 1 | .pieces => 2 | .groups => 3 := by
      cases x.kind <;> simp [IScalar.hcast_val_eq, read_discriminant, params.Kind.read_discriminant, kind]
    have b : (IScalar.hcast .U64 (read_discriminant x.kind)).val + 1 ≤ 3 := by rw [e]; split <;> omega
    exact spec_mono (U64.add_spec (by scalar_tac)) fun r hr => hr.trans e
  refine spec_bind (put_spec _ _ (by simp)) fun x0 ⟨e0, l0⟩ => ?_
  replace l0 : x0.val.length = 40 := l0
  refine spec_bind (put_spec _ _ (by simp [l0])) fun x1 ⟨e1, l1⟩ => ?_
  replace l1 : x1.val.length = 96 := by rw [l1, l0]; rfl
  refine spec_bind (put_spec _ _ (by simp [l1])) fun x2 ⟨e2, l2⟩ => ?_
  replace l2 : x2.val.length = 128 := by rw [l2, l1]; rfl
  refine spec_bind (put_spec _ _ (by simp [l2])) fun x3 ⟨e3, l3⟩ => ?_
  replace l3 : x3.val.length = 176 := by rw [l3, l2]; rfl
  refine spec_bind (put_spec _ _ (by simp [l3])) fun x4 ⟨e4, l4⟩ => ?_
  replace l4 : x4.val.length = 208 := by rw [l4, l3]; rfl
  refine spec_bind (put_spec _ _ (by simp [l4])) fun x5 ⟨e5, l5⟩ => ?_
  replace l5 : x5.val.length = 240 := by rw [l5, l4]; rfl
  refine spec_bind (put_spec _ _ (by simp [l5])) fun x6 ⟨e6, l6⟩ => ?_
  replace l6 : x6.val.length = 304 := by rw [l6, l5]; rfl
  refine spec_bind (put_spec _ _ (by simp [l6])) fun x7 ⟨e7, l7⟩ => ?_
  replace l7 : x7.val.length = 352 := by rw [l7, l6]; rfl
  refine spec_bind (put_spec _ _ (by simp [l7])) fun x8 ⟨e8, l8⟩ => ?_
  replace l8 : x8.val.length = 392 := by rw [l8, l7]; rfl
  refine spec_bind (put_spec _ _ (by simp [l8])) fun x9 ⟨e9, l9⟩ => ?_
  replace l9 : x9.val.length = 400 := by rw [l9, l8]; rfl
  refine spec_bind (put_spec _ _ (by simp [l9]; omega)) fun x10 ⟨e10, l10⟩ => ?_
  rw [deref_val] at l10 e10
  refine spec_mono (put_sizes_spec h _ (by omega)) fun r ⟨e11, l11⟩ => ⟨?_, by show r.val.length ≤ _; omega⟩
  rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, Row.record, ← hf, ← h.counts]
  simp only [List.flatMap_append, List.append_assoc, nats, Array.val_to_slice, Array.make,
    ← h.number, ← h.t, ← h.n, ← h.h, ← h.gam, ← h.p1, ← h.p2, ← h.bw, ← h.l0, ← h.hw, ← h.cw, ← h.ng, ← h.nk, ← h.x1, ← h.x2, ← h.nb1, ← h.nb2,
    ← h.b1, ← h.ba, ← h.bb, ← h.l, ← h.ratio, ← h.fine, ← h.m, ← h.ha, ← h.hb, ← h.ca, ← h.cb, ← h.d0, ← h.cap, ← h.s0, ← h.k, ← h.lm,
    ← h.listed, ← h.peak, ← h.squares, ← h.price, ← h.ceiling, ← h.chi, ← h.a1, ← h.a2, ← h.nr, ← h.fm, ← h.fe, ← h.nc, ← h.lv, ← h.dl]
  simp
  exact congrArg _ hk
theorem digest_spec (C : Laws φ) (h : IsRow x ρ) : params.Row.digest x ⦃ r => bytes r.val = ρ.digest φ ⦄ := by
  have big := @usize_big
  unfold params.Row.digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "row" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, k0⟩ => ?_
  refine spec_bind (record_spec h) fun v ⟨ev, lv⟩ => ?_
  have lv : v.val.length ≤ 2 ^ 10 := lv
  refine spec_bind (part_spec h0 _ (by simp [k0]; omega)) fun f1 ⟨h1, _⟩ => ?_
  exact spec_mono (public_spec C h1 _) fun a e => by rw [e, deref_val, ev]; rfl
end Refine.RimeEarned
