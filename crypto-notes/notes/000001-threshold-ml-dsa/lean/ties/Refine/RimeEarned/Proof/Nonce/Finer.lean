import Refine.RimeEarned.Proof.Nonce.Draw
import Refine.RimeEarned.Proof.Accept
/-! # The finer rounding -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Draw Grids

set_option maxHeartbeats 800000 in
theorem Draw.finer_place_spec (h : IsGroup gx g) (k n : I32) (U : U128) (hp : Place g.ρ k.val n.val) (hU : U.val < 2 ^ 96) :
    nonce.finer_place gx k n U ⦃ r => match g.ρ.finerAt k.val n.val U.val with
      | none => r.2.2.val = 1
      | some z => r.2.2.val = 0 ∧ r.2.1.val = z.1 ∧ r.1.val = z.2 ∧ |z.1| ≤ (2 * g.ρ.L'' : ℕ) ∧ |z.2| ≤ (2 ^ 20 : ℕ) ⦄ := by
  have hL := h.row.sizes.L; have hL' := h.row.sizes.L'; have hL'' := h.row.sizes.L''
  have hh := h.row.sizes.h
  obtain ⟨-, b2, b3⟩ := h.row.sizes.b
  have hd := steps _ h.row.1
  have el := h.row.l; have er := h.row.ratio; have eb := h.row.bb; have ea := h.row.ba
  have q0 : (q : ℤ) = 8380417 := rfl
  have eQ : (core.convert.num.FromU64U32.from mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]
  obtain ⟨⟨k1, k2⟩, n1, u1, u2⟩ := id hp
  have : g.ρ.hA * g.ρ.dA ≤ 9 * 2 ^ 15 := Nat.mul_le_mul hh.1 hd.1
  rw [abs_le] at n1
  unfold nonce.finer_place
  step as ⟨i, e0⟩
  have : i.val * gx.row.ratio.val ≤ 2 ^ 12 := by rw [e0, el, er]; exact hd.2.2.1
  step as ⟨points, ep⟩
  rw [e0, el, er] at ep
  have p0 : 0 < points.val := by rw [ep]; exact Nat.mul_pos (by omega) (by omega)
  simp only [lift, bind_tc_ok]
  have : gx.row.bb.val * (core.convert.num.FromU64U32.from mldsa.ring.Q).val < 2 ^ 40 := by rw [eQ]; omega
  step as ⟨i2, e2⟩
  rw [eQ, eb] at e2
  have et : (UScalar.hcast .I64 i2).val = g.ρ.bB * 8380417 := by
    rw [UScalar.hcast_val_eq, e2]; push_cast; exact b64 (by rw [abs_lt]; omega)
  generalize UScalar.hcast .I64 i2 = T at et ⊢
  refine spec_bind (coarse_step_spec h.row) fun i3 e3 => ?_
  step as ⟨i4, e4⟩
  refine spec_bind (Fx.round_point k i3 i4 (by omega) (by omega)) fun i5 e5 => ?_
  have e5 : i5.val = g.ρ.gA k.val := by rw [e5 (by omega) (by omega), e3, e4, el, RimeCapped.Row.gA]; push_cast; rfl
  have eu := sub32 i5 n (by rw [abs_lt]; omega)
  rw [e5] at eu
  generalize core.num.I32.wrapping_sub i5 n = u at eu ⊢
  have c1 : (UScalar.hcast .I64 gx.row.bb).val = g.ρ.bB := by rw [UScalar.hcast_val_eq, eb]; exact b64 (by rw [abs_lt]; omega)
  have c2 : (UScalar.hcast .I64 gx.row.ba).val = g.ρ.bA := by rw [UScalar.hcast_val_eq, ea]; exact b64 (by rw [abs_lt]; omega)
  have m1 : 0 ≤ g.ρ.bB * u.val ∧ g.ρ.bB * u.val < g.ρ.bB * 8380417 :=
    ⟨mul_nonneg (by omega) (by omega), mul_lt_mul_of_pos_left (by omega) (by omega)⟩
  have m2 : -(g.ρ.bB * 8380417 : ℤ) < g.ρ.bA * n.val ∧ g.ρ.bA * n.val < g.ρ.bB * 8380417 := by
    have := abs_le.1 (mul_le (a := g.ρ.bA) (b := n.val) (α := g.ρ.bA) (β := 8380416) (by simp) (by rw [abs_le]; omega))
    omega
  have a1 := mul64 (UScalar.hcast .I64 gx.row.bb) (core.convert.num.FromI64I32.from u)
    (by rw [c1, core.convert.num.FromI64I32.from_val_eq, abs_lt]; omega)
  have a2 := mul64 (UScalar.hcast .I64 gx.row.ba) (core.convert.num.FromI64I32.from n)
    (by rw [c2, core.convert.num.FromI64I32.from_val_eq, abs_lt]; omega)
  rw [c1, core.convert.num.FromI64I32.from_val_eq] at a1
  rw [c2, core.convert.num.FromI64I32.from_val_eq] at a2
  generalize core.num.I64.wrapping_mul _ (core.convert.num.FromI64I32.from u) = P1 at a1 ⊢
  generalize core.num.I64.wrapping_mul _ (core.convert.num.FromI64I32.from n) = P2 at a2 ⊢
  have eA := add64 P1 P2 (by rw [a1, a2, abs_lt]; omega)
  rw [a1, a2] at eA
  generalize core.num.I64.wrapping_add P1 P2 = A at eA ⊢
  refine spec_bind (IScalar.ShiftRight_IScalar_spec A 63#i32 (by decide) (by decide)) fun under ⟨s1, _⟩ => ?_
  have s1 : under.val = if A.val < 0 then -1 else 0 := s1.trans (Scalar.shr_sign A rfl)
  step as ⟨i12, e12⟩
  have e13 := sub64 i12 A (by rw [abs_lt]; omega)
  generalize core.num.I64.wrapping_sub i12 A = i13 at e13 ⊢
  refine spec_bind (IScalar.ShiftRight_IScalar_spec i13 63#i32 (by decide) (by decide)) fun above ⟨s2, _⟩ => ?_
  have s2 : above.val = if g.ρ.bB * 8380417 ≤ A.val then -1 else 0 :=
    (s2.trans (Scalar.shr_sign i13 rfl)).trans (if_congr (by omega) rfl rfl)
  have e15 := add64 A (under &&& T) (by rw [(Scalar.sign_and s1 T).1, abs_lt]; split_ifs <;> omega)
  rw [(Scalar.sign_and s1 T).1] at e15
  have e16 := sub64 _ (above &&& T) (by rw [e15, (Scalar.sign_and s2 T).1, abs_lt]; split_ifs <;> omega)
  rw [e15, (Scalar.sign_and s2 T).1] at e16
  generalize core.num.I64.wrapping_sub _ (above &&& T) = centre at e16 ⊢
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = if A.val < 0 then -1 else if g.ρ.bB * q ≤ A.val then 1 else 0 := ⟨_, rfl⟩
  have ec : centre.val = A.val - o * g.ρ.bB * q ∧ 0 ≤ centre.val ∧ centre.val < g.ρ.bB * 8380417 := by
    rw [q0] at ho ⊢; split_ifs at ho e16 <;> subst ho <;> omega
  have e17 : ((IScalar.hcast .U64 centre).val : ℤ) = centre.val := by
    rw [IScalar.hcast_val_eq]; show ((_ % 2 ^ 64 : ℤ).toNat : ℤ) = _; omega
  generalize IScalar.hcast .U64 centre = c at e17 ⊢
  refine spec_bind (round_fine_spec h.row h.tables.2.2.1 c U (by show _ < _ * 8380417; omega) hU) ?_
  rintro ⟨p, fail1⟩ hr
  simp only [Std.uncurry_apply_pair] at hr ⊢
  refine spec_bind (fine_step_spec h.row) fun i25 e25 => ?_
  refine spec_bind (Fx.round_point _ i25 points (by omega) (by omega)) fun i26 e26 => (spec_ok _).2 ?_
  have e : g.ρ.finerAt k.val n.val U.val = (g.ρ.fine.round c.val U.val).map fun k' =>
      (k' + 16 * g.ρ.L * g.ρ.L' * o - g.ρ.L' * k.val, g.ρ.gB (k' + 16 * g.ρ.L * g.ρ.L' * o) - u.val) := by
    simp only [RimeCapped.Row.finerAt, ← eu, ← eA, ← ho, ← ec.1, ← e17, Int.toNat_natCast]
  rw [e]
  rcases e' : g.ρ.fine.round c.val U.val with _ | k' <;> rw [e'] at hr
  · exact hr
  · obtain ⟨⟨r1, r2⟩, r3, r4⟩ := fine_range (o := o) (a := c.val) h.row.1 hp (by rw [← eu, ← eA]; exact ho) (by rw [← eu, ← eA, e17]; exact ec.1)
      (round_range _ e')
    obtain ⟨f0, hk⟩ := hr
    have ep' : (points.val : ℤ) = 16 * g.ρ.L * g.ρ.L' := by rw [ep]; push_cast; rfl
    have c3 : (UScalar.hcast .I32 points).val = points.val := by rw [UScalar.hcast_val_eq]; exact b32 (by rw [abs_lt]; omega)
    have c4 : (IScalar.cast .I32 under).val = if A.val < 0 then -1 else 0 := by rw [IScalar.cast_val_eq, s1]; split_ifs <;> rfl
    have c5 : (IScalar.cast .I32 above).val = if g.ρ.bB * 8380417 ≤ A.val then -1 else 0 := by
      rw [IScalar.cast_val_eq, s2]; split_ifs <;> rfl
    rw [← ep'] at r1 r2 r3 r4 ⊢
    rw [q0] at ho
    have e21 := sub32 p (IScalar.cast .I32 under &&& UScalar.hcast .I32 points) (by
      rw [(Scalar.sign_and c4 _).1, c3, abs_lt]; split_ifs at ho ⊢ <;> subst ho <;> omega)
    rw [(Scalar.sign_and c4 _).1, c3] at e21
    have e24 := add32 _ (IScalar.cast .I32 above &&& UScalar.hcast .I32 points) (by
      rw [e21, (Scalar.sign_and c5 _).1, c3, abs_lt]; split_ifs at ho ⊢ <;> subst ho <;> omega)
    rw [e21, (Scalar.sign_and c5 _).1, c3] at e24
    generalize core.num.I32.wrapping_add _ (IScalar.cast .I32 above &&& _) = z at e24 e26 ⊢
    have ez : z.val = k' + points.val * o := by split_ifs at ho e24 <;> subst ho <;> omega
    simp only [Option.map_some]
    rw [← ez] at r1 r2 r3 r4 ⊢
    have e26 : i26.val = g.ρ.gB z.val := by rw [e26 r1 r2, e25, ep', RimeCapped.Row.gB]
    have c6 : (UScalar.hcast .I32 gx.row.ratio).val = g.ρ.L' := by rw [UScalar.hcast_val_eq, er]; exact b32 (by rw [abs_lt]; omega)
    have m3 := mul_le (a := k.val) (b := g.ρ.L') (α := 2 ^ 10) (β := 4) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have e28 := mul32 k (UScalar.hcast .I32 gx.row.ratio) (by rw [c6]; omega)
    rw [c6, mul_comm] at e28
    rw [← eu] at r4
    refine ⟨f0, ?_, ?_, r3, r4⟩
    · rw [sub32, e28]; rw [e28]; omega
    · rw [sub32, e26]; rw [e26]; omega
theorem Draw.vec_put {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ a back => a = v.val[i.val]! ∧ ∀ b, (back b).val = v.val.set i.val b ⦄ := by
  simpa using vec_write v i h
theorem Fresh.within {a} (hρ : ρ ∈ rows) (h : Fresh ρ a) : Within ρ.nP (2 ^ 20) a.n :=
  fun p hp => (h.n p hp).trans (by exact_mod_cast noise_small hρ p)
attribute [local irreducible] every in
theorem finer_spec (C : Laws φ) (h : IsGroup gx g) (tk) (j : U16) {v a u I} (hv : IsNonce g.ρ v a) (hu : IsPlaces g.ρ u I) :
    nonce.finer gx tk j v u ⦃ r v' => v'.y = v.y ∧ r.1.length = g.ρ.nR ∧ match finer φ g.ρ (bytes tk.val) j.val a I with
      | none => r.2 = false
      | some z => r.2 = true ∧ IntsAre' g.ρ.nR r.1.val z.1 ∧ Within g.ρ.nR (2 * g.ρ.L'') z.1 ∧
        Holds g.ρ.k v'.n.val z.2 ∧ Within g.ρ.nP (2 ^ 20) z.2 ⦄ := by
  obtain ⟨-, hn, hk, fresh⟩ := hv
  have hρ := h.row.sizes
  have hm := hρ.m; have hR := hρ.nR; have hk8 := hρ.k
  have np : g.ρ.nP = 256 * g.ρ.k := rfl
  have lI := hu.2.2.1
  have nd : I.Nodup := hu.2.2.2.1.imp ne_of_lt
  have la : u.at.len.val = g.ρ.nR := by simpa using hu.length
  have lt (i : ℕ) (hi : i < g.ρ.nR) : I[i]! < g.ρ.nP := by
    have := hu.2.2.2.2 i hi; have := (hu.entry hρ hi).2.2.1; omega
  have ge (i : ℕ) (hi : i < g.ρ.nR) : g.ρ.grid I[i]! = g.ρ.toRow := Row.grid_scored _ (by
    have := (hu.entry hρ hi).2.2.2; generalize i / g.ρ.m = d at this; omega)
  have inj (i i' : ℕ) (hi : i < g.ρ.nR) (hi' : i' < g.ρ.nR) (e : I[i]! = I[i']!) : i = i' := by
    rw [getElem!_pos I i (by omega), getElem!_pos I i' (by omega)] at e; exact nd.getElem_inj_iff.1 e
  have := usize_big
  unfold nonce.finer nonce.finer_loop
  step as ⟨i0, e0⟩
  refine spec_bind (bytes_spec C tk _ j _ _ i0) fun b ⟨eb, lb⟩ => ?_
  rw [show frame.FINE.val = 3 by unfold frame.FINE; rfl, show i0.val = 12 * g.ρ.nR by omega] at eb
  step as ⟨r, _, lr⟩
  step as ⟨r', er⟩
  subst er
  set f : ℕ → Option (ℤ × ℤ) := fun i => g.ρ.finerAt (a.k I[i]!) (a.n I[i]!)
    (num (φ.stream (bytes tk.val) 3 j.val 0 0 (12 * g.ρ.nR)) (12 * i) 12) with ef
  let J (t : ℕ) (w : nonce.Nonce) (r : List I32) (failed : U64) : Prop := w.y = v.y ∧ w.k = v.k ∧ w.n.val.length = g.ρ.k ∧
    r.length = g.ρ.nR ∧ (failed.val = 0 ↔ ∀ i < t, (f i).isSome) ∧
    (∀ p < g.ρ.nP, (∀ i < t, I[i]! ≠ p) → ((w.n.val[p / 256]!).val[p % 256]!).val = a.n p) ∧
    ∀ i < t, ∀ z ∈ f i, (r[i]!).val = z.1 ∧ ((w.n.val[I[i]! / 256]!).val[I[i]! % 256]!).val = z.2 ∧
      |z.1| ≤ (2 * g.ρ.L'' : ℕ) ∧ |z.2| ≤ (2 ^ 20 : ℕ)
  refine spec_bind (Pₘ := fun z : nonce.Nonce × alloc.vec.Vec I32 × U64 => J g.ρ.nR z.1 z.2.1.val z.2.2) ?_ ?_
  · refine index_loop _ (fun t (z : nonce.Nonce × alloc.vec.Vec U8 × alloc.vec.Vec I32 × U64) => z.2.1 = b ∧ J t z.1 z.2.2.1.val z.2.2.2)
      _ _ _ _ (by simp) ⟨rfl, rfl, rfl, hn.1, by rw [← la]; exact lr, by simp, fun p hp _ => hn.2 p hp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨w, b', r, failed⟩ hi e ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
      dsimp only at a0 a1 a2 a3 a4 a5 a6 a7
      obtain rfl : b = b' := a0.symm
      rw [la] at hi
      obtain ⟨p1, p2, p3, p4⟩ := hu.entry hρ hi
      have : (u.at.val[i.val]!).val < 256 := (u.at.val[i.val]!).hBounds
      simp only [nonce.finer_loop.body, e, bind_tc_ok, lift, Std.uncurry_apply_pair]
      refine spec_bind (places_row_spec hρ hu i hi) fun s es => ?_
      rw [← es] at p4
      refine spec_bind (vec_read u.at i p1) fun c ec => ?_
      have ec : (core.convert.num.FromUsizeU8.from c).val = (u.at.val[i.val]!).val := by rw [ec]; simp
      generalize core.convert.num.FromUsizeU8.from c = p at ec ⊢
      have ds : I[i.val]! / 256 = s.val := by omega
      have dp : I[i.val]! % 256 = p.val := by omega
      refine spec_bind (vec_read w.k s (by rw [a2, hk.1]; omega)) fun k0 e1 => ?_
      refine spec_bind (Mldsa.read_spec k0 p (by show _ < 256; omega)) fun k1 e2 => ?_
      have e2 : (core.convert.num.FromI32I16.from k1).val = a.k I[i.val]! := by
        rw [core.convert.num.FromI32I16.from_val_eq, e2, e1, a2, ← ds, ← dp]; exact hk.2 _ (lt _ hi)
      refine spec_bind (vec_read w.n s (by omega)) fun n0 e3 => ?_
      refine spec_bind (Mldsa.read_spec n0 p (by show _ < 256; omega)) fun n1 e4 => ?_
      have e4 : n1.val = a.n I[i.val]! := by
        rw [e4, e3, ← ds, ← dp]; exact a6 _ (lt _ hi) fun i' hi' d => by have := inj _ _ (by omega) hi d; omega
      step as ⟨i6, e6⟩
      refine spec_bind (coin_spec _ i6 (by have : b.val.length = i0.val := lb; simp only [Slice.length, deref_val]; omega)) fun U ⟨eU, lU⟩ => ?_
      refine spec_bind (finer_place_spec h _ n1 U (by
        have k := fresh.k _ (lt _ hi); have n := fresh.n _ (lt _ hi); have u := fresh.u _ (lt _ hi)
        rw [RimeCappedLevers.Row.steps, ge _ hi] at k; rw [ge _ hi] at n u
        rw [e2, e4]; exact ⟨k, n, u⟩) lU) ?_
      rintro ⟨noise, step, fail1⟩ hr
      rw [e2, e4, eU, e6, deref_val, eb] at hr
      change (match f i.val with | none => _ | some z => _) at hr
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (vec_put w.n s (by omega)) ?_
      rintro ⟨n2, back⟩ ⟨e7, hb⟩
      simp only [Std.uncurry_apply_pair]
      have hp : p.val < 256 := by omega
      step as ⟨n3, e8⟩
      refine spec_bind (vec_put r i (by omega)) ?_
      rintro ⟨_, back'⟩ ⟨-, hb'⟩
      have put (l t : ℕ) : (((back n3).val[l]!).val[t]!).val = if l = s.val ∧ t = p.val then noise.val else ((w.n.val[l]!).val[t]!).val := by
        rw [hb, list_set _ _ _ _ (by omega)]
        split_ifs with c1 c2 c2
        · rw [e8, Mldsa.set_get _ _ _ _ hp, if_pos c2.2]
        · rw [e8, Mldsa.set_get _ _ _ _ hp, if_neg (fun d => c2 ⟨c1, d⟩), e7, c1]
        · exact absurd c2.1 c1
        · rfl
      refine (spec_ok _).2 ⟨_, rfl, rfl, a1, a2, by simp [hb, a3], by simp [hb', a4], ?_, fun t ht d => ?_, fun i' hi' z hz => ?_⟩
      · dsimp only
        rw [or_zero, a5, Nat.forall_lt_succ_right]
        refine and_congr_right fun _ => ?_
        rcases e9 : f i.val with _ | z <;> rw [e9] at hr
        · exact ⟨fun d => by have : fail1.val = 1 := hr; omega, fun d => by cases d⟩
        · exact ⟨fun _ => rfl, fun _ => hr.1⟩
      · have := d i.val (by omega)
        dsimp only
        rw [put, if_neg (by omega)]
        exact a6 t ht fun i' hi' => d i' (by omega)
      · dsimp only
        rw [put, hb', list_set _ _ _ _ (by omega)]
        by_cases c : i' = i.val
        · have hz : f i.val = some z := c ▸ hz
          rw [hz] at hr
          rw [if_pos c, c, if_pos ⟨ds, dp⟩]
          exact hr.2
        · have : I[i']! ≠ I[i.val]! := fun d => c (inj _ _ (by omega) hi d)
          rw [if_neg c, if_neg (by omega)]
          exact a7 i' (by omega) z hz
    · rintro it it' ⟨w, b', r, failed⟩ e ⟨-, hJ⟩
      simp only [nonce.finer_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, la ▸ hJ⟩
  · rintro ⟨w, r, failed⟩ ⟨a1, -, a3, a4, a5, a6, a7⟩
    dsimp only at a1 a3 a4 a5 a6 a7
    simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, spec_ok]
    have z0 : failed = 0#u64 ↔ failed.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
    refine ⟨a1, a4, ?_⟩
    simp only [finer, lI, Option.bind_eq_bind]
    refine (Classical.em (∀ i < g.ρ.nR, (f i).isSome)).elim (fun c => ?_) fun c => ?_
    · rw [every_pos c]
      have fz (i : ℕ) (hi : i < g.ρ.nR) : f i = some ((f i).getD default) := by
        obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (c i hi); rw [e]; rfl
      have idx (p : ℕ) (hp : p ∈ I) : I.idxOf p < g.ρ.nR ∧ I[I.idxOf p]! = p := by
        have := List.idxOf_lt_length_of_mem hp
        exact ⟨by omega, by rw [getElem!_pos I _ this, List.getElem_idxOf]⟩
      have other (p : ℕ) (hp : p ∉ I) (i : ℕ) (hi : i < g.ρ.nR) : I[i]! ≠ p := fun d =>
        hp (by rw [← d, getElem!_pos I i (by omega)]; exact List.getElem_mem _)
      refine ⟨decide_eq_true (z0.2 (a5.2 c)), List.ext_getElem (by simp [a4]) fun i h1 h2 => ?_, fun i hi => (a7 i hi _ (fz i hi)).2.2.1,
        ⟨a3, fun p hp => ?_⟩, fun p hp => ?_⟩
      · have hi : i < g.ρ.nR := by simpa using h2
        have := (a7 i hi _ (fz i hi)).1
        rw [getElem!_pos r.val i (by omega)] at this
        simpa [ints] using this
      · dsimp only
        split_ifs with d
        · have := (a7 _ (idx p d).1 _ (fz _ (idx p d).1)).2.1
          rwa [(idx p d).2] at this
        · exact a6 p hp (other p d)
      · dsimp only
        split_ifs with d
        · exact (a7 _ (idx p d).1 _ (fz _ (idx p d).1)).2.2.2
        · exact fresh.within h.row.1 p hp
    · rw [every_neg c]
      exact decide_eq_false fun d => c (a5.1 (z0.1 d))
end Refine.RimeEarned
