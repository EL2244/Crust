import Refine.GlazeJoined.Proof.Keys.Lists
import Refine.GlazeJoined.Proof.Group
/-! # The digest of an entry, and the tests on a member -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze.Listed (signed_append eight_signed take_ints four_signed one_byte)
open Glaze (ip_get ip_get! small_iff)

theorem br_ok {α ε : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α ε) = ok (.Continue x) := rfl
theorem br_err {α ε : Type} (x : ε) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err x : core.result.Result α ε) = ok (.Break (.Err x)) := rfl
theorem pass_err {α ε : Type} (x : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame ε) (.Err x) =
    ok (.Err x) := by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem boxed_eq (u) : keys.boxed u = ok u := by cases u <;> rfl
theorem values_spec (hw : Words64) (x : Slice Ints) (h : x.val.length ≤ 15) :
    keys.values x ⦃ v => text v.val = signed 8 (x.val.flatMap (ints ·.val)) ∧ v.val.val.length ≤ 2048 * 15 ⦄ := by
  have big := hw.max
  have hN := N_val
  unfold keys.values
  step as ⟨a, ea⟩
  have : a.val * x.val.length ≤ 2048 * 15 := Nat.mul_le_mul (by omega) h
  step as ⟨b, eb⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold keys.values_loop0
  refine index_loop _ (fun k (v : zeroize.Zeroizing (Vec U8)) => text v.val = signed 8 ((x.val.take k).flatMap (ints ·.val)) ∧ v.val.val.length = 2048 * k)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < x.val.length := by simpa using hj
    simp only [keys.values_loop0.body, e, bind_tc_ok]
    have inner : keys.values_loop0_loop0 ⟨0#usize, glaze.ring.N⟩ x v j ⦃ u => text u.val = text v.val ++ signed 8 (ints (x.val[j.val]!).val) ∧
        u.val.val.length = v.val.val.length + 2048 ⦄ := by
      unfold keys.values_loop0_loop0
      refine index_loop _ (fun k (u : zeroize.Zeroizing (Vec U8)) => text u.val = text v.val ++ signed 8 ((ints (x.val[j.val]!).val).take k) ∧
        u.val.val.length = v.val.val.length + 8 * k) _ _ _ _ (by simp) (by simp [signed]) ?_ ?_
      · rintro i it it' u hi e ⟨g1, g2⟩
        have hi : i.val < 256 := hN ▸ hi
        simp only [keys.values_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        step with slice_read x j hj as ⟨p, ep⟩
        step with read_spec p i hi as ⟨y, ey⟩
        refine spec_bind (extend_spec u.val _ (by simp; omega)) fun u' eu => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eu]; simp; omega⟩
        rw [text, eu, bytes_append, to_slice_val, eight_signed, ← text, g1, take_ints _ _ (by simpa using hi), signed_append,
          List.append_assoc, ey, ep]
      · rintro it it' u e ⟨g1, g2⟩
        simp only [keys.values_loop0_loop0.body, e, bind_tc_ok]
        rw [hN] at g1 g2
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1, g2⟩
    step with inner as ⟨u, g1, g2⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [g1, h1, List.take_succ_eq_append_getElem hj, List.flatMap_append, signed_append, List.flatMap_singleton, getElem!_pos x.val _ hj]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [keys.values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simp at h2; omega⟩
theorem digest_spec (hw : Words64) (g) (r : rows.Row) (hr : IsRow r) (e : keys.Entry) (h1 : e.share.val.length ≤ 15) (h2 : e.rest.val.length ≤ 15)
    (h3 : e.set.val.length ≤ 25) (h4 : ∀ j ∈ e.set.val, j.val < e.pairs.val.length) :
    keys.digest g r e ⦃ y => bytes y.val = stamp r (bytes g.val) e ⦄ := by
  have big := hw.max
  have hN := N_val
  unfold keys.digest
  step with values_spec hw e.share.deref (by simpa using h1) as ⟨sh, es, ls⟩
  step with values_spec hw e.rest.deref (by simpa using h2) as ⟨re, er, lr⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨n, en⟩
  have en : n.val = 128 := by rw [en, hN]
  have first : keys.digest_loop0 ⟨0#usize, n⟩ e.kappa ⟨alloc.vec.Vec.with_capacity U8 b⟩ ⦃ u =>
      text u.val = signed 4 (ints e.kappa.val) ∧ u.val.val.length = 512 ⦄ := by
    unfold keys.digest_loop0
    refine index_loop _ (fun k (u : zeroize.Zeroizing (Vec U8)) => text u.val = signed 4 ((ints e.kappa.val).take k) ∧ u.val.val.length = 4 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' u hi e' ⟨g1, g2⟩
      have hi : i.val < 128 := en ▸ hi
      simp only [keys.digest_loop0.body, e', bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with read_spec e.kappa i hi as ⟨y, ey⟩
      refine spec_bind (extend_spec u.val _ (by simp; omega)) fun u' eu => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eu]; simp; omega⟩
      rw [text, eu, bytes_append, to_slice_val, four_signed, ← text, g1, take_ints _ _ (by simpa using hi), signed_append, ey]
    · rintro it it' u e' ⟨g1, g2⟩
      simp only [keys.digest_loop0.body, e', bind_tc_ok]
      rw [en] at g1 g2
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1, g2⟩
  step with first as ⟨ka, ek, lk⟩
  step as ⟨c, ec⟩
  have second : keys.digest_loop1 ⟨0#usize, e.set.len⟩ e.set e.pairs ⟨alloc.vec.Vec.with_capacity U8 c⟩ ⦃ u =>
      text u.val = (nats e.set.val).flatMap ((strs e.pairs.val)[·]!) ∧ u.val.val.length ≤ 32 * 25 ⦄ := by
    unfold keys.digest_loop1
    refine index_loop _ (fun k (u : zeroize.Zeroizing (Vec U8)) => text u.val = ((nats e.set.val).take k).flatMap ((strs e.pairs.val)[·]!) ∧
      u.val.val.length ≤ 32 * k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' u hi e' ⟨g1, g2⟩
      have hi : i.val < e.set.val.length := by simpa using hi
      simp only [keys.digest_loop1.body, e', bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨x, ex⟩
      have nx : (nats e.set.val).take (i.val + 1) = (nats e.set.val).take i.val ++ [x.val] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi), ex]; simp [nats]
      rw [nx, List.flatMap_append, ← g1]
      have := h4 x (ex ▸ List.getElem_mem _)
      step as ⟨p, ep⟩
      refine spec_bind (extend_spec u.val _ (by simp; omega)) fun u' eu => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eu]; simp; omega⟩
      rw [text, eu, bytes_append, to_slice_val, ← text, List.flatMap_singleton, Glaze.strs_index _ _ this, ep]
    · rintro it it' u e' ⟨g1, g2⟩
      simp only [keys.digest_loop1.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1, by simp at g2; omega⟩
  step with second as ⟨pa, ep, lp⟩
  step with Glaze.Start.mask_spec e.set.deref as ⟨m, em⟩
  simp only [lift, bind_tc_ok]
  step with (rowsHold.2.1 r hr).2 as ⟨x, ex⟩
  have lx : x.val.length < 2 ^ 10 := by rw [← bytes_length, ex]; exact Steers.record_length _
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (draw_new_spec (named "glaze-joined/entry" (by simp)) _ (by simp; omega)) fun d hd => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with fill_spec d _ hd as ⟨d', y, ly, ey, _⟩
  rw [deref_val] at es er em
  rw [Array.from_slice_val _ _ (by simpa using ly), ey, stamp, show le 1 1 = bytes [keys.VERSION] by unfold keys.VERSION; rfl, ← es, ← er, ← ek, ← ep, ← em, ← one_byte, ← four_signed, ← u32_to_le, ← ex]
  simp [parts, text, Glaze.digest]

variable {r : rows.Row}
theorem polys_le (c : glaze.params.Row) : 11 ≤ polys c ∧ polys c ≤ 15 := by unfold polys; cases c.format <;> decide
theorem sized_spec (hr : IsRow r) (hp : Plain r.form) (set : Slice Usize) (id a b c : Usize) (d : I64) (h) {share rest : List Ints} {n : ℕ}
    (ha : a.val = share.length) (hb : b.val = rest.length) (hc : c.val = n) :
    keys.sized r set id (Array.make 3#usize [a, b, c] h) d ⦃ y => y = true ↔ Sized r (nats set.val) id.val share rest n d.val ⦄ := by
  have := polys_le r.core
  have cs : core.slice.Slice.contains core.cmp.PartialEqUsize set id = ok (decide (id ∈ set.val)) := by
    convert contains_eq core.cmp.PartialEqUsize (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) set id
  unfold keys.sized
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  have ep : polys r.core = l.val + k.val := by rw [el, ek]; rfl
  step as ⟨p, e⟩
  rw [cs, bind_tc_ok]
  refine spec_bind (Pₘ := fun y : Bool => y = true ↔ id.val ∈ nats set.val ∧ share.length = polys r.core ∧ rest.length = polys r.core ∧
    n = r.core.n.val ∧ d.val = scaleOf r) ?_ fun f hf => ?_
  · rw [← mem_nats]
    by_cases c1 : id ∈ set.val
    · rw [if_pos (decide_eq_true c1), Glaze.Dealer.usizes_eq, bind_tc_ok]
      simp only [Glaze.Dealer.make_inj, List.cons.injEq, and_true, UScalar.eq_equiv, decide_eq_true_eq, ha, hb, hc, e, ← ep]
      split <;> rename_i c2
      · step with scale_spec hr hp as ⟨s, es⟩
        rw [decide_eq_true_iff, IScalar.eq_equiv, es]; tauto
      · exact (spec_ok _).2 ⟨nofun, fun z => absurd ⟨z.2.1, z.2.2.1, z.2.2.2.1⟩ c2⟩
    · rw [if_neg (by simpa using c1)]; exact (spec_ok _).2 ⟨nofun, fun z => absurd z.1 c1⟩
  unfold keys.sized_loop
  refine spec_mono (all_loop _ (fun i => (nats set.val)[i]! < r.core.n.val ∧ (i ≠ 0 → (nats set.val)[i - 1]! < (nats set.val)[i]!)) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' o _ hi e
    have hi : i.val < set.val.length := by simpa using hi
    simp only [keys.sized_loop.body, e, bind_tc_ok]
    step with slice_read set i hi as ⟨x, ex⟩
    have ex : (nats set.val)[i.val]! = x.val := by rw [nats_get _ _ hi, ex]
    refine spec_bind (Pₘ := fun k : Span × Bool => k.1 = it' ∧ (k.2 = true ↔ x.val < r.core.n.val ∧
      (i.val ≠ 0 → (nats set.val)[i.val - 1]! < (nats set.val)[i.val]!))) ?_ ?_
    · split <;> rename_i c
      · exact spec_bind (step_up set i hi) fun k ek => (spec_ok _).2 ⟨rfl, ek.trans (and_iff_right c).symm⟩
      · exact (spec_ok _).2 ⟨rfl, nofun, fun x => absurd x.1 c⟩
    · rintro ⟨_, k⟩ ⟨rfl, ek⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, ek, ex]⟩
  · intro it it' o e; simp [keys.sized_loop.body, e]
  · intro y hy
    rw [hy, hf, Sized, rises, each (P := (· < r.core.n.val)), nats_length]
    simp only [Slice.len_val, show (0#usize).val = 0 from rfl, zero_le, true_imp_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun i hi => (c i hi).2, fun i hi => (c i hi).1, b⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, d⟩, fun i hi => ⟨c i hi, b i hi⟩⟩⟩
theorem group_nonneg (hr : IsRow r) : 0 ≤ groupSize r := by
  have all : ∀ x ∈ allRows, 0 ≤ x.2[0]! := by decide +kernel
  exact all _ hr.1
theorem centre_fits_spec (hr : IsRow r) (hp : Plain r.form) (u : Option (Slice Ints)) : keys.centre_fits r u ⦃ b => b = true ↔ CentreFits r (u.map (·.val)) ⦄ := by
  have := polys_le r.core
  have g0 := group_nonneg hr
  obtain ⟨z, ez, z0⟩ := spec_imp_exists (grid_bits_spec hp)
  obtain ⟨g, eg, hg⟩ := spec_imp_exists (group_read r)
  unfold keys.centre_fits CentreFits
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  have ep : polys r.core = l.val + k.val := by rw [el, ek]; rfl
  step as ⟨p, e⟩
  step as ⟨a, ea⟩
  have ea : a.val = 2 ^ 36 := by rw [ea]; simp only [I64.size, I64.numBits]; decide
  step as ⟨m, em⟩
  have nz : ¬ z > 0#u32 := by scalar_tac
  cases u <;> simp only [ez, eg, bind_tc_ok, if_neg nz, Glaze.Dealer.recentred_eq]
  · by_cases c : r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val
    · rw [if_pos (decide_eq_true c), spec_ok, decide_eq_true_iff]
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff, Option.not_mem_none, false_imp_iff, implies_true, and_true, c, true_and]
      scalar_tac
    · rw [if_neg (by simpa using c), spec_ok]; simp; omega
  · rename_i u
    simp only [Option.map_some, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq, forall_eq']
    by_cases c : r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val
    · rw [if_pos (decide_eq_true c)]
      split <;> rename_i c2
      · step as ⟨w, ew⟩
        refine spec_mono (Steers.within_spec u p w m) fun b hb => hb.trans ?_
        rw [and_iff_right c.1, and_iff_right c.2, and_iff_right (show groupSize r = 0 by scalar_tac), e, ← ep]
        exact and_congr_right fun _ => forall₂_congr fun y _ => forall₂_congr fun v _ => by rw [abs_lt]; omega
      · exact (spec_ok _).2 ⟨nofun, fun x => absurd (by have := x.1.2.2; scalar_tac) c2⟩
    · rw [if_neg (by simpa using c)]; exact (spec_ok _).2 ⟨nofun, fun x => absurd ⟨x.1.1, x.1.2.1⟩ c⟩
theorem or_zero (a b : I64) : a ||| b = 0#i64 ↔ a = 0#i64 ∧ b = 0#i64 := by
  simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_or]
  exact BitVec.or_eq_zero_iff
theorem xor_zero (a b : I64) : a ^^^ b = 0#i64 ↔ a = b := by
  simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_xor]
  exact BitVec.xor_eq_zero_iff
theorem rows_ext {x y : List Ints} (h : x.length = y.length) : x = y ↔ ∀ j < x.length, ∀ i < 256, (x[j]!).val[i]! = (y[j]!).val[i]! :=
  ⟨fun e _ _ _ _ => by rw [e], fun g => List.ext_getElem h fun j h1 h2 => Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h3 h4 => by
    have := g j h1 i (by simpa using h3)
    rwa [getElem!_pos x j h1, getElem!_pos y j h2, getElem!_pos _ i h3, getElem!_pos _ i h4] at this)⟩
theorem rows_all {x : List Ints} {P : ℤ → Prop} : (∀ y ∈ x, ∀ v ∈ ip y, P v) ↔ ∀ j < x.length, ∀ i < 256, P ((x[j]!).val[i]!).val := by
  refine ⟨fun h j hj i hi => ?_, fun h y hy v hv => ?_⟩
  · rw [← ip_get _ i hi, getElem!_pos x j hj]; exact h _ (List.getElem_mem _) _ (Vector.getElem_mem hi)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    rw [ip_get, ← getElem!_pos x j hj]; exact h j hj i hi
theorem bad_share_spec (r : rows.Row) (share rest : Slice Ints) (most : I64) (hl : share.val.length = rest.val.length) (hm : 0 ≤ most.val ∧ most.val < 2 ^ 62) :
    keys.bad_share r share rest most ⦃ b => b = false ↔ Short r share.val rest.val most.val ⦄ := by
  have hN := N_val
  let P (j i : ℕ) : Prop := |((share.val[j]!).val[i]!).val| ≤ most.val ∧ (r.core.n = r.core.t → (share.val[j]!).val[i]! = (rest.val[j]!).val[i]!)
  have outer : keys.bad_share_loop0 ⟨0#usize, share.len⟩ r share rest most 0#i64 ⦃ o => o = 0#i64 ↔ ∀ j < share.val.length, ∀ i < 256, P j i ⦄ := by
    unfold keys.bad_share_loop0
    refine index_loop _ (fun u (s : rows.Row × I64) => s.1 = r ∧ (s.2 = 0#i64 ↔ ∀ j < u, ∀ i < 256, P j i)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro j it it' ⟨r', o⟩ hj e ⟨rfl, h⟩
      have hj : j.val < share.val.length := by simpa using hj
      simp only [keys.bad_share_loop0.body, e, bind_tc_ok]
      have inner : keys.bad_share_loop0_loop0 ⟨0#usize, glaze.ring.N⟩ r' share rest most o j ⦃ a z => a = r' ∧ (z = 0#i64 ↔ o = 0#i64 ∧ ∀ i < 256, P j.val i) ⦄ := by
        unfold keys.bad_share_loop0_loop0
        refine index_loop _ (fun u (z : I64) => z = 0#i64 ↔ o = 0#i64 ∧ ∀ i < u, P j.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro i it it' z hi e g
          have hi : i.val < 256 := hN ▸ hi
          simp only [keys.bad_share_loop0_loop0.body, e, bind_tc_ok, lift]
          step with slice_read share j hj as ⟨a, ea⟩
          step with read_spec a i hi as ⟨x, ex⟩
          have m1 : ((IScalar.hcast .U64 most).val : ℤ) = most.val := by
            rw [IScalar.hcast_val_eq]; simp only [UScalarTy.U64_numBits_eq]; omega
          have : (2#u64).val * (IScalar.hcast .U64 most).val ≤ U64.max := by simp only [U64.max_eq, show (2#u64).val = 2 from rfl]; omega
          step as ⟨t, et⟩
          have flag : IScalar.cast_fromBool .I64 (decide (IScalar.hcast .U64 (core.num.I64.wrapping_add x most) > t)) = 0#i64 ↔ |x.val| ≤ most.val := by
            have b := x.hBounds
            have v : ((IScalar.hcast .U64 (core.num.I64.wrapping_add x most)).val : ℤ) = (x.val + most.val) % 2 ^ 64 := by
              rw [IScalar.hcast_val_eq, core.num.I64.wrapping_add_val_eq]
              simp only [UScalarTy.U64_numBits_eq, I64.size, I64.numBits, IScalarTy.I64_numBits_eq, Int.bmod_def]; omega
            have : (IScalar.hcast .U64 (core.num.I64.wrapping_add x most) > t) ↔ ¬ |x.val| ≤ most.val := by
              rw [gt_iff_lt, UScalar.lt_equiv, abs_le]; simp at b; omega
            by_cases c : |x.val| ≤ most.val <;> simp [this, c, IScalar.cast_fromBool, IScalar.eq_equiv_bv_eq] <;> decide
          split <;> rename_i c
          · step with slice_read share j hj as ⟨a', ea'⟩
            step with read_spec a' i hi as ⟨x', ex'⟩
            step with slice_read rest j (hl ▸ hj) as ⟨a2, ea2⟩
            step with read_spec a2 i hi as ⟨y, ey⟩
            refine ⟨_, rfl, ?_⟩
            rw [or_zero, or_zero, g, flag, xor_zero, Nat.forall_lt_succ_right, ex, ex', ey, ea, ea', ea2]
            simp only [P, c, true_imp_iff, and_assoc]
          · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
            rw [or_zero, g, flag, Nat.forall_lt_succ_right, ex, ea]
            simp only [P, c, false_imp_iff, and_true, and_assoc]
        · intro it it' z e g
          simp only [keys.bad_share_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, rfl, hN ▸ g⟩
      step with inner as ⟨a, z, ea, g⟩
      exact ⟨_, rfl, ea, by rw [g, h]; exact (Nat.forall_lt_succ_right (p := fun j => ∀ i < 256, P j i)).symm⟩
    · rintro it it' ⟨r', o⟩ e ⟨-, h⟩
      simp only [keys.bad_share_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold keys.bad_share
  step with outer as ⟨o, ho⟩
  rw [ct.open, spec_ok, bne_eq_false_iff_eq, ho, Short, rows_all, rows_ext hl]
  exact ⟨fun h => ⟨fun j hj i hi => (h j hj i hi).1, fun c j hj i hi => (h j hj i hi).2 c⟩, fun h j hj i hi => ⟨h.1 j hj i hi, fun c => h.2 c j hj i hi⟩⟩

end Refine.GlazeJoined.Held
