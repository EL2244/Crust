import Refine.RimeEarned.Proof.File.Centre
import Refine.RimeEarned.Proof.Math.Image
/-! # Images and offsets -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics Files Images ControlFlow
theorem lifted_spec (v : SignedPoly) : file.lifted v ⦃ r => Red r ∧ rq r = toRq (si v) ⦄ := by
  unfold file.lifted file.lifted_loop
  refine spec_mono (fill_loop _ (fun i (u : U32) => (u.val : ℤ) = (v.val[i]!).val % q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' z _ hi e _ _
    simp only [file.lifted_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec v i hi as ⟨a, ea⟩
    have c : (core.convert.num.FromI64I32.from a).val = a.val := by scalar_tac
    step with Mldsa.reduce_signed_spec (core.convert.num.FromI64I32.from a) (by rw [c]; scalar_tac) as ⟨r, er⟩
    step as ⟨z', ez⟩
    exact ⟨r, by rw [er, c, ea], by rw [ez]⟩
  · intro it it' z e; simp [file.lifted_loop.body, e]
  rintro r ⟨h, -⟩
  refine ⟨fun i hi => ?_, Vector.ext fun i hi => ?_⟩
  · have := h i (Nat.zero_le _) hi
    have := Int.emod_lt_of_pos (v.val[i]!).val (show (0 : ℤ) < q by decide)
    omega
  · rw [rq, Vector.getElem_ofFn, ← Int.cast_natCast, h i (Nat.zero_le _) hi, ZMod.intCast_mod, toRq, Vector.getElem_map,
      Mldsa.si_getElem]
theorem Files.first_column_spec (h : IsGroup gx g) (v : SignedPoly) {u : ℕ → ℤ} (hv : ∀ p < 256, (v.val[p]!).val = u p) :
    file.first_column gx v ⦃ r => r.length = g.ρ.k ∧ AllRed r.val g.ρ.k ∧
      vq r.val g.ρ.k = g.A.times fun i => if i < 256 then u i else 0 ⦄ := by
  have := usize_big
  have zk := h.row.sizes.k
  have l0 : 0 < g.ρ.P.l := by have : 0 < g.ρ.l := by omega
                              exact this
  have e0 : toRq (si v) = poly u := Vector.ext fun i hi => by
    rw [toRq, Vector.getElem_map, Mldsa.si_getElem, hv i hi, poly, Vector.getElem_ofFn]
  unfold file.first_column
  step with lifted_spec v as ⟨a, a1, a2⟩
  refine spec_bind (k2_spec h.row) fun n0 _ => ?_
  step with Mldsa.ntt_spec a a1 as ⟨t, t1, t2⟩
  rw [a2, e0] at t2
  refine spec_bind (k2_spec h.row) fun n k2 => ?_
  unfold file.first_column_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec Poly) => w.val.length = k ∧ ∀ r < k,
    Red w.val[r]! ∧ rq w.val[r]! = (g.A.times fun i => if i < 256 then u i else 0)[r]!) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro r it it' w hr e ⟨h1, h2⟩
    rw [k2] at hr
    obtain ⟨m1, m2⟩ := h.matrix.1.2.2.2.2 ⟨r.val, hr⟩
    simp only [file.first_column_loop.body, e, bind_tc_ok]
    step with Mldsa.read_spec gx.a.rows r (by simp; omega) as ⟨row, er⟩
    step with Mldsa.read_spec row 0#usize (by simp) as ⟨b, eb⟩
    have b1 : Red b := by rw [eb, er]; exact m1.2 0 l0
    have b2 : rq b = (g.A[r.val]!)[0]! := by
      rw [eb, er, getElem!_pos g.A _ hr, getElem!_pos g.A[r.val] 0 l0]
      exact (Mldsa.vq_getElem _ _ 0 l0).symm.trans (congrArg (·[0]) m2)
    step with Mldsa.multiply_out_spec b t b1 t1 as ⟨c, c1, c2⟩
    step as ⟨w', ew⟩
    refine ⟨_, rfl, by rw [ew]; simp [h1], fun s hk => ?_⟩
    rw [ew]
    by_cases d : s = r.val
    · subst d
      rw [getElem!_pos (w.val ++ [c]) _ (by simp [h1]), List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨c1, by rw [c2, times_first _ l0 _ hr, ← intt_multiply, ntt_intt, b2, t2]⟩
    · rw [getElem!_pos (w.val ++ [c]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), ← getElem!_pos w.val s (by omega)]
      exact h2 s (by omega)
  · rintro it it' w e ⟨h1, h2⟩
    rw [k2] at h1 h2
    simp only [file.first_column_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, ⟨h1.ge, fun r hr => (h2 r hr).1⟩,
      Mldsa.vq_ext fun r hr => (h2 r hr).2.trans (getElem!_pos _ r hr)⟩
theorem Files.push {ty} {k} {l : List (UScalar ty)} {f} (h : NatsAre k l f) {z : UScalar ty} (hz : z.val = f k) :
    NatsAre (k + 1) (l ++ [z]) f := by
  unfold NatsAre at *
  rw [nats_append, h, List.range_succ, List.map_append]
  simp [nats, hz]
theorem Files.image_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.k = g.ρ.k) (v : SignedPoly) {u : ℕ → ℤ}
    (hv : ∀ p < 256, (v.val[p]!).val = u p) (b : Usize) (hb : b.val < 128) :
    file.File.image f gx v b ⦃ r => IsImage g.ρ r.val (F.image g (RimeCappedLevers.File.lift u b.val)) ⦄ := by
  have := usize_big
  have hq : q = 8380417 := rfl
  have hQ := q_val
  have zk := h.row.sizes.k
  have zP := h.row.sizes.nP
  have l1 : 1 < g.ρ.P.l := by have : 1 < g.ρ.l := by omega
                              exact this
  have la : gx.a1.val.length = g.ρ.k := h.matrix.2.1
  unfold file.File.image
  step with first_column_spec h v hv as ⟨c, c0, c1, c2⟩
  refine spec_bind (row_places_spec h.row) fun n0 _ => spec_bind (row_places_spec h.row) fun n en => ?_
  unfold file.File.image_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec U32) => NatsAre k w.val (F.image g (RimeCappedLevers.File.lift u b.val))) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro p it it' w hp e hw
    have hp : p.val < g.ρ.nP := en ▸ hp
    have lw : w.val.length = p.val := by simpa using congrArg List.length hw
    simp only [file.File.image_loop.body, e, bind_tc_ok]
    step as ⟨r, er⟩
    step as ⟨i, ei⟩
    have hr : r.val < g.ρ.k := by omega
    have hi : i.val < 256 := by omega
    step with Centre.vec_at c r (hr.trans_le c1.1) as ⟨a, ea⟩
    step with array_index a i hi as ⟨i1, e1⟩
    step with Centre.vec_at gx.a1 r (by omega) as ⟨a1, ea1⟩
    step with turned_spec a1 (ea1 ▸ (column h hr).1) b i (by omega) hi as ⟨i2, b2, e2⟩
    have b1 : i1.val < q := by rw [e1, ea]; exact c1.2 _ hr _ hi
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with Centre.vec_at f.high r (by have := hf.high.1.1; omega) as ⟨a2, ea2⟩
    step with array_index a2 i hi as ⟨i5, e5⟩
    have b5 : i5.val < q := by rw [e5, ea2]; exact hf.high.1.2 _ (by omega) _ hi
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨w', ew⟩
    refine ⟨_, rfl, ew ▸ push hw ?_⟩
    have v5 : (i5.val : ℤ) = F.high p.val := by rw [e5, ea2, er, ei]; exact hf.high.2.2 _ (by omega)
    have v1 : (i1.val : Fq) = mul1 (intt (g.A[r.val]!)[0]!).get (fun e => (u e : Fq)) ⟨i.val, hi⟩ := by
      rw [e1, ea, ← rq_at _ hi, ← Mldsa.vq_getElem _ _ _ hr, c2, ← getElem!_pos (g.A.times _) _ hr, times_first _ (by omega) _ hr,
        ← poly_get, ← ringProduct_get, getElem!_pos (ringProduct _ _) _ hi]
      rfl
    rw [ea1, (column h hr).2] at e2
    have lt := image_lt F g (RimeCappedLevers.File.lift u b.val) p.val
    have ec := image_cast F g (RimeCappedLevers.File.lift u b.val) p.val
    simp only [← er, ← ei] at ec
    rw [times_lift _ l1 _ (by omega) hr, ← v1, ← e2, ← v5] at ec
    have e8 : (i7.val : Fq) = i1.val + i2.val - ((i5.val : ℤ) : Fq) := by
      rw [e7, hQ, ← hq, ZMod.natCast_mod, e6, Nat.cast_sub (by omega), e4, e3, hQ, ← hq, Nat.cast_add, Nat.cast_add,
        ZMod.natCast_self, add_zero, Int.cast_natCast]
    have := (ZMod.natCast_eq_natCast_iff' _ _ q).1 (e8.trans ec.symm)
    rwa [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by rw [e7, hQ]; exact Nat.mod_lt _ (by norm_num))] at this
  · rintro it it' w e hw
    simp only [file.File.image_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ hw, fun p _ => image_lt ..⟩
theorem Files.turned_range (F : File) (t i) : |F.turned t i| ≤ 2 ^ 23 := by
  unfold RimeCappedLevers.File.turned
  dsimp only
  split_ifs
  · exact abs_le.2 ⟨(v0_range F _).1, (v0_range F _).2.le⟩
  · rw [abs_neg]; exact abs_le.2 ⟨(v0_range F _).1, (v0_range F _).2.le⟩
theorem Files.turned_signed_spec {f F} (hf : IsFile f F) (e i : Usize) (he : e.val < 512) (hi : i.val < 256) :
    file.turned_signed f.v0 e i ⦃ r => r.val = F.turned e.val i.val ⦄ := by
  have := usize_big
  unfold file.turned_signed RimeCappedLevers.File.turned
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨j, ej⟩
  have ej' : (i.val + 512 - e.val) % 512 = j.val := by omega
  simp only [ej']
  split
  · next c =>
    have c : j.val < 256 := by scalar_tac
    exact spec_mono (array_index f.v0 j c) fun r hr => by rw [if_pos c, hr, hf.v0 _ c]
  · next c =>
    have c : ¬ j.val < 256 := by scalar_tac
    step as ⟨i3, e3⟩
    step with array_index f.v0 i3 (by simp; omega) as ⟨i4, e4⟩
    have v4 : i4.val = F.v0 (j.val - 256) := by rw [e4, hf.v0 _ (by omega), e3]
    have := v0_range F (j.val - 256)
    step as ⟨r, er⟩
    rw [if_neg c, er, v4]
theorem off_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.k = g.ρ.k) (e : U16) (base : Slice U16) (hl : 256 ≤ base.length) :
    file.File.off f gx e base ⦃ r => IsOffset g.ρ r (F.off g e.val (nats base.val)).1 (F.off g e.val (nats base.val)).2 ⦄ := by
  have be : e.val < 65536 := by scalar_tac
  unfold file.File.off
  step as ⟨i0, e0⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  have a0 : (core.convert.num.FromUsizeU16.from i0).val = e.val / 512 := by rw [← e0]; simp
  have a1 : (core.convert.num.FromUsizeU16.from i1).val = e.val % 512 := by rw [← e1]; simp
  generalize core.convert.num.FromUsizeU16.from i0 = b at a0
  generalize core.convert.num.FromUsizeU16.from i1 = t at a1
  step with centre_for_spec h hf hk b (by omega) base hl as ⟨y, hy⟩
  rw [a0] at hy
  let u₀ (i : ℕ) : ℤ := F.centred g (e.val / 512) (nats base.val) i + F.turned (e.val % 512) i
  have small (i : ℕ) : |u₀ i| ≤ 2 ^ 23 + 2 ^ 19 := by
    have := centred_range F g (e.val / 512) (nats base.val) i
    have := abs_le.1 (turned_range F (e.val % 512) i)
    exact abs_le.2 (by dsimp only [u₀]; omega)
  refine spec_bind (?_ : WP.spec _ fun s : file.File × SignedPoly => s.1 = f ∧ ∀ p < 256, (s.2.val[p]!).val = u₀ p) ?_
  · unfold file.File.off_loop
    refine index_loop _ (fun n (z : SignedPoly) => ∀ p < 256, (z.val[p]!).val =
      if p < n then u₀ p else F.centred g (e.val / 512) (nats base.val) p) _ _ _ _ (by simp) (fun p hp => hy p hp) ?_ ?_
    · intro p it it' z hp n hz
      have hp : p.val < 256 := hp
      simp only [file.File.off_loop.body, n, bind_tc_ok]
      step with turned_signed_spec hf t p (by omega) hp as ⟨i2, e2⟩
      step with array_index z p hp as ⟨i3, e3⟩
      have s : i3.val + i2.val = u₀ p.val := by rw [e3, hz _ hp, if_neg (lt_irrefl _), e2, a1]
      have := abs_le.1 (small p.val)
      step as ⟨i4, e4⟩
      step as ⟨z', ez⟩
      refine ⟨_, rfl, fun k hk' => ?_⟩
      rw [ez, Mldsa.set_get _ _ _ _ hp]
      split
      · next d => rw [d, if_pos (Nat.lt_succ_self _), e4, s]
      · rw [hz k hk']; exact if_congr (by omega) rfl rfl
    · intro it it' z n hz
      simp only [file.File.off_loop.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, fun p hp => by rw [hz p hp, if_pos (show p < (256#usize : Usize).val from hp)]⟩
  rintro ⟨f', z⟩ ⟨ef, hz⟩
  obtain rfl : f = f' := ef.symm
  dsimp only at hz ⊢
  step with image_spec h hf hk z hz b (by omega) as ⟨o, ho⟩
  rw [a0] at ho
  exact ⟨by dsimp only; omega, ⟨u₀, by rw [a0]; rfl, fun p hp => ⟨hz p hp, small p⟩⟩, ho⟩
end Refine.RimeEarned
