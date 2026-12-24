import Refine.GlazeLasting.Proof.Early.Copies
/-! # The draws of Commit -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
open glaze_joined (keys.Group keys.Key)
open GlazeJoined (Setting Key Drawn Bound Scored Tested setting keyOf keyWith Digest Bytes32 Words context cut zeros packF hedge fixing turning shifts padCommit cellPad)
open GlazeJoined.Sign (rb kd gd zd zn zm branch_ok branch_err HEAD_val vec_at vec_at' vec_mut vec_mut' vec_to vec_full vec_range_mut array_to array_to_mut slice_range
  slice_from at_map zero_u8 zero_i128 array_zero each_ok u32_cast named per_eq l_eq)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open GlazeJoined.Sign (flat_length cellsOf_length)

def Fixes [Ext] : Prop := ∀ (c : Slice U8), c.length < 2 ^ 32 → ∀ (seed : Bytes32) (a : Usize),
  Runs (strings.fixed c seed a) (fixing cshake (bytes c.val) (bytes seed.val) a.val) fun r y => fixedOf r = y ∧ ranges.fixed y

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem commit_draws (hf : Fixes) (ρ : pool.Run) (toss : Digest) (b : Usize) (hb : b.val < ρ.listed.seeds.val.length ∧ b.val < 2 ^ 16) (ctx : Std.Array U8 70#usize)
    {f i} (d) (hd : Gives d f i) (turn) (ht : ranges.rotation (Glaze.rotOf turn)) (rounder)
    (hr : ∀ (g0 : Slice I128) x d f i, ranges.latent x → ints g0.val = x.g.take 256 → Gives d f i →
      Runs (glaze_joined.nonce.build d g.samplers rounder g.public g.follows.score.cell K.tested g0) ((keyOf g A K).nonce (ints g0.val) f i) fun x y =>
        Glaze.nonceOf x.1 = y.1 ∧ Gives x.2 f y.2 ∧ y.1.y.length = Glaze.Dealer.polys g.row.core ∧ (∀ v ∈ y.1.y, Small 45 v) ∧
        y.1.cells.length = (setting g A Φ).cells ∧ ∀ c ∈ y.1.cells, c < 2 ^ 11)
    (drawn cells) (h0 : drawn.val = [] ∧ cells.val.val = []) (G : List (Drawn × List ℕ) × ℕ → ℕ → Option (List (Drawn × List ℕ) × ℕ))
    (hG : ∀ xs i k, G (xs, i) k = do
      let x ← fixing cshake (bytes ctx.val) (strs ρ.listed.seeds.val)[b.val]! (b.val * (setting g A Φ).per + k)
      let z := Glaze.Sample.latent x (shifts cshake (bytes toss.val) K.id.val (b.val * (setting g A Φ).per + k)) (Glaze.rotOf turn) f i
      let y ← (keyOf g A K).nonce (z.1.g.take 256) f z.2
      pure (xs ++ [((⟨y.1.y.take (setting g A Φ).l, z.1, Glaze.roundedUp z.1.rho 54, { x with direction := [] }⟩ : Drawn), y.1.cells)], y.2)) :
    Runs (sign.steps.Pool.commit_loop0 ⟨0#usize, g.row.core.per_block⟩ ρ g K toss b g.row.core.format g.row.core.per_block ctx d turn drawn
      cells rounder g.follows.score.cell) ((List.range (setting g A Φ).per).foldlM G ([], i)) fun r y =>
      r.1 = ρ ∧ r.2.1.val.map oneOf = y.1.map (·.1) ∧ Glaze.cellsOf r.2.2.val.val = y.1.flatMap (·.2) ∧ y.1.length = (setting g A Φ).per ∧
      (∀ x ∈ y.1, x.2.length = (setting g A Φ).cells ∧ ∀ c ∈ x.2, c < 2 ^ 11) ∧ ∀ x ∈ r.2.1.val, DrawnOk (setting g A Φ).l True x := by
  have w := E.w64.max
  obtain ⟨p1, p2⟩ := E.built.sizes.per
  obtain ⟨kp, kl⟩ := E.plain.kl
  have hN := Glaze.N_val
  replace kp : (setting g A Φ).S.P = par (setOf g.row.core.format) := kp
  replace kl : (par (setOf g.row.core.format)).k = 6 ∧ (par (setOf g.row.core.format)).l = 5 ∨
      (par (setOf g.row.core.format)).k = 8 ∧ (par (setOf g.row.core.format)).l = 7 := kl
  have cl : (setting g A Φ).cells ≤ 2048 := by rw [Setting.cells, kp]; omega
  unfold sign.steps.Pool.commit_loop0
  rw [List.range_eq_range', per_eq]
  refine Glaze.Runs.index_loop _ G (fun k s t => Gives s.1 f t.2 ∧ s.2.1.val.map oneOf = t.1.map (·.1) ∧
    Glaze.cellsOf s.2.2.val.val = t.1.flatMap (·.2) ∧ t.1.length = k ∧ (∀ x ∈ t.1, x.2.length = (setting g A Φ).cells ∧ ∀ c ∈ x.2, c < 2 ^ 11) ∧
    ∀ x ∈ s.2.1.val, DrawnOk (setting g A Φ).l True x) _ 0#usize g.row.core.per_block _ _ (by simp)
    ⟨hd, by simp [h0.1], by simp [h0.2, Glaze.cellsOf], rfl, by simp, by simp [h0.1]⟩ ?_ ?_
  · rintro k it it' ⟨d, drawn, cells⟩ ⟨xs, j⟩ - hk nx ⟨h1, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h3 h4 h5 h6 h7
    have m1 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul hb.2.le p2
    simp only [sign.steps.Pool.commit_loop0.body, nx, bind_tc_ok, hG, Bool.false_eq_true, if_false, lift, kd, gd, zm, uncurry_apply_pair]
    refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun t et => rb (vec_at ρ.listed.seeds b hb.1) fun sd es => ?_
    have et : t.val = b.val * (setting g A Φ).per + k.val := by rw [et, ea]; rfl
    rw [← et, Glaze.strs_index _ _ hb.1, ← es]
    have fx := hf ctx.to_slice (by simp) sd t
    rw [to_slice_val] at fx
    refine Glaze.Runs.bind fx fun x y _ ⟨ex, hx⟩ => ?_
    subst ex
    refine rb (GlazeJoined.shifts_spec toss K.id t) fun sh ⟨e1, e2, e3⟩ => ?_
    refine rb (Mldsa.read_spec sh 0#usize (by simp)) fun s0 e4 => rb (Mldsa.read_spec sh 1#usize (by simp)) fun s1 e5 => ?_
    have c0 : (UScalar.cast .Usize s0).val = sh.val[0]!.val := by rw [e4]; scalar_tac
    have c1 : (UScalar.cast .Usize s1).val = sh.val[1]!.val := by rw [e5]; scalar_tac
    refine rb (Glaze.drawsLatent.1 d f j x ⟨UScalar.cast .Usize s0, UScalar.cast .Usize s1⟩ turn h1 hx ht (c0 ▸ e2) (c1 ▸ e3)) ?_
    rintro ⟨lat, d1⟩ ⟨el, hd1⟩
    have hl := (Glaze.drawsLatent.2 _ (shifts cshake (bytes toss.val) K.id.val t.val) _ f j hx ht).1
    simp only [c0, c1, e1] at el
    rw [← el] at hl ⊢
    have ⟨lg, r0, r1, _⟩ := hl
    simp only [latentOf, ints_length] at lg r0 r1
    simp only [uncurry_apply_pair, zero_i128, bind_tc_ok]
    have hF : glaze.fixed.FRAC.val = 64 := by simp [glaze.fixed.FRAC]
    have hR : glaze.params.RADIUS_BITS.val = 10 := by simp [glaze.params.RADIUS_BITS]
    refine Glaze.Runs.step ?_
    step as ⟨dn, edn⟩
    refine Glaze.Runs.step ?_
    step as ⟨u, eu⟩
    refine Glaze.Runs.step ?_
    step as ⟨one, eo⟩
    have eo : one.val = 2 ^ 53 := by rw [eo, show u.val = 53 by omega]; simp [Int.shiftLeft_eq, I128.size, I128.numBits, Int.bmod]
    refine Glaze.Runs.step ?_
    step as ⟨v, ev⟩
    refine Glaze.Runs.step ?_
    step as ⟨rd, er⟩
    have er : rd.val = Glaze.roundedUp lat.rho.val 54 := by rw [er, Scalar.shr_eq, ev, eo, show dn.val = 54 by omega]; rfl
    have rr : (IScalar.cast .I64 rd).val = rd.val := by
      have : 0 ≤ rd.val ∧ rd.val < 2 ^ 20 := by rw [er, Glaze.roundedUp]; omega
      exact Glaze.cast_down (by rw [abs_lt]; omega)
    refine rb (vec_to lat.g _ (by omega)) fun g0 eg => ?_
    have eg : ints g0.val = (latentOf lat).g.take 256 := by rw [eg, hN]; simp [latentOf, ints, List.map_take]
    rw [← eg]
    refine Glaze.Runs.bind (hr g0 _ d1 f _ hl eg hd1) ?_
    rintro ⟨nc, d2⟩ ⟨y, j'⟩ - ⟨en, hd2, ly, sy, lc, sc⟩
    dsimp only at en hd2 ly sy lc sc
    subst en
    simp only [Glaze.nonceOf, List.length_map, cellsOf_length] at ly sy lc sc
    have l4 := congrArg List.length h4
    rw [cellsOf_length, flat_length _ _ _ fun y hy => (h6 y hy).1, h5] at l4
    have m2 : k.val * (setting g A Φ).cells ≤ 306 * 2048 := Nat.mul_le_mul (by omega) cl
    have l3 : drawn.val.length = k.val := by simpa [h5] using congrArg List.length h3
    have pl : Glaze.Dealer.polys g.row.core = (par (setOf g.row.core.format)).l + (par (setOf g.row.core.format)).k := rfl
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine Glaze.Runs.some (spec_bind (extend_spec' _ (fun x => ?_) _ _ (by simp; omega)) fun c' ec => spec_bind (Glaze.format_l_spec _) fun l el' =>
      spec_bind (vec_to nc.y l (by omega)) fun ys ey => spec_bind (alloc.slice.Slice.to_vec_spec _ ys fun x _ => ?_) fun yv ev =>
      spec_bind (alloc.vec.Vec.push_spec drawn _ (by omega)) fun dr ed => (spec_ok _).2 ⟨_, rfl, hd2, ?_, ?_, by simp [h5], ?_, ?_⟩)
    · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 x fun _ _ => rfl); exact e
    · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 x fun _ _ => rfl); exact e
    all_goals have yy : yv.val = nc.y.val.take (setting g A Φ).l := by rw [l_eq, ← el', ← ey, ev]; rfl
    · simp [ed, h3, oneOf, yy, rr, er, Glaze.nonceOf, List.map_take, latentOf, fixedOf, ints]
    · simp [ec, ← h4, Glaze.cellsOf, Glaze.nonceOf]
    · intro z hz
      rcases List.mem_append.1 hz with c | c
      · exact h6 z c
      · rw [List.mem_singleton.1 c]; exact ⟨by simpa [Glaze.nonceOf, cellsOf_length] using lc, sc⟩
    · intro z hz
      rw [ed] at hz
      rcases List.mem_append.1 hz with c | c
      · exact h7 z c
      · rw [List.mem_singleton.1 c]
        obtain ⟨-, -, x1, x2, x3, x4⟩ := hx
        refine ⟨⟨by simp [yy, l_eq]; omega, fun v hv => sy _ (List.mem_map_of_mem (List.mem_of_mem_take (yy ▸ hv)))⟩,
          ⟨by simpa [fixedOf] using x1, fun v hv => x2 _ (List.mem_map_of_mem hv), x3, x4⟩, fun _ => hl⟩
  · rintro it it' ⟨d, drawn, cells⟩ ⟨xs, j⟩ nx ⟨-, h3, h4, h5, h6, h7⟩
    simp only [sign.steps.Pool.commit_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h3, h4, h5, h6, h7⟩


end Refine.GlazeLasting.Sign
