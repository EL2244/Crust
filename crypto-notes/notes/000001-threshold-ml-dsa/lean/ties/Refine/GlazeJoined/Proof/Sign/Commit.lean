import Refine.GlazeJoined.Proof.Sign.Take
import Refine.Glaze.Proof.Parts.Latent
/-! # Commit -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem flat_at {α β : Type} [Inhabited β] (f : α → List β) (n : ℕ) (l : List α) (h : ∀ y ∈ l, (f y).length = n) (k x : ℕ) (hk : k < l.length)
    (hx : x < n) : (l.flatMap f)[k * n + x]! = (f l[k])[x]! := by
  induction l generalizing k with
  | nil => cases hk
  | cons y l ih =>
    have e := h y (by simp)
    rw [List.flatMap_cons]
    cases k with
    | zero => simp [List.getElem?_append_left (show x < (f y).length by omega)]
    | succ k =>
      have := ih (fun z hz => h z (by simp [hz])) k (by simpa using hk)
      simp only [List.getElem!_eq_getElem?_getD, List.getElem_cons_succ] at this ⊢
      rw [List.getElem?_append_right (by rw [e, Nat.succ_mul]; omega), ← this, e, Nat.succ_mul]
      congr 2; omega
theorem flat_length {α β : Type} (f : α → List β) (n : ℕ) (l : List α) (h : ∀ y ∈ l, (f y).length = n) : (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left h]; simp
theorem cellsOf_length (l : List (Std.Array U16 256#usize)) : (Glaze.cellsOf l).length = l.length * 256 := flat_length _ _ _ (by simp)
def oneOf (x : sign.Drawn) : Drawn := ⟨x.y.val.map ip, latentOf x.latent, x.radius.val, fixedOf x.fixed⟩

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem commit_draws (sid toss : Digest) (seeds : Vec Bytes32) (b : Usize) (hb : b.val < seeds.val.length ∧ b.val < 2 ^ 16) (ctx : Std.Array U8 70#usize)
    {f i} (d) (hd : Gives d f i) (turn) (ht : ranges.rotation (Glaze.rotOf turn)) (radii rounder hide)
    (hr : ∀ (g0 : Slice I128) x d f i, ranges.latent x → ints g0.val = x.g.take 256 → Gives d f i →
      Runs (nonce.build d g.samplers rounder g.public g.follows.score.cell K.tested g0) ((keyOf g A K).nonce (ints g0.val) f i) fun x y =>
        Glaze.nonceOf x.1 = y.1 ∧ Gives x.2 f y.2 ∧ y.1.y.length = Glaze.Dealer.polys g.row.core ∧ (∀ v ∈ y.1.y, Small 45 v) ∧
        y.1.cells.length = (setting g A Φ).cells ∧ ∀ c ∈ y.1.cells, c < 2 ^ 11)
    (drawn cells) (h0 : drawn.val = [] ∧ cells.val.val = []) (G : List (Drawn × List ℕ) × ℕ → ℕ → Option (List (Drawn × List ℕ) × ℕ))
    (hG : ∀ xs i k, G (xs, i) k = do
      let x ← fixing cshake (bytes ctx.val) (strs seeds.val)[b.val]! (b.val * (setting g A Φ).per + k)
      let z := Glaze.Sample.latent x (shifts cshake (bytes toss.val) K.id.val (b.val * (setting g A Φ).per + k)) (Glaze.rotOf turn) f i
      let y ← (keyOf g A K).nonce (z.1.g.take 256) f z.2
      pure (xs ++ [((⟨y.1.y.take (setting g A Φ).l, z.1, Glaze.roundedUp z.1.rho 54, { x with direction := [] }⟩ : Drawn), y.1.cells)], y.2)) :
    Runs (sign.Pool.commit_loop0 ⟨0#usize, g.row.core.per_block⟩ sid toss seeds g K b g.row.core.format g.row.core.per_block ctx d false turn drawn
      radii cells rounder g.follows.score.cell hide) ((List.range (setting g A Φ).per).foldlM G ([], i)) fun r y =>
      r.1.val.map oneOf = y.1.map (·.1) ∧ Glaze.cellsOf r.2.2.val.val = y.1.flatMap (·.2) ∧ y.1.length = (setting g A Φ).per ∧
      (∀ x ∈ y.1, x.2.length = (setting g A Φ).cells ∧ ∀ c ∈ x.2, c < 2 ^ 11) ∧ ∀ x ∈ r.1.val, DrawnOk (setting g A Φ).l True x := by
  have w := E.max
  obtain ⟨p1, p2⟩ := E.sizes.per
  obtain ⟨kp, kl⟩ := E.kl
  have hN := Glaze.N_val
  have cl : (setting g A Φ).cells ≤ 2048 := by rw [Setting.cells, kp]; omega
  unfold sign.Pool.commit_loop0
  rw [List.range_eq_range', per_eq]
  refine Glaze.Runs.index_loop _ G (fun k s t => Gives s.1 f t.2 ∧ s.2.1 = turn ∧ s.2.2.1.val.map oneOf = t.1.map (·.1) ∧
    Glaze.cellsOf s.2.2.2.2.val.val = t.1.flatMap (·.2) ∧ t.1.length = k ∧ (∀ x ∈ t.1, x.2.length = (setting g A Φ).cells ∧ ∀ c ∈ x.2, c < 2 ^ 11) ∧
    ∀ x ∈ s.2.2.1.val, DrawnOk (setting g A Φ).l True x) _ 0#usize g.row.core.per_block _ _ (by simp)
    ⟨hd, rfl, by simp [h0.1], by simp [h0.2, Glaze.cellsOf], rfl, by simp, by simp [h0.1]⟩ ?_ ?_
  · rintro k it it' ⟨d, turn', drawn, radii, cells⟩ ⟨xs, j⟩ - hk nx ⟨h1, rfl, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h3 h4 h5 h6 h7
    have m1 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul hb.2.le p2
    simp only [sign.Pool.commit_loop0.body, nx, bind_tc_ok, hG, Bool.false_eq_true, if_false, lift, kd, gd, zm, uncurry_apply_pair]
    refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun t et => rb (vec_at seeds b hb.1) fun sd es => ?_
    have et : t.val = b.val * (setting g A Φ).per + k.val := by rw [et, ea]; rfl
    rw [← et, Glaze.strs_index _ _ hb.1, ← es]
    have fx := fixed_runs E.w64 ctx.to_slice (by simp) sd t
    rw [to_slice_val] at fx
    refine Glaze.Runs.bind fx fun x y _ ⟨ex, hx⟩ => ?_
    subst ex
    refine rb (shifts_spec toss K.id t) fun sh ⟨e1, e2, e3⟩ => ?_
    refine rb (Mldsa.read_spec sh 0#usize (by simp)) fun s0 e4 => rb (Mldsa.read_spec sh 1#usize (by simp)) fun s1 e5 => ?_
    have c0 : (UScalar.cast .Usize s0).val = sh.val[0]!.val := by rw [e4]; scalar_tac
    have c1 : (UScalar.cast .Usize s1).val = sh.val[1]!.val := by rw [e5]; scalar_tac
    refine rb (Glaze.drawsLatent.1 d f j x ⟨UScalar.cast .Usize s0, UScalar.cast .Usize s1⟩ turn' h1 hx ht (c0 ▸ e2) (c1 ▸ e3)) ?_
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
      spec_bind (alloc.vec.Vec.push_spec drawn _ (by omega)) fun dr ed => (spec_ok _).2 ⟨_, rfl, hd2, rfl, ?_, ?_, by simp [h5], ?_, ?_⟩)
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
  · rintro it it' ⟨d, turn', drawn, radii, cells⟩ ⟨xs, j⟩ nx ⟨-, -, h3, h4, h5, h6, h7⟩
    simp only [sign.Pool.commit_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3, h4, h5, h6, h7⟩

omit E in
theorem padded_cells (w : Usize.max = 2 ^ 64 - 1) (cells) (n : Usize) (mask : U16) (hm : mask.val = 2 ^ 11 - 1) (k : Usize) (pad) (cs : List ℕ)
    (hn : n.val ≤ 2048 ∧ 256 ∣ n.val ∧ k.val < 2 ^ 16 ∧ (k.val + 1) * n.val ≤ cells.val.val.length * 256)
    (hc : cs.length = n.val ∧ (∀ x ∈ cs, x < 2 ^ 11) ∧ ∀ x < n.val, (Glaze.cellsOf cells.val.val)[k.val * n.val + x]! = cs[x]!)
    (hp : pad.val.val.length = n.val ∧ ∀ x ∈ pad.val.val, x.val < 2 ^ 11) :
    sign.Pool.commit_loop1_loop0 ⟨0#usize, n⟩ cells n mask k pad (alloc.vec.Vec.with_capacity U32 n) ⦃ r =>
      nats r.val = List.zipWith (fun c r => (c + r) % 2 ^ 11) cs (nats pad.val.val) ⦄ := by
  have hN := Glaze.N_val
  obtain ⟨n1, ⟨m, n2⟩, n3, n4⟩ := hn
  unfold sign.Pool.commit_loop1_loop0
  refine index_loop _ (fun i r => nats r.val = (List.zipWith (fun c r => (c + r) % 2 ^ 11) cs (nats pad.val.val)).take i ∧ r.val.length = i)
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro x it it' r hx nx ⟨h1, h2⟩
    have m1 : k.val * n.val ≤ 2 ^ 16 * 2048 := Nat.mul_le_mul n3.le n1
    rw [Nat.succ_mul] at n4
    simp only [sign.Pool.commit_loop1_loop0.body, nx, bind_tc_ok, zd, lift]
    step as ⟨a, ea⟩
    step as ⟨t, et⟩
    step as ⟨q, eq⟩
    rw [hN] at eq
    refine spec_bind (vec_at' _ q (by omega)) fun row er => ?_
    step as ⟨u, eu⟩
    rw [hN] at eu
    refine spec_bind (Mldsa.read_spec row u (by simp; omega)) fun cx ec => spec_bind (vec_at' _ x (by omega)) fun px ep => ?_
    have e1 : cx.val = cs[x.val]'(by omega) := by
      have := hc.2.2 x.val hx
      rw [show k.val * n.val + x.val = q.val * 256 + u.val by rw [eq, eu, et, ea, n2, ← Nat.mul_assoc, Nat.mul_right_comm]; omega, Glaze.cellsOf,
        flat_at _ 256 _ (by simp) _ _ (by omega) (by omega), ← er, getElem!_pos cs _ (by omega)] at this
      rw [← this, ec]; simp [nats, show u.val < 256 by omega]
    have b1 := hc.2.1 _ (List.getElem_mem (show x.val < cs.length by omega))
    have b2 := hp.2 _ (ep ▸ List.getElem_mem _)
    step as ⟨s, es⟩
    refine spec_bind (alloc.vec.Vec.push_spec r _ (by omega)) fun r' e' => (spec_ok _).2 ⟨_, rfl, ?_, by simp [e', h2]⟩
    rw [List.take_succ_eq_append_getElem (by simp; omega), ← h1, e', nats_append, List.getElem_zipWith]
    have : (UScalar.cast .U32 (s &&& mask)).val = s.val % 2 ^ 11 := by rw [← Scalar.and_low hm]; scalar_tac
    simp [nats, this, es, e1, ep]
  · rintro it it' r nx ⟨h1, -⟩
    simp only [sign.Pool.commit_loop1_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp; omega)]⟩

end Refine.GlazeJoined.Sign
