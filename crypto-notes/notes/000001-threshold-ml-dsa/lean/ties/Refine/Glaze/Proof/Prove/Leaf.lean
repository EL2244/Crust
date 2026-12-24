import Refine.Glaze.Proof.Prove.Public
import Refine.Glaze.Proof.Start.Base
/-! # The reply to Prove -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
variable {γ : Type}

open Rules
theorem radius_val (rho : I128) (h : |rho.val| < 2 ^ 100) {β : Type} (f : U32 → Result β) {s : Option γ} {R : β → γ → Prop}
    (hf : ∀ r : U32, r.val = ((rho.val + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat → Runs (f r) s R) :
    Runs (do
      let i1 ← fixed.FRAC - params.RADIUS_BITS
      let i2 ← i1 - 1#u32
      let half ← 1#i128 <<< i2
      let i3 ← rho + half
      let i4 ← fixed.FRAC - params.RADIUS_BITS
      let i5 ← i3 >>> i4
      let radius ← lift (IScalar.hcast .U32 i5)
      f radius) s R := by
  have e1 : fixed.FRAC.val = 64 := by simp [fixed.FRAC]
  have e2 : params.RADIUS_BITS.val = 10 := by simp [params.RADIUS_BITS]
  rw [abs_lt] at h
  refine Runs.step ?_; step as ⟨i1, h1⟩
  refine Runs.step ?_; step as ⟨i2, h2⟩
  refine Runs.step ?_; step as ⟨half, h3⟩
  have eh : half.val = 2 ^ 53 := by
    rw [h3, h2, h1, e1, e2]; simp only [I128.size, I128.numBits]; decide
  refine Runs.step ?_; step as ⟨i3, h4⟩
  refine Runs.step ?_; step as ⟨i4, h5⟩
  refine Runs.step ?_; step as ⟨i5, h6⟩
  refine Runs.step ?_; step as ⟨r, h7⟩
  apply hf
  rw [h7, IScalar.hcast_val_eq, h6, h5, h4, eh, e1, e2, Int.shiftRight_eq_div_pow]
  rfl

theorem open_leaf_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (b k : Usize) (rho : I128)
    (bd : session.Bound) (sent : Slice Fp) (seed : Seed) (hb : b.val < p.blocks.val) (hk : k.val < g.per_block.val)
    (hrho : |rho.val| < 2 ^ 100) (live : Live (setting g) ρ (poolOf p) b.val) (sc : Scored (setting g) (boundOf bd))
    (hs : Canons bd.scores.val) (h1 : Canons sent.val) (h2 : sent.length = p.set.length) :
    Runs (p.open_leaf g K 0#i64 b k rho bd sent seed)
      ((poolOf p).openLeaf O (setting g) (keyOf K) b.val k.val rho.val (boundOf bd) (sent.val.map fp) (bytes seed.val)).run
      (Res fun a y => text a.1 = y.1 ∧ fourOf a.2 = y.2 ∧ Canons a.2.val) := by
  have hw := S.words
  have hmax := hw.max
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  obtain ⟨n1, n2, n3⟩ := sc
  have n1 : bd.picks.val.length = g.per_block.val := by simpa [boundOf, setting] using n1
  have n2 : bd.scores.val.length = g.per_block.val := by simpa [boundOf, setting] using n2
  have G := h.good
  have pl : p.place.val < p.set.val.length := by simpa [poolOf] using G.place.1
  have bl : p.blocks.val < 2 ^ 16 := G.blocks.2.1
  have c1 : p.coins.val.length = p.blocks.val * g.per_block.val := by simpa [poolOf, setting] using G.attempts.1
  have c2 : p.fixed.val.length = p.coins.val.length := by simpa [poolOf] using G.attempts.2.1
  have c3 : p.salts.val.val.length = p.coins.val.length := by simpa [poolOf, owned] using G.attempts.2.2
  have c4 : p.block_seeds.val.val.length = p.blocks.val := by simpa [poolOf, strs] using G.each.1
  have c5 : p.block_digests.val.length = p.blocks.val := by simpa [poolOf, strs] using G.each.2.1
  have lt : b.val * g.per_block.val + k.val < p.blocks.val * g.per_block.val :=
    lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb))
  have big : p.blocks.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul bl.le hp
  unfold session.Pool.open_leaf Pool.openLeaf
  refine Runs.step ?_; step as ⟨o, ho⟩
  have eo : (boundOf bd).picks[k.val]! = o.map pickOf := by
    rw [ho]; exact Rules.map_get _ (by omega)
  rw [eo]
  simp only [core.option.Option.as_ref, bind_tc_ok]
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, tries, Option.map_none, orElse, Option.elim, run_err]
    exact Runs.ok rfl
  | some pick =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some, orElse,
      Option.elim, run_ok]
    have hc : Small 1 (ip pick.c) := by
      have m : some pick ∈ bd.picks.val := by rw [ho]; exact List.getElem_mem _
      exact n3 (some (pickOf pick)) (List.mem_map_of_mem (f := fun x => x.map pickOf) m) (pickOf pick) rfl
    have h2 : sent.val.length = p.set.val.length := h2
    refine Runs.step ?_; step as ⟨f, hf⟩
    refine Runs.step ?_; step as ⟨f1, hf1⟩
    have cf : Canon f := hf ▸ h1 _ (List.getElem_mem _)
    have cf1 : Canon f1 := hf1 ▸ hs _ (List.getElem_mem _)
    have ef : (sent.val.map fp)[(poolOf p).place]! = fp f := by rw [hf]; exact Rules.map_get _ (by show p.place.val < _; omega)
    have ef1 : (boundOf bd).scores[k.val]! = fp f1 := by rw [hf1]; exact Rules.map_get _ (by omega)
    rw [ef, ef1, ne_of_eq (c := decide (f = f1)) _ rfl, bind_tc_ok]
    by_cases e : f = f1
    swap
    · rw [need_neg (fun c => e ((fp_inj cf cf1).1 c.1)), run_err, if_pos (by simpa using e)]
      exact Runs.ok rfl
    rw [if_neg (by simp [e])]
    refine Runs.step ?_; step with in_window_spec g S.group sent h1 as ⟨b2, hb2⟩
    by_cases e2 : b2 = true
    swap
    · rw [need_neg (fun c => e2 (hb2.2 c.2)), run_err, if_neg e2]
      exact Runs.ok rfl
    rw [need_pos ⟨by rw [e], hb2.1 e2⟩, run_ok, if_pos e2]
    refine Runs.step ?_; step as ⟨i, hi⟩
    refine Runs.step ?_; step as ⟨gk, hgk⟩
    have egk : b.val * (setting g).perBlock + k.val = gk.val := by rw [hgk, hi]; rfl
    rw [egk]
    have lt : gk.val < p.blocks.val * g.per_block.val := by omega
    have et : (poolOf p).toss = p.toss.map fun t => tossOf t.seed t.lambda t.links := rfl
    rw [et]
    cases et' : p.toss with
    | none =>
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Option.map_none, run_err]
      exact Runs.ok rfl
    | some t =>
      simp only [bind_tc_ok, Option.map_some, run_ok]
      have ht := (h.words.toss t et').1
      refine Runs.step ?_; step as ⟨coin, hcoin⟩
      refine Runs.step ?_; step as ⟨f2, hf2⟩
      have ec : (poolOf p).coins[gk.val]! = coinOf coin := by rw [hcoin]; exact Rules.map_get _ (by omega)
      have ex : (poolOf p).fixed[gk.val]! = fixedOf f2 := by rw [hf2]; exact Rules.map_get _ (by omega)
      have wc : CoinWords coin := hcoin ▸ h.words.coins _ (List.getElem_mem _)
      have fx := S.shaped.fixed _ (ex ▸ egk ▸ live k.val hk)
      refine Runs.step ?_; step with pre_of_spec f2 K coin wc S.key fx as ⟨pre, hpre, epre⟩
      refine Runs.step ?_; step as ⟨ctx, ectx, lctx⟩
      refine Runs.step ?_; step as ⟨v, hv⟩
      subst hv
      refine Runs.step ?_; step as ⟨a, ha⟩
      have ea : (poolOf p).seeds[b.val]! = bytes a.val := by rw [ha]; exact Rules.map_get _ (by omega)
      have hl := S.computes.leaf ctx.deref a pre (by simpa using lctx) hpre
      rw [deref_val, show bytes ctx.val = _ from ectx, epre] at hl
      rw [ec, ex, ea, run_call]
      refine Runs.bind hl ?_
      rintro (values | _) (_ | y) hy hm
      · exact hm.elim
      swap
      · exact Runs.ok rfl
      swap
      · exact hm.elim
      have hm : Holds values.val y := hm
      have ly : y.length = 1035 := S.shaped.leaf _ _ _ y (by rw [Option.mem_def.1 hy]; rfl)
      simp only [Option.elim]
      refine Runs.step ?_; step as ⟨links, wl, el⟩
      refine Runs.step ?_; step as ⟨s1, hs1⟩
      refine Runs.step ?_; step
      refine Runs.step ?_; step
      refine Runs.step ?_; step as ⟨a1, ha1⟩
      refine Runs.step ?_; step as ⟨s3, hs3⟩
      refine Runs.step ?_; step
      have ed : (poolOf p).digests[b.val]! = bytes a1.val := by rw [ha1]; exact Rules.map_get _ (by omega)
      rw [run_opt, ed]
      refine on (public_runs S p.id t K.id b k pick.c hc (by omega) (by omega)) ?_ ?_
      · intro e
        simp only [Pool.statement, tossOf, keyOf, e]; rfl
      intro pub rot hrot hpub
      refine Runs.step ?_; step as ⟨f3, hf3⟩
      refine Runs.step ?_; step as ⟨a2, ha2⟩
      refine radius_val rho hrho _ fun radius hrad => ?_
      refine Runs.step ?_; step as ⟨s5, hs5⟩
      refine Runs.step ?_; step as ⟨s6, hs6⟩
      refine Runs.step ?_; step as ⟨i6, hi6⟩
      have hh : |g.derived.half_b2_units.val| < 2 ^ 62 := lt_trans S.group.scale.2.2.2.2 (by norm_num)
      refine Runs.step ?_; step as ⟨f4, cf4, ef4⟩
      refine Runs.step ?_; step as ⟨i7, hi7⟩
      refine Runs.step ?_; step as ⟨v1, hv1⟩
      subst hv1
      refine Runs.step ?_; step as ⟨a3, ha3⟩
      obtain rfl : f3 = f1 := by rw [hf3, hf1]
      obtain rfl : a2 = a1 := by rw [ha2, ha1]
      obtain rfl : a3 = a := by rw [ha3, ha]
      subst hs5 hs6 hi6 hi7
      obtain ⟨ok1, est⟩ := statement_is S (poolOf p) t K.id.val b.val k.val (ip pick.c) pub rot ht hrot hpub bd.content a2 f3 f4 links
        values.deref cf1 cf4 ef4 wl (by rw [deref_val]; exact hm.1) (by simpa using hm.length.trans ly)
      rw [deref_val, hm.2, el] at est
      rw [show (keyOf K).id = K.id.val from rfl, show (pickOf pick).c = ip pick.c from rfl,
        show (boundOf bd).content = bytes bd.content.val from rfl, show (tossOf t.seed t.lambda t.links).lambda = fourOf t.lambda from rfl,
        est, ← el]
      refine (?_ : Runs _ (ExceptT.run (Run.call _ _ >>= _)) _)
      have hpr := S.computes.prove _ pre radius a3 seed ok1 hpre
      rw [epre, hrad] at hpr
      rw [run_call]
      refine Runs.bind hpr ?_
      rintro (proof | _) (_ | π) hπ hm2
      · exact hm2.elim
      swap
      · obtain ⟨_, e, -⟩ := spec_imp_exists (Start.clear_fp values)
        simp only [e, bind_tc_ok]
        exact Runs.ok rfl
      swap
      · exact hm2.elim
      have hm2 : bytes proof.val = π := hm2
      have lπ : π.length < 2 ^ 30 := S.shaped.prove _ _ _ _ _ π (by rw [Option.mem_def.1 hπ]; rfl)
      have lπ' : proof.val.length < 2 ^ 30 := by rw [← hm2] at lπ; simpa using lπ
      have lv : values.val.length = 1035 := hm.length.trans ly
      have len (x : Vec U8) : x.val.length = (text x).length := by simp [text]
      refine Runs.some ?_
      step with head_of_spec O S.computes.H g bd.content pick as ⟨hd, eh⟩
      step as ⟨f5, hf5⟩
      obtain rfl : f5 = f3 := by rw [hf5, hf3]
      step as ⟨out, eo0, lo0⟩
      rw [eh] at eo0
      step as ⟨s9, hs9⟩
      subst hs9
      step with put_fps_spec hw out links.to_slice (by simpa using wl) (by simp [lo0]) as ⟨o1, e1⟩
      have l1 : o1.val.length = 96 := by rw [len, e1, List.length_append, putF_length, ← len, show out.val.length = 72 from lo0]; simp
      step with put_fps_spec hw o1 values.deref (by rw [deref_val]; exact hm.1) (by simp [l1, lv]) as ⟨o2, e2⟩
      have l2 : o2.val.length = 6306 := by rw [len, e2, List.length_append, putF_length, ← len, l1]; simp [lv]
      step as ⟨v2, hv2⟩
      subst hv2
      step as ⟨v3, hv3⟩
      have es : (poolOf p).salts[gk.val]! = bytes v3.val := by rw [hv3]; exact Rules.map_get _ (by omega)
      have ls : v3.val.length < 2 ^ 10 := by
        have := G.salts (bytes v3.val) (List.mem_map_of_mem (f := fun s : Vec U8 => bytes s.val) (hv3 ▸ List.getElem_mem _))
        have := S.group.lengths.2
        simp only [bytes_length] at *; omega
      step with extend_spec o2 v3.deref (by simp; omega) as ⟨o3, e3⟩
      step as ⟨i8, hi8⟩
      have sh : Shape (treeOf p.tree) (depth ((poolOf p).blocks + (poolOf p).coins.length)) := G.tree
      have ed' : (poolOf p).blocks + (poolOf p).coins.length = p.blocks.val + p.coins.val.length := by simp [poolOf]
      rw [ed'] at sh
      generalize hd : depth (p.blocks.val + p.coins.val.length) = d at sh
      have d1 : p.blocks.val + p.coins.val.length ≤ 2 ^ d := hd ▸ Nat.le_pow_clog (by norm_num) _
      have d2 : d ≤ 27 := hd ▸ (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
      step with path_spec p.tree sh i8 (by omega) as ⟨v4, e4, l4⟩
      have l3 : o3.val.length < 2 ^ 14 := by rw [e3]; simp; omega
      step with put_digests_spec hw o3 v4.deref (by simp [show v4.val.length = d from l4]; omega) as ⟨o4, e5⟩
      have flat (x : List (Std.Array U8 64#usize)) : (strs x).flatten.length = 64 * x.length := by
        induction x with
        | nil => rfl
        | cons a x ih => simp only [strs, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢; simp [ih]; omega
      have l5 : o4.val.length < 2 ^ 15 := by
        rw [len, e5, List.length_append, ← len, flat, deref_val, show v4.val.length = d from l4]; omega
      step as ⟨a4, ha4⟩
      obtain rfl : a4 = a2 := by rw [ha4, ha2]
      step as ⟨s13, hs13⟩
      subst hs13
      step with extend_spec o4 a4.to_slice (by simp; omega) as ⟨o5, e6⟩
      step with path_spec p.tree sh b (by omega) as ⟨v5, e7, l7⟩
      have l6 : o5.val.length < 2 ^ 16 := by rw [e6]; simp; omega
      step with put_digests_spec hw o5 v5.deref (by simp [show v5.val.length = d from l7]; omega) as ⟨o6, e8⟩
      have l8 : o6.val.length < 2 ^ 17 := by
        rw [len, e8, List.length_append, ← len, flat, deref_val, show v5.val.length = d from l7]; omega
      step as ⟨i10, hi10⟩
      step as ⟨a5, ha5⟩
      step as ⟨s15, hs15⟩
      subst hs15
      step with extend_spec o6 a5.to_slice (by simp; omega) as ⟨o7, e9⟩
      step with extend_spec o7 proof.deref (by rw [e9]; simp; omega) as ⟨o8, e10⟩
      have e11 : bytes a5.val = le 4 π.length := by
        rw [ha5]
        refine (toLE_bytes 4 i10.bv).trans ?_
        have : i10.bv.toNat = proof.val.length := by
          rw [hi10]; refine (UScalar.cast_val_eq ..).trans ?_
          simp only [UScalarTy.numBits, vec_len_val]; omega
        rw [this, ← hm2, bytes_length]
      refine ⟨?_, rfl, wl⟩
      simp only [text] at *
      simp only [e10, e9, e6, e3, bytes_append, e8, e5, e2, e1, eo0, deref_val, to_slice_val, e11, hm2, e4, e7, hm.2, es, hi8,
        ofFn_fourOf]
      rfl

end Refine.Glaze
