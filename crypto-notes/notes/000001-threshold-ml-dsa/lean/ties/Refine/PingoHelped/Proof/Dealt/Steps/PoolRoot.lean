import Refine.PingoHelped.Proof.Dealt.Steps.PoolOpen
import Refine.Pingo.Proof.Steps.Roots.Tree
import Refine.PingoHelped.Proof.Steps.Roots.Kappa
/-! # The root of a block and the masked values of a pool -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt ControlFlow
open dealt.engine (Engine)

/-- One more value, at its place in two lists. -/
theorem AreFp.step {v : List fp.Fp} {x y : List Fp} {k : ℕ} {a} (h : AreFp v ((List.zipWith (· - ·) x y).take k)) (hx : k < x.length) (hy : k < y.length)
    (ha : IsFp a (x[k] - y[k])) : AreFp (v ++ [a]) ((List.zipWith (· - ·) x y).take (k + 1)) := by
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_zipWith]
  exact List.rel_append h (.cons ha .nil)
theorem AreFp.at {v : List fp.Fp} {y : List Fp} (h : AreFp v y) {k : ℕ} (hk : k < v.length) : IsFp v[k] (y[k]'(h.length_eq ▸ hk)) :=
  List.Forall₂.get h hk _
theorem AreFp.short {v : List fp.Fp} {z : List Fp} {k : ℕ} (h : AreFp v (z.take k)) : v.length ≤ k := by
  rw [h.length_eq]; exact List.length_take_le ..

theorem masked_leaf_spec [glaze_helped.Ext] (hw : Words64) (f : attempt.Fixed) (zero : Slice fp.Fp) (z) (hz : AreFp zero.val z) (hl : 259 ≤ z.length) :
    relation.masked_leaf f zero ⦃ r => AreFp r.val.val (List.zipWith (· - ·) (Signer.leafValues f) z) ⦄ := by
  obtain ⟨ar, sm, sg, -⟩ := residue_calls hw
  have m := hw.max
  have lz := hz.length_eq
  have la : f.base.a.val.length = 257 := by simp
  have lu : f.u.val.length = 2 := by simp
  have ll : (Signer.leafValues f).length = 259 := by simp [Signer.leafValues, ints, nats]
  have dim : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  have atU : relation.at.U.val = 257 := by simp [relation.at.U]
  unfold relation.masked_leaf relation.masked_leaf_loop
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, lift]
  refine spec_bind (Pₘ := fun r : attempt.Fixed × zeroize.Zeroizing (alloc.vec.Vec fp.Fp) => r.1 = f ∧
    AreFp r.2.val.val ((List.zipWith (· - ·) (Signer.leafValues f) z).take 257)) ?_ ?_
  · refine index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec fp.Fp)) => AreFp v.val.val ((List.zipWith (· - ·) (Signer.leafValues f) z).take k))
      _ _ _ _ (by simp) .nil ?_ ?_
    · intro k it it' v hk e hv
      have := hv.short
      simp only [relation.masked_leaf_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, lift]
      step as ⟨a, ha⟩
      have ea : (IScalar.cast .I128 a).val = a.val := by simp
      refine spec_bind (sg _ (by rw [ea]; have := a.hBounds; rw [abs_lt]; scalar_tac)) fun u hu => ?_
      step as ⟨w, hw'⟩
      refine spec_bind (ar u w _ _ hu (hw' ▸ hz.at (by omega))).2.1 fun d hd => ?_
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho]
      refine hv.step (by omega) (by omega) ?_
      rwa [show (Signer.leafValues f)[k.val] = ((IScalar.cast .I128 a).val : Fp) by
        rw [ea, ha]; simp only [Signer.leafValues]; rw [List.getElem_append_left (by simp [ints]; omega)]; simp [ints]]
    · intro it it' v e hv
      simp only [relation.masked_leaf_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, dim ▸ hv⟩
  rintro ⟨f', v⟩ ⟨ef, hv⟩
  dsimp only at ef hv
  subst f'
  have := hv.short
  have un (t : ℕ) (ht : t < 2) : (Signer.leafValues f)[257 + t] = (((f.u.val[t]).val : ℕ) : Fp) := by
    simp only [Signer.leafValues]; rw [List.getElem_append_right (by simp [ints])]; simp [ints, nats]
  simp only [uncurry_apply_pair]
  step as ⟨a, ha⟩
  refine spec_bind (sm _) fun u hu => ?_
  step as ⟨w, hw'⟩
  refine spec_bind (ar u w _ _ hu (hw' ▸ hz.at (by omega))).2.1 fun d hd => ?_
  step as ⟨o, ho⟩
  have h1 : AreFp o.val ((List.zipWith (· - ·) (Signer.leafValues f) z).take 258) := by
    rw [ho]; refine hv.step (by omega) (by omega) ?_
    rw [show (Signer.leafValues f)[257] = _ from un 0 (by omega)]
    simpa [ha, atU] using hd
  have := h1.short
  step as ⟨a', ha'⟩
  refine spec_bind (sm _) fun u' hu' => ?_
  step as ⟨i, hi⟩
  step as ⟨w', hw''⟩
  refine spec_bind (ar u' w' _ _ hu' (hw'' ▸ hz.at (by omega))).2.1 fun d' hd' => ?_
  step as ⟨o', ho'⟩
  have h2 : AreFp o'.val ((List.zipWith (· - ·) (Signer.leafValues f) z).take 259) := by
    rw [ho']; refine h1.step (by omega) (by omega) ?_
    rw [show (Signer.leafValues f)[258] = _ from un 1 (by omega)]
    simpa [ha', hi, atU] using hd'
  rwa [List.take_of_length_le (by simp; omega)] at h2

variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live} {p : dealt.session.Pool} (c : Ctx key S O live p.layout) (hk : p.key.val = key)
include c hk

/-- The step of Roots on block b. -/
def rootOf (S : Signer) (O : Outside) (pid fresh : Bytes) (b : ℕ) : P (Bytes × Block) := do
  let nm := input pid [b, S.j]
  let made ← ends (O.make (S.blockDeal pid b S.j))
  let seed := read (S.draws pid b 3 fresh) 0 32
  let leaves := (← ends (S.fixes O pid b seed)).mapIdx fun k x => fix 64 (leafOf nm k x.2 (List.zipWith (· - ·) (Signer.leafValues x.1) made.zero))
  pure (blockRoot nm (List.ofFn (sure (Common.fixed (fun _ => ()) (tree (nodeOf nm) (leavesAt leaves S.depth) S.depth 1)))) made.root,
    Block.rooted ⟨seed, made, leaves⟩)

theorem root_runs (pid : Digest) (b : Usize) (fresh) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 60) (m : Bytes) :
    Runs (dealt.session.Pool.root p pid b fresh out) (rootOf S O (bytes pid.val) (bytes fresh.val) b.val m).run fun r y => ∃ v, y = .ok (v, m) ∧
      bytes r.2.val = bytes out.val ++ v.1 ∧ v.1.length = 64 ∧ ∀ tr, BlockIs S O (bytes pid.val) tr b.val r.1 v.2 := by
  have mx := c.words.max
  have sz := c.layout.2.2.2.1
  have at' := c.layout.2.1
  have jT := c.isKey.place.2.1
  unfold dealt.session.Pool.root rootOf
  simp only [arc_deref, bind_tc_ok, hk, lift, run_bind, run_ends]
  refine Runs.step (spec_mono (party_spec c) fun me hp => ?_)
  refine Runs.step (spec_mono (input_spec c.words pid _ (by simp)) fun u hu => ?_)
  have eu : bytes u.val = input (bytes pid.val) [b.val, S.j] := by rw [hu, ← hp]; simp [nats]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  refine Runs.step (spec_mono ((names' c.words _ _ _ c.isKey.group c.layout).2.2.2.2.2.2.2.1 pid b me (by omega)).2.2 fun d hd => ?_)
  rw [hp] at hd
  have mk := c.meets.make d _ hd c.isKey.group.plan.2.1.symm c.isKey.place.1.symm
  rcases hz : O.make (S.blockDeal (bytes pid.val) b.val S.j) with _ | z <;> rw [hz] at mk
  · rw [show deal.Deal.make d key.groups = div from mk]; show _ = _; simp
  refine Runs.step (spec_mono mk fun made hm => ?_)
  have lz : 259 ≤ z.zero.length := by rw [hm.2.2.2.2.2.2.1]; unfold Group.blockDeal; dsimp only; split <;> omega
  refine Runs.step (spec_mono (draws_spec c pid b 3#u8 fresh) fun dr hdr => ?_)
  refine Runs.step (spec_mono (Glaze.key_spec dr hdr) ?_)
  rintro ⟨seed, d'⟩ ⟨hseed, -⟩
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Option.map_some,
    Option.bind_eq_bind, Option.bind_some]
  have fx := fix_runs c pid b seed p.layout.attempts at'
  have es : bytes seed.val = read (S.draws (bytes pid.val) b.val 3 (bytes fresh.val)) 0 32 := hseed
  rw [← es]
  rcases hy : S.fixes O (bytes pid.val) b.val (bytes seed.val) with _ | y <;> rw [hy] at fx
  · rw [show dealt.session.fix key pid b seed p.layout.attempts = div from fx]; show _ = _; simp
  refine Runs.step (spec_mono fx ?_)
  rintro ⟨fixed, salts⟩ ⟨f1, f2, f3, f4⟩
  dsimp only at f1 f2
  simp only [uncurry_apply_pair, Option.map_some, Option.bind_some, run_pure]
  set L := y.mapIdx fun k x => fix 64 (leafOf (input (bytes pid.val) [b.val, S.j]) k x.2 (List.zipWith (· - ·) (Signer.leafValues x.1) z.zero)) with hL
  have lL : L.length = S.size := by rw [hL, List.length_mapIdx, f3]
  have lf : fixed.val.length = S.size := by rw [f1, List.length_map, f3]
  have ls : salts.val.val.length = S.size := by simpa [f3] using congrArg List.length f2
  refine Runs.some (spec_bind (Pₘ := fun r : deal.Made × alloc.vec.Vec Digest => r.1 = made ∧ r.2.val.map Pingo.dig = L) ?_ ?_)
  · unfold dealt.session.Pool.root_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Digest) => v.val.map Pingo.dig = L.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' v hk' e hv
      have kl : k.val < S.size := by omega
      have vl : v.val.length = k.val := by simpa [lL, kl.le] using congrArg List.length hv
      simp only [dealt.session.Pool.root_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
      step as ⟨f, h2⟩
      have e2 : f = (y[k.val]'(by omega)).1 := by
        have := List.getElem_of_eq f1 (i := k.val) (by omega)
        simpa [h2] using this
      refine spec_bind (masked_leaf_spec c.words f _ z.zero (by rw [deref_val]; exact hm.2.2.1) lz) fun w hw => ?_
      step as ⟨salt, h1⟩
      have e1 : bytes salt.val = (y[k.val]'(by omega)).2 := by
        have := List.getElem_of_eq f2 (i := k.val) (by simpa [ls] using kl)
        simpa [h1] using this
      have wl : w.val.val.length ≤ 259 := by rw [hw.length_eq]; simp [Signer.leafValues, ints, nats]
      refine spec_bind ((hashes' c.words pid pid (alloc.vec.Vec.deref u) (alloc.vec.Vec.deref u) k (alloc.vec.Vec.deref (.new _)) (by simp [Short, lu]) (by simp [Short, lu])
        (by simp)).1 salt (alloc.vec.Vec.deref w.val) _ (by rw [deref_val]; exact hw) (by simp; omega)) fun g hg => ?_
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← hv, hv1, List.map_append, List.map_singleton]
      simp only [hL, List.getElem_mapIdx]
      rw [Pingo.dig, Rust.fixed, hg, deref_val, eu, e1, e2]
    · intro it it' v e hv
      simp only [dealt.session.Pool.root_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by omega)] at hv⟩
  rintro ⟨made', lv⟩ ⟨em, hv⟩
  dsimp only at em hv
  subst made'
  have ll : lv.val.length = S.size := by simpa [lL] using congrArg List.length hv
  simp only [uncurry_apply_pair]
  step
  step with build_spec (laws c.words) c.words (alloc.vec.Vec.deref u) (by simp [Short, lu]) (alloc.vec.Vec.deref lv) (by simp [ll]; omega) as ⟨nodes, hn'⟩
  rw [deref_val, deref_val, eu, hv] at hn'
  have n2 : 1 < nodes.val.length := by have := hn'.1; have := Nat.two_pow_pos (Nat.clog 2 L.length); omega
  step as ⟨r, hr⟩
  refine spec_bind (hashes' c.words r made.root (alloc.vec.Vec.deref u) (alloc.vec.Vec.deref u) b (alloc.vec.Vec.deref (.new _)) (by simp [Short, lu]) (by simp [Short, lu])
    (by simp)).2.1 fun g hg => ?_
  step as ⟨g', hg'⟩
  step as ⟨o, ho'⟩
  have top : sure (Common.fixed (fun _ => ()) (tree (nodeOf (input (bytes pid.val) [b.val, S.j])) (leavesAt L S.depth) S.depth 1)) = Pingo.dig r := by
    have := hn'.2 _ le_rfl 1 (by simp) (by simp)
    rw [lL, getElem!_pos nodes.val 1 n2, ← hr] at this
    exact sure_of (by rw [Signer.depth, this]; rfl)
  refine ⟨_, rfl, ?_, by simp [blockRoot, digest, Mldsa.read], fun _ => ⟨rfl, hm, lL, hn'⟩⟩
  rw [ho', bytes_append, top, Pingo.dig, ofFn_fixed _ _ (by simp), to_slice_val, hg', hg, deref_val, eu, hm.2.1]

theorem mask_pool_spec (a : engine.Passed) (x) (ha : IsPassed (S.blocks, S.size) a x) (made : deal.Made) (z : List Fp) (hz : AreFp made.zero.val z)
    (lz : z.length = S.pooled) : dealt.session.Pool.mask_pool p a made ⦃ r =>
      AreFp r.val (List.zipWith (· - ·) ((List.ofFn fun t => (S.κ t : Fp)) ++ (x.own.drop S.first).map Nat.cast) z) ⦄ := by
  obtain ⟨ar, sm, sg, -⟩ := residue_calls c.words
  have m := c.words.max
  have bl := c.layout.2.2.1
  obtain ⟨-, -, h3, -, -, h6, -⟩ := ha
  have lo : a.own.val.length = S.first + (S.twins + 160) := by
    have := congrArg List.length h3
    rw [nats_length, h6] at this
    rw [this, Signer.first, Group.twins]; ring
  have lm := hz.length_eq
  have pl : S.pooled = 128 + (S.twins + 160) := by unfold Group.pooled; omega
  have tw : S.twins = 13 * S.blocks := rfl
  have kp := KAPPA_val
  unfold dealt.session.Pool.mask_pool dealt.session.Pool.twins
  simp only [arc_deref, bind_tc_ok, hk, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, to_vec_eq]
  refine spec_bind (kappa_half_spec _ _ c.isKey.turn.2.1) fun κ hκ => ?_
  rw [show (List.ofFn fun t => (S.κ t : Fp)) = κ.val.map fun v => (v.val : Fp) by
    rw [show (List.ofFn fun t => (S.κ t : Fp)) = (List.ofFn S.κ).map Int.cast from (List.map_ofFn ..).symm, ← show _ = List.ofFn S.κ from hκ]; simp [ints]]
  set X := (κ.val.map fun v => (v.val : Fp)) ++ (x.own.drop S.first).map Nat.cast with hX
  have lX : X.length = S.pooled := by rw [hX, ← h3]; simp [nats]; omega
  refine spec_bind (first_twin_spec c) fun i hi => ?_
  step as ⟨s, hs1, hs2⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec fp.Fp => AreFp v.val ((List.zipWith (· - ·) X z).take 128)) ?_ fun v hv => ?_
  · unfold dealt.session.Pool.mask_pool_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec fp.Fp) => AreFp v.val ((List.zipWith (· - ·) X z).take k)) _ _ _ _ (by simp) .nil ?_ ?_
    · intro k it it' v hk' e hv
      have := hv.short
      simp only [dealt.session.Pool.mask_pool_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, lift]
      step as ⟨y, hy⟩
      have ea : (IScalar.cast .I128 y).val = y.val := by simp
      refine spec_bind (sg _ (by rw [ea]; have := y.hBounds; rw [abs_lt]; scalar_tac)) fun u hu => ?_
      step as ⟨w, hw'⟩
      refine spec_bind (ar u w _ _ hu (hw' ▸ hz.at (by omega))).2.1 fun d hd => ?_
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho]
      refine hv.step (by omega) (by omega) ?_
      rwa [show X[k.val] = ((IScalar.cast .I128 y).val : Fp) by
        rw [ea, hy]; simp only [hX]; rw [List.getElem_append_left (by simp; omega)]; simp]
    · intro it it' v e hv
      simp only [dealt.session.Pool.mask_pool_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, kp ▸ hv⟩
  have ls : s.val.length = S.twins + 160 := by rw [hs1]; simp; omega
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec fp.Fp => AreFp v.val (List.zipWith (· - ·) X z)) ?_ fun v hv => ?_
  · unfold dealt.session.Pool.mask_pool_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec fp.Fp) => AreFp v.val ((List.zipWith (· - ·) X z).take (128 + k))) _ _ _ _ (by simp) hv ?_ ?_
    · intro k it it' v hk' e hv
      have := hv.short
      have kl : k.val < S.twins + 160 := by simpa [ls] using hk'
      simp only [dealt.session.Pool.mask_pool_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, lift]
      step as ⟨y, hy⟩
      refine spec_bind (sm _) fun u hu => ?_
      step as ⟨n, hn⟩
      step as ⟨w, hw'⟩
      refine spec_bind (ar u w _ _ hu (hw' ▸ hz.at (by omega))).2.1 fun d hd => ?_
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, ← Nat.add_assoc]
      refine hv.step (by omega) (by omega) ?_
      rw [show X[128 + k.val] = ((y.val : ℕ) : Fp) by
        simp only [hX]; rw [List.getElem_append_right (by simp)]; simp [← h3, nats, hy, hs1, hi]]
      simpa [hn, kp] using hd
    · intro it it' v e hv
      simp only [dealt.session.Pool.mask_pool_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls]; omega)] at hv⟩
  step
  exact hv

end Refine.PingoHelped.Dealt
