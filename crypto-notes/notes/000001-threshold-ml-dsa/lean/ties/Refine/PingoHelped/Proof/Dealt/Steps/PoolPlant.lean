import Refine.PingoHelped.Proof.Dealt.Steps.PoolRoot
/-! # Roots on dealt masks -/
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

section
variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live} {p : dealt.session.Pool} (c : Ctx key S O live p.layout)
include c

theorem plant_blocks (hk : p.key.val = key) (pid : Digest) (fresh) (s : Bytes) :
    Runs (dealt.session.Pool.plant_loop0 ⟨0#usize, p.layout.blocks⟩ p.key p.layout.blocks p.layout.attempts p.stage pid fresh (.new _)
      (alloc.vec.Vec.with_capacity session.block.Block p.layout.blocks))
      ((List.range S.blocks).mapM (rootOf S O (bytes pid.val) (bytes fresh.val)) s).run fun r y => ∃ zs, y = .ok (zs, s) ∧ zs.length = S.blocks ∧
        bytes r.1.val = (zs.map (·.1)).flatten ∧ r.1.val.length = 64 * S.blocks ∧ r.2.length = S.blocks ∧
        ∀ b, ∀ u ∈ r.2.val[b]?, ∀ tr, BlockIs S O (bytes pid.val) tr b u (zs.map (·.2))[b]! := by
  have mx := c.words.max
  have bl := c.layout.2.2.1
  have b1 := c.layout.1
  unfold dealt.session.Pool.plant_loop0
  rw [← b1]
  refine mapM_loop _ _ (fun zs s' (x : alloc.vec.Vec U8 × alloc.vec.Vec session.block.Block) => s' = s ∧
    bytes x.1.val = (zs.map (·.1)).flatten ∧ x.1.val.length = 64 * zs.length ∧ x.2.val.length = zs.length ∧
    ∀ b, ∀ u ∈ x.2.val[b]?, ∀ tr, BlockIs S O (bytes pid.val) tr b u (zs.map (·.2))[b]!) _ _ _ _
    ⟨rfl, rfl, rfl, rfl, fun b u hu => by cases hu⟩ ?_ ?_
  · rintro k it it' ⟨o1, bs⟩ zs s' hk' e zl ⟨rfl, g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [dealt.session.Pool.plant_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have rr := root_runs (p := ⟨p.key, ⟨p.layout.blocks, p.layout.attempts⟩, p.stage⟩) c hk pid k fresh o1 (by show o1.val.length < _; omega) s'
    rcases hy : (rootOf S O (bytes pid.val) (bytes fresh.val) k.val s').run with _ | y <;> rw [hy] at rr
    · rw [show dealt.session.Pool.root _ pid k fresh o1 = div from rr]; show _ = _; simp
    refine Runs.step (spec_mono rr ?_)
    rintro ⟨u, o2⟩ ⟨z, rfl, f1, f2, f3⟩
    dsimp only at f1 f3
    refine Runs.some ?_
    simp only [uncurry_apply_pair]
    step as ⟨bs1, hb⟩
    have lo := congrArg List.length f1
    rw [List.length_append, bytes_length, bytes_length] at lo
    refine ⟨_, rfl, by simp [f1, g1], by rw [List.length_append, List.length_singleton]; dsimp only; omega, by simp [hb, g3], fun b w hw tr => ?_⟩
    rw [hb] at hw
    rcases lt_or_ge b bs.val.length with q | q
    · rw [List.getElem?_append_left q] at hw
      have := g4 b w hw tr
      rwa [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega), ← getElem!_pos (zs.map (·.2)) b (by simp; omega)]
    · have : b = bs.val.length := by have := (List.getElem?_eq_some_iff.1 hw).1; simp at this; omega
      subst this
      rw [List.getElem?_concat_length] at hw
      cases hw
      rw [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      simpa [g3, zl] using f3 tr
  · rintro it it' ⟨o1, bs⟩ zs s' e zl ⟨rfl, g1, g2, g3, g4⟩
    simp only [dealt.session.Pool.plant_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, zs, rfl, zl, g1, zl ▸ g2, g3.trans zl, g4⟩

theorem plant_values (out : alloc.vec.Vec U8) (v : alloc.vec.Vec fp.Fp) (w) (hv : AreFp v.val w) (h1 : out.val.length < 2 ^ 40) (h2 : w.length < 2 ^ 40) :
    dealt.session.Pool.plant_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ out v ⦃ r => bytes r.val = bytes out.val ++ w.flatMap putFp ⦄ := by
  have lv := hv.length_eq
  unfold dealt.session.Pool.plant_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ (w.take k).flatMap putFp) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have kl : k.val < w.length := by simpa [lv] using hk
    have lr : r.val.length = out.val.length + 10 * k.val := by
      simpa [List.length_flatMap, putFp, kl.le, Nat.mul_comm] using congrArg List.length hr
    simp only [dealt.session.Pool.plant_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    have ia : IsFp a w[k.val] := ha ▸ hv.at (by omega)
    refine spec_bind (((residue_calls c.words).1 a a _ _ ia ia).2.2.2.2.2 r (by show r.val.length < _; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, hr, List.take_succ_eq_append_getElem kl, List.flatMap_append, List.append_assoc]; simp
  · intro it it' r e hr
    simp only [dealt.session.Pool.plant_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lv])] at hr⟩

theorem plant_ahead (n : Usize) : dealt.session.Pool.plant_loop2 ⟨0#usize, n⟩ (alloc.vec.Vec.with_capacity _ n) ⦃ r => r.val = .replicate n.val (.new _) ⦄ := by
  have mx := c.words.max
  unfold dealt.session.Pool.plant_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec deal.Drafts)) => r.val = .replicate k (.new _)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' r hk e hr
    have : r.val.length = k.val := by simp [hr]
    simp only [dealt.session.Pool.plant_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, hr, List.replicate_succ']⟩
  · intro it it' r e hr
    simp only [dealt.session.Pool.plant_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem plant_runs (hk : p.key.val = key) (pid : Digest) (a : engine.Passed) (x) (ha : IsPassed (S.blocks, S.size) a x) (fresh opening) (m : Bytes) :
    Runs (dealt.session.Pool.plant p pid a fresh opening) (S.plant O (bytes pid.val) x (bytes fresh.val) (bytes opening.val) m).run fun r y =>
      ∃ v, y = .ok v ∧ bytes r.1.val = v.1.1 ∧ Stands S O live key r.2 v.1.2 := by
  have mx := c.words.max
  have bl := c.layout.2.2.1
  have b1 := c.layout.1
  have jT := c.isKey.place.2.1
  have pl : S.pooled = 288 + 13 * S.blocks := rfl
  unfold dealt.session.Pool.plant Signer.plant
  simp only [arc_deref, bind_tc_ok, hk, run_bind, run_ends]
  refine Runs.step (spec_mono (party_spec c) fun me hp => ?_)
  refine Runs.step (spec_mono (pool_draws_spec c pid 10#u8 opening) fun dr hdr => ?_)
  refine Runs.step (spec_mono (Glaze.key_spec dr hdr) ?_)
  rintro ⟨s, d'⟩ ⟨hs, -⟩
  have es : bytes s.val = read (S.draws' (bytes pid.val) 10 (bytes opening.val)) 0 32 := hs
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, ← es]
  refine Runs.bind (plant_blocks c hk pid fresh m) ?_
  rintro ⟨o, bs⟩ y - ⟨zs, rfl, zl, g1, g2, g3, g4⟩
  dsimp only at g1 g2 g3 g4
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono ((names' c.words _ _ _ c.isKey.group c.layout).2.2.2.2.2.2.2.1 pid me me (by omega)).1 fun d hd => ?_)
  rw [hp] at hd
  have mk := c.meets.make d _ hd c.isKey.group.plan.2.1.symm c.isKey.place.1.symm
  rcases hz : O.make (S.poolDeal (bytes pid.val) S.j) with _ | z <;> rw [hz] at mk
  · rw [show deal.Deal.make d key.groups = div from mk]; show _ = _; simp
  refine Runs.step (spec_mono mk fun made hm => ?_)
  obtain ⟨m1, m2, m3, m4, -, m6, m7, m8, -⟩ := hm
  replace m7 : z.zero.length = S.pooled := m7
  replace m8 : z.own.length = S.pooled := m8
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, run_pure]
  refine Runs.some (spec_bind (mask_pool_spec c hk a x ha made z.zero m3 m7) fun mv hv => ?_)
  generalize hW : List.zipWith (· - ·) ((List.ofFn fun t => (S.κ t : Fp)) ++ (x.own.drop S.first).map Nat.cast) z.zero = W at hv ⊢
  have lW : W.length = S.pooled := by
    rw [← hW, List.length_zipWith, List.length_append, List.length_ofFn, List.length_map, List.length_drop, ha.2.2.2.2.2.1, m7, Signer.first]
    dsimp only; omega
  step as ⟨o1, h1⟩
  have l1 : o1.val.length = 64 * S.blocks + 64 := by rw [h1]; simp [g2]
  refine spec_bind (plant_values c o1 mv W hv (by omega) (by omega)) fun o2 h2 => ?_
  have l2 : o2.val.length = 64 * S.blocks + 64 + 10 * S.pooled := by
    simpa [List.length_flatMap, putFp, l1, lW, Nat.mul_comm] using congrArg List.length h2
  rw [Nm.full_index, bind_tc_ok]
  refine spec_bind (hashes' c.words pid pid s.to_slice s.to_slice me (alloc.vec.Vec.deref (.new _)) (by simp [Short]) (by simp [Short])
    (by simp)).2.2.1 fun g hg => ?_
  step as ⟨g', hg'⟩
  step as ⟨o3, h3⟩
  have l3 : o3.val.length = S.rootedLength := by rw [h3]; simp [l2, Group.rootedLength]
  have e3 : bytes o3.val = (zs.map (·.1)).flatten ++ z.root ++ W.flatMap putFp ++ sealed (bytes pid.val) S.j (bytes s.val) := by
    rw [h3, bytes_append, h2, h1, bytes_append, g1, to_slice_val, to_slice_val, m2, hg', hg, hp, to_slice_val]
  step
  rw [vec_clone, bind_tc_ok]
  refine spec_bind (unmask_spec c _ _ W z.own (by rw [deref_val]; exact hv) (by rw [deref_val]; exact m4) (by omega)) fun pv hpv => ?_
  have ll : made.listing.val.length < 2 ^ 40 := by rwa [← m1, bytes_length] at m6
  have : S.rootedLength < 2 ^ 40 := by unfold Group.rootedLength; omega
  have : o3.val.length + (alloc.vec.Vec.deref made.listing).val.length ≤ Usize.max := by rw [deref_val]; omega
  step as ⟨o4, h4⟩
  refine spec_bind (plant_ahead c _) fun ah hah => (spec_ok _).2 ⟨_, rfl, by rw [h4, bytes_append, e3, deref_val, m1], hk, c.layout,
    fun tr => ⟨rfl, ha, by simp [owned, alloc.slice.Slice.into_vec, e3], rfl, fun _ h => by rw [List.mem_singleton.1 h, ← e3, bytes_length, l3], by
      simpa [alloc.slice.Slice.into_vec] using hpv, rfl, by simp [added, lW, m8], g3, by simp [zl], by show ah.val.length = _; simp [hah, b1],
      List.length_replicate, fun b hb => ⟨fun u hu => g4 b u hu tr, .inr fun w hw => ?_⟩⟩, rfl⟩
  dsimp only at hw ⊢
  rw [hah] at hw
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hw
  rw [getElem!_pos _ _ (by simpa using hb), List.getElem_replicate, List.getElem_replicate]
  rfl

theorem roots_step {s} (h : Stands S O live key p s) (x : Slice U8) (u v) :
    Runs (dealt.session.Pool.roots p x u v) (Signer.pooling (S.roots O (bytes u.val) (bytes v.val)) (bytes x.val) s) (Gave (Stands S O live key)) := by
  obtain ⟨hk, hl, this⟩ := h
  have en : Stands S O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  unfold dealt.session.Pool.roots
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact gave_err en _ | skip
  rename_i pid e' _ _
  obtain ⟨rfl, rfl, lv⟩ := this
  simp only [c.meets.last, bind_tc_ok, Signer.pooling, Signer.roots, run_bind, run_need, arc_deref, hk, parts_eq]
  cases hv : O.last e'
  · simp only [Bool.false_eq_true, if_false]; exact gave_err en _
  simp only [if_true, Option.bind_eq_bind, Option.bind_some, run_get, run_ends]
  have st := c.meets.step e' _ x (Array.repeat 32#usize 0#u8) lv
  rw [show bytes (Array.repeat 32#usize 0#u8).val = .replicate 32 0 by decide] at st
  rcases hy : O.step e' (bytes x.val) (.replicate 32 0) with _ | y <;> rw [hy] at st
  · rw [show Engine.step e' ⟨key.group.val.d, key.groups⟩ x _ = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st fun r hr => ?_)
    rcases r with (⟨e2, out⟩ | cs) | a <;> rcases y with a' | (y | y) <;> first | exact hr.elim | skip
    · rw [branch_ok, bind_tc_ok]; exact gave_err en _
    · rw [branch_ok, bind_tc_ok]
      refine Runs.map (plant_runs (p := { p with stage := .Ended }) c hk pid cs y hr u v (bytes x.val)) ?_
      rintro ⟨o, q⟩ _ - ⟨w, rfl, h1, h2⟩
      exact (spec_ok _).2 ⟨h1, h2⟩
    · cases (show a = a' from hr)
      rw [branch_err, bind_tc_ok]
      simp only [residual_err, bind_tc_ok]
      exact gave_err en _
end

theorem roots : Roots := fun hw _ _ _ _ _ _ x hk hm h u v => roots_step ⟨hw, hk, hm, h.2.1⟩ h x u v

end Refine.PingoHelped.Dealt
