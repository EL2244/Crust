import Refine.StatelessKeygen.Proof.EngineProofGather
import Refine.StatelessKeygen.Proof.EngineProofChain
import Refine.StatelessKeygen.Proof.EngineProofEnds
/-! # The proof of a prover, and the ends of a proof -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP Halving Finset
open Refine.Stateless (Gives)

theorem ends_loop_spec (a : Std.Array extension.Fq16 3#usize) (hide : alloc.vec.Vec extension.Fq16) (la : AllLow a.val)
    (lh : AllLow hide.val) (nh : hide.val.length = 3) : engine.ends_loop ⟨0#usize, 3#usize⟩ a hide ⦃ o =>
      AllLow o.val ∧ o.val.map elem = List.zipWith (· + ·) (a.val.map elem) (hide.val.map elem) ⦄ := by
  unfold engine.ends_loop
  refine spec_mono (fill_loop _ (fun j x => Low x.val ∧ elem x = elem a.val[j]! + elem hide.val[j]!) _ _ a (by simp) (by simp)
    ?_ ?_) ?_
  · intro i it it' x _ hi e _ same
    have hi' : i.val < 3 := by simpa using hi
    unfold engine.ends_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨f1, ef1⟩
    have a1 : f = a.val[i.val]! := by rw [← same _ (.inr le_rfl), ef, getElem!_pos]
    have l1 : Low f.val := by rw [a1, getElem!_pos a.val _ (by simpa using hi')]; exact la _ (List.getElem_mem _)
    step with fq_add_spec f f1 l1 (lh.at _ ef1) as ⟨f2, l2, e2⟩
    step as ⟨f3, e3⟩
    step as ⟨y, ey⟩
    exact ⟨f2, l2, by rw [e2, a1, ef1, getElem!_pos hide.val], by rw [ey, e3]⟩
  · intro it it' x e
    unfold engine.ends_loop.body
    simp [e]
  · rintro o ⟨h, -⟩
    have lo : o.val.length = 3 := by simp
    have l3 : a.val.length = 3 := by simp
    refine ⟨fun x hx => ?_, List.ext_getElem (by simp [nh]) fun j h1 h2 => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := (h j (by simp) (by simpa using hj)).1
      rwa [getElem!_pos o.val j hj] at this
    · have hj : j < 3 := by simpa using h1
      have := (h j (by simp) (by simpa using hj)).2
      rw [getElem!_pos o.val j (by omega), getElem!_pos a.val j (by omega), getElem!_pos hide.val j (by omega)] at this
      simpa using this

variable [Outside] {C : Calls} (law : Laws C)
include law

theorem sumcheck_loop_spec (c : Usize) (cl : engine.Claims) (mask : alloc.vec.Vec extension.Fq16) (l0 : Std.Array U8 64#usize)
    (r0 : alloc.vec.Vec extension.Fq16) {M : ℕ → K} {X Y : List K} {n : ℕ} (ec' : c.val = n) (hn : n ≤ 14) (hr : r0.val = [])
    (hp : IsPair cl X Y) (hX : X.length = 2 ^ n) (lm : AllLow mask.val) (em : mask.val.map elem = first (2 * n + 4) M) :
    engine.sumcheck_loop ⟨0#usize, c⟩ cl mask l0 r0 ⦃ d r =>
      ∃ X' Y' link, IsPair d X' Y' ∧ X'.length = 1 ∧ AllLow r.val ∧ r.val.length = 2 * n ∧
        r.val.map elem ++ C.publish M 0 n link X' Y' = C.publish M n 0 (bytes l0.val) X Y ⦄ := by
  have big := usize_big
  have ml : mask.val.length = 2 * n + 4 := by simpa using congrArg List.length em
  unfold engine.sumcheck_loop
  refine index_loop _ (fun j (x : engine.Claims × Std.Array U8 64#usize × alloc.vec.Vec extension.Fq16) =>
    ∃ X' Y', IsPair x.1 X' Y' ∧ X'.length = 2 ^ (n - j) ∧ AllLow x.2.2.val ∧ x.2.2.val.length = 2 * j ∧
      x.2.2.val.map elem ++ C.publish M (n - j) j (bytes x.2.1.val) X' Y' = C.publish M n 0 (bytes l0.val) X Y)
    _ _ _ _ (by simp) ⟨X, Y, hp, by simpa using hX, by simp [hr, AllLow],
      by simp [hr], by simp [hr]⟩ ?_ ?_
  · rintro j it it' ⟨d, l, r⟩ hj e ⟨X', Y', hd, lX, lr, nr, er⟩
    dsimp only at hd lr nr er
    unfold engine.sumcheck_loop.body
    simp only [e, bind_tc_ok]
    step with level_spec d hd as ⟨a0, a2, la0, la2, ea0, ea2⟩
    step as ⟨i, ei⟩
    step as ⟨f, ef⟩
    step with fq_sub_spec a0 f la0 (lm.at _ ef) as ⟨f1, lf1, ef1⟩
    step as ⟨f2, ef2⟩
    step as ⟨r1, er1⟩
    step as ⟨i1', ei1⟩
    step as ⟨i2', ei2⟩
    step as ⟨f3, ef3⟩
    step with fq_sub_spec a2 f3 la2 (lm.at _ ef3) as ⟨f4, lf4, ef4⟩
    step as ⟨f5, ef5⟩
    have : r1.val.length = 2 * j.val + 1 := by simp [er1, nr]
    step as ⟨r2, er2⟩
    have v2 : r2.val = r.val ++ [f1, f4] := by simp [er2, er1, ef2, ef5]
    have : r2.val.length = 2 * j.val + 2 := by simp [v2, nr]
    step as ⟨i3', ei3⟩
    step as ⟨f6, ef6⟩
    step as ⟨i4', ei4⟩
    step as ⟨i5', ei5⟩
    step as ⟨f7, ef7⟩
    have a6 : f6 = f1 := by rw [ef6]; simp [v2, ei3, nr]
    have a7 : f7 = f4 := by rw [ef7]; simp [v2, ei5, ei4, nr]
    subst a6 a7
    step with chain_next_spec law l f6 f7 lf1 lf4 as ⟨l1, el1⟩
    step with coin_spec law l1 as ⟨g, lg, eg⟩
    step with claims_fold_spec d g hd lg as ⟨d1, hd1, _⟩
    have lt : j.val < n := by omega
    refine ⟨_, rfl, _, _, hd1, ?_, ?_, by omega, ?_⟩
    · rw [fold_length, lX, show n - j.val = (n - (j.val + 1)) + 1 by omega, pow_succ]; omega
    · rw [show r2.val = r.val ++ [f6] ++ [f7] by simp [v2]]; exact (lr.snoc lf1).snoc lf4
    · rw [← er, show n - j.val = (n - (j.val + 1)) + 1 by omega, Calls.publish, v2, List.map_append, List.append_assoc,
        eg, el1, ← ea0, ← ea2, ← ei, ← mask_at em _ ef, ← ef1, ei, ← ei1, ← ei2, ← mask_at em _ ef3, ← ef4]
      rfl
  · rintro it it' ⟨d, l, r⟩ e ⟨X', Y', hd, lX, lr, nr, er⟩
    unfold engine.sumcheck_loop.body
    simp only [e, bind_tc_ok]
    rw [ec', Nat.sub_self] at lX er
    exact (spec_ok _).2 ⟨_, rfl, X', Y', _, hd, lX, lr, ec' ▸ nr, er⟩

theorem sumcheck_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (me : Usize) (ctx : Std.Array U8 64#usize)
    (cl : engine.Claims) (nu : extension.Fq16) {k : ℕ → Bytes} {X Y : List K} {n : ℕ} (hs : IsSeeds me.val seeds k)
    (hme : me.val < 4) (hp : IsPair cl X Y) (hn : n ≤ 14) (hX : X.length = 2 ^ n) (ln : Low nu.val) :
    engine.sumcheck seeds me ctx cl nu ⦃ p => toProof p = ⟨elem nu, C.publish (C.masks k me.val (bytes ctx.val) me.val) n 0
      (C.firstLink (bytes ctx.val) me.val (elem nu)) X Y⟩ ∧ GoodProof p ⦄ := by
  have big := usize_big
  have lx : cl.x.val.length = 2 ^ n := by rw [← hX, ← hp.2.2.1]; simp
  unfold engine.sumcheck
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨c, ec⟩
  have ec' : c.val = n := by
    have a : i1.val = 2 ^ n := by rw [e1, usize_cast_u64]; simpa using lx
    rw [a, zeros_pow hn] at e2
    rw [ec]; scalar_tac
  step with masks_spec law seeds me me ctx c hs hme hme (by omega) as ⟨mask, lm, em⟩
  have ml : mask.val.length = 2 * n + 4 := by simpa [ec'] using congrArg List.length em
  step with chain_start_spec law ctx me nu hme ln as ⟨l0, el0⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  rw [ec'] at em
  step with sumcheck_loop_spec law c cl mask l0 (alloc.vec.Vec.with_capacity extension.Fq16 i4) ec' hn (by simp [alloc.vec.Vec.with_capacity]) hp hX lm em as ⟨d, r, X', Y', link, hd, lX, lr, nr, er⟩
  obtain ⟨dx, dy, ex, ey, exy⟩ := hd
  have : d.x.val.length = 1 := by rw [← lX, ← ex]; simp
  have : d.y.val.length = 1 := by rw [← lX, exy, ← ey]; simp
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨al, eal⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨be, ebe⟩
  step as ⟨f, ef⟩
  step with at_two_spec al f (lm.at _ eal) (dx.at _ ef) as ⟨f1, lf1, ef1⟩
  step as ⟨f2, ef2⟩
  step with at_two_spec be f2 (lm.at _ ebe) (dy.at _ ef2) as ⟨f3, lf3, ef3⟩
  step as ⟨a2, la2, ea2⟩
  step with fq_mul_spec al be (lm.at _ eal) (lm.at _ ebe) as ⟨f4, lf4, ef4⟩
  step as ⟨i9, e9⟩
  step as ⟨f5, ef5⟩
  step with fq_sub_spec f4 f5 lf4 (lm.at _ ef5) as ⟨f6, lf6, ef6⟩
  step as ⟨f7, ef7⟩
  step as ⟨r2, er2⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨f8, ef8⟩
  step with fq_sub_spec a2 f8 la2 (lm.at _ ef8) as ⟨f9, lf9, ef9⟩
  step as ⟨f10, ef10⟩
  have : r2.val.length = 2 * n + 1 := by simp [er2, nr]
  step as ⟨r3, er3⟩
  rw [Stateless.vec_wipe]
  have v3 : r3.val = r.val ++ [f6] ++ [f9] := by simp [er3, er2, ef7, ef10]
  refine (spec_ok _).2 ⟨?_, ln, by simp [v3, nr]; omega, v3 ▸ (lr.snoc lf6).snoc lf9⟩
  simp only [toProof, Proof.mk.injEq, true_and]
  rw [← el0, ← er, v3, List.append_assoc, List.map_append, Calls.publish]
  refine congrArg (_ ++ ·) ?_
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  rw [ef6, ef9, ef4, ea2, ef1, ef3, mask_at em _ eal, mask_at em _ ebe, mask_at em _ ef5, mask_at em _ ef8, elem_at _ ef,
    elem_at _ ef2, ex, ey, e6, e5, e8, e7, e9, e11, e10, ec']
  exact ⟨rfl, by push_cast; ring⟩

theorem prove_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (me : Usize) (ctx : Std.Array U8 64#usize)
    (gamma : extension.Fq16) (windows : Slice engine.Window) (products : Slice engine.Product) {k : ℕ → Bytes} {R : ℕ → Round}
    (hme : me.val < 4) (hs : IsSeeds me.val seeds k) (hg : elem gamma = C.challenge (bytes ctx.val)) (lg : Low gamma.val)
    (_hw : GoodWindows windows.val) (hc : Cover (windows.val.map toWindow))
    (hp : List.Forall₂ IsRound products.val (first 2 R)) :
    engine.prove seeds me ctx gamma windows products ⦃ p =>
      toProof p = C.prove k me.val R (bytes ctx.val) (windows.val.map toWindow) ∧ GoodProof p ⦄ := by
  unfold engine.prove
  step with sizes_of_spec products _ hp as ⟨v, ev⟩
  step with covers_spec windows v.deref (by simpa using ev) as ⟨b, eb⟩
  rw [if_pos (eb.2 hc)]
  step with gather_claims_spec me gamma windows products hme lg hc hp as ⟨cl, hcl, ll, el, hb, hX⟩
  step with sum_spec cl hcl ll hb as ⟨f, lf, ef⟩
  step as ⟨nu, en⟩
  subst en
  refine spec_mono (sumcheck_spec law seeds me ctx cl nu hs hme hcl (depth_le hc me.val).2 hX lf) fun p h => ⟨?_, h.2⟩
  rw [h.1, ef, el, hg]; rfl

theorem ends_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (me prover : Usize) (ctx : Std.Array U8 64#usize)
    (gamma : extension.Fq16) (windows : Slice engine.Window) (products : Slice engine.Product) (proof : engine.Proof)
    {k : ℕ → Bytes} {R : ℕ → Round}
    (hme : me.val < 4) (hs : IsSeeds me.val seeds k) (hg : elem gamma = C.challenge (bytes ctx.val)) (lg : Low gamma.val)
    (_hw : GoodWindows windows.val) (hc : Cover (windows.val.map toWindow))
    (hp : List.Forall₂ IsRound products.val (first 2 R)) (hh : prover.val ∈ provers (windows.val.map toWindow))
    (gp : GoodProof proof) :
    engine.ends seeds me prover ctx gamma windows products proof ⦃ r =>
      Gives r (C.ends k me.val R (bytes ctx.val) (windows.val.map toWindow) prover.val (toProof proof)) fun a b =>
        a.val.flatMap (vals ·.val) = b ∧ ∀ x ∈ a.val, Low x.val ⦄ := by
  have big := usize_big
  have h4 : prover.val < 4 := List.mem_range.1 (List.mem_filter.1 hh).1
  have pos := (claimCount_pos hc.1 prover.val).2 hh
  have most := hc.claimCount_le prover.val
  have dl := depth_le hc prover.val
  have cc : (claims R (C.challenge (bytes ctx.val)) (windows.val.map toWindow) prover.val).c =
    depth (windows.val.map toWindow) prover.val := rfl
  have pr : (toProof proof).rounds.length = proof.rounds.val.length := by simp [toProof]
  unfold engine.ends
  step with sizes_of_spec products _ hp as ⟨v, ev⟩
  step with covers_spec windows v.deref (by simpa using ev) as ⟨b, eb⟩
  rw [if_pos (eb.2 hc)]
  step as ⟨i, ei⟩
  rw [if_neg (by intro h; rw [h] at ei; simp at ei; omega)]
  step with levels_spec windows prover (by omega) as ⟨c, ec⟩
  have ec' : c.val = depth (windows.val.map toWindow) prover.val := ec
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  split
  · rename_i ne
    have : proof.rounds.val.length ≠ 2 * c.val + 2 := by scalar_tac
    refine (spec_ok _).2 ?_
    rw [Calls.ends]
    simp only [cc, pr, ← ec']
    rw [if_pos (.inl this)]; rfl
  rename_i eq
  have nv : proof.rounds.val.length = 2 * c.val + 2 := by scalar_tac
  step with masks_spec law seeds me prover ctx c hs hme h4 (by omega) as ⟨mask, lm, em⟩
  step with gather_claims_spec prover gamma windows products h4 lg hc hp as ⟨cl, hcl, ll, el, _, hX⟩
  rw [hg] at hcl el hX
  rw [cc, ← ec'] at hX
  step with challenges_spec law ctx prover proof h4 gp as ⟨rs, lr, er⟩
  rw [nv, show (2 * c.val + 2) / 2 = c.val + 1 by omega] at er
  step with bare_ends_spec cl mask.deref rs.deref proof (by omega) hcl ll hX (by simpa using lm) (by simpa using em)
    (by simpa using lr) (by simpa using er) gp nv as ⟨bare, eb2⟩
  rw [Stateless.vec_wipe, Calls.ends]
  simp only [cc, pr, ← ec']
  split at eb2
  · rename_i one
    rw [eb2, Stateless.branch_err, bind_tc_ok]
    dsimp only
    rw [Stateless.try_err, if_pos (.inr one)]
    exact (spec_ok _).2 rfl
  rename_i one
  obtain ⟨a, rfl, la, ea⟩ := eb2
  rw [Stateless.branch_ok, bind_tc_ok, if_neg (by rintro (h | h); exacts [h nv, one h])]
  dsimp only
  step as ⟨s3, es3⟩
  step with proof_digest_spec law ctx prover proof h4 gp as ⟨dg, edg⟩
  step as ⟨i4, ei4⟩
  step with label_spec s3 dg i4 (by simp [es3]) as ⟨nm, enm, lnm⟩
  step as ⟨i5, ei5⟩
  step with vanishing_share_spec law seeds me prover nm.deref i5 k hs hme h4 (by simp [lnm, es3]) (by omega) as ⟨w, hw⟩
  step with elements_spec w hw.1 as ⟨hide, eh, lh⟩
  have : i4.val = prover.val := by rw [ei4]; scalar_tac
  have lab : bytes nm.deref.val = Calls.label "vanish" (C.G "proof" (bytes ctx.val ++ n4 prover.val ++ (toProof proof).bytes))
      prover.val := by rw [← edg, ← this, ← enm "vanish" (by rw [es3]; rfl)]; simp
  rw [hw.length, hw.2, lab, ei5, show 48 = 16 * 3 from rfl, Nat.mul_div_cancel_left _ (by norm_num), elements_first] at eh
  step with ends_loop_spec a hide la lh (by simpa using congrArg List.length eh) as ⟨o, lo, eo⟩
  rw [Stateless.vec_wipe]
  refine (spec_ok _).2 ⟨?_, lo⟩
  have : o.val.flatMap (vals ·.val) = (o.val.map elem).flatMap K.values := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun x _ => (elem_values x).symm
  rw [this, eo, ea, eh, el]
  simp only [first, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

end Refine.StatelessKeygen
