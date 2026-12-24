import Refine.GlazeKeygen.Proof.Commit.Tests
import Refine.GlazeKeygen.Proof.Points
import Refine.GlazeKeygen.Proof.Algebra
/-! # The opening: masks, the part of u_0 and the image -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_done run_ends run_map branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
open Refine.Pingo.Kg (cut_slice same_list hashed_length digest64_spec finish_spec)
open Refine.Pingo.Nm (full_index)
open ControlFlow

theorem polys_within {c : Class} (h : Facts c) : 11 ≤ c.polys ∧ c.polys ≤ 15 ∧ c.par.k ≤ 8 ∧ c.centred ≤ 15 := by
  have := h.sizes; unfold Class.centred Class.polys; split <;> omega
theorem polysOf_halves (n : ℕ) (f g : V) : polysOf n f ++ polysOf n g = polysOf (2 * n) fun e => if e < 256 * n then f e else g (e - 256 * n) := by
  unfold polysOf
  rw [two_mul, List.range_add, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => congrArg Vector.ofFn (funext fun i => ?_))
    (List.map_congr_left fun j hj => congrArg Vector.ofFn (funext fun i => ?_)) <;> have := List.mem_range.1 hj <;> have := i.2
  · exact (if_pos (by omega)).symm
  · exact (congrArg g (by beta_reduce; omega)).trans (if_neg (by beta_reduce; omega)).symm
theorem Has.take' {v n g} (h : Has v n g) {m} (hm : m ≤ n) : Has (v.take m) m g := by
  refine ⟨by simp [h.1, hm], fun c hc => ?_⟩
  have : (v.take m)[c / 256]! = v[c / 256]! := by
    rw [list_at _ _ (by simp [h.1]; omega), list_at _ _ (by rw [h.1]; omega), List.getElem_take]
  rw [cell, this]; exact h.2 c (by omega)
theorem Has.drop' {v n g} (h : Has v n g) {m k} (hm : m + k = n) : Has (v.drop m) k fun e => g (256 * m + e) := by
  refine ⟨by simp [h.1]; omega, fun c hc => ?_⟩
  have : (v.drop m)[c / 256]! = v[(256 * m + c) / 256]! := by
    rw [list_at _ _ (by simp [h.1]; omega), list_at _ _ (by rw [h.1]; omega), List.getElem_drop]; congr 1; omega
  rw [cell, this, show c % 256 = (256 * m + c) % 256 by omega]; exact h.2 _ (by omega)
theorem head_mut {T : Type} (v : Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨n⟩ ⦃ s back => s.val = v.val.take n.val ∧
      ∀ y : Slice T, y.val.length = n.val → (back y).val = y.val ++ v.val.drop n.val ⦄ := by
  simp only [alloc.vec.Vec.index_mut]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨n⟩ v.slice h) ?_
  rintro ⟨s, back⟩ ⟨e, -, b⟩
  rw [show v.slice.val = v.val from rfl] at e
  simp only [show v.slice.val = v.val from rfl] at b
  simp only [pure, bind_tc_ok, uncurry_apply_pair]
  refine (spec_ok _).2 ⟨by rw [e]; simp [List.slice], fun y hy => ?_⟩
  show (back y).val = _
  rw [b, Pingo.Four.setSlice_fit _ _ _ (by simp; omega)]; simp [hy]
variable [pingo.Keys]

set_option maxRecDepth 20000 in
theorem mask_loop_spec (hw : Words64) (i a : Usize) (part : Slice Poly) {n} (hn : n ≤ 15) (g : ℕ → Fq) (h : Has part.val n g) (mask f) (hm : Gives mask f 0) :
    Runs (run.KeyGen.mask_loop i a part mask 0#usize)
      ((Glaze.draws (Glaze.firstKept 3 (fun b => if number b % 2 ^ 23 < q then some (number b % 2 ^ 23) else none) f) (256 * n) 0).map (·.1)) fun r m =>
      Has r.val n fun c => g c + (if i.val ≤ a.val then 1 else -1 : Fq) * (m[c]! : ℕ) := by
  have mx := Pingo.Words64.max hw
  unfold run.KeyGen.mask_loop
  refine Pingo.Kg.kept_loop _ _ _ f (256 * n) (fun xs p (s : Slice Poly × mldsa.keccak.Stream × Usize) => Gives s.2.1 f p ∧ s.2.2.val = xs.length ∧
    Has s.1.val n fun c => g c + (if i.val ≤ a.val then 1 else -1 : Fq) * (xs[c]! : ℕ)) _ _ ⟨hm, rfl, by simpa using h⟩ ?_ ?_
  · rintro ⟨im, m, c⟩ xs p hl ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have li : im.val.length = n := q3.1
    simp only [run.KeyGen.mask_loop.body, bind_tc_ok, lift, ct.open, uncurry_apply_pair]
    step as ⟨k, hk⟩
    rw [if_pos (by scalar_tac)]
    step with Mldsa.byte_spec m q1 as ⟨b0, m1, e0, g1⟩
    step with Mldsa.byte_spec m1 g1 as ⟨b1, m2, e1, g2⟩
    step as ⟨x, hx, _⟩
    step with Mldsa.byte_spec m2 g2 as ⟨b2, m3, e2, g3⟩
    step as ⟨z, hz, _⟩
    have ev := Pingo.Kg.three_bytes b0 b1 b2 x _ z hx rfl hz
    rw [e0, e1, e2, show [f p, f (p + 1), f (p + 1 + 1)] = read f p 3 by simp [Mldsa.read, List.ofFn_succ, add_assoc]] at ev
    generalize (UScalar.cast .U32 b0 ||| x) ||| z = v at ev ⊢
    rw [← ev]
    by_cases c1 : v.val < q
    swap
    · rw [if_neg (by simpa [← Pingo.Sto.Q_val] using c1), if_neg c1]
      exact (spec_ok _).2 ⟨_, rfl, g3, by simpa using q2, by simpa using q3⟩
    rw [if_pos (by simpa [← Pingo.Sto.Q_val] using c1), if_pos c1]
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step with sget im j (by omega) as ⟨r, er⟩
    step with aget r b (by simp; omega) as ⟨y, ey⟩
    have old := q3.2 c.val (by omega)
    dsimp only at old
    rw [← hj, ← hb, cell, ← er, ← ey, getElem!_neg xs c.val (by omega)] at old
    refine spec_bind (Pₘ := fun u : U32 => u.val < q ∧ (u.val : Fq) = g c.val + (if i.val ≤ a.val then 1 else -1 : Fq) * (v.val : Fq)) ?_ fun u ⟨u1, u2⟩ => ?_
    · split
      · exact spec_mono (Mldsa.add_spec y v old.1 c1) fun u hu => ⟨hu.1, by rw [hu.2, old.2, if_pos (by scalar_tac)]; simp⟩
      · exact spec_mono (Mldsa.sub_spec y v old.1 c1) fun u hu => ⟨hu.1, by rw [hu.2, old.2, if_neg (by scalar_tac)]; simp [sub_eq_add_neg]⟩
    step as ⟨j', hj'⟩
    step as ⟨b', hb'⟩
    have lj : j'.val < im.val.length := by omega
    step as ⟨o, back, eo, eb⟩
    step as ⟨w, ew⟩
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, g3, by simp [hc', q2], ?_⟩
    have : (back w).val = im.val.set j'.val ((im.val[j'.val]!).set b' u) := by rw [eb, ew, eo, list_at _ _ lj]; simp
    dsimp only
    rw [this]
    refine (q3.set c j' b' (by omega) hj' hb' u u1).congr fun d _ => ?_
    by_cases e : d = c.val
    · rw [e, Function.update_self, u2, q2]; simp
    · rw [Function.update_of_ne e]
      rcases lt_or_gt_of_ne e with k | k
      · rw [list_at (xs ++ _) d (by rw [List.length_append]; omega), List.getElem_append_left (by omega), list_at xs d (by omega)]
      · rw [getElem!_neg xs d (by omega), getElem!_neg (xs ++ _) d (by simp; omega)]
  · rintro ⟨im, m, c⟩ xs p hl ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have li : im.val.length = n := q3.1
    simp only [run.KeyGen.mask_loop.body, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, q3⟩
theorem mask_spec (hw : Words64) {x r} (h : Rooted x r) (hs : bytes x.salt.val = r.k.salt) (a : Usize) (ha : a.val < r.k.c.N - 1) (part : Slice Poly) (g : ℕ → Fq)
    (hp : Has part.val r.k.c.polys g) : Runs (x.mask a part) (r.mask (other r.k.i a.val)) fun p m =>
      Has p.val r.k.c.polys fun c => g c + (if r.k.i < other r.k.i a.val then 1 else -1 : Fq) * (m[c]! : ℕ) := by
  have sz := h.size
  have hi := h.i
  have lt : 2 ^ a.val < 2 ^ (r.k.c.N - 1) := Nat.pow_lt_pow_right (by norm_num) ha
  have l24 : 2 ^ a.val < 2 ^ 24 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold run.KeyGen.mask Run.mask
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step ?_; step as ⟨b, hb, _⟩
  have eb : b.val = 2 ^ a.val := by
    rw [hb]; simp only [U32.size, U32.numBits, UScalarTy.numBits, Nat.shiftLeft_eq]
    exact (Nat.mod_eq_of_lt (by simp; omega)).trans (by simp)
  refine Runs.step (spec_mono (with_spec x.i b (by omega) (by omega)) fun w ew => ?_)
  refine Runs.step (spec_mono (named_spec w) fun p ep => ?_)
  refine Runs.step (spec_mono (root_at (h.root ha)) fun y hy => ?_)
  refine Runs.step (spec_mono (hash_spec "glaze/key-mask" _ (labels _ (by decide)) _) fun u hu => ?_)
  refine Runs.step (spec_mono (finish_spec hu) fun s gs => ?_)
  have wd : w.val = word {r.k.i, other r.k.i a.val} := by rw [ew, eb, hi.1, ← (grp_facts sz.2 hi.2 lt).1, (grp_pair sz.2 hi.2 ha).1]
  have sg : (r.k.i < other r.k.i a.val) = (x.i.val ≤ a.val) := by rw [hi.1, other]; split <;> exact propext (by omega)
  simp only [sg]
  exact mask_loop_spec hw x.i a part (polys_within h.facts).2.1 g hp s _ (by simpa [hs, ep, wd, hy] using gs)
theorem recentre_spec (hw : Words64) {x r} (h : Rooted x r) (hs : bytes x.salt.val = r.k.salt) (hr : bytes x.run.val.val = r.run) (hc : r.k.c.Recentred)
    (v : Std.Array U64 2#usize) (hv : nats v.val = [r.k.c.own.1, r.k.c.own.2]) (part : Slice Poly) (hp : Has part.val r.k.c.polys (r.k.dealt ·)) (m : Bytes) :
    Runs (x.recentre v part) (r.part m).run fun a y => match y with
      | .ok y => a.1 = .Ok () ∧ y.2 = m ∧ Has a.2.val r.k.c.polys y.1 | .error e => a.1 = .Err e := by
  have sz := h.size
  unfold run.KeyGen.recentre Run.part
  rw [if_pos hc, run_bind, run_orElse]
  refine Runs.step (spec_mono (draw_is 64#usize x r hr 5#u8 0#usize) fun key hk => ?_)
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step (spec_mono (centre_spec hw h.cls v hv x.salt key.val x.i (h.i.1 ▸ h.i.2)) fun o ho => ?_)
  rw [hs, h.i.1, hk, show r.k.c.sample r.k.c.own (cshake "glaze/key-centre" (r.k.salt ++ le 8 (word {r.k.i}) ++
    r.draw (5#u8).val (0#usize).val (64#usize).val)) = r.psi from rfl] at ho
  rcases o with _ | y <;> rcases e : r.psi with _ | f <;> rw [e] at ho
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  · exact ho.elim
  · exact ho.elim
  have hy : Holds y.val.val r.k.c.polys f := ho
  have small (c) : |f c| < 2 ^ 13 := (sample_le h.facts.fits.2.1 e c).1.trans_lt (figures h.cls.listed).2.1
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  have lp : part.len.val = r.k.c.polys := by simp [hp.1]
  have first : run.KeyGen.recentre_loop0 ⟨0#usize, part.len⟩ part y ⦃ p => Has p.val r.k.c.polys fun c => r.k.dealt c + f c ⦄ := by
    unfold run.KeyGen.recentre_loop0
    refine index_loop _ (fun n (p : Slice Poly) => Has p.val r.k.c.polys fun c => if c / 256 < n then (r.k.dealt c : Fq) + f c else r.k.dealt c) _ _ _ _ (by simp)
      (hp.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
    · rintro j it it' p hj e g
      rw [lp] at hj
      have lj : j.val < p.val.length := by rw [g.1]; exact hj
      simp only [run.KeyGen.recentre_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, back, ea, eb⟩
      refine spec_bind (by simpa only [alloc.vec.Vec.index_slice_index] using vget y.val j (by rw [hy.1]; exact hj)) fun b eb' => ?_
      have at1 (i) (hi : i < 256) : (b.val[i]!).val = f (256 * j.val + i) := by rw [eb', ← at_eq _ hi]; exact hy.2 _ (by omega)
      have nb : Mldsa.norm1 (Mldsa.si b) < q := (Mldsa.norm1_lt _ (by simp [q])).2 fun i => by
        have := small (256 * j.val + i)
        rw [← at1 _ i.2, abs_lt] at this
        simp only [Mldsa.si, Fin.getElem_fin, Vector.getElem_ofFn, q]; omega
      step with Mldsa.lifted_spec b nb as ⟨u, u1, u2⟩
      rw [← list_at _ _ lj] at ea
      step with Mldsa.add_assign_spec a u (ea ▸ g.red hj) u1 as ⟨w, w1, w2⟩
      refine ⟨_, rfl, ?_⟩
      have : (back w).val = p.val.set j.val w := by rw [eb]; simp
      rw [this]
      refine Has.row' (· + ·) _ hj g u w (fun i hi => ?_) w1 (ea ▸ w2)
      rw [← Pingo.Kg.rq_at u i hi, u2, ← at1 i hi]; simp only [Fips204.toRq, Mldsa.si, Vector.getElem_map, Vector.getElem_ofFn]
    · rintro it it' p e g
      simp only [run.KeyGen.recentre_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, g.congr fun c hc => if_pos (by omega)⟩
  refine Runs.step (spec_mono first fun p gp => ?_)
  refine Runs.step (spec_mono h.cls.n fun N hN => ?_)
  refine Runs.step ?_; step as ⟨M, hM⟩
  have eM : M.val = r.k.others.length := by rw [h.count]; omega
  rw [run_bind, Pingo.Kg.mapM_range, ← eM]
  refine Runs.bind (Q := fun (a : Slice Poly) y => ∃ ms, y = .ok (ms, m) ∧ Has a.val r.k.c.polys fun c => (r.k.dealt c : Fq) + f c +
    ((r.k.others.zip ms).map fun y => (if r.k.i < y.1 then 1 else -1 : Fq) * (y.2[c]! : ℕ)).sum) ?_ ?_
  · unfold run.KeyGen.recentre_loop1
    refine Pingo.mapM_loop _ _ (fun ms m' (a : Slice Poly) => m' = m ∧ Has a.val r.k.c.polys fun c => (r.k.dealt c : Fq) + f c +
      ((r.k.others.zip ms).map fun y => (if r.k.i < y.1 then 1 else -1 : Fq) * (y.2[c]! : ℕ)).sum) _ M _ _ ⟨rfl, gp.congr (by simp)⟩ ?_ ?_
    · rintro n it it' a ms _ hn e lm ⟨rfl, g⟩
      have hn' : n.val < r.k.c.N - 1 := by omega
      have en : r.k.others[n.val]! = other r.k.i n.val := by rw [list_at _ _ (by omega), h.at hn']
      simp only [run.KeyGen.recentre_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [run_ends, en]
      refine Runs.map (mask_spec hw h hs n hn' a _ g) fun b ys _ hb => (spec_ok _).2 ⟨b, rfl, rfl, hb.congr fun c _ => ?_⟩
      rw [Pingo.Kg.zip_snoc _ _ _ (by omega), lm, en]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc]
    · rintro it it' a ms _ e lm ⟨rfl, g⟩
      simp only [run.KeyGen.recentre_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, ms, rfl, g⟩
  · rintro a _ - ⟨ms, rfl, g⟩
    exact Runs.ok ⟨rfl, rfl, g.congr fun c _ => by dsimp only; ring⟩
theorem lifted_spec' (carried : Slice Ints) {n} (f : V) (h : Holds carried.val n f) (hf : ∀ e < 256 * n, |f e| < 2 ^ 50) (N : Usize) (hN : N.val = n)
    (v : Vec Poly) (lv : v.val.length = n) : run.KeyGen.contribution_loop ⟨0#usize, N⟩ carried ⟨v⟩ ⦃ z => Has z.val.val n (f ·) ⦄ := by
  unfold run.KeyGen.contribution_loop
  refine index_loop _ (fun j (z : Z (Vec Poly)) => z.val.val.length = n ∧ ∀ c < 256 * j, (cell z.val.val (c / 256) (c % 256)).val = (f c : Fq).val)
    _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro j it it' z hj e ⟨g1, g2⟩
    rw [hN] at hj
    simp only [run.KeyGen.contribution_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with sget carried j (by rw [h.1]; exact hj) as ⟨a, ea⟩
    have at1 (i) (hi : i < 256) : (a.val[i]!).val = f (256 * j.val + i) := by rw [ea, ← at_eq _ hi]; exact h.2 _ (by omega)
    step with reduce_spec a (fun i hi => at1 i hi ▸ hf _ (by omega)) as ⟨b, hb⟩
    refine spec_bind (by simpa only [alloc.vec.Vec.index_mut_slice_index] using vmut z.val j (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [eb, g1], fun c hc => ?_⟩
    have m : c % 256 < 256 := Nat.mod_lt _ (by decide)
    simp only [eb, cell]
    rw [Pingo.Sto.bang_set _ _ _ _ (by omega)]
    split
    · rw [hb _ m, at1 _ m]; congr 3; omega
    · exact g2 c (by omega)
  · rintro it it' z e ⟨g1, g2⟩
    simp only [run.KeyGen.contribution_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g1, fun c hc => by rw [g2 c (hN ▸ hc)]; exact ⟨ZMod.val_lt _, by simp⟩⟩
theorem contribution_spec (hw : Words64) {x r} (h : Rooted x r) (hs : bytes x.salt.val = r.k.salt) (hr : bytes x.run.val.val = r.run)
    (ho : bytes x.rho.val = r.rho) {t} (ht : IsTotals t r.k) (carried : Slice Ints) (hc : carried.val = t.carried.val.val) (m : Bytes) :
    Runs (x.contribution carried) (r.part m).run (Res fun z y => y.2 = m ∧
      text z.val = pack r.k.c.centred y.1 ++ pack r.k.c.par.k (r.k.c.image r.rho r.k.weighed) ++ r.draw 3 0 32) := by
  have mx := Pingo.Words64.max hw
  have pl := polys_within h.facts
  have ec := h.setup.2
  have hh : Holds carried.val (2 * r.k.c.polys) _ := polysOf_iff.1 (by rw [hc, ht.1, polysOf_halves])
  have sm := (sums_eq h.cls.listed h.i.2).2.2.1
  unfold run.KeyGen.contribution
  refine Runs.step (spec_mono h.cls.polys fun polys hp => ?_)
  refine Runs.step (spec_mono h.setup.1.opened fun op eop => ?_)
  rw [← ec] at eop
  have pk : store.PACKED.val = 736 := by simp [store.PACKED]
  refine Runs.step ?_; step as ⟨i1, e1⟩
  refine Runs.step ?_; step as ⟨i2, e2⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine Runs.step ?_; step as ⟨i3, e3⟩
  refine Runs.step (spec_mono (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 i3) fun v ⟨lv, _⟩ => ?_)
  refine Runs.step ?_; step as ⟨i4, e4⟩
  refine Runs.step (spec_mono (lifted_spec' carried _ hh (fun e _ => ?_) i4 (by omega) v (by omega)) fun z hz => ?_)
  · split
    · exact (sm e).trans (by norm_num)
    · rw [abs_of_nonneg (by positivity)]; have := ZMod.val_lt (r.k.weighed (e - 256 * r.k.c.polys)); simp only [q] at this; omega
  have back : Has (z.val.val.drop r.k.c.polys) r.s.c.polys r.k.weighed :=
    ec ▸ (Has.drop' hz (by omega)).congr fun e _ => by simp
  have fin (s : Slice Poly) (es : s.val = z.val.val.drop r.k.c.polys) (out : Vec U8) (lo : out.val.length ≤ 736 * 15) : (do
      let y ← run.image x.s x.rho s
      let v5 ← store.pack y.val.deref out
      let fresh ← run.KeyGen.draw 32#usize x 3#u8 0#usize
      let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 fresh.val.to_slice
      ok (core.result.Result.Ok (⟨v7⟩ : Z (Vec U8))) : Result (core.result.Result _ Abort)) ⦃ o => ∃ u, o = .Ok u ∧
        text u.val = text out ++ pack r.k.c.par.k (r.k.c.image r.rho r.k.weighed) ++ r.draw 3 0 32 ⦄ := by
    step with image_spec hw h.setup.1 x.rho s (es ▸ back) as ⟨y, hy⟩
    rw [← ec, ho] at hy
    step with pack_spec hw y.val.deref (by rwa [deref_val]) out (by simp; omega) as ⟨a, ha⟩
    step with draw_is 32#usize x r hr 3#u8 0#usize as ⟨f, hf⟩
    have la : a.val.length = out.val.length + 736 * r.k.c.par.k := by simpa [text, pack_length] using congrArg List.length ha
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [← ha]; simp [text, hb, hf]⟩
  have cen := h.cls.centre
  rcases e : x.s.class.centre with _ | w <;> rw [e] at cen
  · have nc : ¬ r.k.c.Recentred := fun c => by rw [if_pos c] at cen; cases cen
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, full_index]
    rw [Run.part, if_neg nc, run_pure]
    refine Runs.some ?_
    step as ⟨s, es, _⟩
    refine spec_mono (fin s (by rw [es, hp]) _ (by simp [alloc.vec.Vec.with_capacity])) ?_
    rintro _ ⟨u, rfl, hu⟩
    exact ⟨rfl, by rw [hu, Class.centred, if_neg nc, List.eq_nil_of_length_eq_zero (pack_length 0 _)]; simp [text, alloc.vec.Vec.with_capacity, bytes]⟩
  · have yc : r.k.c.Recentred := by by_contra c; rw [if_neg c] at cen; cases cen
    rw [if_pos yc] at cen
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, full_index]
    refine Runs.step (spec_mono (head_mut z.val polys (by rw [hz.1]; omega)) ?_)
    rintro ⟨s, bk⟩ ⟨es, eb⟩
    simp only [uncurry_apply_pair]
    have hd : Has s.val r.k.c.polys (r.k.dealt ·) := by
      rw [es, hp]; exact (Has.take' hz (by omega)).congr fun e he => by simp [he]
    rw [← Option.map_id_apply (x := (r.part m).run)]
    refine Runs.map (recentre_spec hw h hs hr yc w (Option.some.inj cen) s hd m) ?_
    rintro ⟨a, s1⟩ (err | y) - g
    · obtain rfl : a = .Err err := g
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    obtain ⟨(rfl : a = _), g2, (g3 : Has s1.val _ _)⟩ := g
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have ev := eb s1 (g3.1.trans hp.symm)
    have l2 : (bk s1).val.length = 2 * r.k.c.polys := by rw [ev]; simp [g3.1, hz.1]; omega
    step as ⟨s2, e2, _⟩
    have : s2.val = s1.val := by rw [e2, ev]; simp [List.slice, g3.1, hp]
    step with pack_spec hw s2 (this ▸ g3) (alloc.vec.Vec.with_capacity U8 i2) (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨o, eo⟩
    step as ⟨s3, e3', _⟩
    have lo : o.val.length = 736 * r.k.c.polys := by simpa [text, pack_length, alloc.vec.Vec.with_capacity] using congrArg List.length eo
    refine spec_mono (fin s3 (by rw [e3', ev, hp]; simp [g3.1]) o (by omega)) ?_
    rintro _ ⟨u, rfl, hu⟩
    exact ⟨g2, by rw [hu, eo, Class.centred, if_pos yc]; simp [text, alloc.vec.Vec.with_capacity, bytes]⟩

end Refine.GlazeKeygen
