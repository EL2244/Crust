import Refine.PingoHelped.Proof.Dealt.Steps.PoolOpen
import Refine.Pingo.Proof.Locks.Views
/-! # Toss on dealt masks -/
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

/-- What Toss reads of place q. -/
def rootFrom (S : Signer) (O : Outside) (pid : Bytes) (q : ℕ) : P (Bytes × List Fp) := do
  let r ← S.dealt (S.poolDeal pid q) S.rootedLength
  let masked ← orElse .Malformed (getAll S.pooled (S.pooledBytes r.1))
  pure (r.1, added masked (← S.pointsIn O (S.poolDeal pid q) ((r.1.drop (64 * S.blocks)).take 64) r.2).1)
theorem getAll_size {n b v} (h : getAll n b = some v) : v.length = n := by
  have (l : List ℕ) (f : ℕ → Option Fp) : ∀ v, l.mapM f = some v → v.length = l.length := by
    induction l with
    | nil => rintro _ ⟨⟩; rfl
    | cons a l ih =>
      intro v e
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, -, w, e, rfl⟩ := e
      simp [ih w e]
  simpa using this _ _ v h
theorem within_residues {n : ℕ} {b : Bytes} (h : b.length = 10 * n) (s : Bytes) :
    (within b (residues n) s).run = some ((getAll n b).elim (.error .Malformed) fun v => .ok (v, s)) := by
  rw [run_within, residues, run_bind, run_take, if_pos h.ge, List.take_of_length_le h.le, List.drop_of_length_le h.le]
  simp only [Option.bind_eq_bind, Option.bind_some, run_orElse]
  cases getAll n b <;> simp

section
variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
include c

theorem pooled_bytes_is (v : Slice U8) (h : v.length = S.rootedLength) :
    dealt.session.pooled_bytes ℓ v ⦃ r => bytes r.val = S.pooledBytes (bytes v.val) ∧ r.length = 10 * S.pooled ⦄ := by
  have mx := c.words.max
  have bl := c.layout.2.2.1
  have b1 := c.layout.1
  unfold Group.rootedLength at h
  unfold dealt.session.pooled_bytes
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨r, h1, h2⟩
  have e : k.val - j.val = 10 * S.pooled := by scalar_tac
  refine ⟨?_, h2.trans e⟩
  rw [h1, Signer.pooledBytes, ← bytes_drop, ← bytes_take, ← e, show 64 * S.blocks + 64 = j.val by omega]; rfl

theorem read_root_runs (pool : dealt.session.Rooted) (q : Usize) (hq : q.val < 25) (hj : q.val ≠ S.j) {r s} (h : Left r s)
    (l1 : pool.common.val.length < 25) (l2 : pool.pooled.val.length < 25) :
    Runs (dealt.session.read_root key ℓ pool q r) (rootFrom S O (bytes pool.pid.val) q.val s).run fun a y => match y with
      | .ok v => ∃ cm pl, a.1 = .Ok () ∧ a.2.1 = { pool with common := cm, pooled := pl } ∧ a.2.2.b = r.b ∧ Left a.2.2 v.2 ∧
          owned cm.val = owned pool.common.val ++ [v.1.1] ∧ (∃ w, pl.val = pool.pooled.val ++ [w] ∧ AreFp w.val v.1.2) ∧
          v.1.1.length = S.rootedLength ∧ v.1.2.length = S.pooled
      | .error e => a.1 = .Err e := by
  have mx := c.words.max
  have bl := c.layout.2.2.1
  have b1 := c.layout.1
  have nm := names' c.words _ _ _ c.isKey.group c.layout
  unfold dealt.session.read_root rootFrom
  simp only [arc_deref, bind_tc_ok, run_bind]
  refine Runs.step (spec_mono (nm.2.2.2.2.2.2.2.1 pool.pid q q hq).1 fun d hd => ?_)
  refine Runs.step (spec_mono nm.2.1 fun n hn => ?_)
  refine Runs.step (spec_mono (party_spec c) fun me hp => ?_)
  rw [← hn]
  refine (read_dealt_reads c hd h n me hp).bind (fun ⟨cm, part⟩ r2 ⟨y1, y2⟩ s2 e1 ⟨e2, e3, e4, _⟩ e5 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only at e2 e3 e4
  subst e2 e3
  have lc : cm.val.length = S.rootedLength := by rw [← hn, ← e4, bytes_length]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_orElse, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono (pooled_bytes_is c _ (by simpa using lc)) fun w ⟨hw, lw⟩ => ?_)
  refine Runs.step (spec_mono (pooled_is c.layout) fun m ⟨hm, lm⟩ => ?_)
  have rs := (hashes' c.words pool.pid pool.pid pool.pid.to_slice pool.pid.to_slice m (alloc.vec.Vec.deref (.new _)) (by simp [Short])
    (by simp [Short]) (by simp)).2.2.2.2.2.2.2 w m (by omega)
  rw [within_residues (by rw [bytes_length, hm]; exact lw), hm, hw, deref_val] at rs
  refine Runs.step (spec_mono rs fun u hu => ?_)
  rcases hg : getAll S.pooled (S.pooledBytes (bytes cm.val)) with _ | z <;> rw [hg] at hu <;> rcases u with u | e <;> first | exact hu.elim | skip
  · cases (show e = .Malformed from hu)
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  replace hu : AreFp u.val z := hu
  have lz := getAll_size hg
  simp only [branch_ok, bind_tc_ok, Option.elim_some]
  refine Runs.step ?_; step as ⟨i, hi⟩
  refine Runs.step (spec_mono (digest_at_spec _ i (by simp [lc, Group.rootedLength]; omega)) fun root hr => ?_)
  rw [deref_val, hi, b1] at hr
  have pt := points_runs c hd rfl hj root (alloc.vec.Vec.deref part) s2
  rw [hr, deref_val] at pt
  refine Runs.bind pt ?_
  rintro (a | e) (e' | ⟨y, s3⟩) - ha <;> first | exact ha.elim | skip
  swap
  · cases (show e = e' from ha)
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨⟨a1, -⟩, rfl, a2, -⟩ := ha
  replace a2 : y.1.length = S.pooled := a2
  simp only [branch_ok, bind_tc_ok]
  refine Runs.some (spec_bind (unmask_spec c _ _ z y.1 (by rw [deref_val]; exact hu) (by rw [deref_val]; exact a1) (by omega)) fun v hv => ?_)
  step as ⟨pl, h1⟩
  step as ⟨cs, h2⟩
  exact ⟨cs, pl, rfl, e1, e5, by simp [h2, owned], ⟨v, h1, hv⟩, by rw [bytes_length, lc, hn], by simp [added, lz, a2]⟩

theorem read_roots_runs (pool : dealt.session.Rooted) {cm pl} (h1 : owned pool.common.val = [cm]) (h2 : List.Forall₂ (fun v w => AreFp v.val w) pool.pooled.val [pl])
    (l1 : cm.length = S.rootedLength) (l2 : pl.length = S.pooled) {r s} (h : Left r s) :
    Runs (dealt.session.read_roots key ℓ pool r)
      ((List.range 25).mapM (fun q => if q = S.j then pure (cm, pl) else rootFrom S O (bytes pool.pid.val) q) s).run fun a y => match y with
      | .ok v => ∃ cs ps, a.1 = .Ok () ∧ a.2.1 = { pool with common := cs, pooled := ps } ∧ Left a.2.2 v.2 ∧ owned cs.val = v.1.map (·.1) ∧
          List.Forall₂ (fun v w => AreFp v.val w) ps.val (v.1.map (·.2)) ∧ v.1.length = 25 ∧
          ∀ z ∈ v.1, z.1.length = S.rootedLength ∧ z.2.length = S.pooled
      | .error e => a.1 = .Err e := by
  have mx := c.words.max
  have t := c.isKey.group.sizes.1
  obtain ⟨mine, e1, rfl⟩ : ∃ u, pool.common.val = [u] ∧ bytes u.val = cm := by simpa [owned] using h1
  obtain ⟨own, e2, ho⟩ : ∃ u, pool.pooled.val = [u] ∧ AreFp u.val pl := by
    generalize pool.pooled.val = l at h2
    rcases h2 with _ | ⟨h, _ | _⟩
    exact ⟨_, rfl, h⟩
  unfold dealt.session.read_roots dealt.session.read_roots_loop alloc.vec.Vec.remove
  simp only [e1, e2, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, bind_tc_ok, uncurry_apply_pair, arc_deref, zeroize.Zeroizing.new, ← t]
  refine mapM_loop _ _ (fun ys s (x : dealt.session.Rooted × pingo.wire.Reader × zeroize.Zeroizing (alloc.vec.Vec fp.Fp)) =>
    (∃ cs ps, x.1 = { pool with common := cs, pooled := ps } ∧ owned cs.val = ys.map (·.1) ∧ List.Forall₂ (fun v w => AreFp v.val w) ps.val (ys.map (·.2))) ∧
    Left x.2.1 s ∧ (ys.length ≤ S.j → x.2.2.val = own) ∧ ∀ z ∈ ys, z.1.length = S.rootedLength ∧ z.2.length = S.pooled) _ _ _ _
    ⟨⟨_, _, rfl, by simp [owned], by simp⟩, h, fun _ => rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨_, r1, pts⟩ ys s1 hk e yl ⟨⟨cs, ps, rfl, g1, g2⟩, g3, g4, g5⟩
    dsimp only at g3 g4
    have lc : cs.val.length = k.val := by simpa [owned, yl] using congrArg List.length g1
    have lp : ps.val.length = k.val := by simpa [yl] using g2.length_eq
    simp only [dealt.session.read_roots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.step (spec_mono (party_spec c) fun me hp => ?_)
    by_cases q : k.val = S.j
    · rw [if_pos (by scalar_tac), if_pos q, run_pure, vec_clone]
      simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, core.mem.take,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default]
      refine Runs.some ?_
      step as ⟨cs', h1⟩
      step as ⟨ps', h2⟩
      refine ⟨_, rfl, ⟨cs', ps', rfl, by simp [h1, owned, ← g1], ?_⟩, g3, fun k => by simp at k; omega, fun z hz => ?_⟩
      · rw [h2, List.map_append, g4 (by omega)]; exact List.rel_append g2 (.cons ho .nil)
      · rcases List.mem_append.1 hz with m | m
        exacts [g5 z m, List.mem_singleton.1 m ▸ ⟨l1, l2⟩]
    rw [if_neg (by scalar_tac), if_neg q, ← Option.map_id' (x := (rootFrom S O _ _ s1).run)]
    refine Runs.map (read_root_runs c { pool with common := cs, pooled := ps } k (by omega) q g3 (by dsimp only; omega) (by dsimp only; omega)) ?_
    rintro ⟨a, pool1, r2⟩ (err | ⟨v, s2⟩) - ha
    · cases (show a = .Err err from ha)
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨cs', ps', rfl, rfl, -, f2, f3, ⟨w, f4, f5⟩, f6⟩ := ha
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ⟨cs', ps', rfl, by rw [f3, List.map_append, ← g1]; rfl, ?_⟩, f2, fun k => g4 (by simp at k; omega), fun z hz => ?_⟩
    · rw [f4, List.map_append]; exact List.rel_append g2 (.cons f5 .nil)
    · rcases List.mem_append.1 hz with m | m
      exacts [g5 z m, List.mem_singleton.1 m ▸ f6]
  · rintro it it' ⟨_, r1, pts⟩ ys s1 e yl ⟨⟨cs, ps, rfl, g1, g2⟩, g3, -, g5⟩
    simp only [dealt.session.read_roots_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, cs, ps, rfl, rfl, g3, g1, g2, yl, g5⟩
end

theorem tosses : Tosses := by
  intro _ hw key S O live p s x ik hm ⟨hk, hl, this⟩
  have c : Ctx key S O live p.layout := ⟨hw, ik, hm, hl⟩
  have en : Stands S O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  have bl := hl.2.2.1
  unfold dealt.session.Pool.toss
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact gave_err en _ | skip
  rename_i r op y _
  obtain ⟨hp, rfl⟩ := this
  obtain ⟨g1, -, g3, g4, g5, g6, g7, g8, -⟩ := hp []
  obtain ⟨cm, e1⟩ := List.length_eq_one_iff.1 g4
  obtain ⟨pl, e2⟩ := List.length_eq_one_iff.1 g7
  simp only [Signer.pooling, Signer.toss, run_bind, arc_deref, hk, bind_tc_ok]
  refine Runs.step ?_; step with reader_new_spec as ⟨r0, _, l0⟩
  have rr := read_roots_runs c r (g3.trans e1) (e2 ▸ g6) (g5 _ (by simp [e1])) (g8 _ (by simp [e2])) l0
  rw [g1, show (cm, pl) = (y.common[0]!, y.pooled[0]!) by simp [e1, e2]] at rr
  rw [Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind rr ?_
  rintro ⟨a, pool1, r2⟩ (err | ⟨v, s2⟩) - ha
  · cases (show a = .Err err from ha)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact gave_err en _
  obtain ⟨cs, ps, rfl, rfl, f1, f2, f3, f4, f5⟩ := ha
  dsimp only at f1 f2 f3 f4 f5
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step ?_; step with done_spec f1 as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact gave_err en _
  have lc : ∀ u ∈ v.map (·.1), u.length = S.rootedLength := fun u hu => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu; exact (f5 z hz).1
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, to_vec_eq]
  refine Runs.step (spec_mono (list_spec r.pid (alloc.vec.Vec.deref cs) fun u hu => ?_) fun lst hs => ?_)
  · have := lc (bytes u.val) (f2 ▸ List.mem_map_of_mem (deref_val cs ▸ hu))
    rw [bytes_length] at this
    have pl : S.pooled = 288 + 13 * S.blocks := rfl
    show u.val.length < _
    unfold Group.rootedLength at this; omega
  rw [deref_val, f2, g1] at hs
  refine Runs.ok ⟨by simp [Res], hk, hl, fun tr => ?_, hs⟩
  obtain ⟨k1, k2, -, -, -, -, -, -, k9⟩ := hp tr
  exact ⟨k1, k2, f2, by simpa using f4, lc, f3, by simpa using f4, fun u hu => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu; exact (f5 z hz).2, k9⟩

end Refine.PingoHelped.Dealt
