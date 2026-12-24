import Refine.GlazeJoined.Proof.Sign.Claim
/-! # Prove -/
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

theorem cut_at (w n : ℕ) (b : Bytes) {i : ℕ} (h : i < n) : (cut w n b)[i]! = (b.drop (w * i)).take w := by simp [cut, h]
theorem fp_ne (a b : Fp) (ha : Canon a) (hb : Canon b) : core.cmp.PartialEq.ne.trait_default glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r =>
    r = true ↔ fp a ≠ fp b ⦄ := by
  obtain ⟨c, e, h⟩ := spec_imp_exists (Glaze.eq_spec a b ha hb)
  rw [ne_of_eq _ e, spec_ok, Ne, ← h]; simp
theorem used_cut {n k : ℕ} {v : List Digest} {b : Bytes} (h : List.Forall₂ Padded v (cut n k b)) (hl : k * n ≤ b.length) :
    v.map (Glaze.Argument.used n) = cut n k b := by
  have : ∀ y ∈ cut n k b, y.length = n := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have := Nat.mul_le_mul_right n (List.mem_range.1 hi)
    rw [Nat.succ_mul] at this
    simp; rw [Nat.mul_comm]; omega
  generalize cut n k b = l at h this
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih fun y hy => this y (by simp [hy]), Glaze.Argument.used, h, List.take_left' (this _ (by simp))]

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem called_spec {p} (G : Good (setting g A Φ) K p) (b : Usize) (hb : b.val < 2 ^ 16) (c bd sc) (hs : BlockGood (setting g A Φ) (.Scored c bd sc))
    (x : sign.Call) (hx : x.k.val < (setting g A Φ).per ∧ x.sum.val.length < 2 ^ 32 ∧ x.seeds.val.length = (setting g A Φ).secret * (setting g A Φ).signers ∧
      x.scores.val.length = (setting g A Φ).signers ∧ Words x.scores.val) :
    p.called g b c bd sc x ⦃ r => let P := poolOf p; let Γ := setting g A Φ; let each := cut Γ.secret P.ready.set.length (text x.seeds)
      Res (fun _ _ => True) r (do
        need (bound cshake ((P.ready.set.zip each).map fun (i, s) => padCommit cshake (P.ctx i b.val) s) (climb (sumNode cshake)
          (sumLeaf cshake P.ready.sid b.val x.k.val (text x.sum)) x.k.val (strs x.path.val)) = bytes bd.digest.val ∧ each[P.place]! = text c.seed.val ∧
          sc.live.val[x.k.val]! ∧ (x.scores.val.map fp)[P.place]! = (sc.scores.val.val.map fp)[x.k.val]! ∧ InWindow Γ (x.scores.val.map fp)) .coordinator
        let cells ← orElse (openSum cshake Γ.cells Γ.secret P.ready.sid P.ready.set b.val x.k.val (text x.sum) (text x.seeds)) .malformed
        need (∃ y ∈ steer Γ.S Γ.file (bytes bd.mu.val) cells Γ.signers, y.ct = (strs sc.c_tilde.val)[x.k.val]!) .coordinator) ⦄ := by
  have w := E.max
  have se := E.secret
  have sg := E.sizes.signers
  have ls := (E.id G).2
  obtain ⟨-, s1, s2, s3, s4⟩ := hs
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  have pl := G.place.2
  simp only [alloc.vec.Vec.length, signers_eq] at ls s1 s2 s3 x3 x4 pl
  have lP : (poolOf p).ready.set.length = p.ready.set.val.length := by simp [poolOf, readyOf]
  unfold sign.Pool.called
  refine spec_bind (seed_bytes_spec E.made) fun n en => ?_
  have mul (l : ℕ) (h : l < p.ready.set.val.length) : n.val * (l + 1) ≤ x.seeds.val.length ∧ n.val * (l + 1) = n.val * l + n.val ∧ n.val * (l + 1) ≤ 64 * 25 :=
    ⟨by rw [x3, en]; exact Nat.mul_le_mul_left _ (by omega), by ring, Nat.mul_le_mul (by omega) (by omega)⟩
  dsimp only
  rw [← en, lP]
  refine spec_bind (?_ : WP.spec _ fun r => r.1 = x ∧ strs r.2.val = ((poolOf p).ready.set.zip (cut n.val p.ready.set.val.length (text x.seeds))).map
    fun (i, s) => padCommit cshake ((poolOf p).ctx i b.val) s) ?_
  · unfold sign.Pool.called_loop
    refine index_loop _ (fun k v => strs v.val = (((poolOf p).ready.set.zip (cut n.val p.ready.set.val.length (text x.seeds))).map
      fun (i, s) => padCommit cshake ((poolOf p).ctx i b.val) s).take k ∧ v.val.length = k) _ _ _ _ (by simp) (by simp [strs]) ?_ ?_
    · rintro l it it' v hl nx ⟨h1, h2⟩
      have hl : l.val < p.ready.set.val.length := by simpa using hl
      obtain ⟨m1, m2, m3⟩ := mul _ hl
      simp only [sign.Pool.called_loop.body, nx, bind_tc_ok, lift]
      refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun a1 e1 => ?_
      have e1 : a1.val = l.val + 1 := by scalar_tac
      refine spec_bind (Usize.mul_spec (by rw [e1]; scalar_tac)) fun a2 e2 => ?_
      rw [e1] at e2
      refine spec_bind (vec_range _ a a2 (by omega)) fun s es => spec_bind (vec_at _ l hl) fun i ei => spec_bind (ctx_spec p i b (by omega)) fun ctx ec =>
        spec_bind (pad_commit_spec _ s (by simp [es]; omega)) fun d ed => spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev =>
        (spec_ok _).2 ⟨_, rfl, ?_, by simp [ev, h2]⟩
      rw [List.take_succ_eq_append_getElem (by simp [cut, lP, hl]), ← h1, ev]
      simp [strs, ed, ec, es, ei, cut, ea, show a2.val - n.val * l.val = n.val by omega, poolOf, readyOf, nats, text, bytes_take, bytes_drop]
    · rintro it it' v nx ⟨h1, -⟩
      simp only [sign.Pool.called_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [h1, List.take_of_length_le (by simp [cut, lP])]⟩
  rintro ⟨x', cms⟩ ⟨e0, ec⟩
  obtain rfl : x = x' := e0.symm
  simp only [uncurry_apply_pair, zd, gd, bind_tc_ok]
  refine spec_bind (sum_leaf_spec _ _ _ _ (by simpa using x2)) fun lf el => spec_bind (sum_root_spec _ _ _) fun rt er =>
    spec_bind (bound_spec _ _) fun bo eb => ?_
  simp only [deref_val] at el er eb
  rw [← ec, show (poolOf p).ready.sid = bytes p.ready.sid.val from rfl, show (poolOf p).place = p.place.val from rfl, text, ← el, ← er, ← eb, array_ne]
  simp only [bind_tc_ok, decide_eq_true_eq]
  split
  · rename_i c
    rw [need_neg fun h => c (Std.Array.ext _ _ (bytes_inj.1 h.1))]; exact (spec_ok _).2 rfl
  rename_i c1
  obtain ⟨m1, m2, m3⟩ := mul _ pl
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun a1 e1 => ?_
  have e1 : a1.val = p.place.val + 1 := by scalar_tac
  refine spec_bind (Usize.mul_spec (by rw [e1]; scalar_tac)) fun a2 e2 => ?_
  rw [e1] at e2
  refine spec_bind (vec_range _ a a2 (by omega)) fun s es => spec_bind (vec_full _) fun s' es' => ?_
  have k2 : (cut n.val p.ready.set.val.length (text x.seeds))[p.place.val]! = bytes s.val := by
    rw [cut_at _ _ _ pl, es, bytes_take, bytes_drop, ea, show a2.val - n.val * p.place.val = n.val by omega]; rfl
  rw [ne_of_eq _ (slice_eq s s'), bind_tc_ok, k2, es']
  split
  · rename_i c
    rw [need_neg fun h => by simp [bytes_inj.1 h.2.1] at c]; exact (spec_ok _).2 rfl
  rename_i c2
  refine spec_bind (vec_at _ _ (by omega)) fun lv e3 => ?_
  rw [getElem!_pos sc.live.val _ (by omega), ← e3]
  split
  swap
  · rename_i c
    rw [need_neg fun h => c h.2.2.1]; exact (spec_ok _).2 rfl
  rename_i c3
  refine spec_bind (vec_at _ _ (by omega)) fun f e4 => spec_bind (vec_at _ _ (by omega)) fun f' e5 =>
    spec_bind (fp_ne f f' (x5 _ (e4 ▸ List.getElem_mem _)) (s4 _ (e5 ▸ List.getElem_mem _))) fun ne e6 => ?_
  rw [at_map _ _ (by omega), at_map _ _ (by omega), ← e4, ← e5]
  split
  · rename_i c
    rw [need_neg fun h => e6.1 c h.2.2.2.1]; exact (spec_ok _).2 rfl
  rename_i c4
  refine spec_bind (in_window_spec E.made _ (by rw [deref_val]; exact x5)) fun iw e7 => ?_
  rw [deref_val] at e7
  split
  swap
  · rename_i c
    rw [need_neg fun h => c (e7.2 h.2.2.2.2)]; exact (spec_ok _).2 rfl
  rename_i c5
  rw [need_pos ⟨by simpa using congrArg (bytes ·.val) (not_not.1 c1), by simpa [text, bytes_inj] using c2, c3, not_not.1 (mt e6.2 c4), e7.1 c5⟩, ok_bind]
  refine spec_bind (open_sum_spec E.made E.w64 _ _ (by simp; omega) _ _ _ _ (by simp; omega)) fun o eo => ?_
  simp only [deref_val, ← en] at eo
  rw [show (poolOf p).ready.set = nats p.ready.set.val from rfl, text, ← eo]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact (spec_ok _).2 rfl
  | some cells =>
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, orElse, Option.elim_some, ok_bind]
    refine spec_bind (E.made.steers bd.mu cells.deref) fun y ey => ?_
    rw [deref_val] at ey
    rw [show steer (setting g A Φ).S (setting g A Φ).file _ _ (setting g A Φ).signers = _ from ey.symm]
    cases y with
    | none => rw [need_neg (by simp)]; exact (spec_ok _).2 rfl
    | some pick =>
      refine spec_bind (vec_at _ _ (by omega)) fun ct e8 => ?_
      rw [array_eq, bind_tc_ok, Glaze.strs_index _ _ (by omega), ← e8]
      split
      · rename_i c
        rw [need_pos ⟨_, rfl, by rw [← of_decide_eq_true c]; rfl⟩]; exact (spec_ok _).2 trivial
      · rename_i c
        rw [need_neg fun ⟨_, m, h⟩ => c (decide_eq_true (Std.Array.ext _ _ (bytes_inj.1 (by cases m; exact h))))]; exact (spec_ok _).2 rfl

end Refine.GlazeJoined.Sign
