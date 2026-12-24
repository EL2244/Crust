import Refine.GlazeJoined.Proof.Sign.Score
/-! # Score, as a whole -/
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

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem Env.hb : (setting g A Φ).hb = 48 ∨ (setting g A Φ).hb = 64 := by
  obtain ⟨_, -, h1, h2⟩ := spec_imp_exists (hash_bytes_spec E.made); exact h1 ▸ h2
theorem Env.shares {p} (G : Good (setting g A Φ) K p) {b : ℕ} (hb : b < p.state.val.length) :
    (b + 1) * (setting g A Φ).per ≤ 4 * p.ready.mu.val.length ∧ p.ready.e.val.length = 4 * p.ready.mu.val.length ∧
    p.ready.own_links.val.length = p.ready.mu.val.length ∧ p.ready.links.val.length = p.ready.mu.val.length := by
  obtain ⟨q1, q2, q3, q4⟩ := G.shaped.quartets
  have := Nat.mul_le_mul_right (setting g A Φ).per (G.lt hb).1
  simp only [alloc.vec.Vec.length, Nat.succ_eq_add_one] at *
  omega
omit E in
theorem Good.words {Γ} {p} (G : Good Γ K p) : Words p.ready.e.val ∧ Words p.ready.nu.val ∧ Words (p.ready.mu.val.flatMap (·.val)) ∧
    ∀ x, x ∈ p.ready.own_links.val ∨ x ∈ p.ready.links.val ∨ x ∈ p.ready.ties.val → Words x.val := by
  have h := G.shaped.words
  simp only [Words, List.mem_append, List.mem_flatMap, List.mem_cons] at h ⊢
  exact ⟨fun w m => h w (.inl m), fun w m => h w (.inr ⟨_, by simp, m⟩), fun w ⟨a, m, n⟩ => h w (.inr ⟨a, by simp [m], n⟩),
    fun x m w n => h w (.inr ⟨x, by tauto, n⟩)⟩

theorem score_runs {p} (G : Good (setting g A Φ) K p) (msg u : Slice U8) (hm : msg.length < 2 ^ 32 ∧ u.length < 2 ^ 32) :
    Runs (p.score g K msg u) ((poolOf p).score cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val)) (Gave (setting g A Φ) K) := by
  have w := E.max
  have := HEAD_val
  obtain ⟨p1, p2⟩ := E.sizes.per
  unfold sign.Pool.score Pool.score
  refine on_fresh (fun he => ?_) (fun e he => ?_) fun b he hb => ?_
  · simp only [he, error_bind, after_error]; exact refused G .Bytes
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind, after_error]; exact refused G e
  simp only [he, branch_ok, bind_tc_ok, ok_bind, gd]
  refine rb (hash_bytes_spec E.made) fun n ⟨en, hn⟩ => ?_
  have m1 : g.row.core.per_block.val * n.val ≤ 306 * 64 := Nat.mul_le_mul p2 (by omega)
  refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun a1 ea1 => ?_
  rw [← en, per_eq]
  split
  · rw [need_neg (by simp; scalar_tac)]; exact refused G .Malformed
  have hl : msg.val.length = 12 + g.row.core.per_block.val * n.val := by scalar_tac
  rw [need_pos (by simpa using hl), ok_bind, state_at p hb]
  refine rb (vec_at _ b hb) fun x ex => ?_
  have gx := G.state _ (List.getElem_mem hb)
  rw [← ex] at gx ⊢
  obtain ⟨b1, b2⟩ := G.lt hb
  cases x with
  | Bound c bd =>
    simp only [bind_tc_ok, if_true, phaseOf]
    refine rb (vec_mut _ b hb) ?_
    rintro ⟨y, back⟩ ⟨ey, hk⟩
    rw [← ex] at ey; subst ey
    simp only [uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, kd, zd, zn]
    refine rb (ctx_spec p K.id b (by omega)) fun ctx ec => rb (hedged_spec E G _ b.val _ msg u (by rw [to_slice_val, ec]) ⟨by simp, hm⟩) fun z ⟨ez, lz⟩ => ?_
    refine rb (vec_full z.val) fun s es => rb (Glaze.draw_new_spec (named "glaze-joined/score" (by simp)) _ (by simp [es]; scalar_tac)) fun d hd => ?_
    have ef : parts (Std.Array.make 2#usize [ctx.to_slice, s]).to_slice.val = [(poolOf p).ctx (keyOf g A K).id b.val,
        (poolOf p).bytesOf cshake (setting g A Φ) (keyOf g A K) 3 b.val (bytes msg.val) (bytes u.val)] := by
      rw [show sign.SCORE.val = 3 by simp [sign.SCORE]] at ez
      rw [← ez]; simp [parts, ec, es, text, keyOf, keyWith]
    rw [ef] at hd
    obtain ⟨s1, s2, -⟩ := E.shares G hb
    have G' := G.put _ _ .Spent (hk _) trivial
    show Runs _ (keep _ _) _
    rw [keep_bind]
    refine Glaze.Runs.bind (score_loop_runs E p.ready.e G.words.1 msg b n ⟨en, by omega⟩ hl ⟨b2, by omega⟩ c gx d hd _ _ _ ⟨rfl, rfl, rfl⟩ _ rfl _ rfl _
      fun _ _ _ => rfl) ?_
    rintro ⟨cm, v1, v2, sc, fit⟩ y - ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    cases y with
    | error e =>
      obtain ⟨rfl, rfl⟩ := h7
      simp only [uncurry_apply_pair, Bool.false_eq_true, if_false]
      refine rb (wipe_spec E G' b (by simp [hk, hb])) fun r ⟨r1, r2, _⟩ => Glaze.Runs.ok ⟨rfl, ?_, r2⟩
      rw [r1, put_eq p _ _ _ (hk _)]; rfl
    | ok y =>
      obtain ⟨xs, i⟩ := y
      obtain ⟨rfl, rfl⟩ := h7
      simp only [uncurry_apply_pair, if_true, keep_pure]
      refine rb (put_fps_spec _ (sc.val.val.map fp) ⟨by rw [deref_val]; exact h6, by rw [deref_val]⟩ (by simp [h5, per_eq]; omega)) fun out ⟨eo, _⟩ => rb (vec_mut _ b (by simp [hk, hb])) ?_
      rintro ⟨_, back'⟩ ⟨-, hk'⟩
      have hv (x) : (back' x).val = p.state.val.set b.val x := by simp [hk', hk]
      refine Glaze.Runs.ok ⟨by simp [outcome, eo], ?_, G.put _ _ _ (hv _) ⟨⟨by simpa [h1] using gx.1, fun x hx => ?_⟩, ?_, ?_, h5, h6⟩⟩
      · rw [put_eq p _ _ _ (hv _), phaseOf, h2, h3, h4, show drawnOf cm = (drawnOf c).map fun x => { x with latent := ⟨0, 0, []⟩ } by
          simp [drawnOf, h1, cleared, latentOf, ints]]; rfl
      · rw [h1] at hx
        obtain ⟨x, m, rfl⟩ := List.mem_map.1 hx
        exact ⟨(gx.2 x m).1, (gx.2 x m).2.1, nofun⟩
      · simpa [strs, cut] using congrArg List.length h3
      · simp [h4, cut]
  | _ => simp only [bind_tc_ok]; exact refused G .Coordinator

end Refine.GlazeJoined.Sign
