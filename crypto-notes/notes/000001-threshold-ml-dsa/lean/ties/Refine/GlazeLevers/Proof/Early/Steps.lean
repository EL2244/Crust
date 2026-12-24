import Refine.GlazeLevers.Proof.Early.Shared
/-! # Commit, Reveal and Score -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign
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

variable [Ext] [Strings.Laws] [Pool.Starts] {g : keys.Group} {A Φ} {K : keys.Key} {p : sign.Pool} {P : Pool}
theorem blank_iff (u : Slice U8) : glaze_joined.keys.blank u ⦃ c => (decide (¬ c = true) = true ↔ ∃ x ∈ bytes u.val, x ≠ 0) ⦄ :=
  spec_mono (GlazeJoined.blank_spec u) fun c h => by rw [← h]; simp
theorem run_adapt' {ε ε' α : Type} (f : ε → ε') (x : ExceptT ε Option α) : (ExceptT.adapt f x).run = x.run.map (Except.mapError f) := rfl
theorem runs_bind' {α β β' γ δ : Type} {x : Result α} {f : α → Result γ} {s : Option β} {m : β → β'} {g : β' → Option δ} {Q : α → β → Prop}
    {R : γ → δ → Prop} (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → Runs (f a) (g (m y)) R) : Runs (x >>= f) (s.map m >>= g) R := by
  have := Glaze.Runs.bind (g := fun y => g (m y)) h h'
  cases s <;> exact this
theorem ctx_spec {Γ κ} (G : PoolIs Γ κ p P) (i b : Usize) (hb : b.val < 2 ^ 32) :
    glaze_joined.toss.context p.run.channel.sid i (UScalar.cast .U32 b) ⦃ c => bytes c.val = P.ctx i.val b.val ⦄ :=
  spec_mono (GlazeJoined.context_spec _ _ _) fun _ h => by rw [h, u32_cast b hb, sid_eq G]; rfl
theorem some_toss {x} (h : P.toss = .ok x) : P.run.toss = some x := by
  unfold Pool.toss orElse at h; cases e : P.run.toss <;> simp_all

variable (w64 : Words64) (h : Premises g A Φ K) (G : PoolIs (setting g A Φ) (keyOf g A K) p P) (msg u : Slice U8) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32)
include w64 h G hm hu
theorem commit_runs : Runs (sign.steps.Pool.commit p g K msg u) (P.commit cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val))
    (Gave (setting g A Φ) (keyOf g A K)) := by
  have E := env w64 h G.key.1
  have w := w64.max
  have := HEAD_val
  obtain ⟨p1, p2⟩ := E.built.sizes.per
  have kp := E.built.params
  have kl : (par (setOf g.row.core.format)).k = 6 ∧ (par (setOf g.row.core.format)).l = 5 ∨
    (par (setOf g.row.core.format)).k = 8 ∧ (par (setOf g.row.core.format)).l = 7 := E.plain.kl.2
  have hN := Glaze.N_val
  obtain ⟨c1, c2, -, c4, -⟩ := G.counts
  unfold sign.steps.Pool.commit Pool.commit
  refine rb (blank_iff u) fun c hc => on_check _ hc (fun he => ?_) fun _ he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine on_outcome (toss_spec G) (fun e he => ?_) fun toss he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  have ts := some_toss he
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine on_outcome (block_spec G msg) (fun e he => ?_) fun b he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  have hb := (block_lt he).1
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine on_check ((bytes msg.val).length = 12) (by simp; scalar_tac) (fun he => ?_) fun _ he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine rb (G.at hb) ?_
  rintro x ⟨-, hx⟩
  generalize P.state[b.val]! = X at hx
  cases x <;> cases X <;> simp only [BlockIs] at hx <;> simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, Sign.residual]
  all_goals try exact refused G .State
  simp only [gd, kd, lift, zd, zn, zm, keep_option, ct.open, pool.Run.sid, bind_tc_ok]
  refine rb (ctx_spec G K.id b (by omega)) fun c ec => rb (hedged_spec w64 h G _ b.val _ msg u (by rw [to_slice_val, ec]) hm hu (by simp)) fun z ⟨ez, lz⟩ => ?_
  refine rb (vec_full z.val) fun s es => rb (Glaze.draw_new_spec (named "glaze-joined/commit" (by simp)) _ (by simp [es]; scalar_tac)) fun d hd => ?_
  have ef : parts (Std.Array.make 2#usize [c.to_slice, s]).to_slice.val = [P.ctx (keyOf g A K).id b.val,
      P.bytesOf cshake (keyOf g A K) 2 b.val (bytes msg.val) (bytes u.val)] := by
    rw [show sign.COMMIT.val = 2 by simp [sign.COMMIT]] at ez
    rw [← ez]; simp [parts, ec, es, text, keyOf, keyWith]
  rw [ef] at hd
  generalize stream cshake _ _ = f at hd ⊢
  refine rb (alloc.vec.from_elem_spec _ _ 32#usize rfl) fun v ⟨_, lv⟩ => ?_
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine rb (Glaze.fill_spec d _ hd) ?_
  rintro ⟨d1, s5⟩ ⟨l5, e5, hd1⟩
  have lv : v.val.length = 32 := by simpa using lv
  have l4 : v.slice.length = 32 := lv
  simp only [l4, Nat.zero_add] at l5 e5 hd1
  simp only [uncurry_apply_pair]
  refine Glaze.Runs.bind (GlazeJoined.rotates w64 toss K.id b).1 fun turn y _ ⟨et, ht⟩ => ?_
  subst et
  refine rb (Glaze.format_k_spec _) fun k ek => rb (Usize.mul_spec (by have := Nat.mul_le_mul p2 (show k.val ≤ 8 by omega); scalar_tac)) fun _ _ => ?_
  refine rb (GlazeJoined.nonces (plainOf g) A Φ K w64 E.built.plain (Tested.plain E.tested)) fun rounder hr => ?_
  refine Glaze.Runs.bind (commit_draws E (fun c hc s a => Strings.Laws.fixed c s a hc) p.run toss b ⟨by omega, by omega⟩ c d1 hd1 turn ht rounder hr
    _ _ ⟨rfl, rfl⟩ _ fun xs i k => by rw [ec, G.run.1.kept.1]; rfl) ?_
  rintro ⟨ρ, drawn, cells⟩ ⟨xs, j⟩ - ⟨h0, h1, h2, h3, h4, h5⟩
  dsimp only at h0 h1 h2 h3 h4 h5
  subst h0
  simp only [uncurry_apply_pair, keep_pure]
  refine Glaze.Runs.some (spec_bind E.built.cells_bytes fun cb ecb => ?_)
  have : cb.val ≤ 2816 := by rw [ecb, Setting.cb, kp]; omega
  have := Nat.mul_le_mul p2 this
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have sd : text (⟨s5⟩ : Vec U8) = read f 0 32 := e5
  refine spec_bind (GlazeJoined.pad_commit_spec _ _ (by simp; scalar_tac)) fun pc epc => spec_bind (extend_spec _ _ (by simp; omega)) fun out eo =>
    spec_bind (Glaze.format_k_spec _) fun k ek => ?_
  have : k.val * glaze.ring.N.val ≤ 8 * 256 := by rw [hN]; omega
  step as ⟨n, en⟩
  have hb11 := E.built.sizes.bits.1
  step as ⟨o, eo1⟩
  have eo1 : o.val = 2 ^ 11 := by rw [eo1, hb11]; simp [U16.size, U16.numBits]
  step as ⟨mask, em⟩
  have nc : n.val = (setting g A Φ).cells := by rw [Setting.cells, kp, en, ek, hN]
  rw [pads_eq]
  refine spec_bind (GlazeJoined.Sign.commit_pads w64 _ n _ hb11 mask (by omega) c ⟨⟨s5⟩⟩ (by simp; scalar_tac) cells xs
    ⟨by rw [en, hN]; omega, by rw [en, hN]; simp, p2⟩ ⟨h2, h3, nc ▸ h4⟩ out (by simp [eo])) fun out' e' => spec_bind (vec_mut' _ b (G.len ▸ hb)) ?_
  rintro ⟨_, back'⟩ ⟨-, hv⟩
  refine (spec_ok _).2 ⟨?_, G.put _ _ _ _ (hv _) ⟨h1, by simp [h3], h5, sd, by simp [Mldsa.read]⟩ (by simp [ts]) nofun⟩
  simp only [outcome, e', sd, ec, nc]
  rw [text, eo, with_capacity_val, List.nil_append, to_slice_val, epc, to_slice_val, deref_val, ec, show bytes (⟨s5⟩ : Vec U8).val = _ from sd]
  rfl

theorem reveal_runs : Runs (sign.steps.Pool.reveal p g msg u) (P.reveal cshake (setting g A Φ) (bytes msg.val) (bytes u.val))
    (Gave (setting g A Φ) (keyOf g A K)) := by
  have w := w64.max
  have := HEAD_val
  unfold sign.steps.Pool.reveal Pool.reveal
  refine on_outcome (toss_spec G) (fun e he => ?_) fun toss he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  have ts := some_toss he
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine on_outcome (block_spec G msg) (fun e he => ?_) fun b he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  have hb := (block_lt he).1
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  refine rb (Usize.add_spec (by scalar_tac)) fun i ei => on_check ((bytes msg.val).length = 76) (by simp; scalar_tac) (fun he => ?_) fun hl he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, lift_error, keep_throw]; exact refused G _
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  have hl : msg.val.length = 76 := by simpa using hl
  refine rb (G.at hb) ?_
  rintro x ⟨ex, hx⟩
  generalize P.state[b.val]! = X at hx
  cases x <;> cases X <;> simp only [BlockIs] at hx <;> simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, Sign.residual]
  all_goals try exact refused G .State
  rename_i c drawn seed
  refine rb (vec_mut _ b (G.len ▸ hb)) ?_
  rintro ⟨y, back⟩ ⟨ey, hk⟩
  rw [← ex] at ey; subst ey
  simp only [uncurry_apply_pair, core.mem.replace, bind_tc_ok, gd, zd, to_vec_eq, pool.Run.sid, ct.open_slice]
  refine rb (slice_from msg _ (by omega)) fun s es => rb (GlazeJoined.arrays_spec s) fun v ev => ?_
  have ls : s.length = 64 := by simp [es]; omega
  rw [ls] at ev
  have lv : v.val.length = 1 := by simpa [strs, cut] using congrArg List.length ev
  refine rb (vec_at v 0#usize (by simp [lv])) fun d ed => rb (h.1.mu u) fun mu em => ?_
  have ed : bytes d.val = (bytes msg.val).drop 12 := by
    have := congrArg (·[0]!) ev
    simp only [strs, cut] at this
    rw [at_map _ _ (by omega)] at this
    rw [show d = v.val[0] from ed, this, es, bytes_drop, HEAD_val]
    simp [List.take_of_length_le, hl]
  have lset : p.run.request.set.val.length ≤ 32 := by simpa [← G.run.1.request.set] using G.run.1.request.fits.2.1
  refine rb (Strings.Laws.content _ _ _ _ _ _ (by simp; omega)) fun ct ect => rb (vec_mut _ b (by simp [hk, G.len, hb])) ?_
  rintro ⟨_, back'⟩ ⟨-, hk'⟩
  have hv (x) : (back' x).val = p.state.val.set b.val x := by simp [hk', hk]
  rw [keep_pure]
  refine Glaze.Runs.ok ⟨by simp [outcome, ← hx.2.2.2.1, text], G.put _ _ _ _ (hv _) ⟨hx, ?_⟩ (by simp [ts]) nofun⟩
  simp only [boundOf, ed, em, ect, sid_eq G, deref_val, G.run.1.request.set]

theorem score_runs : Runs (sign.steps.Pool.score p g K msg u) (P.score cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val))
    (Gave (setting g A Φ) (keyOf g A K)) := by
  have E := env w64 h G.key.1
  have w := w64.max
  have := HEAD_val
  obtain ⟨p1, p2⟩ := E.built.sizes.per
  obtain ⟨c1, c2, -, -, -, c6⟩ := G.counts
  unfold sign.steps.Pool.score Pool.score
  refine rb (blank_iff u) fun c hc => on_check _ hc (fun he => ?_) fun _ he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, error_bind, after_error]; exact refused G _
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  refine on_outcome (block_spec G msg) (fun e he => ?_) fun b he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, error_bind, after_error]; exact refused G _
  have hb := (block_lt he).1
  simp only [he, branch_ok, bind_tc_ok, ok_bind, gd]
  refine rb E.built.hash_bytes fun n ⟨en, hn⟩ => ?_
  have m1 : g.row.core.per_block.val * n.val ≤ 306 * 64 := Nat.mul_le_mul p2 (by omega)
  refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun a1 ea1 => ?_
  rw [← en]
  refine on_check ((bytes msg.val).length = 12 + (setting g A Φ).per * n.val) (by simp [per_eq]; scalar_tac) (fun he => ?_) fun hl he => ?_
  · simp only [he, branch_err, Sign.residual, bind_tc_ok, error_bind, after_error]; exact refused G _
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  have hl : msg.val.length = 12 + (setting g A Φ).per * n.val := by simpa using hl
  refine rb (G.at hb) ?_
  rintro x ⟨ex, hx⟩
  have ts := G.tossed hb
  generalize P.state[b.val]! = X at hx ts
  cases x <;> cases X <;> simp only [BlockIs] at hx <;> simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, Sign.residual]
  all_goals try exact refused G .State
  rename_i c bd drawn seed bd'
  replace ts := ts nofun
  obtain ⟨⟨rfl, q2, q3, q4, q5⟩, rfl⟩ := hx
  refine rb (vec_mut _ b (G.len ▸ hb)) ?_
  rintro ⟨y, back⟩ ⟨ey, hk⟩
  rw [← ex] at ey; subst ey
  simp only [uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, kd, zd, zn, pool.Run.sid, ct.open_slice]
  refine rb (ctx_spec G K.id b (by omega)) fun ctx ec => rb (hedged_spec w64 h G _ b.val _ msg u (by rw [to_slice_val, ec]) hm hu (by simp)) fun z ⟨ez, lz⟩ => ?_
  refine rb (vec_full z.val) fun s es => rb (Glaze.draw_new_spec (named "glaze-joined/score" (by simp)) _ (by simp [es]; scalar_tac)) fun d hd => ?_
  have ef : parts (Std.Array.make 2#usize [ctx.to_slice, s]).to_slice.val = [P.ctx (keyOf g A K).id b.val,
      P.bytesOf cshake (keyOf g A K) 3 b.val (bytes msg.val) (bytes u.val)] := by
    rw [show sign.SCORE.val = 3 by simp [sign.SCORE]] at ez
    rw [← ez]; simp [parts, ec, es, text, keyOf, keyWith]
  rw [ef] at hd
  have G' := G.put _ _ .Spent .spent (hk _) trivial ts nofun
  have m2 : (b.val + 1) * (setting g A Φ).per ≤ (setting g A Φ).per * P.state.length := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb
  show Runs _ (keep _ _) _
  rw [keep_bind, run_adapt']
  refine runs_bind' (score_loop_runs E p.run _ rfl G.run.1.e.1 msg b n ⟨en, by omega⟩ hl ⟨by omega, by rw [c6 ts]; exact m2⟩ c
    ⟨by simpa using q2, q3⟩ d hd _ _ _ ⟨rfl, rfl, rfl⟩ _ rfl _ rfl _ fun _ _ _ => by rw [G.run.1.e.2]; rfl) ?_
  rintro ⟨ρ, cm, v1, v2, sc, fit⟩ y - ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0
  cases y with
  | error e =>
    obtain ⟨rfl, rfl⟩ := h7
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact rb (wipe_spec w64 G' b ts (by simp [Pool.put, hb])) fun r r1 => Glaze.Runs.ok ⟨rfl, r1⟩
  | ok y =>
    obtain ⟨xs, i⟩ := y
    obtain ⟨rfl, rfl⟩ := h7
    simp only [uncurry_apply_pair, if_true, keep_pure, Except.mapError]
    refine rb (GlazeJoined.put_fps_spec _ (sc.val.val.map fp) ⟨by rw [deref_val]; exact h6, by rw [deref_val]⟩ (by simp [h5, per_eq]; omega)) fun out ⟨eo, _⟩ =>
      rb (vec_mut _ b (by simp [hk, G.len, hb])) ?_
    rintro ⟨_, back'⟩ ⟨-, hk'⟩
    have hv (x) : (back' x).val = p.state.val.set b.val x := by simp [hk', hk]
    refine Glaze.Runs.ok ⟨by simp [outcome, eo], G.put _ _ _ _ (hv _) ⟨⟨?_, by simpa using q2, fun x hx => ?_, h2 ▸ q4, q5⟩, rfl, h3, h4, ⟨h6, rfl⟩,
      by simp [cut], by simp [cut], by simpa using h5⟩ ts nofun⟩
    · simp [h1, cleared, oneOf, latentOf, ints]
    · rw [h1] at hx
      obtain ⟨x, m, rfl⟩ := List.mem_map.1 hx
      exact ⟨(q3 x m).1, (q3 x m).2.1, nofun⟩

end Refine.GlazeLevers.Sign
