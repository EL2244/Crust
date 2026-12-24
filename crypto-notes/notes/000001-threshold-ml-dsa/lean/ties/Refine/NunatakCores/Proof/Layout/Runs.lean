import Refine.NunatakCores.Proof.Layout.Runs.Parts
/-! # The code of layout.rs runs the script -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)
open Lay

theorem new_refuses (W : Words64) {p terms preparers o} (_ : attempts o ≤ 64) (h : ¬ Accepts p terms preparers o) :
    layout.Layout.new p terms preparers o ⦃ r => r = .Err .Order ⦄ := by
  unfold layout.Layout.new
  step with validRow_spec W p as ⟨b, hb⟩
  split
  swap; · simp
  have hp := hb.1 ‹_›
  step as ⟨b1, hb1⟩
  split
  swap; · simp
  split
  · simp
  step with roles_spec o.signers preparers hp as ⟨x, hx⟩
  cases x with
  | none => simp
  | some r =>
    dsimp only
    step with lengths_loop hp o as ⟨q, g, hq, hg⟩
    split
    swap; · simp
    refine (h ⟨hp, hb1.1 ‹_›, ?_, hx.2.1 ▸ hx.2.2 ▸ hx.1.1, hg.1 ‹_›⟩).elim
    unfold attempts; scalar_tac

theorem new_runs (W : Words64) {p terms preparers o r} (ho : attempts o ≤ 64) (h : Accepts p terms preparers o)
    (e : program p terms preparers o = ok r) : layout.Layout.new p terms preparers o ⦃ x => x = r ⦄ := by
  obtain ⟨hp, ht, h0, ha, hl⟩ := h
  have hs : Short p o := ⟨ho, hl⟩
  have := hp.f_le
  unfold layout.Layout.new
  step with validRow_spec W p as ⟨b, hb⟩
  rw [if_pos (hb.2 hp)]
  step as ⟨bb, hb1⟩
  rw [if_pos (hb1.2 ht), if_neg (by unfold attempts at h0; scalar_tac)]
  step with roles_spec o.signers preparers hp as ⟨x, hx⟩
  cases x with
  | none => exact (hx ha).elim
  | some R =>
  obtain ⟨hr, e1, e2⟩ := hx
  dsimp only
  step with lengths_loop hp o as ⟨q, g, hq, hg⟩
  subst hq
  rw [if_pos (hg.2 hl)]
  step with origins_runs hp hs as ⟨«from», new, old, hf, hn, hold⟩
  have eR : (⟨o.signers, preparers, vec ((order o.signers.val preparers.val).map word)⟩ : Roles) = R := by
    obtain ⟨S, P, v⟩ := R
    obtain rfl : S = o.signers := e1
    obtain rfl : P = preparers := e2
    congr 1
    exact vec_eq' (by rw [← hr.2]; simp [nats, Function.comp_def])
  have narrow : (if q.slots = 1#usize then do let x ← Roles.narrow R q.f; ok (true, x) else do
      let i ← q.f + 1#usize; let x ← Roles.panel R i 0#usize; ok (false, x)) ⦃ a x => a = decide (q.slots.val = 1) ∧
      x = word32 (setOf' (if q.slots.val = 1 then narrow o.signers.val preparers.val q.f.val
        else panel o.signers.val preparers.val (q.f.val + 1) 0)) ⦄ := by
    split
    · have : q.slots.val = 1 := by scalar_tac
      step with narrow_spec R q.f hp hr as ⟨x, hx⟩
      exact ⟨by simp [this], (setOf_members x (by rw [hx, if_pos this, e1, e2])).symm⟩
    · have : ¬ q.slots.val = 1 := by scalar_tac
      step as ⟨i, hi⟩
      step with panel_spec W R i 0#usize hp hr (by omega) (by simp) as ⟨x, hx⟩
      exact ⟨by simp [this], (setOf_members x (by rw [hx, if_neg this, e1, e2, hi])).symm⟩
  step with narrow as ⟨folds, few, hfo, hfe⟩
  subst hfo hfe
  unfold program at e
  dsimp only at e
  obtain ⟨start₀, s1, a0⟩ := bind_ok e
  obtain ⟨start, s0, a1⟩ := bind_ok a0
  obtain ⟨⟨L, cL⟩, b0, a2⟩ := bind_ok a1
  obtain ⟨plan, s2, a3⟩ := bind_ok a2
  rw [eR] at b0
  unfold batch at b0
  obtain ⟨nonces, c1, m0, b1⟩ := run_bind_ok b0
  obtain ⟨blocks, c2, m1, b2⟩ := run_bind_ok b1
  obtain ⟨low, c3, m2, eb⟩ := run_bind_ok b2
  clear e a0 a1 a2 b0 b1 b2
  have z1 (x : U32) : (if q.sealed then ok (true, R, R.signers) else ok (false, R, x)) =
      ok (q.sealed, R, if q.sealed then o.signers else x) := by rw [e1]; cases q.sealed <;> rfl
  have z2 : (if q.sealed then do let x ← seed_engine.program.sealed.Program.guard start₀ R.signers false; ok (R, x) else ok (R, start₀)) =
      ok (R, start) := by
    rw [e1]; split_ifs at s0 ⊢
    · rw [s0, bind_tc_ok]
    · rw [Result.ok_injective s0]
  simp only [z1, bind_tc_ok, Std.uncurry_apply_pair, s1, z2]
  step with blank_loop W hp as ⟨v0, hv0⟩
  obtain ⟨n0, n1, en, hn0, hn1⟩ := Counts.get (E := entries (carries o)) hn
  simp only [(two_get en).1, (two_get en).2, bind_tc_ok]
  have pick (x : Usize) : (if x > 0#usize then ok q.slots else ok 0#usize) ⦃ y => y.val = if 0 < x.val then q.slots.val else 0 ⦄ := by
    split <;> split <;> first | exact .ret rfl | scalar_tac
  step with pick n0 as ⟨k0, hk0⟩
  step with nonces_loop W hp hr hs hn (hn0 ▸ hk0) hv0 m0 as ⟨v1, d1, hv1, hd1⟩
  step with pick n1 as ⟨k1, hk1⟩
  subst hd1
  step with blocks_loop W hp hr hs hn (hn1 ▸ hk1) hv1 m1 as ⟨v2, d2, hv2, hd2⟩
  subst hd2
  have hc : o.attempts.len.val = attempts o := by simp [attempts]
  step with lower_loop W hp hr hs hold hc h0 (making_g m0) hv2 m2 as ⟨v3, d3, opened, round, hv3, hd3, hop, hround⟩
  subst hd3
  have hlow : low.length = q.slots.val := by simpa using mapM_length m2
  have hsh (s) (h : s < low.length) : Shape q o s low[s].1 := by
    obtain ⟨_, _, e⟩ := mapM_get m2 s (by simpa [hlow] using h) h
    rw [List.getElem_range] at e
    exact lowering_shape W hp hr hs e
  have diff : ∃ x y c4, (do let first1 ← if decide (q.form = .Exact) = true then ok round else opened + 1#usize
                            layout.difference d3 q R.signers o.attempts.len first1) = ok ((x, y), c4) ∧ (do
      let known := max opened.val (← look (Program.ready_public · x.2))
      let least ← after known
      let high ← low.zipIdx.mapM fun x => do turn x.2; upper q o R known x.2 x.1.1
      let last := (high.map (·.2)).foldr max least
      turn 0
      let tags ← (listed R.signers.val).zipIdx.mapM fun v => do
        let loose (ring : Ring) := call (Program.loose · ring (word (attempts o)) (word v.1) (word32 (tagPanel q R v.2)) (word last))
        pure (⟨← loose .F, ← loose .K⟩ : layout.Tags)
      pure ⟨R, vec ((origins o).map vec), vec (high.map (·.1)), x, y, vec tags⟩ : Build Layout) c4 = ok (L, cL) := by
    dsimp only at eb
    rw [← hop] at eb
    split at eb
    · rename_i ex
      obtain ⟨_, c4, f, ec⟩ := run_bind_ok eb
      clear eb
      obtain ⟨x, fa, rfl⟩ := map_ok f
      obtain ⟨z, f', rfl⟩ := call_ok fa
      rw [← word_eq (hround ex)] at f'
      obtain ⟨⟨_, _⟩, g, rfl, rfl⟩ := spec_imp_exists (sum_runs hs ex hc f')
      exact ⟨_, _, _, by simp [ex, g], ec⟩
    · rename_i ex
      obtain ⟨t, _, f0, ec⟩ := run_bind_ok eb
      obtain ⟨_, c4, f, ed⟩ := run_bind_ok ec
      clear eb ec
      obtain ⟨hlt, rfl, rfl⟩ := after_ok f0
      obtain ⟨x, fa, rfl⟩ := map_ok f
      obtain ⟨z, f', rfl⟩ := call_ok fa
      obtain ⟨t, et, ht⟩ := spec_imp_exists (show opened + 1#usize ⦃ t => t.val = opened.val + 1 ⦄ by have := Batch.Proof.umax W; step*)
      rw [← word_eq ht] at f'
      obtain ⟨⟨_, _⟩, g, rfl, rfl⟩ := spec_imp_exists (cut_runs hp hs ex hc f')
      exact ⟨_, _, _, by simp [ex, et, g], ed⟩
  clear eb
  obtain ⟨⟨x1, x2⟩, y, c4, ed, g1⟩ := diff
  obtain ⟨first1, ed1, ed2⟩ := bind_ok ed
  obtain ⟨_, _, f0, g6⟩ := run_bind_ok g1
  obtain ⟨_, _, f4, g2⟩ := run_bind_ok g6
  obtain ⟨high, c5, m3, g3⟩ := run_bind_ok g2
  obtain ⟨_, _, f2, g4⟩ := run_bind_ok g3
  obtain ⟨tags, c6, m4, g5⟩ := run_bind_ok g4
  clear g1 g2 g3 g4 g6
  obtain ⟨t, f1, rfl, rfl⟩ := look_ok f0
  obtain ⟨hlt, rfl, rfl⟩ := after_ok f4
  obtain ⟨z, f3, rfl⟩ := turn_ok' (i := 0#usize) rfl f2
  obtain ⟨rfl, rfl⟩ := pure_ok g5
  dsimp only at f1
  simp only [formEq_eq, bind_tc_ok, ed1, ed2, Std.uncurry_apply_pair, f1]
  step as ⟨known, hk⟩
  rw [← hk] at m3 m4 hlt
  have := Batch.Proof.umax W
  step as ⟨least, hle⟩
  rw [← hle] at m4
  step with upper_loop W hp hr hs hf hlow hsh hround hv3 m3 as ⟨v4, d4, last, hv4, hd4, hlast⟩
  subst hd4
  simp only [f3, bind_tc_ok]
  step as ⟨sg, hsg⟩
  rw [← word_eq hlast, ← word_eq hc] at m4
  step with tags_loop W hp hr hsg m4 as ⟨u, tg, hu, htg⟩
  subst hu
  rw [s2, bind_tc_ok]
  have ef : Batch.Build.vec ((origins o).map Batch.Build.vec) = «from» := vec_eq' (by rw [← hf]; simp [lists, Function.comp_def])
  cases plan <;> obtain rfl := Result.ok_injective a3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch, ef, vec_eq' hv4, vec_eq' htg,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

end Refine.NunatakCores.Proof
