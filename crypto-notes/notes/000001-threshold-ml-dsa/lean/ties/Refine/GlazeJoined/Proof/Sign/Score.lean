import Refine.GlazeJoined.Proof.Sign.CommitTop
import Refine.Glaze.Proof.Parts.Score
import Refine.Glaze.Proof.Steer.Admit
/-! # Score -/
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

attribute [local irreducible] numbers followOf Glaze.Score.padded Glaze.rounded Glaze.roundedUp
theorem Runs.then {α β γ : Type} {x : Result α} {k : α → Result γ} {s : Option β} {R : γ → β → Prop} (Q : α → β → Prop) (h : Runs x s Q)
    (h' : ∀ a y, Q a y → k a ⦃ r => R r y ⦄) : Runs (x >>= k) s R := by
  simpa using Glaze.Runs.map (g := id) h fun a y _ q => h' a y q
theorem fold_run {σ : Type} (G : σ → ℕ → Run σ) (l : List ℕ) (s : Except Abort σ) :
    (match s with | .ok s => (l.foldlM G s).run | .error e => some (.error e)) =
      l.foldlM (fun t k => match t with | .ok s => (G s k).run | .error e => some (.error e)) s := by
  induction l generalizing s with
  | nil => cases s <;> rfl
  | cons k l ih =>
    cases s with
    | error e => rw [List.foldlM_cons]; exact ih (.error e)
    | ok s =>
      simp only [List.foldlM_cons]
      rcases h : (G s k).run with _ | t
      · rw [show G s k = none from h]; rfl
      · rw [show G s k = some t from h]
        refine .trans ?_ (ih t)
        cases t <;> rfl
def cleared (x : sign.Drawn) : sign.Drawn := { x with latent := ⟨0#usize, 0#i128, alloc.vec.Vec.new I128⟩ }

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem Env.b : g.follows.numbers.b.val = (setting g A Φ).row.b ∧ g.follows.numbers.b = g.follows.score.b := by
  have h : g.follows.numbers.b.val = (numbers g.row).b := congrArg (·.b) E.made.follows.numbers.1
  exact ⟨h, IScalar.eq_of_val_eq (h.trans E.made.follows.score.1.2.2.2.2.1.symm)⟩
theorem sent_score_runs (c : Glaze.Ints) (hc : Small 1 (ip c)) (x) (hx : ranges.latent (latentOf x)) (e : Fp) (he : Canon e) (d) {f i} (hd : Gives d f i) :
    Runs (sign.sent_score g K c x e d) (Pool.sentScore (setting g A Φ) (keyOf g A K) (ip c) (latentOf x) (fp e) f i).run fun r y =>
      match y with
      | .ok (o, j) => (∃ z, r.1 = some z ∧ Canon z ∧ fp z = o) ∧ Gives r.2 f j
      | .error e => r.1 = none ∧ e = .nobody := by
  obtain ⟨eb, eb'⟩ := E.b
  obtain ⟨-, -, -, -, b0, b1, -⟩ := E.sizes.numbers
  obtain ⟨i0, i1, t0, t1, l1⟩ := E.sizes.widened
  obtain ⟨et, el, -⟩ := E.made.follows.widened
  have ei := E.made.follows.score.2.2.1
  have rb' : (setting g A Φ).row.b = (numbers g.row).b := rfl
  unfold sign.sent_score Pool.sentScore
  simp only [kd, gd, bind_tc_ok]
  refine rb (Glaze.pad_spec _ c _ hc (fun v hv => (E.tested.kappa v hv).trans (by norm_num)) (by rw [eb, rb', abs_lt]; omega)) fun o ⟨h1, h2⟩ => ?_
  rw [eb] at h1
  cases o with
  | none =>
    rw [need_neg fun h => by simpa using h1.2 h]
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact Glaze.Runs.ok ⟨rfl, rfl⟩
  | some kc =>
    obtain ⟨kc, rt⟩ := kc
    have hk : Glaze.sq (intProduct (keyOf g A K).kappa (ip c)).toList ≤ (setting g A Φ).row.b ^ 2 := h1.1 rfl
    have ek : ip kc = intProduct (keyOf g A K).kappa (ip c) := h2 (kc, rt) (Option.mem_def.2 rfl)
    rw [need_pos hk, lift_ok, run_option]
    simp only [branch_some, bind_tc_ok]
    rw [← ek] at hk ⊢
    have hk' : Glaze.sq (ip kc).toList ≤ (numbers g.row).b ^ 2 := by rw [← rb']; exact hk
    have pr := Glaze.padded_range (le_of_lt b0) (lt_of_le_of_lt b1 (by norm_num)) i0 i1 hx hk'
    have ⟨_, r0, r1, _⟩ := hx
    simp only [latentOf] at r0 r1
    have s1 : |Glaze.rounded (x.rho.val * 2 ^ 16 * x.rho.val) 64| ≤ 2 ^ 92 := Glaze.rounded_le (by norm_num)
      ((Glaze.abs_mul_le (A := 2 ^ 86) (B := 2 ^ 70) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans (by norm_num))
    have s2 : |Glaze.roundedUp (followOf g.row).t 25| ≤ 2 ^ 87 := Glaze.roundedUp_le (by norm_num) (by rw [abs_le]; omega)
    have s3 := Glaze.rounded_le (s := 96) (B := 2 ^ 83) (by norm_num) ((Glaze.abs_mul_le s1 s2).trans (by norm_num))
    have s4 : |Glaze.roundedUp ((followOf g.row).square / 2 + (followOf g.row).Ct) 40| ≤ 2 ^ 79 := Glaze.roundedUp_le (by norm_num) l1.le
    refine rb (?_ : WP.spec _ fun θ : I128 => θ.val = Glaze.Score.padded (setting g A Φ).inverse (setting g A Φ).row.b (ip kc) (latentOf x) +
      (setting g A Φ).lift - Glaze.rounded (Glaze.rounded (x.rho.val * 2 ^ 16 * x.rho.val) 64 * (setting g A Φ).halfT) 96 ∧ ranges.theta θ.val)
      fun θ ⟨eθ, hθ⟩ => ?_
    · have hB := Glaze.bits_val
      have hF : glaze.fixed.FRAC.val = 64 := by simp [glaze.fixed.FRAC]
      unfold sign.widened
      simp only [gd, bind_tc_ok, eb']
      step as ⟨n, en⟩
      step as ⟨u, eu⟩
      have eu : u.val = x.rho.val * 2 ^ 16 := by
        rw [eu, show n.val = 16 by omega, Int.shiftLeft_eq, Glaze.bmod128 (by rw [abs_lt]; omega)]
      refine spec_bind (Glaze.mul_any u x.rho) fun s es => ?_
      rw [eu, Int.bmod_eq_of_le (by have := abs_le.1 s1; omega) (by have := abs_le.1 s1; omega)] at es
      refine spec_bind (Glaze.padded_spec _ kc x ⟨by rw [← eb', eb]; exact b0.le, by rw [← eb', eb, rb']; omega, ei ▸ i0, ei ▸ i1⟩ hx
        (by rw [← eb', eb]; exact hk)) fun p ep => ?_
      rw [ei, ← eb', eb, rb'] at ep
      rw [← ep] at pr; rw [← el] at s4
      have := abs_le.1 pr; have := abs_le.1 s4
      step as ⟨v, ev⟩
      refine spec_bind (Glaze.mul_shift_spec s _ _ (by simp) (by simp) (by rw [es, et]; exact s3.trans_lt (by norm_num))) fun w ew => ?_
      rw [es, et, show (96#u32).val = 96 from rfl] at ew
      rw [← ew] at s3
      have := abs_le.1 s3
      step as ⟨z, ez⟩
      exact ⟨by rw [ez, ev, ep, ew, el]; rfl, by show |_| < _; rw [abs_lt]; omega⟩
    simp only [latentOf] at eθ ⊢
    rw [← eθ]
    refine Glaze.Runs.bind (Glaze.dithers.1 d f i θ hd hθ) ?_
    rintro ⟨u, d'⟩ ⟨y, j⟩ hy ⟨eu, hd'⟩
    simp only [uncurry_apply_pair]
    refine Glaze.Runs.some (spec_bind (array_zero _ 0#i64 (fun _ => rfl) kc) fun _ _ => ?_)
    refine spec_bind (Glaze.from_i64_spec u (eu ▸ (Glaze.dithers.2 _ f i hθ _ hy).1)) fun a ⟨a1, a2⟩ =>
      spec_bind (Glaze.add_spec e a he a1) fun z ⟨z1, z2⟩ => (spec_ok _).2 ⟨⟨z, rfl, z1, by rw [z2, a2, eu]⟩, hd'⟩

theorem score_loop_runs (ev : Vec Fp) (hw : Words ev.val) (msg : Slice U8) (b n : Usize) (hn : n.val = (setting g A Φ).hb ∧ n.val ≤ 64)
    (hm : msg.val.length = 12 + (setting g A Φ).per * n.val) (hb : b.val < 2 ^ 16 ∧ (b.val + 1) * (setting g A Φ).per ≤ ev.val.length)
    (c : sign.Committed) (hc : ComOk (setting g A Φ) True c) (d) {f} (hd : Gives d f 0) (v1 v2 sc) (h0 : v1.val = [] ∧ v2.val = [] ∧ sc.val.val = [])
    (cts : List Bytes) (ec : cts = (cut n.val (setting g A Φ).per ((bytes msg.val).drop 12)).map (· ++ zeros (64 - n.val))) (live : List Bool)
    (el : live = cts.map fun ct => decide (Glaze.Steering.Admits (setting g A Φ).S (Glaze.Steering.challenge (setting g A Φ).S ct)))
    (G : List F × ℕ → ℕ → Run (List F × ℕ)) (hG : ∀ xs i k, G (xs, i) k = if live[k]! then (fun y => (xs ++ [y.1], y.2)) <$>
      Pool.sentScore (setting g A Φ) (keyOf g A K) (Glaze.Steering.challenge (setting g A Φ).S cts[k]!) (drawnOf c)[k]!.latent
        (ev.val.map fp)[b.val * (setting g A Φ).per + k]! f i else pure (xs ++ [0], i)) :
    Runs (sign.Pool.score_loop ⟨0#usize, g.row.core.per_block⟩ ev g K msg b g.row.core.per_block n c d v1 v2 sc true)
      ((List.range (setting g A Φ).per).foldlM G ([], 0)).run fun r y => r.1.drawn.val = c.drawn.val.map cleared ∧ r.1.seed = c.seed ∧
        strs r.2.1.val = cts ∧ r.2.2.1.val = live ∧ r.2.2.2.1.val.val.length = (setting g A Φ).per ∧ Words r.2.2.2.1.val.val ∧
        match y with | .ok y => r.2.2.2.2 = true ∧ r.2.2.2.1.val.val.map fp = y.1 | .error e => r.2.2.2.2 = false ∧ e = .nobody := by
  have w := E.max
  have hH := HEAD_val
  obtain ⟨p1, p2⟩ := E.sizes.per
  obtain ⟨lc, hc⟩ := hc
  have lct : cts.length = g.row.core.per_block.val := by simp [ec, cut, per_eq]
  simp only [per_eq, alloc.vec.Vec.length] at hm hb lc
  unfold sign.Pool.score_loop
  rw [show ((List.range (setting g A Φ).per).foldlM G ([], 0)).run = _ from fold_run G _ (.ok ([], 0)), List.range_eq_range', per_eq]
  refine Glaze.Runs.index_loop _ _ (fun k s t => s.1.drawn.val = c.drawn.val.mapIdx (fun j x => if j < k then cleared x else x) ∧ s.1.seed = c.seed ∧
    strs s.2.2.1.val = cts.take k ∧ s.2.2.2.1.val = live.take k ∧ s.2.2.2.2.1.val.val.length = k ∧ Words s.2.2.2.2.1.val.val ∧
    match t with
    | .ok y => s.2.2.2.2.2 = true ∧ s.2.2.2.2.1.val.val.map fp = y.1 ∧ Gives s.2.1 f y.2
    | .error e => s.2.2.2.2.2 = false ∧ e = .nobody) _ 0#usize g.row.core.per_block _ _ (by simp)
    ⟨List.ext_getElem (by simp) (by simp), rfl, by simp [h0.1, strs], by simp [h0.2.1], by simp [h0.2.2], by simp [h0.2.2, Words],
      rfl, by simp [h0.2.2], hd⟩ ?_ ?_
  · rintro k it it' ⟨cm, d, v1, v2, sc, fit⟩ t - hk nx ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have m1 : (k.val + 1) * n.val ≤ g.row.core.per_block.val * n.val := Nat.mul_le_mul_right _ hk
    have m2 : g.row.core.per_block.val * n.val ≤ 306 * 64 := Nat.mul_le_mul p2 hn.2
    have m3 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul hb.1.le p2
    rw [Nat.succ_mul] at m1 hb
    have l1 : cm.drawn.val.length = g.row.core.per_block.val := by simp [h1, lc]
    have l3 : v1.val.length = k.val := by simpa [strs, lct, hk.le] using congrArg List.length h3
    have l4 : v2.val.length = k.val := by simp [h4, el, lct, hk.le]
    simp only [sign.Pool.score_loop.body, nx, bind_tc_ok, gd, zm]
    refine rb (array_to_mut _ n hn.2) ?_
    rintro ⟨s, back⟩ ⟨ls, hk'⟩
    simp only [uncurry_apply_pair]
    refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun a1 ea1 => rb (Usize.add_spec (by scalar_tac)) fun a2 ea2 => ?_
    have m4 : a2.val * n.val = k.val * n.val + n.val := by rw [ea2]; simp [Nat.succ_mul]
    refine rb (Usize.mul_spec (by scalar_tac)) fun a3 ea3 => rb (Usize.add_spec (by scalar_tac)) fun a4 ea4 => rb (slice_range msg a1 a4 (by omega)) fun s1 e1 => ?_
    have ls1 : s1.val.length = n.val := by rw [e1]; simp; omega
    refine rb (core.slice.Slice.copy_from_slice.step_spec _ _ s1 (by simp [ls, ls1])) fun s2 e2 => ?_
    subst e2
    have ct : bytes (back s2).val = cts[k.val]'(by omega) := by
      simp only [hk' _ ls1, ec, List.getElem_map, cut, List.getElem_range, bytes_append, Glaze.Argument.zeros_drop, e1, bytes_take]
      rw [bytes_drop, List.drop_drop, show a4.val - a1.val = n.val by omega, ea1, ea, hH, Nat.mul_comm]; rfl
    refine rb (array_to (back s2) n hn.2) fun s3 e3 => rb (challenge_spec E.made E.w64 s3 (cts[k.val]'(by omega))
      ⟨by rw [e3, bytes_take, ct, hn.1], by simp [e3, ← hn.1, hn.2]⟩) fun ch ⟨e4, sm⟩ => ?_
    refine rb (Glaze.Steer.admissible_spec _ (setting g A Φ).S ⟨E.kl.1, by rw [← E.format]; rfl⟩ ch sm) fun lv e5 => ?_
    have e6 : live[k.val]'(by simp [el]; omega) = lv := by simp only [el, List.getElem_map, ← e4, ← e5]; simp
    have dk : cm.drawn.val[k.val] = c.drawn.val[k.val] := by simp [h1]
    refine Runs.then (fun (r : sign.Committed × _ × Bool × Span × Fp) (y : Except Abort (List F × ℕ)) => r.1 = cm ∧ r.2.2.2.1 = it' ∧ Canon r.2.2.2.2 ∧ match y with
      | .ok y => r.2.2.1 = true ∧ sc.val.val.map fp ++ [fp r.2.2.2.2] = y.1 ∧ Gives r.2.1 f y.2
      | .error e => r.2.2.1 = false ∧ e = .nobody) ?_ ?_
    · cases t with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h7
        cases lv <;> exact Glaze.Runs.ok ⟨rfl, rfl, Glaze.zero_canon, rfl, rfl⟩
      | ok y =>
        obtain ⟨xs, i⟩ := y
        obtain ⟨rfl, rfl, h9⟩ := h7
        simp only [hG, getElem!_pos live k.val (by simp [el]; omega), e6]
        cases lv with
        | false => exact Glaze.Runs.ok ⟨rfl, rfl, Glaze.zero_canon, rfl, by rw [Glaze.zero_fp], h9⟩
        | true =>
          simp only [if_true]
          refine rb (Usize.mul_spec (by scalar_tac)) fun u eu => rb (Usize.add_spec (by scalar_tac)) fun u1 eu1 => rb (vec_at ev u1 (by omega)) fun e ee =>
            rb (vec_at cm.drawn k (by omega)) fun x ex => ?_
          have hs := sent_score_runs E ch sm x.latent ((hc _ (ex ▸ dk ▸ List.getElem_mem _)).2.2 trivial) e (hw _ (ee ▸ List.getElem_mem _)) d h9
          rw [getElem!_pos cts k.val (by omega), ← e4, drawnOf, at_map _ _ (by omega), ← dk, ← ex, per_eq, ← eu, ← eu1, at_map _ _ (by omega), ← ee]
          refine Glaze.Runs.map (g := Except.map fun y => (sc.val.val.map fp ++ [y.1], y.2)) hs ?_ |> fun h => by
            convert h using 1
            rcases Pool.sentScore _ _ _ _ _ _ _ with _ | _ | _ <;> rfl
          rintro ⟨o, d'⟩ (e | ⟨y, j⟩) - h
          · obtain ⟨rfl, rfl⟩ := h
            simp only [uncurry_apply_pair, bind_tc_ok]
            exact (spec_ok _).2 ⟨rfl, rfl, Glaze.zero_canon, rfl, rfl⟩
          · obtain ⟨⟨z, rfl, z1, rfl⟩, h⟩ := h
            simp only [uncurry_apply_pair, bind_tc_ok]
            exact (spec_ok _).2 ⟨rfl, rfl, z1, rfl, rfl, h⟩
    · rintro ⟨cm', d1, fit1, it2, o⟩ y ⟨q1, q2, co, hy⟩
      obtain rfl : cm = cm' := q1.symm
      obtain rfl : it' = it2 := q2.symm
      dsimp only at co hy
      simp only [uncurry_apply_pair, zero_i128, zeroize.Zeroize.Blanket.zeroize]
      refine spec_bind (vec_mut _ k (by omega)) ?_
      rintro ⟨x1, b1⟩ ⟨e1, k1⟩
      simp only [uncurry_apply_pair, bind_tc_ok]
      refine spec_bind (vec_mut _ k (by simp [k1]; omega)) ?_
      rintro ⟨x2, b2⟩ ⟨e2, k2⟩
      simp only [uncurry_apply_pair, bind_tc_ok]
      refine spec_bind (vec_mut _ k (by simp [k1, k2]; omega)) ?_
      rintro ⟨x3, b3⟩ ⟨e3, k3⟩
      simp only [uncurry_apply_pair, bind_tc_ok]
      simp only [k1, k2, List.getElem_set_self] at e2 e3
      refine spec_bind (alloc.vec.Vec.push_spec v1 _ (by omega)) fun w1 f1 => spec_bind (alloc.vec.Vec.push_spec v2 _ (by omega)) fun w2 f2 =>
        spec_bind (alloc.vec.Vec.push_spec sc.val _ (by omega)) fun w3 f3 => (spec_ok _).2 ⟨_, rfl, ?_, h2, ?_, ?_, by simp [f3, h5], ?_, ?_⟩
      · simp only [k3, k2, k1, List.set_set, e3, e2, e1, dk, h1]
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        simp only [List.getElem_set, List.getElem_mapIdx]
        by_cases q : k.val = j
        · subst q; rw [if_pos rfl, if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _)]; rfl
        · rw [if_neg q]; exact if_congr (by omega) rfl rfl
      · rw [List.take_succ_eq_append_getElem (by omega), ← h3, ← ct]; simp [f1, strs]
      · rw [List.take_succ_eq_append_getElem (by simp [el]; omega), ← h4, e6]; exact f2
      · intro z hz
        rw [f3] at hz
        rcases List.mem_append.1 hz with q | q
        · exact h6 z q
        · exact List.mem_singleton.1 q ▸ co
      · cases y with
        | error e => exact hy
        | ok y => exact ⟨hy.1, by rw [← hy.2.1]; simp [f3], hy.2.2⟩
  · rintro it it' ⟨cm, d, v1, v2, sc, fit⟩ t nx ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [sign.Pool.score_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1.trans (List.ext_getElem (by simp) fun j _ h => ?_), h2, by rw [h3, List.take_of_length_le lct.le],
      by rw [h4, List.take_of_length_le (by simp [el, lct])], h5, h6, ?_⟩
    · rw [List.getElem_mapIdx, List.getElem_map, if_pos (by simpa [lc] using h)]
    · cases t with
      | error e => exact h7
      | ok y => exact ⟨h7.1, h7.2.1⟩

end Refine.GlazeJoined.Sign
