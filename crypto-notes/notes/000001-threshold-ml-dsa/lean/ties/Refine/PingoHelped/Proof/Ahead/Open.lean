import Refine.PingoHelped.Proof.Ahead.Coin
/-! # Helpers ahead: Open -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Holder (put blocking)
variable {Γ : Family}

/-- Open, once the view and the second parts stand. -/
def closing (H : Holder Γ) (O : Outside) (r : Ready) (b : ℕ) (p : Kept) (s : Seen) (view : Bytes × List F) (parts : List (List F)) : P (Bytes × Block) := do
  let twists ← H.K.active.zipIdx.mapM fun (i, a) => if a = H.K.j then pure p.twist else ends (O.twist r.tr b s.call.k i)
  let pid := r.x.pid; let n := b / H.Z.blocks
  let pool := ofPool H.rig pid; let u := ofSeries H.rig H.Z pid r.x.μ n; let a := screens H.rig pid n
  let e := applied Γ H.Z O pid s.call H.K.active s.proofs twists view.2 (s.first, s.z, parts) u.1 (kappas (r.roots.map (·.1)) pool.1) pool.1[0]! -
    H.among * a.1[0]! + if H.Z.coin then view.2[Γ.row.active]! * H.among * (r.x.μ[31 * n + 1]! - s.z * blind H.rig pid) else 0
  let e' := (ofBlock H.rig pid b (s.call.k + 1)).getLastD 0 + u.2.headD 0 + bitsIn H.τ (s.proofs.map (·.chi)) * pool.2.headD 0 + H.amongL * a.2.headD 0
  pure (H.covered (view.1 ++ [0]) ([e], [e']), .opened view.1 p.hash p.nonce)
theorem opening_proved (H : Holder Γ) (O r b p s) : (H.opening O r b (.proved p) s).run = ((need (H.Z.coin = false) .Refused >>= fun _ =>
    H.called O r b p >>= fun x => closing H O r b p x.1 (plainView p.ct (s.take (50 + 2 * Γ.row.active)) x.2) []) s).run := rfl
theorem opening_folded (H : Holder Γ) (O r b p w s) : (H.opening O r b (.folded p w) s).run = ((H.listed w.second >>= fun all => done >>= fun _ =>
    sure' (all.mapM (getAll 11)) >>= fun parts => closing H O r b p w (secondView w.first w.z all) parts) s).run := rfl
theorem kappas_length {m : List (List ℤ)} (u) : (kappas m u).length = 128 * m.length := by
  rw [kappas, List.length_flatten, mapIdx_bang, List.map_map, List.map_congr_left (g := fun _ => 128) (by simp)]; simp [Nat.mul_comm]
theorem big_at {τ : Tower} {l v} (h : HoldsL τ l v) {i : ℕ} (hi : i < l.length) {x} (e : x = l[i]) : bigVal τ x = v.getD i 0 := e ▸ (eachL_of h).2 i hi
theorem mapM_length {α β : Type} {f : α → Except Abort β} : ∀ {l : List α} {v}, l.mapM f = .ok v → v.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    rcases e : f a with _ | y <;> rw [e] at h <;> try cases h
    rcases e' : l.mapM f with _ | w <;> rw [e'] at h <;> cases h
    simp [mapM_length e']
theorem add_gap_spec {R : Rig Γ} {p Z z} (c : Rigged R p Z z) {h pid μ} (k : Keeps R p Z z h pid μ) (s : Usize) (hs : s.val < Z.series) {x v} (hx : Is x v)
    (g : Slice field.Fe) {w} (hg : Holds g.val w) (lg : Z.coin = true → Γ.row.active < w.length) {a u} (ha : Is a u) (y : Slice field.Fe) {e} (hy : Holds y.val [e]) :
    blocks.add_gap z h s x g a y ⦃ t => Holds t.val [e + if Z.coin then w[Γ.row.active]! * u * (μ[31 * s.val + 1]! - v * blind R pid) else 0] ⦄ := by
  have zn := c.sizes.2.2.2.2.2.1
  unfold blocks.add_gap
  rw [c.sizes.1]
  split
  · rename_i co
    have := lg co; have := hg.length; have ly : y.val.length = 1 := hy.length
    step as ⟨f, hf⟩
    step as ⟨f1, h1⟩
    step with mul_is (h1 ▸ hg.get _ _) ha as ⟨f2, h2⟩
    step with gap_spec c k s hs co hx as ⟨f3, h3⟩
    step with mul_is h2 h3 as ⟨f4, h4⟩
    step with add_is (hf ▸ hy.get _ _) h4 as ⟨f5, h5⟩
    step as ⟨t, ht⟩
    obtain ⟨d, ed⟩ := List.length_eq_one_iff.1 ly
    exact holds_one (d := f5) (by rw [ht]; simp [ed]) (by simpa [zn] using h5)
  · simpa using hy

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
set_option maxHeartbeats 1200000 in
theorem open_step (x : Slice U8) : Runs (blocks.Pool.open p x) (Holder.blocking (fun r _ => r) (H.opening O) (bytes x.val) s) (Gave (Stands key H O live)) := by
  have hk := h.1; have hz := h.2.1; have hw := c.c.words; have big := hw.max; have f := c.c.facts
  unfold blocks.Pool.open
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, hk]
  rcases e : p.stage with _ | _ | _ | _ | _ | q | _ <;> first | exact unready h (by simp [e]) _ _ _ | skip
  obtain ⟨r, rfl, hq⟩ := h.ready e
  refine block_frame hk hz hq x _ _ (fun _ _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q rd s hb hl hs h2 hu hq hused
  replace hu := hu.move (r' := put r b.val .used) rfl rfl rfl
  generalize r.x.blocks[b.val]! = y at hu ⊢
  refine Runs.mono (R := Left' H O p q (put r b.val .used) b.val) ?_ fun _ _ _ => left_move
  rw [show H.opening O r b.val y = H.opening O (put r b.val .used) b.val y from rfl]
  generalize put r b.val .used = r at hu hq ⊢
  have rg := c.rigged hz; have zn := hz.2.2.2.2.2.1; have zb := hz.2.2.1; have act := c.active
  have lb : b.val < q.pool.blocks.val.length := hq.lengths.1 ▸ hb
  have bp : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun e => by simp [e] at hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rcases u with _ | _ | _ | _ | own | _ | ⟨own, seen⟩ | _ | _ <;> rcases y with _ | _ | _ | _ | y | _ | ⟨y, w⟩ | _ | _ <;>
    first | exact hu.elim | exact Runs.ok rfl | skip
  on_goal 1 =>
    have ho := hu.1
    dsimp only
    rw [opening_proved, run_bind, run_need, hz.1]
    by_cases co : H.Z.coin = true
    · rw [if_pos co, if_neg (by simp [co])]; exact Runs.ok rfl
    rw [if_neg co, if_pos (by simpa using co)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind]
    refine (called_reads c hz hq b hb ho hl).bind ?_ fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    rintro ⟨seen, all⟩ r3 ⟨w, l⟩ s3 - ⟨hw', g2, g3, g4, g5⟩ - -
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine call_cut hw x p.z.signers (by omega) h2 (by rw [zn, ← hs]; exact g5) _ (Q := fun t => Runs t _ _) fun cut hc sc => ?_
    rw [zn, ← hs] at hc
    refine Runs.step (spec_mono (plain_view_spec hw own.ct cut sc all.deref (by rw [deref_val]; exact g4)) ?_)
    rintro ⟨vw, ws⟩ ⟨hv, hγ⟩
    dsimp only at hv hγ g2 g3 hw'
    rw [hc, deref_val, g2, ho.1] at hv hγ
    have lγ : Γ.row.active ≤ (plainView y.ct (s.take (50 + 2 * Γ.row.active)) l).2.length := by simp [plainView, g3]
    have lγ' : H.Z.coin = true → Γ.row.active < (plainView y.ct (s.take (50 + 2 * Γ.row.active)) l).2.length := by simp [co]
    generalize plainView y.ct (s.take (50 + 2 * Γ.row.active)) l = view at hv hγ lγ lγ' ⊢
    generalize hsec : alloc.vec.Vec.new (alloc.vec.Vec field.Fe) = sec
    have hp : H.Z.coin = true → ([] : List (List F)).length = Γ.row.active ∧ List.Forall₂ (fun a y => Holds a.val y ∧ y.length = 11) sec.val [] := by simp [co]
    generalize ([] : List (List F)) = parts at hp ⊢
  on_goal 2 =>
    obtain ⟨ho, hw', co, l2⟩ := hu
    have e2 := hw'.2.2.2.2.2.2.2.1
    have ls : seen.second.val.length = 352 := by rw [← l2, ← e2]; simp
    dsimp only
    rw [opening_folded, run_bind]
    have rl := listed_reads hw c.row hz H key.place c.place hq.1 seen.second.deref (by simp [ls]) hl
    rw [deref_val, e2] at rl
    refine rl.bind (fun all r9 l s3 _ q9 l9 _ => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Runs.step (spec_mono (done_spec l9) ?_)
    rintro _ rfl
    rw [run_bind, run_done]
    by_cases emp : s3 = []
    swap
    · simp only [if_neg emp, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    simp only [if_pos emp, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
    have la : all.val.length = Γ.row.active := by rw [← q9.2.1, ← q9.1]; simp [owned]
    refine Runs.step (spec_mono (second_view_spec hw seen.first hw'.2.2.2.2.2.2.1 all.deref (fun v hv => by
      have := q9.2.2 (bytes v.val) (q9.1 ▸ List.mem_map_of_mem (by simpa using hv))
      simp [ls] at this; show v.val.length < _; omega) (by simp [la]; omega)) ?_)
    rintro ⟨vw, ws⟩ ⟨hv, hγ⟩
    rw [deref_val, q9.1, hw'.2.2.2.2.2.1] at hv hγ
    refine Runs.step (spec_mono (seconds_spec hw all.deref) fun a ha => ?_)
    rw [deref_val, q9.1] at ha
    rw [run_bind, run_sure]
    rcases e3 : l.mapM (getAll 11) with er | parts <;> rw [e3] at ha <;> rcases a with sec | a <;> first | exact ha.elim | skip
    · cases (show a = er from ha); simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    have hp : H.Z.coin = true → parts.length = Γ.row.active ∧ List.Forall₂ (fun a y => Holds a.val y ∧ y.length = 11) sec.val parts :=
      fun _ => ⟨(mapM_length e3).trans q9.2.1, ha⟩
    have lγ' : H.Z.coin = true → Γ.row.active < (secondView w.first w.z l).2.length := by simp [secondView, q9.2.1]
    have lγ := (lγ' co).le
    simp only [branch_ok, bind_tc_ok, Except.map, Option.bind_eq_bind, Option.bind_some]
    generalize secondView w.first w.z l = view at hv hγ lγ lγ' ⊢
  all_goals
    have ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := hw'
    have ⟨sg, ⟨pid, _, _, _, kp, _⟩, _, _, m1, _, one, tw, ka⟩ := hq
    have ln := lengths_of H.rig f.2.1 H.Z r.x.pid r.x.μ (b.val / H.Z.blocks) b.val (w.call.k + 1)
    simp only [uncurry_apply_pair]
    refine Runs.step ?_; step as ⟨n, hn⟩
    rw [zb] at hn
    have nb : n.val < H.Z.series := hn ▸ (Nat.div_lt_iff_lt_mul bp).2 hb
    rw [parts_eq', bind_tc_ok]
    have ov : (match own.own with | none => blocks.own_values key q n | some v => ok v) ⦃ v => OwnIs H r.x.pid r.x.μ (b.val / H.Z.blocks) v ⦄ := by
      rcases eo : own.own with _ | v
      · exact hn ▸ own_values_spec c hz hq n nb
      · exact (spec_ok _).2 (ho.2.2.2.2.2.2.2.2.2 v eo)
    refine Runs.step (spec_mono ov fun vs ⟨⟨u1, u2⟩, s1, s2⟩ => ?_)
    dsimp only at u1 u2 s1 s2
    unfold closing
    rw [run_bind]
    refine Runs.bind (twists_runs c hz hq (own := { own with own := none }) ho.2.2.2.2.2.2.2.1 hw' s3) ?_
    rintro ⟨ts, own1⟩ _ - ⟨twl, rfl, t1, t2, t3, t4⟩
    dsimp only at t2 t3 t4
    simp only [uncurry_apply_pair, values.Held.impl.basis, bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    refine Runs.some (spec_bind (among_spec c hz sg) ?_)
    rintro ⟨wt, sm⟩ ⟨iw, is⟩
    have l1 : q.one.val.val.length = 1 := one.length
    have l2 := s1.length; have l3 := s2.length; have l4 := u2.length; have l5 := tw.length
    have la : key.active.val.length = Γ.row.active := by rw [← act.2.1, ← act.1]; simp
    simp only [uncurry_apply_pair]
    step as ⟨o, eo⟩
    refine spec_bind (apply_spec hw c.row hz O _ (x := w.call) (proofs := w.proofs) (twists := twl) (w := view.2) (second := (w.first, w.z, parts)) _ kp.basis a1
      (by rw [a2]; exact hn) H.K.active (by simp [act.1, act.2.1]) (by simp [la]) (by simpa using a4) a5 (by simpa using t2) t1 (holds_to hγ (by simp)) lγ
      (fun co => ⟨a6, a7, (hp co).1, by simpa using (hp co).2⟩) _ _ (holds_to u1 (by simp)) ln.2.2.2.2.1 (holds_to ka (by simp))
      (by rw [kappas_length]; simp [m1]) o (eo ▸ one.get 0 _)) fun ck hck => ?_
    step as ⟨a0, ea⟩
    step with mul_is iw (ea ▸ s1.get 0 _) as ⟨f2, h2'⟩
    step with sub_is hck h2' as ⟨f3, h3⟩
    refine spec_bind (add_gap_spec rg kp n nb a7 _ (holds_to hγ (by simp)) lγ' iw _ (holds_one rfl h3)) fun t ht => ?_
    have ek := a1.2.1
    have fa := c.fine.2.2.1
    step as ⟨i3, e3'⟩
    refine spec_bind (of_block_spec rg kp b i3 (by omega)) fun yb hyb => ?_
    rw [show i3.val = w.call.k + 1 by omega] at hyb
    have l6 := hyb.length
    step as ⟨b2, e2'⟩
    step as ⟨b3, e3''⟩
    step with plus_spec H.τ b2 b3 as ⟨b4, h4⟩
    refine spec_bind (all_chi_spec hw H.τ _ (Z := H.Z) (y := w.proofs) (by simpa using a4) (by omega)) fun b5 h5 => ?_
    step as ⟨b6, e6⟩
    step with times_spec H.τ b5 b6 as ⟨b7, h7⟩
    step with plus_spec H.τ b4 b7 as ⟨b8, h8⟩
    step as ⟨b9, e9⟩
    step with scale_spec H.τ b9 sm as ⟨c1, i1⟩
    step with plus_spec H.τ b8 c1 as ⟨c2, i2⟩
    step with staged_spec vw as ⟨v1, j1⟩
    refine spec_bind (pad_spec rg namedP _ (by omega) _ _ (holds_to ht rfl)) fun t1' k1 => ?_
    step with staged_spec vw as ⟨v2, j2⟩
    refine spec_bind (pad_big_spec rg namedL _ (by omega) _ _ (v := [bigVal H.τ c2]) rfl) fun t2' k2 => ?_
    refine spec_bind (write_spec hw _ (holds_to k1 (by simp)) (by simp [padded])) fun out hout => ?_
    have lo : out.val.length = 32 := by have := congrArg List.length hout; rw [flat_putF] at this; simpa [padded] using this
    refine spec_bind (write_big_spec hw H.τ _ (v := _) (show HoldsL _ _ _ by simpa using k2) out (by simp [paddedL, lo])) fun out1 hout1 => ?_
    step as ⟨_, back, _, hback⟩
    refine left_ok hback ?_ ⟨hv, t3 ▸ ho.2.2.2.1, t4 ▸ ho.2.2.2.2.2.2.2.2.1, ⟨u1, u2⟩, s1, s2⟩
    rw [hout1, hout, deref_val, j1, j2, hv, zn, i2, h8, h4, h7, i1, h5, is, big_at hyb _ e2', big_at u2 _ e3'', big_at tw _ e6, big_at s2 _ e9,
      pid, hn, ek]
    simp only [Holder.covered, Holder.both, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ln.2.2.2.2.2.2, List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getD_eq_getElem?_getD, Nat.add_sub_cancel, List.getElem!_cons_zero]
    rfl

end Refine.PingoHelped.Ahead
