import Refine.PingoHelped.Proof.Dealt.Steps.Frame
import Refine.PingoHelped.Proof.Dealt.Steps.LinkBase
import Refine.Pingo.Proof.Steps.Prove
/-! # Prove -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)

open Refine.Pingo.Pv (swap_spec at_map sure_fixed path_length ints_self)

theorem Lk.radius_spec (l : glaze.latent.Latent) (h : |l.rho.val| < 2 ^ 119) :
    pingo.latent.radius l ⦃ r => r.val = (l.rho.val + 2 ^ 99) / 2 ^ 100 ∧ |r.val| < 2 ^ 20 ⦄ := by
  obtain ⟨h0, h1⟩ := abs_lt.1 h
  unfold pingo.latent.radius
  have a : pingo.latent.RHO_BITS.val = 112 := by simp [pingo.latent.RHO_BITS]
  have b : pingo.params.RADIUS_BITS.val = 12 := by simp [pingo.params.RADIUS_BITS]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  have v2 : i2.val = 2 ^ 99 := by
    rw [hi2, show i1.val = 99 by omega]; simp only [I128.size, I128.numBits]; decide
  step as ⟨i3, hi3⟩
  have v3 : i3.val = l.rho.val + 2 ^ 99 := by
    rw [hi3, core.num.I128.wrapping_add_val_eq, v2]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  rw [v3, show i4.val = 100 by omega, Int.shiftRight_eq_div_pow] at hi5
  have e : (IScalar.cast .I64 i5).val = (l.rho.val + 2 ^ 99) / 2 ^ 100 := by
    rw [IScalar.cast_val_eq, hi5]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
  exact ⟨e, by rw [e, abs_lt]; omega⟩
theorem Lk.masks_spec : relation.MASKS ⦃ r => r.val = 462 ⦄ := by
  unfold relation.MASKS
  have : relation.FOLD.val = 19 := by simp [relation.FOLD]
  have : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
theorem Lk.ints_at {N : Usize} {n : ℕ} (a : Std.Array I64 N) (h : N.val = n) : IntsAre a.val fun i : Fin n => (ints a.val)[i.val]! := by
  have l : (ints a.val).length = n := (ints_length _).trans (a.property.trans h)
  exact List.ext_getElem (by simp [← l]) fun i h1 _ => by rw [List.getElem_ofFn, getElem!_pos]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem proves' : Proves := by
  intro _ hw key S O live p s x hk hm h fresh
  have c : Ctx key S O live p.layout := ⟨hw, hk, hm, h.2.1⟩
  unfold dealt.session.block.Pool.prove
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, h.1]
  refine Runs.step (spec_mono (party_spec c) fun me hme => ?_)
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.stage = .Ready a b) ∨ ∀ a b, p.stage ≠ .Ready a b := by
    cases p.stage <;> simp
  swap
  · have := unready h e (fun y tr _ _ b => S.prove O y tr b (bytes fresh.val)) (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ _ e').elim
  obtain ⟨y, tr, linked, vs, rfl, hs⟩ := h.ready e
  rw [e]
  obtain rfl : tr = bytes ready.tr.val := hs.2.1.symm
  refine block_frame h.1 h.2.1 hs x _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r hb _ _ _ l hu hq ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = v at hu ha ⊢
  generalize (bytes x.val).drop 2 = s at l ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok (.err hq) | skip
  rename_i early drawn ct scored ea a ct' picks sent
  obtain ⟨⟨-, hmade, e3, e4⟩, ⟨d1, d2, d3, -, d5, d6, d7⟩, rfl, s1, s2, s3, s4, s5, s6⟩ := hu
  have ha := ha (by simp)
  have mx := hw.max
  have t : key.group.val.d.row.t.val = 25 := Lk.t_val c
  obtain ⟨lb, la, b16, s16, -, most⟩ := h.2.1
  have ⟨p1, ⟨q1, _, q3, _, q5, q6, q7, _⟩, _⟩ := hq
  dsimp only at p1 q1 q3 q5 q6 q7
  have j := hk.place.2.1
  simp only [Signer.prove, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  refine (attempt_reads c l).bind (fun k r5 k' s5' _ ⟨ek, hk'⟩ l5 _ => ?_) fun er r' _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (.err hq)
  subst ek
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [show many 25 score' = many key.group.val.d.row.t.val score' by rw [t]]
  refine (scores_reads l5 _).bind (fun o r7 o' s7 _ ⟨eo, lo, _⟩ l7 _ => ?_) fun er r' _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (.err hq)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l7) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (.err hq)
  subst hs0
  simp only [branch_ok, bind_tc_ok, Option.bind_some]
  have lp : scored.picks.val.length = S.size := by rw [s2]; simpa using s1
  refine Runs.step (spec_mono (swap_spec Global scored.picks k (by omega)) ?_)
  rintro ⟨o2, _⟩ (e2 : o2 = _)
  have pk : picks[k.val]? = some picks[k.val]! := by rw [getElem!_pos picks _ (by omega), List.getElem?_eq_getElem]
  rw [at_map s2 pk] at e2
  subst e2
  rcases hpick : picks[k.val]! with _ | ⟨pc, n⟩
  · simp only [uncurry_apply_pair, Option.map_none, core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (.err hq)
  rw [hpick] at pk
  obtain ⟨c1, n1, hvoid⟩ := s6 _ _ _ pk
  simp only [uncurry_apply_pair, Option.map_some, core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.elim_some, run_need, Option.bind_some]
  have ls : scored.sent.val.length = S.size := by rw [← s5, ← s4, nats_length]
  have lo' : o.val.length = 25 := by rw [← t, ← lo, ← eo, nats_length]
  have idx : b.val * S.size + k.val < S.blocks * S.size := by nlinarith
  have lm : q.passed.coins.masked.val.length = S.blocks * S.size := by rw [← q5, ← q1, nats_length]
  refine Runs.step ?_; step as ⟨sn, hsn⟩
  have esn : sn.val = sent[k.val]! := by rw [← s4, nats_get _ _ (by omega), hsn]
  refine Runs.step ?_; step as ⟨i3, hi3⟩
  refine Runs.step ?_; step as ⟨i4, hi4⟩
  rw [hi3, la] at hi4
  refine Runs.step ?_; step as ⟨i2, hi2⟩
  have ei2 : i2.val = o'[S.j]! := by rw [← eo, ← hme, nats_get _ _ (by omega), hi2]
  by_cases ne : i2 = sn
  swap
  · rw [if_pos (by simpa using ne), if_neg fun hh => ne (UScalar.eq_of_val_eq (by rw [ei2, esn, hh.1]))]; exact Runs.ok (.err hq)
  rw [if_neg (by simp [ne])]
  refine Runs.step ?_; step as ⟨i5, hi5⟩
  have nm := names' hw _ _ _ hk.group h.2.1
  refine Runs.step (spec_mono (nm.2.2.2.2.2.2.2.2.2.2 i5 _ (by simp; omega)) fun b1 hb1 => ?_)
  rw [deref_val, eo, show i5.val = y.passed.coins[b.val * S.size + k.val]! by rw [← q1, ← hi4, nats_get _ _ (by omega), hi5]] at hb1
  cases b1
  · rw [if_neg (by simp), if_neg fun hh => by simpa using hb1.2 hh.2]; exact Runs.ok (.err hq)
  rw [if_pos rfl, if_pos ⟨by rw [← ei2, ← esn, ne], hb1.1 rfl⟩]
  obtain ⟨z, hz⟩ : ∃ z, a[k.val]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨fx, -, sh, rho, w, hw1, vd⟩ := d7 _ z hz
  have hw1 : O.twist (bytes ready.tr.val) b.val k.val S.j = some w := hw1
  have tw := hm.twist ready.tr b k me
  rw [hme, hw1] at tw
  simp only [run_ends, hw1, hz, Option.map_some, Option.elim_some, Option.bind_some]
  refine Runs.step (spec_mono tw ?_)
  rintro w ⟨rfl, -, w2⟩
  refine Runs.step (spec_mono (w2 (vd ▸ hvoid z hz)) fun mt hmt => ?_)
  have k13 : pingo.params.SCORE_BITS.val = 13 := by simp [pingo.params.SCORE_BITS]
  have lown : q.passed.own.val.length = 13 * (S.blocks * S.size + S.blocks) + 160 := by rw [← q6, ← q3, nats_length]
  have bits : ∀ v ∈ q.passed.own.deref.val, v.val ≤ 1 := fun v hv => q7 _ (by rw [← q3]; exact List.mem_map_of_mem (by simpa using hv))
  refine Runs.step ?_; step as ⟨i6, hi6⟩
  refine Runs.step (spec_mono (thirteen_spec _ i6 (by rw [k13] at hi6; simp; omega) bits) fun mask ⟨hmask, m13⟩ => ?_)
  refine Runs.step (spec_mono (first_twin_spec c) fun ft hft => ?_)
  have hft' : ft.val = 13 * (S.blocks * S.size) := hft
  refine Runs.step ?_; step as ⟨i7, hi7⟩
  refine Runs.step ?_; step as ⟨i8, hi8⟩
  refine Runs.step (spec_mono (thirteen_spec _ i8 (by rw [k13] at hi7; simp; omega) bits) fun twins ⟨htw, t13⟩ => ?_)
  rw [deref_val, q3, hi6, k13, hi4] at hmask
  rw [deref_val, q3, hi8, hi7, k13, hft] at htw
  rw [← hmask, ← htw]
  simp only [lift, bind_tc_ok, _root_.ct.open]
  refine Runs.step (spec_mono (input_spec hw q.pid _ (by simp)) fun v hv => ?_)
  have hv : bytes (alloc.vec.Vec.deref v).val = input y.pid [b.val, S.j] := by simpa [nats, p1, hme] using hv
  have lpid : y.pid.length = 64 := by rw [← p1]; simp
  have lv : (alloc.vec.Vec.deref v).length = 68 := by simpa [input_length, lpid] using congrArg List.length hv
  have h48 : pingo.names.HASH.val = 48 := by simp [pingo.names.HASH]
  have l64 : pc.c_tilde.to_slice.length = 64 := by simp
  refine Runs.step ?_; step as ⟨s3', hs3, ls3⟩
  have hs3 : bytes s3'.val = hashOf pc := by rw [hs3, h48]; simp [List.slice, bytes, List.map_take, hashOf]
  refine Runs.step (spec_mono (statement_spec hw _ ct k s3' (by unfold Short; omega) (by unfold Short; scalar_tac)) fun st hst => ?_)
  rw [hv, hs3] at hst
  refine Runs.step (spec_mono (kappa_half_spec _ _ hk.turn.2.1) fun kap hkap => ?_)
  have lf : drawn.fixed.val.length = S.size := by rw [d2]; simpa using d1
  have ll : drawn.latents.val.length = S.size := by rw [d5]; simpa using d1
  have lsc : scored.scores.val.val.length = S.size := by simpa [s1] using congrArg List.length s3
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, _root_.ct.open_slice]
  refine Runs.step ?_; step as ⟨fixed, hfixed⟩
  obtain rfl : fixed = z.fixed := hfixed.trans (at_map d2 hz _)
  refine Runs.step ?_; step as ⟨lat, hlat⟩
  obtain rfl : lat = z.latent := hlat.trans (at_map d5 hz _)
  refine Runs.step (spec_mono (Lk.radius_spec z.latent rho) fun rad ⟨hrad, r20⟩ => ?_)
  refine Runs.step ?_; step as ⟨sc, hsc⟩
  have esc : sc.val = n := by
    have := at_map s3 pk (by simp; omega)
    simpa [ints, ← hsc] using this
  refine Runs.step (spec_mono (draws_spec c q.pid b 8#u8 fresh) fun dr hdr => ?_)
  refine Runs.step (spec_mono Lk.masks_spec fun n462 h462 => ?_)
  have ⟨m1, m2, m3, _, _, m5, m6, _⟩ := hmade
  have z462 : 462 ≤ ea.made.zero.length := by rw [m6]; unfold Group.blockDeal; dsimp only; split <;> omega
  have lz := Lk.are_length m3
  refine Runs.step ?_; step as ⟨zero, hzero, _⟩
  refine Runs.step (spec_mono nm.2.2.2.2.2.2.1 fun nb hnb => ?_)
  have lzt : (ea.made.zero.take 462).length = 462 := by rw [List.length_take]; omega
  have run := (provers hw dr _ 0 zero (ea.made.zero.take 462) hdr (by rw [hzero, h462]; simpa [List.slice] using Lk.are_take m3 462)).1 S.numbers
    (Signer.publicOf O y b.val (bytes ct.val) k.val S.j pc w sent[k.val]! (mask.val ^^^ twins.val))
    ⟨fun t => (ints z.fixed.base.a.val)[t.val]!, fun t => (nats z.fixed.u.val)[t.val]!, z.latent.shell.val, (z.latent.rho.val + 2 ^ 99) / 2 ^ 100,
      S.κ, n, mask.val, twins.val⟩ nb ⟨st.deref, pc.c, mt.deref, w.shifts, sn, mask ^^^ twins⟩
    ⟨z.fixed.base.a, z.fixed.u, z.latent.shell, rad, kap, sc, mask, twins⟩ hnb ?_ ?_ lzt
  rotate_left
  · have two (a : Std.Array U32 2#usize) (t : Fin 2) : a.val[t.val]! ∈ a.val := by
      rw [getElem!_pos a.val _ (by rw [a.property]; exact t.2)]; exact List.getElem_mem _
    refine ⟨(deref_val st).symm ▸ hst, ?_, ints_self _ rfl, fun i => c1 _ ?_, (deref_val mt).symm ▸ hmt.1, hmt.2.1, ?_, fun t => hmt.2.2 _ (two _ t), esn, UScalar.val_xor ..⟩
    · have := congrArg List.length hst
      simp [statement, input_length, lpid, two_length, hashOf] at this
      show (alloc.vec.Vec.deref st).length < _
      simp; omega
    · rw [getElem!_pos pc.c.val _ (by simp)]; exact List.getElem_mem _
    · refine List.ext_getElem (by simp) fun i h1 _ => ?_
      simp only [nats, List.getElem_map, List.getElem_ofFn, Signer.publicOf, shiftsOf]
      rw [getElem!_pos]
  · refine ⟨Lk.ints_at _ rfl, ?_, rfl, hrad, hkap, esc, rfl, rfl, fun i => ?_, fun t => ?_, sh.trans (by norm_num), hrad ▸ r20,
      fun t => (hk.turn.2.2 t).trans_lt (by norm_num), n1⟩
    · exact List.ext_getElem (by simp) fun i h1 _ => by rw [List.getElem_ofFn]; exact (getElem!_pos (nats z.fixed.u.val) i h1).symm
    · dsimp only
      rw [ints_get _ _ (by simp)]
      exact (fx.1 _ (List.getElem_mem _)).trans_lt (by norm_num)
    · dsimp only
      rw [nats_get _ _ (by rw [z.fixed.u.property]; exact t.2)]
      exact fx.2 _ (List.getElem_mem _)
  rw [p1] at run
  simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Option.bind_some]
  refine Runs.bind run ?_
  rintro ⟨bd, _⟩ ⟨w', _⟩ e' ⟨hr, -⟩
  simp only [Lk.run_lifted, uncurry_apply_pair]
  rcases bd with bd | bd <;> rcases w' with w' | w' <;> first | exact hr.elim | skip
  swap
  · obtain rfl : bd = w' := hr
    simp only [branch_err, bind_tc_ok, residual_err]
    exact Runs.ok (.err hq)
  have lw := Lk.proof_length e' lzt
  obtain rfl : bytes bd.val = w' := hr
  rw [bytes_length] at lw
  simp only [branch_ok, bind_tc_ok, to_vec_eq]
  refine Runs.some ?_
  have lsa : drawn.salts.val.val.length = S.size := by simpa [d1] using congrArg List.length d3
  step as ⟨sa, hsa⟩
  have esa : bytes sa.val = z.salt := by
    have := at_map d3 hz (by simp; omega)
    simpa [← hsa] using this
  have dk : k.val < 2 ^ Nat.clog 2 ea.leaves.length := lt_of_lt_of_le (e3 ▸ hk') (Nat.le_pow_clog (by norm_num) _)
  step with path_spec hw _ ea.leaves (alloc.vec.Vec.deref early.nodes) k (by simpa using e4) dk as ⟨pt, hpt⟩
  have lpt : pt.val.length ≤ 16 := by
    have := path_length _ _ _ _ _ _ hpt
    have : Nat.clog 2 ea.leaves.length ≤ 16 := Lk.clog_le (by omega)
    simp only [List.length_map] at *
    omega
  rw [e3] at hpt
  have ept := sure_fixed hpt
  unfold dealt.session.block.Pool.prove_loop
  refine spec_bind (Pv.append_loop hw pt.val (fun a => bytes a.val) (fun a => by simp) _ _ _ (by simp) (by omega) (by simp) ?_ ?_) fun v1 h1 => ?_
  · intro i it it' v h e hl
    simp only [dealt.session.block.Pool.prove_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step with extend_spec v a.to_slice (by simp; scalar_tac) as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, ha]; simp⟩
  · intro it it' v e; simp [dealt.session.block.Pool.prove_loop.body, e]
  have l1 : v1.val.length ≤ 32 + 64 * 16 := by
    have := congrArg List.length h1
    rw [bytes_length, List.length_append, Lk.flat_length _ 64 (fun a => by simp)] at this
    simp at this; omega
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v2 h2 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h2]; omega)) fun v3 h3 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h2, h3]; omega)) fun v4 h4 => ?_
  have l4 : v4.val.length < 2 ^ 32 := by simp [h2, h3, h4]; omega
  have ll' := congrArg List.length m1
  rw [bytes_length] at ll'
  rw [vec_clone, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v5 h5 => ?_
  have ln : drawn.nonces.val.length = S.size := d6.length_eq.trans d1
  step with swap_spec Global drawn.nonces k (by omega) as ⟨nn, _, hnn⟩
  have lbl : q.blocks.val.length = S.blocks := hq.2.2.2.2.2.2.2.2.1
  step as ⟨_, back, _, hb1'⟩
  subst hb1'
  have e4' : bytes v4.val = z.salt ++ (pt.val.map Pingo.dig).flatMap List.ofFn ++ ea.made.root ++ two (mask.val ^^^ twins.val) ++ bytes bd.val := by
    rw [h4, h3, h2, bytes_append, bytes_append, bytes_append, h1, to_slice_val, to_slice_val, m2, u16_to_le, deref_val, vec_mk_val, to_slice_val, esa,
      List.flatMap_map]
    have (a : Digest) : List.ofFn (Pingo.dig a) = bytes a.val := ofFn_fixed 64 _ a.property
    simp only [this, two, UScalar.val_xor]
  unfold Signer.depth
  rw [ept, ← e4']
  refine Leaves.put hq hb (by simp) ?_ ha (alloc.vec.Vec.set_val_eq ..) (by rw [h5, bytes_append, deref_val, m1])
  refine ⟨rfl, rfl, rfl, c1, esn, rfl, by simpa using l4, rfl, hmt, hmade, ?_⟩
  obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  exact hnn ▸ d6.get (by omega) hk2

end Refine.PingoHelped.Dealt
