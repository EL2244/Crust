import Refine.PingoHelped.Proof.Ahead.DeskAnsweredBase
/-! # Helpers ahead: Combine -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
open Common (q sampleInBall)
open _root_.JointTest (offsetVec)
open Refine.Mldsa (Poly Red rq used)
open Refine.Glaze.Ans (get_set)
open Fips204 (real ml65)
open Refine.Pingo.St Refine.Pingo.An
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

theorem offset_at (p : glaze.steer.Pick) (h1 : p.first = none) (o : ZMod 512 × Fin 8) (o1 : p.offset.1.val = o.1.val) (o2 : p.offset.2.val = o.2.val)
    (su : alloc.vec.Vec (Std.Array I64 256#usize)) (s2 : ∀ j < 5, ∀ i < 256, ((su.val[j]!).val[i]!).val = Glaze.Pick.shift (Glaze.pickOf p) j i) (l : Fin 5) (i : Fin 256) :
    ((su.val[l.val]!).val[i.val]!).val = offsetVec o (finProdFinEquiv (l, i)) := by
  rw [s2 l l.2 i i.2]
  simp only [Glaze.Pick.shift, Glaze.pickOf, h1, Option.map_none, Glaze.offset, o1, o2, offsetVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.ext_iff]
  have := i.2; have := ZMod.val_lt o.1
  split_ifs <;> first | rfl | (simp at * <;> omega)
theorem answered_did (hw : Words64) (h : IsDesk B co H D) (full : D.prime ≠ []) {s y} (hs : IsAsked H s y) (x : Slice (alloc.vec.Vec U8)) {A u}
    (hv : Verifies co.group.val A u) : let pk := bytes co.group.val.public.pk.val
    (y.block.pid ≠ D.pid ∨ y.call = none → Coordinator.answered co s x = .ok (.Err .Refused)) ∧
    ∀ c ∈ y.call, y.block.pid = D.pid → let ct := (bytes c.1.c_tilde.val).take 48
      let o := offsetVec (c.1.offset.1.val, .ofNat 8 c.1.offset.2.val)
      Coordinator.answered co s x ⦃ r => Res (fun a z => a.map Glaze.text = Mldsa.assembleOn ml65 A (.ofFn (sampleInBall (shake ct))) pk ct
          (polys (Common.modq o + z - Common.scale (sampleInBall (shake ct)) u)) (Mldsa.vi c.1.w1.val 6) ∧
        ∀ σ ∈ a, A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 →
          Fips204.verifyMu ml65 real used pk y.mu (Glaze.text σ) = some true) r (H.unlocked (owned x.val) D y.block.b y.view) ⦄ := by
  intro pk
  have ow := owns_eq h hs.1
  obtain ⟨⟨-, -, -, -, b5, -⟩, -, -, -, a4, -, -, -, -, a9, -⟩ := id hs
  refine ⟨fun e => ?_, ?_⟩
  · by_cases c : y.block.pid = D.pid
    · rw [e.resolve_left (not_not.2 c)] at a4
      have e : s.call = none := by generalize s.call = w at a4; cases a4; rfl
      simp only [Coordinator.answered, ow, if_pos c, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e]
    · simp only [Coordinator.answered, ow, if_neg c, branch_err, bind_tc_ok, residual_err]
  rintro ⟨pick, call, nm⟩ e own ct off
  rw [show y.call = _ from e] at a4
  rcases ec : s.call with _ | ⟨pick', cl, nm'⟩ <;> rw [ec] at a4 <;> cases a4
  rename_i a4
  obtain ⟨rfl, k2, -, ⟨h1, h2, p1, p2, hc, hfull⟩, k5, -⟩ := a4
  have eb : cl.b.val = y.block.b := k2.1.trans k5
  obtain ⟨o, eo, h3⟩ : ∃ o : ZMod 512 × Fin 8, off = offsetVec o ∧ (pick'.offset.1.val, pick'.offset.2.val) = (o.1.val, o.2.val) :=
    ⟨_, rfl, Prod.ext (ZMod.val_natCast_of_lt p1).symm (Nat.mod_eq_of_lt p2).symm⟩
  rw [eo]
  replace h1 : pick'.first = none := h1
  replace h2 : pick'.w1.length = 6 := h2
  have f := h.facts; have big := hw.max
  obtain ⟨-, -, z3, -, -, z6, fine⟩ := h.sizes.1
  obtain ⟨-, -, F3, F4⟩ := h.kept.2.2.2 full
  have lp := h.sums.2.2.2.1.length
  have lb : co.binary.val.length = D.binary.length := by rw [← h.sums.2.2.2.2, List.length_map]
  have b5 : y.block.b < H.Z.series * H.Z.blocks := b5
  have ls : y.block.b / H.Z.blocks < H.Z.series := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have s16 := fine.1
  have pb : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun k => by simp [k] at b5
  have os : Γ.row.active ≤ H.Z.ofSeries Γ ∧ H.Z.ofSeries Γ ≤ 17 * 344 := by
    unfold Form.ofSeries Form.places; split <;> omega
  have resp : names.RESPONSE ⦃ i => i.val = 3680 ⦄ := by unfold names.RESPONSE; step*
  unfold Coordinator.answered Holder.unlocked
  simp only [ow, if_pos own, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ec, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step with resp as ⟨i1, h1'⟩
  step as ⟨i2, h2'⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [z6, show i2.val = 64 * Γ.row.active + 3680 by scalar_tac] at hr
  subst hr
  by_cases c : Counted (owned x.val) Γ.row.active (64 * Γ.row.active + 3680)
  swap
  · simp only [c, if_false, not_false_eq_true, if_true, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [c, if_true, not_true_eq_false, if_false, branch_ok, bind_tc_ok]
  step as ⟨j, hj⟩
  rw [eb, z3] at hj
  rw [← hj] at ls ⊢
  step as ⟨i3, e3⟩
  step with (sizes_spec hw h.row h.sizes.1).2.2.2.1 as ⟨i4, e4⟩
  have m1 : (j.val + 1) * H.Z.ofSeries Γ ≤ H.Z.series * H.Z.ofSeries Γ := Nat.mul_le_mul_right _ ls
  have m2 : H.Z.series * H.Z.ofSeries Γ ≤ 2 ^ 16 * (17 * 344) := Nat.mul_le_mul s16.le os.2
  have m3 : H.Z.ofSeries Γ ≤ (j.val + 1) * H.Z.ofSeries Γ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have m4 : (j.val + 1) * (1 + Γ.row.active) ≤ H.Z.series * (1 + Γ.row.active) := Nat.mul_le_mul_right _ ls
  have m5 : H.Z.series * (1 + Γ.row.active) ≤ 2 ^ 16 * 18 := Nat.mul_le_mul s16.le (by omega)
  rw [Nat.succ_mul] at m4
  step with Usize.mul_spec (x := i3) (y := i4) (by rw [e3, e4]; omega) as ⟨en, e5⟩
  rw [e3, e4] at e5
  step as ⟨i5, e6⟩
  step with Usize.mul_spec (x := j) (y := i5) (by rw [e6, z6]; omega) as ⟨i6, e7⟩
  rw [e6, z6] at e7
  generalize (j.val + 1) * H.Z.ofSeries Γ = P at *
  generalize j.val * (1 + Γ.row.active) = P' at *
  generalize H.Z.series * H.Z.ofSeries Γ = P2 at *
  generalize H.Z.series * (1 + Γ.row.active) = P3 at *
  step as ⟨fr, e8⟩
  step as ⟨i7, e9⟩
  step as ⟨s1, g1, _⟩
  step with alloc.slice.Slice.to_vec_spec field.Fe.Insts.CoreCloneClone s1 (fun _ _ => rfl) as ⟨keys, g2⟩
  step as ⟨i8, e10⟩
  step as ⟨s2, g3, _⟩
  step with alloc.slice.Slice.to_vec_spec binary.Big.Insts.CoreCloneClone s2 (fun _ _ => rfl) as ⟨twins, g4⟩
  refine spec_bind (Glaze.Steer.rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 5#usize) fun z ⟨z1, z2⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have ek := keys_cut h.sums.2.2.2.1 i7.val Γ.row.active (by omega) keys.slice.val (by rw [← g2, g1, List.slice, show en.val - i7.val = Γ.row.active by omega])
  have et := twins_cut h.sums.2.2.2.2 fr.val Γ.row.active (by omega) twins.slice.val (by rw [← g4, g3, List.slice, show i8.val - fr.val = Γ.row.active by omega])
  rw [e9, e5, z6] at ek
  rw [e8, e7] at et
  refine spec_bind (add_answers_spec hw H.τ x _ _ _ _ ek et (by omega) z.slice
    (five_of (z := z.val) z1 fun m => ⟨fun i hi => by rw [z2 m m.2 i hi]; decide, fun i => by rw [z2 m m.2 i i.2]; simp⟩)) ?_
  rintro ⟨r, k', t', z'⟩ hr
  show _ ⦃ r => Res _ r ((owned x.val).mapM (front · (replyOf H.τ Γ.row.active)) >>= _) ⦄
  generalize (owned x.val).mapM (front · (replyOf H.τ Γ.row.active)) = w at hr ⊢
  rcases r with _ | er <;> rcases w with ez | l <;> try exact hr.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have lo := h.order
  step with unlock_spec hw H.τ co.z.signers co.order (by omega) s.view ⟨k'⟩ ⟨t'⟩ _ _ (z6 ▸ hr.1) (z6 ▸ hr.2.1) ⟨z'⟩ hr.2.2 as ⟨z2, hz⟩
  rw [z6, ← h.active, a9] at hz
  step with challenge_spec pick'.c_tilde.to_slice (by simp) as ⟨ch, _, c1, c2, _⟩
  rw [to_slice_val] at c2
  obtain ⟨o1, o2⟩ := Prod.mk.inj h3
  step with Glaze.Comb.offset_spec params.FORMAT pick' (o1 ▸ ZMod.val_lt _) (by have := o.2.2; omega) as ⟨su, s1, s2⟩
  have fm : params.FORMAT = .MlDsa65 := by simp [params.FORMAT]
  rw [fm] at s1 s2
  refine spec_bind (last_spec co.group.val z2 u _ hv.fraction hz ch _ c1 c2 su (offsetVec o) (offset_small o) ⟨s1, offset_at pick' h1 o o1 o2 su s2⟩) ?_
  rintro ⟨_, w⟩ ⟨rfl, w1, w2⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (Cb.finish65 hw hv pick' h2 w _ ⟨w1, w2⟩) fun r hr => (spec_ok _).2 ?_
  exact ⟨hr, fun σ hσ hA => (accepts (by simpa [pk] using hv.pk) (by rw [← hr, show r = some σ from hσ]; rfl) hA hc).2 hfull⟩

end Refine.PingoHelped.Ahead
