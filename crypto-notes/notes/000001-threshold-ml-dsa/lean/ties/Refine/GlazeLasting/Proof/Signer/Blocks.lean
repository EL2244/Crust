import Refine.GlazeLasting.Proof.Signer.Gates
/-! # The steps of a block, as calls of the signer -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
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
open glaze_lasting.error (Abort)

variable [Ext] [Store.Laws] [Early.Laws] {O : Relation.Fns} {C : Check.Fns} [T : Late.Laws O C] {g : keys.Group} {A Φ} {K : keys.Key} {s : sign.Signer}
  {σ : Signer O.Part} {L : store.Loaded} {l : Loaded} (h : Premises g A Φ K) (I : SignerIs O g A Φ K s σ) (hL : IsLoaded L l) (on : σ.On (keyOf g A K) l)
  (m : Slice U8) (hm : m.length < 2 ^ 32)
abbrev Sent (O : Relation.Fns) (g : keys.Group) (A : Glaze.Dealer.Matrix g.public.format) (Φ : Glaze.Steering.File) (K : keys.Key) (L : store.Loaded)
  (r : core.result.Result (Vec U8) Abort × sign.Signer) (y : Except Abort Out × Signer O.Part × Loaded) : Prop := Told (some <| .Send ·) O g A Φ K r.1 r.2 L y
theorem arc {T : Type} (x : T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global (⟨x⟩ : alloc.sync.Arc T) = ok x := rfl
theorem names_spec (K : keys.Key) ν (a : Digest) (set : Slice Usize) : sign.names K a set ⦃ c =>
    c = true ↔ bytes a.val = (keyWith K ν).group ∧ nats set.val = (keyWith K ν).set ⦄ := by
  simp only [sign.names, kd, array_eq, bind_tc_ok]
  split
  · rename_i h
    refine spec_bind (vec_full _) fun x ex => ?_
    rw [GlazeJoined.Sign.sizes_eq, spec_ok, decide_eq_true_eq, ex, of_decide_eq_true h]
    exact ⟨fun e => ⟨rfl, congrArg nats e⟩, fun e => GlazeJoined.Sign.nats_inj.1 e.2⟩
  · rename_i h
    exact (spec_ok _).2 ⟨nofun, fun e => absurd (decide_eq_true (Std.Array.ext _ _ (bytes_inj.1 e.1))) h⟩

include h I hL on hm
theorem commit_call (u : Seed) : Runs (s.commit L m u) (σ.onBlock l (.ok ()) (·.commit cshake (setting g A Φ) (keyOf g A K) (bytes m.val) (bytes u.val)))
    (Sent O g A Φ K L) := by
  unfold sign.Signer.commit
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, I.group, I.key, arc, lift]
  have := (Early.Laws.steps m u.to_slice h G hm (by simp)).1
  rw [to_slice_val] at this
  exact on_pool I hL G o Rules.commit_calm this
theorem score_call (u : Seed) : Runs (s.score L m u) (σ.onBlock l (.ok ()) (·.score cshake (setting g A Φ) (keyOf g A K) (bytes m.val) (bytes u.val)))
    (Sent O g A Φ K L) := by
  unfold sign.Signer.score
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, I.group, I.key, arc, lift]
  have := (Early.Laws.steps m u.to_slice h G hm (by simp)).2.2
  rw [to_slice_val] at this
  exact on_pool I hL G o Rules.score_calm this
theorem reveal_call (a : glaze_joined.sign.Approval) (ha : a.message.length < 2 ^ 32) : Runs (s.reveal L m a)
    (σ.onBlock l (need (bytes a.key.val = (keyOf g A K).group ∧ nats a.set.val = (keyOf g A K).set) .Task)
      (·.reveal cshake (setting g A Φ) (bytes m.val) (bytes a.message.val))) (Sent O g A Φ K L) := by
  unfold sign.Signer.reveal
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, I.key]
  refine rb (names_spec K (keyOf g A K).nonce a.key a.set) fun c hc => on_check (bytes a.key.val = (keyOf g A K).group ∧ nats a.set.val = (keyOf g A K).set) hc (fun he => ?_) fun _ he => ?_
  · simp only [he, branch_err, residual, bind_tc_ok]; exact no hL _ _ I on
  simp only [he, branch_ok, bind_tc_ok, e, I.group, arc]
  exact on_pool I hL G o Rules.reveal_calm (Early.Laws.steps m a.message h G hm ha).2.1
include T
theorem prove_call (u : Seed) : Runs (s.prove L m u) (σ.onBlock l (need ((keyOf g A K).form.1 ≠ 4) .Task)
    (·.prove cshake (setting g A Φ) (keyOf g A K) (bytes m.val) (bytes u.val))) (Sent O g A Φ K L) := by
  unfold sign.Signer.prove
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, I.key, kd]
  refine rb (GlazeJoined.tossed_spec K.form) fun c hc => on_check ((keyOf g A K).form.1 ≠ 4) (by rw [decide_eq_true_eq]; exact not_congr hc) (fun he => ?_) fun _ he => ?_
  · simp only [he, branch_err, residual, bind_tc_ok]; exact no hL _ _ I on
  simp only [he, branch_ok, bind_tc_ok, e, I.group, arc, lift]
  have := (Late.Laws.prove m u.to_slice h G hm (by simp))
  rw [to_slice_val] at this
  exact on_pool I hL G o Rules.prove_calm this
theorem fix_call (u : Seed) : Runs (sign.tossed.Signer.fix s L m u) (σ.onBlock l (need ((keyOf g A K).form.1 = 4) .Task)
    (·.fix cshake (setting g A Φ) (keyOf g A K) (bytes m.val) (bytes u.val))) (Sent O g A Φ K L) := by
  unfold sign.tossed.Signer.fix
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, I.key, kd]
  refine rb (GlazeJoined.tossed_spec K.form) fun c hc => on_check ((keyOf g A K).form.1 = 4) hc (fun he => ?_) fun q he => ?_
  · simp only [he, branch_err, residual, bind_tc_ok]; exact no hL _ _ I on
  simp only [he, branch_ok, bind_tc_ok, e, I.group, arc, lift]
  have := (Late.Laws.fix m u.to_slice h G (G.key.2.2.2.2.2 (G.key.1.2.1 ▸ q)) hm (by simp))
  rw [to_slice_val] at this
  exact on_pool I hL G o Rules.fix_calm this
omit h
theorem weigh_call : Runs (s.weigh L m) (σ.onBlock l (.ok ()) (·.weigh cshake C (setting g A Φ) l (bytes m.val))) (Sent O g A Φ K L) := by
  unfold sign.Signer.weigh
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, I.group, I.key]
  exact on_pool I hL G o Rules.weigh_calm ((Late.Laws.weigh m G n hL o hm).mono fun _ _ _ x => x.1)
theorem open_call : Runs (sign.tossed.Signer.open s L m) (σ.onBlock l (.ok ()) (·.open cshake C (setting g A Φ) l (bytes m.val))) (Sent O g A Φ K L) := by
  unfold sign.tossed.Signer.open
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, I.group, I.key]
  exact on_pool I hL G o Rules.open_calm ((Late.Laws.open m G n hL o hm).mono fun _ _ _ x => x.1)
theorem call_call : Runs (sign.tossed.Signer.call s L m) (σ.onBlock l (.ok ()) (·.call cshake (bytes m.val))) (Sent O g A Φ K L) := by
  unfold sign.tossed.Signer.call
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, I.group, I.key]
  exact on_pool I hL G o Rules.call_calm (Late.Laws.call m G hm)
theorem answer_call : Runs (s.answer L m) (σ.answer C l (bytes m.val)) fun r y => Told (some <| .Write ·) O g A Φ K r.1 r.2.1 r.2.2 y := by
  unfold sign.Signer.answer
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no' hL _ e J o) fun p P e _ G o n => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, sign.Pool.answering, bind_assoc]
  refine on_outcome (Early.Laws.block m G) (fun x he => ?_) fun b he => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind]; exact no' hL _ _ I on
  have hb := (block_lt he).1
  simp only [he, branch_ok, bind_tc_ok, ok_bind, bind_assoc]
  refine rb (G.at hb) ?_
  rintro x ⟨-, hx⟩
  have ts := G.tossed hb
  generalize P.state[b.val]! = X at hx ts
  cases x <;> cases X <;> simp only [BlockIs] at hx <;> simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, residual]
  all_goals try exact no' hL _ .State I on
  refine Glaze.Runs.map (Late.Laws.test b m G n hL o hb (ts nofun) hm) ?_
  rintro ⟨r, p', L'⟩ ⟨y, P', l'⟩ - ⟨h1, h2, h3, h4⟩
  cases r <;> cases y <;> simp only [Alike] at h1 <;>
    simp only [uncurry_apply_pair, sign.Signer.or_end, core.result.Result.is_err, bind_tc_ok, if_true, Bool.false_eq_true, if_false, spec_ok]
  · exact ⟨h1, I.holding h2, h3, on_holding h2 h4⟩
  · exact ⟨h1, I.ended, h3, on_ended⟩

end Refine.GlazeLasting.Sign
