import Refine.MoulinHelpedSealed.Layer.Proof.Wrap
import Refine.MoulinHelpedSealed.Layer.Proof.Greet
import Refine.MoulinHelped.Core.Proof.Fips.Key
/-! # The first calls -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem refused {β : Type} {f : core.ops.control_flow.ControlFlow _ Unit → Result (Outcome β)} (e : f (.Break (.Err .Task)) = core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    β (core.convert.FromSame Abort) (.Err .Task)) : (do let r ← moulin_majority.require false .Task; let c ← core.result.Result.Insts.CoreOpsTry.branch r; f c) ⦃ r => r = .Err .Task ⦄ := by
  rw [show moulin_majority.require false .Task = ok (.Err .Task) from rfl, bind_tc_ok, go_off, bind_tc_ok, e, go_back]; exact (spec_ok _).2 rfl
theorem own_eq (c : committee.Committee) : c.is_own = ok (decide (Own c)) := by
  unfold committee.Committee.is_own
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) c.form.version () = ok c.form.version.slice from rfl, bind_tc_ok,
    show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) suite.VERSION () = ok suite.VERSION from rfl, bind_tc_ok, Rust.slice_eq]
  exact congrArg ok (decide_eq_decide.2 Iff.rfl)
section
variable (L : LayerClaim R i keys hedge)
include L
theorem task_err {y : Slice U8} (h : ¬ encode [text "sealed"] <:+ bytes y.val) : sealed.inner_task y = ok (.Err .Task) := by
  obtain ⟨t | a, e, u⟩ := spec_imp_exists (L.task y)
  · exact absurd ⟨_, u.symm⟩ h
  · rw [e, u.1]
theorem task_ok {y inner : Slice U8} (h : bytes y.val = bytes inner.val ++ encode [text "sealed"]) : sealed.inner_task y = ok (.Ok inner) := by
  obtain ⟨t | a, e, u⟩ := spec_imp_exists (L.task y)
  · rw [e, Slice.ext t inner (bytes_injective (List.append_cancel_right (u.symm.trans h)))]
  · exact absurd ⟨_, h.symm⟩ u.2
theorem draw_eq {x s kind joins} {key : Slice U8} {drawn : Octets} (hx : SourceIs x hedge s) (hk : bytes key.val = R.key i)
    (hp : R.purpose = [kindByte kind, if joins then 1 else 0]) (hd : bytes drawn.val = drawnBytes R i keys hedge s) :
    sealed.Source.draw (X := R.X.ext) x kind joins key = ok drawn := by
  obtain ⟨d, e, h⟩ := spec_imp_exists (L.draw x s kind joins key hx hk hp)
  rw [e, vec_ext (h.trans hd.symm)]
end
theorem apart_loop {old new : committee.Committee} {n n'} (h : KeysIn old n) (h' : KeysIn new n') (b : Bool) {e : Usize} (he : e.val = n' + 1) :
    sealed.party.Reshare.task_loop0 ⟨1#usize, e⟩ old new b ⦃ r => r = true ↔ b = true ∧ ∀ a ∈ Finset.Icc 1 n', ∀ c ∈ Finset.Icc 1 n, keyOf new a ≠ keyOf old c ⦄ := by
  have l : n < 256 := h.2.2 ▸ Fin.isLt _
  have l' : n' < 256 := h'.2.2 ▸ Fin.isLt _
  unfold sealed.party.Reshare.task_loop0
  refine index_loop _ (fun k (r : Bool) => 1 ≤ k ∧ (r = true ↔ b = true ∧ ∀ a ∈ Finset.Ico 1 k, ∀ c ∈ Finset.Icc 1 n, keyOf new a ≠ keyOf old c)) _ _ _ _ (by simp [he]) (by simp) ?_ ?_
  · rintro a it it' r ha u ⟨a1, hr⟩
    simp only [sealed.party.Reshare.task_loop0.body, u, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (n_raw old (by have := h.2.1; omega)) fun m hm => ?_
    rw [h.2.2] at hm
    step as ⟨m1, hm1⟩
    unfold sealed.party.Reshare.task_loop0_loop0
    refine spec_bind (Pₘ := fun r' => r' = true ↔ r = true ∧ ∀ c ∈ Finset.Icc 1 n, keyOf new a.val ≠ keyOf old c) (index_loop _
      (fun k (r' : Bool) => 1 ≤ k ∧ (r' = true ↔ r = true ∧ ∀ c ∈ Finset.Ico 1 k, keyOf new a.val ≠ keyOf old c)) _ _ _ _ (by simp [hm1]) (by simp) ?_ ?_) fun r' hr' => ?_
    · rintro c jt jt' r' hc u' ⟨c1, hr'⟩
      simp only [sealed.party.Reshare.task_loop0_loop0.body, u', bind_tc_ok, uncurry_apply_pair]
      have step' : ∀ P : ℕ → Prop, (∀ d ∈ Finset.Ico 1 (c.val + 1), P d) ↔ (∀ d ∈ Finset.Ico 1 c.val, P d) ∧ P c.val := fun P => by
        rw [Nat.Ico_succ_right_eq_insert_Ico c1, Finset.forall_mem_insert, and_comm]
      cases r' with
      | false => exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [step', ← and_assoc, ← hr']; simp⟩
      | true =>
        rw [if_pos rfl]
        step as ⟨x, hx⟩
        have ex : x.val = a.val := by rw [hx, UScalar.cast_val_eq]; simp; omega
        refine spec_bind (key_raw new h'.1 x (by omega) (by have := h'.2.1; rw [ex]; nlinarith)) fun s hs => ?_
        step as ⟨z, hz⟩
        have ez : z.val = c.val := by rw [hz, UScalar.cast_val_eq]; simp; omega
        refine spec_bind (key_raw old h.1 z (by omega) (by have := h.2.1; rw [ez]; nlinarith)) fun s' hs' => ?_
        rw [slices_ne, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [step', ← and_assoc, ← hr', hs, hs', ex, ez, decide_eq_true_eq]; simp [keyOf, committeeAt]
    · rintro jt jt' r' u' ⟨-, hr'⟩
      simp only [sealed.party.Reshare.task_loop0_loop0.body, u', bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hr', hm1, hm, Finset.Ico_add_one_right_eq_Icc]⟩
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [hr', hr, Nat.Ico_succ_right_eq_insert_Ico a1, Finset.forall_mem_insert]; tauto
  · rintro it it' r u ⟨-, hr⟩
    simp only [sealed.party.Reshare.task_loop0.body, u, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, he, Finset.Ico_add_one_right_eq_Icc]⟩
theorem move_head {old : committee.Shared} {new n n'} (h : KeysIn old.committee n) (h' : KeysIn new n') (task : Slice U8) :
    sealed.party.Reshare.task (X := R.X.ext) task old new =
      if Own old.committee ∧ Own new ∧ ∀ a ∈ Finset.Icc 1 n', ∀ b ∈ Finset.Icc 1 n, keyOf new a ≠ keyOf old.committee b then
        sealed.inner_task task >>= fun
        | .Ok val => committee.Task.read_reshare (X := R.X.ext) val old new >>= fun o => o.elim (ok (.Err .Task)) fun t => .Ok <$> sealed.sealed_task t
        | .Err a => ok (.Err a) else ok (.Err .Task) := by
  obtain ⟨m, em, hm⟩ := spec_imp_exists (n_raw new (by have := h'.2.1; omega))
  rw [h'.2.2] at hm
  have l' : n' < 256 := h'.2.2 ▸ Fin.isLt _
  obtain ⟨m1, e1, h1⟩ := spec_imp_exists (show (m + 1#usize : Result Usize) ⦃ r => r.val = n' + 1 ⦄ by step as ⟨r, e⟩; omega)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (apart_loop h h' (decide (Own old.committee ∧ Own new)) h1)
  have : (if decide (Own old.committee) = true then ok (decide (Own new)) else ok false : Result Bool) = ok (decide (Own old.committee ∧ Own new)) := by
    by_cases c : Own old.committee <;> simp [c]
  unfold sealed.party.Reshare.task
  simp only [own_eq, bind_tc_ok, this, em, e1, eb]
  rw [decide_eq_true_eq, and_assoc] at hb
  split_ifs with c
  · rw [hb.2 c, show moulin_majority.require true .Task = ok (.Ok ()) from rfl, bind_tc_ok, go_on, bind_tc_ok]
    refine bind_congr fun r => ?_
    rcases r with v | a <;> simp only [go_on, go_off, go_back, bind_tc_ok]
    exact bind_congr fun o => by
      cases o
      · rfl
      · exact bind_pure_comp _ _
  · rw [Bool.eq_false_iff.2 (mt hb.1 c), show moulin_majority.require false .Task = ok (.Err .Task) from rfl, bind_tc_ok, go_off, bind_tc_ok]
    exact go_back _ _

theorem start_claim (hw : System.Platform.numBits = 64) (L : LayerClaim R i keys hedge) : StartClaim R i keys hedge where
  greet := greet_spec hw
  key c kem task x s t t' w := by
    have no : moulin_majority.require false .Task = ok (.Err .Task) := rfl
    have yes : moulin_majority.require true .Task = ok (.Ok ()) := rfl
    unfold sealed.party.KeyGen.start sealed.party.Layer.keygen sealed.party.Layer.keygen_on
    refine ⟨fun h => ?_, fun h ht ht' hv => ⟨fun ne => ?_, fun drawn q e hK hx hk hp hd hq => ?_⟩⟩
    · simp only [own_eq, h, decide_false, no, bind_tc_ok, go_off, go_back]; exact (spec_ok _).2 rfl
    · simp only [own_eq, h, decide_true, yes, ht, ht', hv, vec_eq, bytes_inj, ne, decide_false, no, bind_tc_ok, go_on, go_off, go_back]; exact (spec_ok _).2 rfl
    obtain ⟨v, ev, hv'⟩ := kem_eq hK kem
    have l : 64 ≤ drawn.val.length := by rw [← bytes_length, hd]; simp [drawnBytes]
    simp only [own_eq, h, decide_true, yes, ht, ht', hv, vec_eq, e, bind_tc_ok, go_on, ev, draw_eq L (joins := false) hx (hv'.trans hk.symm) hp hd, empty_eq, secret_deref, hq]
    rcases q with ⟨ch, g, f⟩ | a
    · intro p m hn
      have := key_val
      simp only [go_on, bind_tc_ok, uncurry_apply_pair, hn, LawfulMonad.bind_assoc, secret_new]
      step as ⟨z, hz⟩
      exact spec_bind (to_vec' _ (fun _ => rfl) _) fun u eu => (spec_ok _).2 ⟨_, rfl, rfl, ⟨rfl, rfl⟩, by
        show bytes u.val = _; rw [eu, hz, ← bytes_drop, key_val]⟩
    · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
  batch share task x := by
    have no : moulin_majority.require false .Task = ok (.Err .Task) := rfl
    have yes : moulin_majority.require true .Task = ok (.Ok ()) := rfl
    unfold sealed.party.PrepareEither.start
    refine ⟨fun h => ?_, fun inner o h e ho => ?_⟩
    · by_cases c : Own share.public.committee
      · simp only [own_eq, c, decide_true, yes, task_err L (h.resolve_left (· c)), bind_tc_ok, go_on, go_off, go_back]; exact (spec_ok _).2 rfl
      · simp only [own_eq, c, decide_false, no, bind_tc_ok, go_off, go_back]; exact (spec_ok _).2 rfl
    · simp only [own_eq, h, decide_true, yes, task_ok L e, bind_tc_ok, go_on, ho]; cases o <;> rfl
  inner I share t draw me n b hm hn hb := by
    have test : (if me < n then ok b else ok false : Result Bool) = ok (decide (me < n ∧ b)) := by by_cases c : me < n <;> simp [c]
    unfold prepare.Prepare.start_sealed
    simp only [hm, hn, hb, bind_tc_ok, test]
    refine ⟨fun h => ?_, fun held ch nonce p m h1 h2 hp hc e l hq lp lq => ?_⟩
    · rw [decide_eq_false h]; exact refused rfl
    have sh : committee.SHARE.val = 2944 := by unfold committee.SHARE; rfl
    have kv := key_val
    rw [decide_eq_true ⟨h1, h2⟩, show moulin_majority.require true .Task = ok (.Ok ()) from rfl]
    simp only [bind_tc_ok, go_on, group_clone, hp, hc, Fips.key_clone, secret_deref, secret_new, empty_eq, Steer.LEN_L_eq]
    step as ⟨z, hz⟩
    obtain rfl : z = nonce := Slice.ext _ _ (by rw [e, hz, kv]; simp [List.slice])
    simp only [hq, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ea⟩
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun a' ea' => ?_
    step as ⟨c, ec⟩
    exact spec_bind (to_vec' _ (fun _ => rfl) _) fun c' ec' => (spec_ok _).2 ⟨_, _, rfl, by rw [ea', ea, sh]; simp [List.slice], by rw [ec', ec]; simp [List.slice]⟩
  move task old new n n' h h' := by
    intro apart
    rw [move_head h h']
    refine ⟨fun c => ?_, fun inner o c e ho => ?_⟩
    · split_ifs with d
      · rw [task_err L (c.resolve_left (· d)), bind_tc_ok]; exact (spec_ok _).2 rfl
      · exact (spec_ok _).2 rfl
    · rw [if_pos c, task_ok L e, bind_tc_ok]; dsimp only; rw [ho, bind_tc_ok]
  give share new kem task x s o ho := by
    unfold sealed.party.Reshare.give
    rw [ho]
    rcases o with t | a
    · intro held drawn q hK hx hk hp hd hh hq
      obtain ⟨v, ev, hv⟩ := kem_eq hK kem
      simp only [bind_tc_ok, go_on, hh, ev, draw_eq L (joins := false) hx (hv.trans hk.symm) hp hd, secret_deref, secret_new, hq]
      rcases q with ⟨c, g, f⟩ | a
      · intro b hb
        simp only [go_on, bind_tc_ok, uncurry_apply_pair, show t.group.point c.me = ok b from hb]
        refine ⟨fun ne => ?_, fun p m e hn => ?_⟩
        · rw [decide_eq_false ne]; exact refused rfl
        rw [decide_eq_true e, show moulin_majority.require true .Task = ok (.Ok ()) from rfl]
        simp only [go_on, bind_tc_ok, uncurry_apply_pair, hn]
        refine spec_bind (to_vec' _ (fun _ => rfl) _) fun a ea => spec_bind (to_vec' _ (fun _ => rfl) _) fun c ec => ?_
        obtain rfl : a = share.mod_p := alloc.vec.Vec.ext _ _ (ea.trans (deref_val _))
        obtain rfl : c = share.mod_q := alloc.vec.Vec.ext _ _ (ec.trans (deref_val _))
        simp only [sealed.party.Layer.new, empty_eq, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
      · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
    · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
  take old new kem task x s o ho := by
    unfold sealed.party.Reshare.take
    rw [ho]
    rcases o with t | a
    · intro drawn q hK hx hk hp hd hq
      obtain ⟨v, ev, hv⟩ := kem_eq hK kem
      simp only [bind_tc_ok, go_on, ev, draw_eq L (joins := true) hx (hv.trans hk.symm) hp hd, secret_deref, empty_eq, hq]
      rcases q with z | a
      · intro p m hn
        simp only [go_on, bind_tc_ok, uncurry_apply_pair, hn, sealed.party.Layer.new, empty_eq]
        exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
      · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
    · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
end Refine.HelpedLayer
