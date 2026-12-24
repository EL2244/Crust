import Refine.RimeEarned.Proof.Coordinator.Waits
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Proof.Steer
/-! # New, Begin and the calls that show a session -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem new_spec (h : IsGroup gx s) {f} (hf : IsFile f F) (hk : F.Fits s.gid s.ρ) : coordinator.Coordinator.new gx f
    ⦃ (Gives (fun y _ => IsCoordinator y s F ∧ y.g = gx ∧ y.file = f) · (need (F.gid = s.gid) .refused)) ⦄ := by
  have key : f.gid = gx.gid ↔ F.gid = s.gid := by
    rw [← hf.names.1, ← h.names.2.1, bytes_inj]; exact ⟨fun e => by rw [e], Std.Array.ext _ _⟩
  unfold coordinator.Coordinator.new
  rw [array_ne, bind_tc_ok]
  split <;> rename_i c
  · rw [spec_ok, need_neg (mt key.2 (by simpa using c))]; rfl
  · have z := key.1 (by simpa using c)
    obtain ⟨st, e⟩ := steering_returns h hf (hk z)
    rw [e, bind_tc_ok, spec_ok, need_pos z]
    exact ⟨⟨h, ⟨hf, hk z⟩, e⟩, rfl, rfl⟩
theorem div_ceil_spec (x y : U64) (hy : 0 < y.val) : core.num.U64.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
theorem refill_spec (h : IsCoordinator y s F) : coordinator.Coordinator.refill y ⦃ (·.val = s.refill) ⦄ := by
  have sz := h.row.sizes; have ⟨_, _⟩ := sz.K; have ⟨_, _, _⟩ := sz.credit; have hk := h.row.k; have hp := h.row.price
  have e : (UScalar.cast .U64 y.g.row.k).val = s.ρ.K := by rw [← hk]; scalar_tac
  unfold coordinator.Coordinator.refill Group.refill
  simp only [lift, bind_tc_ok]
  refine spec_bind (div_ceil_spec _ _ (by omega)) fun r hr => (spec_ok _).2 ?_
  rw [e, hp] at hr
  have := Nat.div_le_self (s.ρ.D + s.ρ.K - 1) s.ρ.K
  rw [Basics.cast_size r (by omega), hr, Nat.ceilDiv_eq_add_pred_div]
theorem begin_spec (C : Laws φ) (h : IsCoordinator y s F) (set : U64) (fresh) : coordinator.Coordinator.begin y set fresh
    ⦃ (Gives (Asks (IsDesk φ s F)) · (Desk.begin φ s F set.val (bytes fresh.val))) ⦄ := by
  have sz := h.row.sizes; have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K
  unfold coordinator.Coordinator.begin Desk.begin
  refine spec_bind (members_spec h.row set) fun signers hm => spec_bind (quorum_spec h.row set) fun b hb => ?_
  split <;> rename_i c
  swap
  · rw [spec_ok, need_neg fun z => c (hb.2 z.1)]; rfl
  have q := hb.1 c
  have ls : signers.val.length = s.ρ.T := by rw [← q.2, ← hm, nats_length]
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun z hz => ?_
  have e0 : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by decide
  rw [Array.val_to_slice, Array.val_to_slice] at hz
  split <;> rename_i d
  · rw [spec_ok, need_neg fun k => k.2 (by rw [hz.1 d, e0])]; rfl
  rw [need_pos ⟨q, fun k => d (hz.2 (bytes_injective (k.trans e0.symm)))⟩, ok_bind]
  refine spec_bind (cut_spec _ _ _ (by simp)) fun w hw => ?_
  have ew : bytes w.val = bytes fresh.val := by rw [hw]; simp [part, List.take_of_length_le]
  refine send_asks C ‹_› ls ew ⟨rfl, by simp⟩ step_vals.1 h.gid (by simp) (by simp [empty_val]) (by simp [empty_val])
    (by rw [empty_val]; rfl) (by rw [empty_val]; rfl) fun i e hi he => ?_
  exact ⟨⟨h.file.1.names.2, rfl⟩, rfl, ⟨rfl, q⟩, hm, ew, ⟨hi, by simp [send_fst, Stage.rank]⟩, ⟨rfl, by simp [send_fst]⟩, he,
    ⟨rfl, by simp [send_fst, Stage.rank]⟩, ⟨rfl, by simp [send_fst, Stage.rank]⟩, by simp [send_fst, bytes, byte],
    ⟨rfl, by simp [send_fst, Stage.rank]⟩, ⟨rfl, by simp [send_fst, Stage.rank]⟩, ⟨rfl, by simp [send_fst, Stage.rank]⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, by simp [send_fst, Stage.rank], ⟨rfl, by simp [send_fst]⟩, ⟨rfl, by simp [send_fst]⟩,
    ⟨rfl, by simp [send_fst]; omega⟩, ⟨rfl, rfl, rfl, by simp [send_fst, Stage.Asking]⟩, by simp [send_fst]⟩
theorem answers_spec (h : IsDesk φ s F u t) (a : Usize) (b : Slice U8) :
    coordinator.Session.answers u a b ⦃ r => r = true ↔ t.Answers a.val (bytes b.val) ⦄ := by
  have le : u.echoes.val.length = t.echoes.length := by rw [← h.echoes.1, List.length_map]
  unfold coordinator.Session.answers Desk.Answers
  dsimp only
  split <;> rename_i c
  · have c : a.val < u.echoes.val.length := by scalar_tac
    refine spec_bind (vec_index u.echoes a c) fun e he => spec_bind (echoed_spec e b) fun r hr => ?_
    have key : r = true ↔ t.Echoes a.val (bytes b.val) := by
      rw [hr.1, Desk.Echoes, ← h.echoes.1, getElem!_pos (List.map _ _) _ (by simpa using c), List.getElem_map, he,
        getElem!_pos u.echoes.val _ c]
    split <;> rename_i d
    · exact (spec_ok _).2 ⟨fun _ => ⟨le ▸ c, .inl (key.1 d)⟩, fun _ => rfl⟩
    · rw [stage_eq, bind_tc_ok]
      by_cases st : u.stage = .Respond
      · rw [if_pos (by simp [st])]
        have st' : t.stage = .respond := by rw [← h.stage, st]; rfl
        refine spec_mono (is_wait_spec h.last.2.1 a b) fun w hw => hw.trans ?_
        exact ⟨fun z => ⟨le ▸ c, .inr ⟨st', z⟩⟩, fun z => (z.2.resolve_left (mt key.2 d)).2⟩
      · rw [if_neg (by simp [st])]
        exact (spec_ok _).2 ⟨by simp, fun z => absurd (stage_inj (b := .Respond) (h.stage.trans (z.2.resolve_left (mt key.2 d)).1)) st⟩
  · exact (spec_ok _).2 ⟨by simp, fun z => absurd z.1 (by scalar_tac)⟩
theorem handle_spec (h : IsDesk φ s F u t) (a : Usize) :
    coordinator.Session.handle u a ⦃ r => r.map (bytes ·.val) = t.handle a.val ⦄ := by
  have pv := pair_val; have := u.list.property
  have ll : u.list.val.length = t.list.length := by rw [← bytes_length, h.list.1]
  unfold coordinator.Session.handle Desk.handle
  step as ⟨n, hn⟩
  replace hn : n.val = t.list.length / 128 := by rw [hn, pv, ← ll]; simp
  split <;> rename_i c
  · have c : a.val < n.val := by scalar_tac
    refine spec_bind (Usize.mul_spec (x := view.PAIR) (y := a) (by rw [pv]; omega)) fun i hi => ?_
    rw [pv] at hi
    refine spec_bind (digest_at_spec u.list.deref i (by simp; omega)) fun d hd => (spec_ok _).2 ?_
    rw [if_pos (hn ▸ c), Option.map_some, hd, deref_val, bytes_part, h.list.1, hi]
  · rw [spec_ok, if_neg (by scalar_tac)]; rfl
theorem foreign_spec (h : IsCoordinator y s F) (u : coordinator.Session) (v ctx msg) (e : bytes u.fd.val ≠ F.fd) :
    u.committed y v = ok (.Err .Refused) ∧ u.opened y v = ok (.Err .Refused) ∧ u.refined y v = ok (.Err .Refused) ∧
    u.reveal y ctx msg = ok (.Err .Refused) ∧ u.revealed y v = ok (.Err .Refused) ∧ u.flagged y v = ok (.Err .Refused) ∧
    u.ask y = ok none ∧ u.responded y v = ok (.Err .Refused) ∧ u.again y = ok (.Err .Refused) := by
  have a := advance_foreign h e
  have z : u.responded y v = ok (.Err .Refused) := by
    obtain ⟨p, ep, -⟩ := spec_imp_exists (open_places_spec u)
    have e : u.fd ≠ y.file.fd := fun z => e (by rw [z]; exact h.file.1.names.2)
    unfold coordinator.Session.responded
    rw [ep, bind_tc_ok, stage_eq, bind_tc_ok, array_ne, bind_tc_ok, if_pos (by simpa using e)]
  rw [z]
  unfold coordinator.Session.committed coordinator.Session.opened coordinator.Session.refined coordinator.Session.reveal
    coordinator.Session.revealed coordinator.Session.flagged coordinator.Session.ask coordinator.Session.again
  simp only [a, bind_tc_ok, uncurry_apply_pair, try_err, passed_on, true_and, and_true, core.result.Result.ok]
  rw [branch_none, bind_tc_ok]; rfl
end Refine.RimeEarned.Co
