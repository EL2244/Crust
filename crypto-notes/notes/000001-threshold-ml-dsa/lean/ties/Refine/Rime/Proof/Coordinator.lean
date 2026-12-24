import Refine.Rime.Proof.Coordinator.Begin
import Refine.Rime.Proof.Coordinator.Modes
import Refine.Rime.Proof.Coordinator.Steered
import Refine.Rime.Proof.GroupAbs
/-! # The calls of the coordinator meet their claims -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust rime Sess Coord
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}

theorem IsGroup.serves {p} (h : IsGroup O p y g) : Serves O y g :=
  ⟨⟨h.row, h.gid, h.a, h.tr.trans (cut_take _ (show 64 ≤ 256 by decide)).symm, h.steer, h.nonce, h.trials⟩, h.pk, h.set, h.expanded⟩
theorem strange [rime.Ext] (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (x : coordinator.Session) (h : dig x.gid ≠ g.gid) (v i b c picks) :
    coordinator.Session.committed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.revealed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.revealed_first x y v i ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.follow x y b picks ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.signed x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.flagged x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    coordinator.Session.responded x y v ⦃ r x' => Refuses r .refused ∧ x' = x ⦄ ∧
    rime.pair.Session.pair_request x y i b c ⦃ r => Refuses r .refused ⦄ := by
  have no (k n) : coordinator.Session.ready_for x y k n = ok (.Err .Refused) := by rw [ready_for_eq, if_neg (hg ▸ h)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4
    first | unfold coordinator.Session.committed | unfold coordinator.Session.revealed | unfold coordinator.Session.revealed_first
          | unfold coordinator.Session.follow
    dsimp only; rw [no, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  iterate 2
    first | (unfold coordinator.Session.signed; rw [form_at hr, bind_tc_ok, masked_ne, bind_tc_ok])
          | (unfold coordinator.Session.flagged; rw [form_at hr, bind_tc_ok, flags_ne, bind_tc_ok])
    refine spec_ite (fun _ => (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩) fun _ => ?_
    dsimp only; rw [no, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · unfold coordinator.Session.responded
    dsimp only; rw [no, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · have len : pair.Session.peer_reveal_len x ⦃ _ => True ⦄ := by
      unfold pair.Session.peer_reveal_len coordinator.Session.is_bound pair.value_len gate.PASS gate.GATE
      simp only [Std.lift, bind_tc_ok, core.convert.num.FromUsizeBool.from]
      cases x.bound <;> exact spec_bind (Usize.mul_spec (by scalar_tac)) fun d hd => spec_mono (Usize.add_spec (by scalar_tac)) fun _ _ => trivial
    unfold pair.Session.pair_request pair.serves
    simp only [form_at hr, masked_masked, masked_flags, bind_tc_ok]
    refine spec_ite (fun _ => spec_bind len fun n _ => ?_) fun _ => (spec_ok _).2 ⟨_, rfl, rfl⟩
    unfold coordinator.Session.test_early
    dsimp only; rw [no]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Sess.residual]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem open_begin [rime.Ext] (hr : IsRow y.row ρ) (s hds salts) : judge.OpenSession.begin y s hds salts ⦃ r => Refuses r .refused ⦄ := by
  obtain ⟨-, -, n5, -⟩ := sizes ρ hr.mem
  have hn := hr.n
  unfold judge.OpenSession.begin
  refine spec_bind (members_spec s) fun l _ => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun _ => True) (spec_ite (fun _ => spec_bind (U16.add_spec (by scalar_tac)) fun i _ =>
    spec_bind (place_spec s i) fun _ _ => (spec_ok _).2 trivial) fun _ => (spec_ok _).2 trivial) fun _ _ => ?_
  rw [form_at hr, bind_tc_ok, ne_of_eq _ masked_open, bind_tc_ok, if_pos (by simp)]
  exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem desks [rime.Ext] (hX : Computes φ O) (R : Links φ κ) (hR : R.desk = IsDesk O) (hy : Serves O y g) : Desks O R y g :=
  have hr := hy.keyed.row
  ⟨fun x t v h => committed_spec hr hy.keyed.gid R hR (hR ▸ h) v, fun x t ctx msg h hm => hR ▸ reveal_spec hr.mem (hR ▸ h) ctx msg hm,
    fun x t v h => Coord.signed_spec hX hy R hR (hR ▸ h) v, fun x t v h => flagged_spec hr hy.keyed.gid R hR (hR ▸ h) v,
    fun x t v h => responded_spec hX hy R hR (hR ▸ h) v, fun x t h => (hR ▸ h : IsDesk O g x t).gid, strange hr hy.keyed.gid, open_begin hr⟩
theorem coordinates [Free] [rime.Ext] (hX : Computes φ O) (R : Links φ κ) (hR : R.desk = IsDesk O)
    (hy : Serves O y g) : Coordinates O R y g := by
  have hr := hy.keyed.row
  have len {x t} (h' : IsDesk O g x t) : pair.Session.peer_reveal_len x ⦃ n => n.val = 48 ⦄ := by
    unfold pair.Session.peer_reveal_len coordinator.Session.is_bound pair.value_len gate.PASS gate.GATE
    simp only [h'.free, Std.lift, bind_tc_ok, core.convert.num.FromUsizeBool.from, Bool.false_eq_true, if_false]
    exact spec_bind (Usize.mul_spec (by simp)) fun d hd => spec_mono (Usize.add_spec (by scalar_tac)) fun r hr => by simp [hr, hd]
  refine ⟨desks hX R hR hy, fun s hds salts => hR ▸ begin_spec hr hy.keyed.gid s hds salts,
    fun x t v h => revealed_spec hX hy.keyed R hR (hR ▸ h) v, fun x t v i h => first_spec hX hy.keyed R hR (hR ▸ h) v i,
    fun x t b c z pad all h hc => follow_spec hX hy.keyed R hR (hR ▸ h) b c z pad all hc,
    fun x t i b c h hb => ?_, fun x t j b h => ?_, fun x t h => ?_⟩
  · have hb : b.length + 2 ^ 22 ≤ Usize.max := hb
    have h' : IsDesk O g x t := hR ▸ h
    have ht := hr.t
    unfold pair.Session.pair_request pair.serves
    simp only [form_at hr, masked_masked, masked_flags, bind_tc_ok, ne_eq, decide_not, Bool.not_or_self, Bool.and_true, decide_eq_true_eq]
    by_cases t2 : ρ.t = 2
    swap
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ((if_pos (.inl t2)).mpr ⟨_, rfl, rfl⟩)
    rw [if_pos (by scalar_tac)]
    refine spec_bind (len h') fun n hn => spec_bind (test_early_spec hX hy.keyed h' i c n hn) fun r e => ?_
    split at e
    · subst e
      refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ((if_pos (.inr ‹_›)).mpr ⟨_, rfl, rfl⟩)
    rename_i c0
    have c1 : ¬ (¬ ρ.t = 2 ∨ ¬ t.stage = 2 ∨ ∀ j ∈ t.S.1, ¬ j.val + 1 = i.val) := fun a => a.elim (· t2) c0
    obtain ⟨j, hj, ej⟩ : ∃ j ∈ t.S.1, j.val + 1 = i.val := by by_contra a; exact c0 (.inr fun j b d => a ⟨j, b, d⟩)
    have e' := e j ej
    split at e'
    · rename_i good
      subst e'
      refine try_ok _ _ (spec_bind (pack_join_spec b c (by have := good.1; omega)) fun v hv => (spec_ok _).2 ((if_neg c1).mpr fun j' d => ?_))
      obtain rfl : j' = j := Fin.ext (by omega)
      exact (if_pos good).mpr ⟨_, rfl, hv⟩
    · rename_i bad
      subst e'
      refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]
      refine (spec_ok _).2 ((if_neg c1).mpr fun j' d => ?_)
      obtain rfl : j' = j := Fin.ext (by omega)
      exact (if_neg bad).mpr ⟨_, rfl, why_sent ..⟩
  · have h' : IsDesk O g x t := hR ▸ h
    unfold pair.Session.split_reply
    rw [Rime.Tie.Heard.sender_eq, bind_tc_ok]
    refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (len h') fun n hn => spec_bind (reader_take_spec r b n (by omega)) ?_
    rintro ⟨u, r2⟩ ⟨-, c⟩
    split_ifs at c with l
    · obtain ⟨⟨v, rfl, hv⟩, a⟩ := c
      refine try_ok _ _ (spec_bind (reader_rest_spec r2 b (by omega)) ?_)
      rintro ⟨u, r3⟩ ⟨-, ⟨w, rfl, hw⟩, -⟩
      exact try_ok _ _ ((spec_ok _).2 ((if_neg (by omega)).mpr ⟨_, rfl, by rw [hv, r0, hn]; rfl, by rw [hw, a, r0, hn]⟩))
    · rw [c.1]
      refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ((if_pos (by omega)).mpr ⟨_, rfl, by rw [r1]; exact why_sent ..⟩)
  · have h' : IsDesk O g x t := hR ▸ h
    exact ⟨(spec_ok _).2 ⟨h'.made.1, h'.passed.1⟩, (spec_ok _).2 (by rw [deref_val]; exact h'.members), (spec_ok _).2 h'.free⟩
end Rime.Tie
