import GyreHelped.Links.Proof.Follow.HandoffFrame
/-! # A holder's nonce -/
noncomputable section
namespace GyreHelped.Links.Hand
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t s' t' : State p L}

theorem holder_isSome (F : Facts X) (h : Rel X w s t) (i r) :
    (s.holderKey X.E X.sl i r).isSome = (t.holderKey X.E X.sl i r).isSome := by
  have := congrArg Option.isSome (F.holderKey w s t i r h).1
  simpa using this.symm
theorem ideal_nonce {i : Fin p.N} {I : Engine.State p L} (hi : i ∉ p.Cs) (hl : I.nonces.length < p.procs) :
    (X.ideal (.nonce i) I).2 = { I with nonces := I.nonces ++ [(i, true)] } := by
  rw [ideal_eq _ (by simp)]
  simp only [answer, Engine.answerWith, eval_pure, if_pos (And.intro hi hl)]
theorem cap_le : X.cap.n ≤ p.procs := le_trans (Nat.le_add_right _ _) X.cap.room

theorem moves_nonce (O : Ops X) (F : Facts X) (i r) : Moves X (.nonce i r) := fun w s t h => by
  simp only [answerWith]
  refine Ctx.Sim.ite (by rw [holder_isSome F h, h.shadow.nonces]) (fun c => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 c.1
  obtain ⟨-, hi, up, ⟨V, kd⟩, -⟩ := (F.holderKey w s t i r h).2.1 k hk
  have := (O.nonce w i r (.inr (s.nonces.countP fun e => e.1 = i ∧ e.2.1 = r)) h.wire up (by simp [kd])).bind
    (f := fun v => pure (some (s.nonces.length, v), { s with nonces := s.nonces ++ [(i, r, v, true)] }))
    (f' := fun v => pure (some (t.nonces.length, v), { t with nonces := t.nonces ++ [(i, r, v, true)] }))
    (S := fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2) fun a b w' ⟨e, hw, le, ec, en, ma, eI⟩ => .pure fun _ => by
      subst e
      have st := F.step _ (.nonce i) h.reached
      have co := F.coins _ (.nonce i) h.reached h.coins
      have len : w.I.nonces.length < p.procs := by rw [h.nonces, List.length_map]; exact c.2.trans_le cap_le
      rw [← eI] at st co
      rw [ideal_nonce hi len] at eI
      refine ⟨by rw [h.shadow.nonces], frame F h ⟨hw, le, st.1, st.2, co, en, ma, by rw [ec], by rw [ec], by rw [eI]; simp,
        by simp, { h.shadow with nonces := by rw [h.shadow.nonces] }, by rw [eI]; exact h.spent, by rw [eI]; simp [h.nonces],
        by rw [ec]; simp [h.issued], by simpa using c.2, .inl ⟨rfl, by rw [eI]⟩, .inl ⟨rfl, by rw [eI]⟩⟩⟩
  rw [show t.nonces.countP _ = s.nonces.countP _ by rw [h.shadow.nonces]]
  simpa only [bind_assoc, pure_bind] using this
end GyreHelped.Links.Hand
