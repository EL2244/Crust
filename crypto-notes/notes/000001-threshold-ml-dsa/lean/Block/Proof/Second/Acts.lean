import Block.Proof.Second.Sums
/-! # Acts on the board keep the facts -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said} {B' : Board rounds}

/-- Nothing that stands on the board changes. -/
structure Ext (B B' : Board rounds) : Prop where
  sent : ∀ a j, (B.sent a j).isSome → B'.sent a j = B.sent a j
  vowed : ∀ a j, (B.vowed a j).isSome → B'.vowed a j = B.vowed a j
  counted : ∀ a j, (B.counted a j).isSome → B'.counted a j = B.counted a j
theorem Ext.check (e : Ext J.B B') (F : J.Boarded g bad s) {a} (h : (J.B.check bad a).isSome) : B'.check bad a = J.B.check bad a := by
  have c := total_some h
  unfold Board.check Channels.total
  rw [if_pos c, if_pos fun j hj => (congrArg Option.isSome (e.counted a j (c j hj))).trans (c j hj)]
  exact congrArg some (sum_congr rfl fun j hj => by rw [e.vowed a j (F.counted a j (c j hj))])
theorem Ext.asked (e : Ext J.B B') (F : J.Inv g bad Q s) {a} (h : J.Asked g bad a) : ({ J with B := B' } : Joint).Asked g bad a :=
  ⟨h.1, by rw [show _ = _ from e.check F.board h.2.1]; exact h.2.1, h.2.2⟩
theorem Ext.cancels (e : Ext J.B B') (F : J.Inv g bad Q s) {a} (h : J.Asked g bad a) :
    ({ J with B := B' } : Joint).Cancels g bad a ↔ J.Cancels g bad a := by
  simp only [Joint.Cancels, e.check F.board h.2.1, e.counted _ _ (total_some h.2.1 _ (Task.Fit.honest (F.started.fit _ _ h.1.1)))]
theorem Ext.passed (e : Ext J.B B') (F : J.Inv g bad Q s) (a) (h : J.Passed g bad a) : ({ J with B := B' } : Joint).Passed g bad a :=
  ⟨e.asked F h.1, (e.cancels F h.1).2 h.2⟩
theorem Ext.truth (e : Ext J.B B') (F : J.Inv g bad Q s) {sid t k msg L L₀} (d : J.Drawn sid t) (q : L <:+ L₀)
    (h : J.Sent (t.lead bad) sid k msg L₀) :
    truth g bad J.u J.b B' ⟨sid, t, some (k, msg), L⟩ = truth g bad J.u J.b J.B ⟨sid, t, some (k, msg), L⟩ := by
  obtain ⟨t', S, h⟩ := h
  obtain ⟨-, at', d', _, _, _, _, _, _, -, -, -, p⟩ := F.board.sent _ _ h
  obtain rfl := d.1.unique d'.1
  by_cases l : L.length < 4
  · unfold Middle.truth
    dsimp only
    split <;> first | (simp at l; done) | rfl
  · obtain rfl : L = L₀ := q.eq_of_length_le (by cases p <;> simp only [List.length] <;> omega)
    rw [at'] at h
    unfold Middle.truth
    simp only [e.sent _ _ h]
theorem Ext.inv (e : Ext J.B B') (F : J.Inv g bad Q s) (bd : ({ J with B := B' } : Joint).Boarded g bad s) :
    ({ J with B := B' } : Joint).Inv g bad Q s := by
  refine ⟨bd, { F.started with }, fun sid t d r => ⟨(F.keyed sid t d r).first, (F.keyed sid t d r).stage.imp_right ?_⟩,
    fun sid o h S k d => ⟨(F.batched sid o h S k d).first, (F.batched sid o h S k d).stage.imp_right ?_⟩,
    fun sid k => (F.tried sid k).imp_right ?_, F.unset⟩
  · rintro ⟨sd, D, x, db, a, m⟩
    refine ⟨sd, D, x, db, e.asked F a, m.imp (mt (e.cancels F a).1) (And.imp_right (Or.imp_right ?_))⟩
    rintro ⟨Xi, bits, t', y, a', m'⟩
    exact ⟨Xi, bits, t', y, e.asked F a', fun c => m' ((e.cancels F a').1 c)⟩
  · rintro ⟨D, dw, a, m⟩
    exact ⟨D, dw, e.asked F a, fun c => m ((e.cancels F a).1 c)⟩
  · rintro ⟨t, msg, L, L₀, d, ne, q, h, st, a, b⟩
    refine ⟨t, msg, L, L₀, d, ne, q, ?_, st, fun L' q' n => (a L' q' n).trans (congrArg some (e.truth F d (q'.trans q) h).symm), b⟩
    obtain ⟨t', S, h⟩ := h
    exact ⟨t', S, by rw [show _ = _ from e.sent _ _ h]; exact h⟩
theorem Ext.sends (e : Ext J.B B') (F : J.Inv g bad Q s) {j a} (h : J.Sends g bad s j a) : ({ J with B := B' } : Joint).Sends g bad s j a :=
  h.mono (fun _ _ => id) (e.passed F) (fun _ _ _ => rfl) (.refl s)
theorem Ext.vows (e : Ext J.B B') (F : J.Inv g bad Q s) {j a} (h : J.Vows g bad s j a) : ({ J with B := B' } : Joint).Vows g bad s j a :=
  h.mono (fun _ _ => id) (e.passed F) (.refl s)
theorem Ext.grows (e : Ext J.B B') (F : J.Inv g bad Q s) {i} (h : ∀ a j, i ≠ some j → B'.sent a j = J.B.sent a j) :
    J.Grows g bad i { J with B := B' } := ⟨fun _ _ => id, fun _ _ => id, e.passed F, fun _ => id, fun _ => id, h⟩

/-- A change of offers, leaves and heads alone. -/
theorem Joint.Inv.surface (F : J.Inv g bad Q s) (h : B'.sent = J.B.sent ∧ B'.vowed = J.B.vowed ∧ B'.counted = J.B.counted ∧ B'.used = J.B.used)
    (i) : ({ J with B := B' } : Joint).Inv g bad Q s ∧ J.Grows g bad i { J with B := B' } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : Ext J.B B' := ⟨fun _ _ _ => by rw [h1], fun _ _ _ => by rw [h2], fun _ _ _ => by rw [h3]⟩
  refine ⟨e.inv F ⟨fun a j h => ?_, fun a j h => ?_, ?_, ?_, ?_⟩, e.grows F fun _ _ _ => by rw [h1]⟩
  · exact (F.board.sent a j (h1 ▸ h)).imp_right (And.imp_right (e.sends F))
  · exact (F.board.vowed a j (h2 ▸ h)).imp_right (And.imp (e.vows F) fun u => by rw [show _ = _ from h4]; exact u)
  · simp only [h2]; exact F.board.once
  · simp only [h2, h3]; exact F.board.counted
  · simp only [Joint.Sent, h1]; exact F.board.path
theorem put_some {A I M : Type} {f : A → I → Option M} {a a' i j x} (h : (put f a i x a' j).isSome) :
    (a' = a ∧ j = i) ∨ (f a' j).isSome := by
  unfold put at h
  by_cases e : a' = a
  · subst e; rw [update_self] at h
    by_cases c : j = i
    · exact .inl ⟨rfl, c⟩
    · rw [update_of_ne c] at h; exact .inr h
  · rw [update_of_ne e] at h; exact .inr h
theorem put_ne {A I M : Type} (f : A → I → Option M) {a a' i j} (x) (h : ¬ (a' = a ∧ j = i)) : put f a i x a' j = f a' j := by
  unfold put
  by_cases e : a' = a
  · subst e; rw [update_self, update_of_ne fun c => h ⟨rfl, c⟩]
  · rw [update_of_ne e]
theorem put_keeps {A I M : Type} {f : A → I → Option M} {a i} (x) (n : f a i = none) (a' j) (h : (f a' j).isSome) :
    put f a i x a' j = f a' j := put_ne f x fun ⟨e, c⟩ => by rw [e, c, n] at h; cases h

/-- What party `i` may do on the board. -/
def Joint.May (g : Table) (bad : ℕ → Prop) (s : Said) (J : Joint) (i : ℕ) : Act rounds Val Moulin.F → Prop
  | .send a _ => a = a.1.at ∧ J.Sends g bad s i a.1 ∧ ∀ k msg, a.1.attempt = some (k, msg) →
      ∀ msg' L', J.Sent i a.1.sid k msg' L' → msg' = msg ∧ L' <:+ a.1.view
  | .commit a _ => a = a.1.at ∧ J.Vows g bad s i a.1
  | _ => True
theorem Joint.Inv.act (F : J.Inv g bad Q s) {i} (hon : ¬ bad i) (y : Act rounds Val Moulin.F) (may : J.May g bad s i y) :
    ({ J with B := (J.B.act bad i y).2 } : Joint).Inv g bad Q s ∧ J.Grows g bad (some i) { J with B := (J.B.act bad i y).2 } := by
  cases y with
  | follow n => exact F.surface (by exact ⟨rfl, rfl, rfl, rfl⟩) _
  | passes a => simp only [Board.act]; split_ifs <;> exact F.surface (by exact ⟨rfl, rfl, rfl, rfl⟩) _
  | send a x =>
    simp only [Board.act]
    split_ifs with c
    swap; · exact F.surface (by exact ⟨rfl, rfl, rfl, rfl⟩) _
    let B' : Board rounds := { J.B with sent := put J.B.sent a i x, heads := J.B.heads ++ [.send a ()] }
    have e : Ext J.B B' := ⟨put_keeps x c.2, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have split {j sid k msg L} (h : ({ J with B := B' } : Joint).Sent j sid k msg L) :
        (j = i ∧ a.1.sid = sid ∧ a.1.attempt = some (k, msg) ∧ a.1.view = L) ∨ J.Sent j sid k msg L := by
      obtain ⟨t, S, h⟩ := h
      exact (put_some h).imp (fun ⟨q, r⟩ => ⟨r, q ▸ rfl, q ▸ rfl, q ▸ rfl⟩) fun h => ⟨t, S, h⟩
    refine ⟨e.inv F ⟨fun a' j h => ?_, fun a' j h => (F.board.vowed a' j h).imp_right (And.imp_left (e.vows F)), F.board.once,
      F.board.counted, fun j sid k msg msg' L L' h h' => ?_⟩, e.grows F fun a' j n => put_ne _ _ fun q => n (congrArg some q.2.symm)⟩
    · rcases put_some h with ⟨rfl, rfl⟩ | h
      · exact ⟨hon, may.1, e.sends F may.2.1⟩
      · exact (F.board.sent a' j h).imp_right (And.imp_right (e.sends F))
    · rcases split h with ⟨rfl, rfl, q, rfl⟩ | u <;> rcases split h' with ⟨r0, r1, r, r2⟩ | u'
      · cases q.symm.trans r; exact ⟨rfl, .inl (r2 ▸ List.suffix_refl _)⟩
      · exact (may.2.2 _ _ q _ _ u').imp .symm .inr
      · subst r0 r1 r2; exact (may.2.2 _ _ r _ _ u).imp_right .inl
      · exact F.board.path _ _ _ _ _ _ _ u u'
  | commit a δ =>
    simp only [Board.act]
    by_cases c : rounds.Member i a ∧ ¬ J.B.used i (rounds.ctx a.1)
    swap
    · refine F.surface ?_ _
      refine ⟨rfl, if_neg c, rfl, ?_⟩
      funext j x; exact propext ⟨fun h => h.elim id fun q => absurd q.1 c, .inl⟩
    rw [if_pos c]
    have fresh a' (e : rounds.ctx a'.1 = rounds.ctx a.1) : ¬ (J.B.vowed a' i).isSome := fun h => c.2 (e ▸ (F.board.vowed a' i h).2.2)
    generalize hB : Board.mk .. = B'
    have v : B'.vowed = put J.B.vowed a i δ := hB ▸ rfl
    have e : Ext J.B B' := hB ▸ ⟨fun _ _ _ => rfl, put_keeps δ (Option.not_isSome_iff_eq_none.1 (fresh a rfl)), fun _ _ _ => rfl⟩
    have st : B'.sent = J.B.sent := hB ▸ rfl
    refine ⟨e.inv F ⟨fun a' j h => (F.board.sent a' j (st ▸ h)).imp_right (And.imp_right (e.sends F)), fun a' j h => ?_,
      fun a' a'' j h h' q => ?_, fun a' j h => ?_, ?_⟩, e.grows F fun _ _ _ => by rw [st]⟩
    · rcases put_some (v ▸ h) with ⟨rfl, rfl⟩ | h
      · exact ⟨may.1, e.vows F may.2, hB ▸ .inr ⟨c, rfl, rfl⟩⟩
      · exact (F.board.vowed a' j h).imp_right (And.imp (e.vows F) fun u => hB ▸ .inl u)
    · rcases put_some (v ▸ h) with ⟨rfl, rfl⟩ | h <;> rcases put_some (v ▸ h') with ⟨rfl, r⟩ | h'
      · rfl
      · exact absurd h' (fresh _ q.symm)
      · exact absurd (r ▸ h) (fresh _ q)
      · exact F.board.once _ _ _ h h' q
    · have := F.board.counted a' j (by subst hB; exact h)
      rw [show _ = _ from e.vowed _ _ this]; exact this
    · simp only [Joint.Sent, st]; exact F.board.path
  | release a =>
    simp only [Board.act]
    split
    swap; · exact F.surface (by exact ⟨rfl, rfl, rfl, rfl⟩) _
    split_ifs with c
    swap; · exact F.surface (by exact ⟨rfl, rfl, rfl, rfl⟩) _
    rename_i σ _
    let B' : Board rounds := { J.B with counted := put J.B.counted a i σ, heads := J.B.heads ++ [.release a] }
    have e : Ext J.B B' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, put_keeps σ c.2.2⟩
    refine ⟨e.inv F ⟨fun a' j h => (F.board.sent a' j h).imp_right (And.imp_right (e.sends F)),
      fun a' j h => (F.board.vowed a' j h).imp_right (And.imp_left (e.vows F)), F.board.once, fun a' j h => ?_, F.board.path⟩,
      e.grows F fun _ _ _ => rfl⟩
    rcases put_some h with ⟨rfl, rfl⟩ | h
    exacts [c.2.1, F.board.counted a' j h]
end Block.Middle.OnCore
