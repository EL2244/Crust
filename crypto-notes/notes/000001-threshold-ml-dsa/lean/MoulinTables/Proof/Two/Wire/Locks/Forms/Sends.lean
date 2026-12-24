import MoulinTables.Proof.Two.Wire.Locks.Forms.Plain

/-! # The messages of both boards, from the operations -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Form
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables.Wire.Locks (via_foldlM)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {N : Names R} {ε : ℝ} {j : p.Party}
attribute [local irreducible] each List.finRange

/-- The boards make no call of `H`. -/
abbrev mute : (x : Bytes) → Code R Out := fun _ => pure 0
/-- The names agree with the setting at all positions that a label releases. -/
def Fits (N : Names R) (σ : Setting R) : Label p → Prop | .step v => Agree N σ v v.steps.sum | _ => True

theorem garble_eq (m : Named R) {a g} (hg : g ∉ C') :
    (garbleO C C' m (hid ω a) a g).via (still C C' ω N) = onCells C' ω mute (garble C C' m (hid ω a) a g) := by
  simp only [garbleO, garble, via_bind, via_every, via_map, via_op, via_pure, own_first, own_last, own_bundle, on_bind, on_all, on_map, on_look,
    on_pure, tb_first, tb_last, tb_bundle, Named.labels, Named.seedAt, Named.seeds, hg, if_false]
theorem streams_eq {σ : Setting R} {l : Label p} (h : Fits N σ l) :
    (streamsO C C' σ (sec ω l) j l).via (still C C' ω N) = onCells C' ω mute (streams C C' σ (sec ω l) j l) := by
  cases l with
  | commit a =>
    simp only [streamsO, via_ite, via_lift]
    split_ifs with e
    · simp only [streams, if_pos (mem_sdiff.1 e.1).1, via_map, via_every, via_op, own_row, on_map, on_all, on_look, tb_row, sec]
    · exact on_streams ..
  | list l => rfl
  | step v =>
    simp only [streamsO, via_ite, via_lift]
    split_ifs with e
    · exact on_streams ..
    · simp only [streams, via_map, via_each, on_map, on_each]
      refine congrArg _ (congrArg _ (funext fun i => ?_))
      rw [via_ite, on_ite]
      split_ifs with r
      · rw [via_op, own_body h r.2 e, on_look, tb_body]
      · rfl
theorem bare_mem (hR : R.Ok ε) (hj : j ∈ C') (σ : Setting R) (o o' : Values R) (s) (l : Label p) {Q A} :
    (bare C C' σ o s j l : With R Q A _) = bare C C' σ o' s j l := by
  cases l with
  | commit a | list l => rfl
  | step v => simp only [bare, Sums.response_mem hR hj σ v o o']

/-- The message beside the pads. -/
theorem dress_pad (hR : R.Ok ε) {J : Job R} {l : Label p} (h : Fits N J.setting l) (w) (m : l.Msg R) (d : Bool) :
    Prod.fst <$> (dress C C' ⟨false, d, false⟩ J (sec ω l) w j l m).via (still C C' ω N) = onCells C' ω mute (do
      pure ((← ahead C C' J (sec ω l) j l m, ← bare C C' J.setting J.values (sec ω l) j l) + (← streams C C' J.setting (sec ω l) j l))) := by
  cases l with
  | commit a =>
    simp only [dress, ahead, Bool.false_eq_true, if_false, via_bind, via_every, via_toOp, via_pure, map_bind, map_pure, streams_eq h, on_bind, on_all,
      on_look, on_pure, bind_assoc, pure_bind]
    refine congrArg _ (funext fun y => ?_)
    refine congrFun (congrArg _ ?_) _
    rw [via_ite]
    split_ifs with e
    · rw [via_map, bare, if_pos (mem_sdiff.1 e).1, on_map]
      exact congrArg _ (garble_eq _ (mem_sdiff.1 e).2)
    · rw [via_lift]; exact on_bare ..
  | list l => simp only [dress, ahead, bare, streams, via_pure, map_pure, pure_bind, on_pure, add_zero]
  | step v =>
    simp only [dress, ahead, Bool.false_eq_true, if_false, via_bind, via_pure, map_bind, map_pure, streams_eq h, on_bind, on_pure, pure_bind]
    refine congrFun (congrArg _ ?_) _
    rw [via_ite]
    split_ifs with e
    · rw [via_lift, bare_mem hR e _ {} J.values]; exact on_bare ..
    · simp only [bare, via_map, via_each, on_map, on_each]
      refine congrArg _ (congrArg _ (funext fun i => ?_))
      rw [via_ite, on_ite]
      split_ifs with r
      · rw [via_map, on_map, via_op, own_lock h r.2, on_look, tb_lock]
      · rfl
/-- The message beside the locks. -/
theorem dress_lock {J : Job R} {l : Label p} (h : Fits N J.setting l) (w) (m : l.Msg R) (d : Bool) :
    (dress C C' ⟨true, d, true⟩ J (sec ω l) w j l m).via (still C C' ω N) = onCells C' ω mute (do
      let z : Bare R ← (if j ∈ C' then bare C C' J.setting {} (sec ω l) j l else
        pure (fun i : Fin 16 => if ∃ v, l = .step v ∧ Released v i then w i else 0, 0))
      let out ← cover C C' J.setting (sec ω l) j z l m
      pure (out, z.1)) := by
  cases l with
  | commit a =>
    simp only [dress, cover, if_true, via_bind, via_toOp, via_pure, on_bind, on_look, on_pure, bind_assoc, pure_bind, via_ite, on_ite, via_lift,
      streams_eq h, via_map, on_map, via_op, tb_tables, still, reduceCtorEq, false_and, exists_false, if_false]
    by_cases e : j ∈ C'
    · simp only [e, if_true, mem_sdiff, not_true, and_false, if_false, pure_bind, bare, on_ite, on_map, on_pure,
        on_garble (e := fun x : Empty => x.elim) (e' := mute)]
      split_ifs <;> simp only [bind_map_left, pure_bind] <;> rfl
    · simp only [e, if_false, pure_bind]; rfl
  | list l =>
    simp only [dress, cover, bare, via_pure, on_bind, on_pure, on_ite, reduceCtorEq, false_and, exists_false, if_false]
    split_ifs <;> rfl
  | step v =>
    simp only [dress, cover, if_true, via_bind, via_pure, on_bind, on_pure, via_ite, on_ite, via_lift, streams_eq h, on_map, bind_map_left,
      Label.step.injEq, exists_eq_left', on_bare (e := fun x : Empty => x.elim) (e' := mute)]

theorem unlock_lock (σ : Setting R) (v i x z M) (d : Bool) :
    (unlockO C C' ⟨true, d, true⟩ σ v i x z M).via (still C C' ω N) = onCells C' ω mute (unlock C C' σ v i x z M) := by
  simp only [unlockO, unlock, if_true, via_bind, via_lift, on_secrets, via_every, via_toOp, via_op, via_pure, on_bind, on_all, on_look, on_pure,
    pure_bind, bind_assoc, tb_tables, still]
/-- The notes that the board with pads keeps. -/
def strip (M : Notes R) : Notes R := { who := M.who, sent := M.sent, set := M.set }
theorem unlock_pad (σ : Setting R) (v i x z M) (d : Bool) :
    ∃ M', (unlockO C C' ⟨false, d, false⟩ σ v i x z M).via (still C C' ω N) = pure M' ∧ strip M' = strip M ∧ M'.answers = M.answers := by
  simp only [unlockO, Bool.false_eq_true, if_false, via_bind, via_lift, on_secrets, via_pure, pure_bind]
  cases z <;> exact ⟨_, rfl, rfl, rfl⟩
theorem unlocks_pad (σ : Setting R) (v) (d : Bool) (l : List (Fin 16)) (M : Notes R) :
    ∃ M', (l.foldlM (fun (M : Notes R) i => (M.answers v i).elim (pure M) fun z => unlockO C C' ⟨false, d, false⟩ σ v i z.1 z.2 M) M).via (still C C' ω N) =
      pure M' ∧ strip M' = strip M := by
  induction l generalizing M with
  | nil => exact ⟨M, rfl, rfl⟩
  | cons i l ih =>
    rw [List.foldlM_cons, via_bind]
    rcases M.answers v i with _ | z
    · exact ih M
    · obtain ⟨M', a, b, -⟩ := unlock_pad (C := C) (C' := C') (ω := ω) (N := N) σ v i z.1 z.2 M d
      obtain ⟨M'', a', b'⟩ := ih M'
      exact ⟨M'', by rw [Option.elim_some, a, pure_bind, a'], b'.trans b⟩

end MoulinTables.Two.Wire.Locks.Form
