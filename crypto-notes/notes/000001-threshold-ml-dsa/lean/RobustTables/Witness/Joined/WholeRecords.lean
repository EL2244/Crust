import RobustTables.MainJoined
import RobustTables.Witness.BothRecords

/-! # Joined accounts on batches: the records of a run are short, and the account of a run reaches the act of proof

The claims of this file hold whatever answers the oracles, the service for signatures and the steps of accounts. -/
noncomputable section
namespace RobustTables.Whole.Knit.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Checks)
open RobustTables.Witness.Recording (lv_bind lv_seq lv_any lv_map lv_mono lv_via lv_serve lv_stays one_round Grows grows_put)
open Firm Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Keeping
open Firm.Course (Sight Track Turn)
variable {Q : Type} {A : Q → Type}
theorem lv_onOwn {β : Type} {P : β → Prop} {key s j b} {T : J.R.Track} {no : β} {f : J.R.Ground → Chain.Over J.R C Q A β} (h : P no) (h' : ∀ G, Leaves P (f G)) :
    Leaves P (Chain.onOwn (C' := C') key s T j b no f) := by
  unfold Chain.onOwn
  split
  · split_ifs; exacts [lv_seq _ fun _ => h' _, h]
  · exact h
theorem running_leaves (W : Batch.Ports E Q A) (code key s) (T : J.R.Track) (x : J.R.Turn C) :
    Leaves (fun r => Grows (J := J.toJoint) T r.2.1 ∧ Witness.Recording.Sent (J := J.toJoint) T r.2.1 x r.1) (Chain.running W code key s T x) := by
  have same := Grows.refl (J := J.toJoint) T
  cases x with
  | ask z => exact lv_any _ fun _ => ⟨same, trivial⟩
  | fix k => exact ⟨same, trivial⟩
  | offer b o =>
    rw [Chain.running]; split_ifs
    exacts [lv_any _ fun _ => ⟨same, trivial⟩, ⟨same, trivial⟩]
  | start j b x =>
    rw [Chain.running]; refine lv_onOwn ⟨same, trivial⟩ fun G => lv_seq _ fun g => ?_
    split_ifs with h
    · exact lv_seq _ fun g => lv_seq _ fun m => ⟨grows_put (J := J.toJoint) (T := T) (by simp [h.1]), by simp [Witness.Recording.Sent, Track.put]⟩
    · exact ⟨same, trivial⟩
  | reply j b y =>
    rw [Chain.running]; refine lv_onOwn ⟨same, trivial⟩ fun G => ?_
    split
    · rename_i u e
      have up {a x} : Grows (J := J.toJoint) T (T.put j b { u with last := a.1, said := u.said ++ [(y, (a : J.R.Dg × J.R.Coins).2)] } x) :=
        grows_put fun v z k => by rw [e] at k; cases k; simp
      split_ifs
      · refine lv_seq _ fun a => ?_
        dsimp only
        split_ifs with c d
        · exact ⟨up, trivial⟩
        · exact lv_seq _ fun m => ⟨up, u, _, _, _, e, (congrFun (update_self ..) b).trans (update_self ..), by simp, d⟩
        · exact lv_seq _ fun h => ⟨up, by cases h <;> trivial⟩
      · exact ⟨same, trivial⟩
    · exact ⟨same, trivial⟩
  | root j b ρ =>
    rw [Chain.running]; refine lv_onOwn ⟨same, trivial⟩ fun G => ?_
    split
    exacts [lv_any _ fun _ => ⟨same, trivial⟩, ⟨same, trivial⟩]
  | list j b l =>
    rw [Chain.running]; refine lv_onOwn ⟨same, trivial⟩ fun G => ?_
    split
    · rename_i u e
      split_ifs
      · refine lv_any _ fun r => ⟨?_, trivial⟩
        dsimp only
        split_ifs
        exacts [same, grows_put fun v z k => by rw [e] at k; cases k; exact le_rfl]
      · exact ⟨same, trivial⟩
    · exact ⟨same, trivial⟩
variable (X : Rules F C C') (N many : ℕ) (code : F.Dg → Bytes) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds) (w : (J.R.words C).Table) (t : (J.R.tallying C).Table)
theorem inside_leaves (x : Chain.Act E J.R) {P : x.Reply × Chain.Hall J.R → Prop} (s : Inside E J.toJoint)
    (h : ∀ (Q : Type) (A : Q → Type) (W : Batch.Ports E Q A), Leaves P (Chain.act X N false W code key υ x s.1.1)) :
    Leaves (fun r => P (r.1, r.2.1.1)) (Knit.inside X N code key υ w t x s) :=
  lv_map (lv_serve (P := fun r : (x.Reply × Chain.Hall J.R) × (J.R.tallying C).commits.State × Unit => P r.1) (lv_serve (h _ _ _) _ _) _ _)
theorem act_batch (W : Batch.Ports E Q A) (x : Batch.Turn Y E) (s : Chain.Hall J.R) :
    Leaves (fun r => r.2.track = s.track) (Chain.act X N false W code key υ (.batch x) s) := by
  cases x with
  | cover => exact rfl
  | move x => cases x <;> first | exact rfl | exact lv_any _ fun _ => rfl
  | _ => exact lv_any _ fun _ => rfl
theorem act_run (W : Batch.Ports E Q A) (x : J.R.Turn C) (s : Chain.Hall J.R) :
    Leaves (fun r => Grows (J := J.toJoint) s.track r.2.track ∧ Witness.Recording.Sent (J := J.toJoint) s.track r.2.track x r.1) (Chain.act X N false W code key υ (.run x) s) := by
  refine lv_bind (running_leaves W code key s.home s.track x) ?_
  rintro ⟨r, T, _ | y⟩ h
  exacts [h, lv_any _ fun _ => h]
theorem after_records (L : Log (C := C) (C' := C') J.toJoint) (x : Chain.Act E J.R) (r : x.Reply) : (L.after X x r).records = L.records := by
  unfold Log.after
  split <;> first | rfl | (split_ifs <;> first | rfl | (cases L.runs _ _ <;> rfl))
theorem recorded_short (P : Ports J C Q A) (L : Log (C := C) (C' := C') J.toJoint) {T T' : J.R.Track} (h : Witness.Recording.Short (J := J.toJoint) T L.records) (x : J.R.Turn C) (r : x.Reply)
    (g : Grows (J := J.toJoint) T T') (s : Witness.Recording.Sent (J := J.toJoint) T T' x r) : Leaves (Witness.Recording.Short (J := J.toJoint) T') (Knit.recorded P L x r) := by
  have h' := h.grows g
  cases x with
  | start j b x =>
    obtain _ | m := r
    · exact h'
    refine lv_any _ ?_
    rintro (_ | d)
    · exact h'
    · obtain ⟨⟨u, y⟩, e⟩ := Option.ne_none_iff_exists'.1 s
      exact h'.put ⟨u, y, e, by simp, one_round b⟩
  | reply j b y =>
    obtain _ | m := r
    · exact h'
    rw [Knit.recorded]; dsimp only
    cases e : L.records j b with
    | none => exact h'
    | some v =>
      refine lv_any _ ?_
      rintro (_ | a)
      · exact h'
      refine h'.put ?_
      obtain m | d := m
      · obtain ⟨u, x, u', x', k, k', l, l'⟩ := s
        obtain ⟨u₀, x₀, k₀, n, -⟩ := h j b v e
        rw [k] at k₀; cases k₀
        exact ⟨u', x', k', by simp; omega, by simp; omega⟩
      · simpa using h' j b v e
  | root j b ρ =>
    obtain _ | m := r
    · exact h'
    rw [Knit.recorded]; dsimp only
    cases e : L.records j b with
    | none => exact h'
    | some v => refine h'.put ?_; exact h' j b v e
  | _ => exact h'
attribute [local irreducible] Knit.inside in
/-- Each call of the adversary keeps the records short. -/
theorem host_short (x : Bytes ⊕ Deed E J) (s : Inside E J.toJoint × Log (C := C) (C' := C') J.toJoint × Oath J C) (same : Witness.Recording.Short (J := J.toJoint) s.1.1.1.track s.2.1.records) :
    Leaves (fun r => Witness.Recording.Short (J := J.toJoint) r.2.1.1.1.track r.2.2.1.records) (host X N many code key υ w t x s) := by
  obtain ⟨s, L, O⟩ := s
  have move (y : Batch.Turn Y E) : Leaves (fun r => Witness.Recording.Short (J := J.toJoint) r.2.1.1.track L.records) (Knit.inside X N code key υ w t (.batch y) s) :=
    lv_mono (inside_leaves X N code key υ w t (.batch y) (P := fun r => r.2.track = s.1.1.track) s fun _ _ W => act_batch X N code key υ W y _) fun _ e => by
      rw [show _ = s.1.1.track from e]; exact same
  rcases x with z | x
  · exact lv_any _ fun _ => same
  cases x with
  | move x =>
    refine lv_map (lv_via (lv_via ?_ _) _)
    cases x with
    | told => exact same
    | run x =>
      refine lv_bind (inside_leaves X N code key υ w t (.run x) s fun _ _ W => act_run X N code key υ W x s.1.1) fun r h => ?_
      exact lv_bind (recorded_short _ L (T' := r.2.1.1.track) same x r.1 h.1 h.2) fun _ k => k
    | batch x =>
      cases x with
      | move y =>
        rw [Knit.moving]
        split_ifs
        exacts [same, lv_map (move _)]
      | _ => exact lv_map (lv_mono (move _) fun r k => by rw [← after_records X L _ r.1] at k; exact k)
  | _ => exact lv_any _ fun _ => same
end Keeping
open Keeping

/-- **In the game on batches a record holds no more messages than its run has rounds.** This holds at each end of each adversary that starts with an empty record, from any state of the
batches. -/
theorem records_short (X : Rules F C C') (N many code key υ w t) {α : Type} (A : Player E J α) (s : Inside E J.toJoint) :
    Leaves (fun y => ∀ j b r, y.2.2.1.records j b = some r → r.said.length ≤ Course.Sight.rounds J.R b) (A.serve (host X N many code key υ w t) (s, {}, {})) :=
  lv_mono (lv_stays (B := fun s => Witness.Recording.Short (J := J.toJoint) s.1.1.1.track s.2.1.records) (host_short X N many code key υ w t) A nofun)
    fun _ h j b r e => let ⟨_, _, _, _, l⟩ := h j b r e; l
variable (E J) in
/-- At each end of each adversary that starts with an empty record, whatever answers its calls, the account on each record is allowed on the larger hand. -/
def AllowsRecords (X : Rules F C C') : Prop := ∀ N many code key υ w t (α : Type) (A : Player E J α) (s : Inside E J.toJoint),
  Leaves (fun y => ∀ j b r, y.2.2.1.records j b = some r → Allowed C (wider (J.account b j r))) (A.serve (host X N many code key υ w t) (s, {}, {}))
theorem allowsRecords (X : Rules F C C') (ok : J.Ok C) (room : ∀ b j r, r.said.length ≤ J.R.deep + 2 → Allowed C (wider (J.account b j r))) : AllowsRecords E J X :=
  fun N many code key υ w t _ A s => lv_mono (records_short X N many code key υ w t A s) fun _ k j b r e => room b j r ((k j b r e).trans (by
    have := ok.course.blocks b
    rw [Course.Sight.rounds]
    cases c : J.R.blocks b <;> simp only [c, Option.elim] at this ⊢ <;> omega))
/-- **From a stated state, the account of a run reaches the act of proof.** The test on rows and the stop at a node lie inside this act. The known streams are named, the preparer is honest and holds the record, the
sources stand under the cap on batches, and the account is allowed. No run to this state is played. -/
theorem run_account_opens (X : Rules F C C') {Q : Type} {A : Q → Type} (many) (P : Ports J C Q A) (L : Log (C := C) (C' := C') J.toJoint) (O : Oath J C) {k} (fix : O.fixed = some k)
    {j b r} (hj : j ∉ C) (new : O.proved j (.inr (b, r)) = none) (stands : L.Stands many (L.sources j (.inr (b, r)))) (kept : L.records j b = some r)
    (room : Allowed C (wider (J.account b j r))) :
    ∃ f : World J.toJoint C → J.Y.Dg → Option (accounting J.toJoint C).Talk → Over J C Q A (Option ((accounting J.toJoint C).Talk × Option J.Y.Γ.Sig) × Oath J C),
      let S := wider (J.account b j r); let src := L.sources j (.inr (b, r))
      proving X many P L O j (.inr (b, r)) = port (P.world src k.1) >>= fun W => port (P.extra (.inl (.name j (.inr (b, r))))) >>= fun st =>
        act (.prove j st S fun l => withKnown k.2 j st S l (hand X src W l)) >>= f W st := by
  have go : ¬ (j ∈ C ∨ ¬ L.Stands many (L.sources j (.inr (b, r)))) := not_or.2 ⟨hj, not_not.2 stands⟩
  have st : port (J := J) (C := C) (stated P L j (.inr (b, r))) = pure (some (wider (J.account b j r))) := by
    simp only [stated, kept, if_true, port, lift, via_pure]
  simp only [proving, fix, new, Option.elim_some, Option.elim_none, if_neg go, st, pure_bind, Option.filter_some, room, decide_true, if_true]
  exact ⟨_, rfl⟩

end RobustTables.Whole.Knit.Witness
