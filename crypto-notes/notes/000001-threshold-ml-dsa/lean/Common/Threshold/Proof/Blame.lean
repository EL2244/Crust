import Common.Threshold.Statement.Blame
import Common.Threshold.Proof.Schnorr
import Common.Threshold.Proof.VotesNetwork
/-! # Proof of what local blame protects -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

theorem early_tick_blames : EarlyTickBlames := by
  intro Q R N Γ code E r hd
  refine pr_one E _ (leaves_bind _ _ ?_)
  unfold Model.play
  refine leaves_bind _ _ (leaves_map _ _ (leaves_all _ fun ks => ?_))
  simp only [Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false]
  unfold earlyTick
  let d : Desk N Γ := ⟨fun j => (ks j).1, (ks r.aux.1).2, fun _ => none, fun _ _ _ => none⟩
  let d' : Desk N Γ := { d with request := update d.request r.aux.2 (some r) }
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil ⟨fun _ e => (by cases e; rfl), fun _ e => (by cases e)⟩
    (fun _ _ _ _ => List.not_mem_nil) d rfl (fun _ => none) (.inl (d'.notes fair r.aux.2 false)) (fun _ => d') (fun _ => ())
    (fun _ _ _ => rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) ⟨fun _ e => (by cases e), fun y e => ?_⟩
    (by simp) d' (upd_self (τ := VoteTypes N Γ) _ _ _) (fun _ => none) (.inl (d'.notes fair r.aux.2 true)) (fun _ => d')
    (fun _ => ()) (fun _ _ _ => rfl) fun _ => ?_
  · cases e
    refine ⟨⟨_, _, _, List.mem_cons_self⟩, ?_⟩
    rw [if_pos (by simp [voteWire])]
    intro j k _ _ y hy
    simp [Wire.sent, voteWire] at hy
  · refine ⟨fun i => by simp [Log.Corrupt], fun c hc => ⟨⟨_, _, _, List.mem_cons_self, ?_⟩, ?_⟩⟩
    · have hT : 0 < r.share.key.1 := lt_of_le_of_lt (Nat.zero_le _) hd.2.2.2
      simp [d', d, Desk.notes, hd.1, fair, hc, Nat.not_le.2 hT]
    · rintro ⟨i, -, run, o, n, he⟩
      simp at he

theorem pr_zero {O : Type} {RO : O → Type} (E : Env O RO) (p : Prog O RO Prop) (h : Leaves Not p) : E.Pr p = 0 := by
  have := pr_one E (Not <$> p) (leaves_map _ _ h)
  rw [Env.pr_not] at this
  linarith

/-- Where the two moves of the early tick end: the log holds the start of the coordinator and its tick. -/
theorem early_tick_ends {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes)
    (r : Request (VoteTypes N Γ)) (hd : Drivable ∅ r) :
    Leaves (fun y => y.1 = (⟨r.share, r.aux.1, r.aux.2⟩, r) ∧ y.2.log.events =
        [.step r.aux.1 r.aux.2 (.inr none) none (fair true r fun _ => none),
          .step r.aux.1 r.aux.2 (.inl (.coordinate r)) none (fair false r fun _ => none)])
      ((voteModel (Γ := Γ) code fair).play ∅ (earlyTick code r)) := by
  unfold Model.play
  refine leaves_bind _ _ (leaves_map _ _ (leaves_all _ fun ks => ?_))
  simp only [Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false]
  unfold earlyTick
  let d : Desk N Γ := ⟨fun j => (ks j).1, (ks r.aux.1).2, fun _ => none, fun _ _ _ => none⟩
  let d' : Desk N Γ := { d with request := update d.request r.aux.2 (some r) }
  have nt (t : Bool) : d'.notes fair r.aux.2 t = fair t r fun _ => none := by simp [d', d, Desk.notes, hd.1]
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil ⟨fun _ e => (by cases e; rfl), fun _ e => (by cases e)⟩
    (fun _ _ _ _ => List.not_mem_nil) d rfl (fun _ => none) (.inl (fair false r fun _ => none)) (fun _ => d') (fun _ => ())
    (fun _ _ _ => by rw [← nt]; rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) ⟨fun _ e => (by cases e), fun y e => ?_⟩
    (by simp) d' (upd_self (τ := VoteTypes N Γ) _ _ _) (fun _ => none) (.inl (fair true r fun _ => none)) (fun _ => d')
    (fun _ => ()) (fun _ _ _ => by rw [← nt]; rfl) fun _ => ⟨rfl, rfl⟩
  cases e
  refine ⟨⟨_, _, _, List.mem_cons_self⟩, ?_⟩
  rw [if_pos (by simp [voteWire])]
  intro j k _ _ y hy
  simp [Wire.sent, voteWire] at hy

theorem early_tick_aborts : EarlyTickAborts := by
  intro Q R N Γ code E r hd M W
  have hT : 0 < r.share.key.1 := lt_of_le_of_lt (Nat.zero_le _) hd.2.2.2
  have ends := early_tick_ends code r hd
  -- No moment of the log is live, since no signer approved.
  have dead : ∀ (pub : Fin N → Γ.PK) (u : List (Event (votes code fair))) (b : Bool),
      u <:+ [.step r.aux.1 r.aux.2 (.inr none) none (fair true r fun _ => none),
        .step r.aux.1 r.aux.2 (.inl (.coordinate r)) none (fair false r fun _ => none)] →
      ¬ M.Live ⟨pub, u⟩ b ⟨r.share, r.aux.1, r.aux.2⟩ r := by
    rintro pub u b hu ⟨-, -, ⟨-, -, ap, -⟩, -⟩
    obtain ⟨c, hc⟩ := card_pos.1 (hT.trans_le hd.2.1)
    obtain ⟨i, -, run, o, n, he⟩ := (ap c hc ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, h⟩ => by simpa using hu.subset h⟩).2.2.1
    simpa using hu.subset he
  refine ⟨pr_one E _ (leaves_bind _ _ (leaves_mono _ ends ?_)), pr_zero E _ (leaves_bind _ _ (leaves_mono _ ends ?_)),
    pr_zero E _ (leaves_bind _ _ (leaves_mono _ ends ?_))⟩
  · rintro ⟨a, ⟨pub, l⟩, st, sh⟩ ⟨rfl, rfl⟩
    refine ⟨fun i => by simp [Log.Corrupt], ⟨_, _, _, List.mem_cons_self, ?_⟩, ?_⟩
    · simp [fair, Nat.not_le.2 hT]
    · rintro s ⟨x, o, n, he, hn⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | he <;> cases he <;> simp [fair, Nat.not_le.2 hT] at hn
  · rintro ⟨a, ⟨pub, l⟩, st, sh⟩ ⟨rfl, rfl⟩
    simp only [Model.stalled]
    split
    · rename_i v hv
      obtain ⟨u, rfl, hu, -⟩ := first_some pub _ _ v hv
      exact leaves_bind _ _ (leaves_all _ fun _ h => dead pub u _ hu h.1)
    · exact id
  · rintro ⟨a, ⟨pub, l⟩, st, sh⟩ ⟨rfl, rfl⟩
    simp only [Model.unexplained]
    split
    · rename_i v hv
      obtain ⟨u, rfl, hu, -⟩ := first_some pub _ _ v hv
      exact leaves_bind _ _ (leaves_all _ fun _ h => dead pub u _ hu h.1)
    · exact id

abbrev Vs (code : Ballot 2 → Bytes) := votes (Γ := alwaysSigns) code (scapegoat 1)
def deskZero : Desk 2 alwaysSigns := ⟨fun _ => (), (), fun _ => none, fun _ _ _ => none⟩
def deskOne : Desk 2 alwaysSigns := { deskZero with request := update deskZero.request 0 (some oneSigner) }

theorem scapegoat_frames : ScapegoatFrames := by
  intro code
  refine pr_one _ _ (leaves_bind _ _ ?_)
  unfold Model.play
  simp only [Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false]
  show Leaves _ (Prog.serve _ (frameApprover code (fun _ => (), fun _ => none))
    (⟨⟨fun _ => (), []⟩, fun _ => deskZero, ()⟩ : Config (Vs code)))
  unfold frameApprover
  have s : Sound oneSigner := ⟨rfl, subset_univ _⟩
  have n0 : deskOne.notes (scapegoat 1) 0 false = [] := by
    simp [Desk.notes, deskOne, deskZero, s, scapegoat]; simp [oneSigner]
  have n1 : deskOne.notes (scapegoat 1) 0 true = [.abort, .blame 1 ()] := by
    simp [Desk.notes, deskOne, deskZero, s, scapegoat]; simp [oneSigner]
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil ⟨nofun, nofun⟩ (fun _ _ _ _ => List.not_mem_nil) deskZero rfl
    (fun _ => none) (.inl []) (fun _ => deskZero) (fun _ => ()) (fun _ _ _ => by simp [oneSigner]; rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) ⟨fun r h => by cases h; rfl, nofun⟩ (by simp) deskZero (by simp)
    (fun _ => none) (.inl []) (fun _ => deskOne) (fun _ => ()) (fun _ _ _ => by rw [← n0]; rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) ⟨nofun, fun y h => ?_⟩ nofun deskOne (upd_self _ _ _)
    (fun _ => none) (.inl [.abort, .blame 1 ()]) (fun _ => deskOne) (fun _ => ()) (fun _ _ _ => by rw [← n1]; rfl)
    fun _ => ?_
  · cases h
    refine ⟨⟨_, _, _, List.mem_cons_self⟩, ?_⟩
    refine (if_pos (show none = (voteWire (Γ := alwaysSigns) code (scapegoat 1)).tick from rfl)).mpr ?_
    intro j r _ _ y hy
    simp [Wire.sent, voteWire] at hy
  · refine ⟨by simp [Log.Corrupt], ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_,
      ⟨⟨1, rfl, trivial⟩, fun ⟨i, _, h⟩ => by simp [Log.Corrupt] at h⟩, ?_⟩
    · show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
      rw [Finset.filter_false_of_mem]
      · simp [oneSigner]
      · exact fun x _ => not_not_intro ⟨⟨x, rfl, trivial⟩, fun ⟨i, _, h⟩ => by simp [Log.Corrupt] at h⟩
    · simp [Log.first, Log.moments, Log.notes, List.find?, Log.Serves, Log.Holds, Log.Party, Log.Noted, Log.Approved,
        Log.Started, Log.Echoed, oneSigner]
      rintro _ _ _ _ rfl rfl rfl rfl; simp
theorem credulous_judge_loses : CredulousJudgeLoses := by
  intro code
  refine pr_one _ _ (leaves_bind _ _ ?_)
  unfold Model.play
  simp only [Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false]
  refine leaves_bind _ _ (leaves_map _ _ (leaves_all _ fun ks => ?_))
  unfold accuse
  simp only [Pg.pure_eq]
  simp [Prog.serve, Leaves, Model.slandered, Model.Fitting]
  have clean (x : Fin 2) : (Log.mk (S := votes (Γ := alwaysSigns) code fair) (fun i => (ks i).1) []).Clean x :=
    ⟨⟨x, rfl, trivial⟩, fun ⟨i, _, h⟩ => by simp [Log.Corrupt] at h⟩
  refine ⟨?_, clean 1⟩
  show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
  rw [Finset.filter_false_of_mem fun x _ => not_not_intro (clean x)]
  simp [oneSigner]
end Common.Threshold.Witness
