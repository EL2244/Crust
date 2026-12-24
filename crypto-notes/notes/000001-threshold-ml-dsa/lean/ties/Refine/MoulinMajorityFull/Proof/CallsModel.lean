import Refine.MoulinMajorityFull.Proof.CallsSpec
open Refine.MoulinMajorityFull.Words Rust
open MoulinMajority moulin_majority_full.signing
/-! # The model shows in the game what the answers show -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
variable {X : Tables} {ops : ReadyOps batch.Ready Signing} {run : RunQ (DutyQ batch.Ready Signing) batch.Ready}
  {rd : AdmitReads} {q : State}

theorem stored_of {file d rep x c} (h : storedKey X file = .ok (d, rep, x, c)) : Words.fromStored X file = some (d, x, rep) := by
  have := storedKey_toOption X file; rw [h] at this; exact this.symm

theorem moveFails_right (d x new runs) : moveFails X d x (X.hashed "cohort" [d]) new (wordFor X d x new) runs =
    if ¬ mayReshare d new then some .BadResharing else if runs = 0 then some .BadResharing else none := by
  simp [moveFails]

theorem model_key (k1 : q.party.keyGens < Words.top) (k2 : q.keyGens < Words.top) :
    Words.approveKey X q = shownApproval q (approveKeyGeneration X q (List.ofFn q.committeeHash) q.title) := by
  unfold Words.approveKey approveKeyGeneration
  rw [if_neg (not_not.2 ⟨rfl, rfl⟩)]
  by_cases c : q.party.host.lacks (fix 64 (committeeHash X q.party.committee)) = true
  · rw [if_pos c, if_pos ⟨k1, k2⟩, if_neg (not_not.2 c)]; rfl
  · rw [if_neg c, if_pos c]; rfl

theorem model_message {file d rep x c context m} (h : storedKey X file = .ok (d, rep, x, c)) (hc : context.length ≤ 255) :
    Words.approve X q file context m = shownApproval q (approve X q d rep c (keptFor X d x) (formatted context m)) := by
  unfold Words.approve approve
  have hhead : ¬ (formatted context m).head? = some 255 := by simp [formatted]
  rw [stored_of h, (storedKey_takes h).2.2]
  dsimp only
  rw [if_neg (by omega), if_neg hhead, if_neg hhead]
  by_cases held : Words.holds X q rep
  · rw [if_pos held, if_neg (not_not.2 held), if_neg (not_not.2 rfl)]; rfl
  · rw [if_neg held, if_pos held]; rfl

theorem model_certificate {rep kept} (h : ∀ z ∈ ownKeyShare X q rep, kept = keptFor X z.1.committee (z.1.report X)) :
    Words.vouch X q rep = shownApproval q (vouch X q rep kept) := by
  unfold Words.vouch vouch
  generalize ownKeyShare X q rep = z at h
  rcases z with _ | ⟨share, own⟩
  · rfl
  dsimp only
  by_cases e : own = rep
  · by_cases m : q.party.host.fault 2 = true
    · rw [if_pos ⟨e, m⟩, if_neg (not_not.2 e), if_neg (not_not.2 (h _ rfl)), if_neg (not_not.2 m)]; rfl
    · rw [if_neg fun z => m z.2, if_neg (not_not.2 e), if_neg (not_not.2 (h _ rfl)), if_pos m]; rfl
  · rw [if_neg fun z => e z.1, if_pos e]; rfl

theorem model_resharing {file d rep x c new runs} (h : storedKey X file = .ok (d, rep, x, c)) (takes : committeeTakes X new)
    (le : runs ≤ Words.top) : Words.resharing X q file new runs =
      shownApproval q (approveResharing X q d rep c (X.hashed "cohort" [d]) new (wordFor X d x new) runs) := by
  unfold approveResharing
  rw [(storedKey_takes h).2.2]
  dsimp only
  rw [moveFails_right]
  by_cases held : Words.holds X q rep
  swap
  · rw [Words.resharing, stored_of h, if_pos held]
    dsimp only
    rw [if_neg (not_not.2 ⟨takes, le⟩), if_pos held]; rfl
  rw [if_neg (not_not.2 held)]
  by_cases may : mayReshare d new
  swap
  · rw [Words.resharing, stored_of h, if_pos may]
    dsimp only
    rw [if_neg (not_not.2 ⟨takes, le⟩), if_neg (not_not.2 held), if_pos may]; rfl
  rw [if_neg (not_not.2 may), resharing_reshare (stored_of h) takes le held may]
  by_cases z : runs = 0
  · rw [if_pos z, ApprovalsQ.reshare, if_neg fun c => c.2 z]; rfl
  · rw [if_neg z]
    dsimp only
    cases q.party.approvals.reshare X (fix 64 x.name) new runs <;> rfl

theorem model_joining {file d rep x c new runs} (h : storedKey X file = .ok (d, rep, x, c)) (takes : committeeTakes X new)
    (le : runs ≤ Words.top) : Words.joining X q file new runs =
      shownApproval q (approveJoining X q d rep c (X.hashed "cohort" [d]) new (wordFor X d x new) runs) := by
  unfold approveJoining
  rw [(storedKey_takes h).2.2]
  dsimp only
  rw [moveFails_right]
  by_cases may : mayReshare d new
  swap
  · rw [Words.joining, stored_of h, if_pos may]
    dsimp only
    rw [if_neg (not_not.2 ⟨takes, le⟩), if_pos may]; rfl
  rw [if_neg (not_not.2 may)]
  by_cases z : runs = 0
  · rw [Words.joining, stored_of h, if_pos z]
    dsimp only
    rw [if_neg (not_not.2 ⟨takes, le⟩), if_neg (not_not.2 may), if_pos z]; rfl
  rw [if_neg z]
  dsimp only
  by_cases lk : q.party.host.lacks (fix 64 (committeeHash X new)) = true
  · rw [if_neg (not_not.2 lk), Words.joining_join (stored_of h) takes le may lk]
    cases q.party.approvals.join X rep d new runs <;> rfl
  · rw [Words.joining, stored_of h, if_pos lk]
    dsimp only
    rw [if_neg (not_not.2 ⟨takes, le⟩), if_neg (not_not.2 may), if_neg z, if_pos lk]; rfl

theorem model_start (task new) : q.startOn run rd X task new = shownBegun <$> start X run rd q task new := by
  unfold SignerQ.startOn start
  rcases q.party.sound with ⟨_ | _, m⟩
  · simp only [map_pure]; rfl
  · simp only [map_bind, map_pure]
    congr 1; funext y; congr 1
    obtain ⟨_ | ⟨r, first⟩, m'⟩ := y
    · refine Prod.ext ?_ rfl
      unfold SignerQ.started
      split <;> rfl
    · refine Prod.ext ?_ rfl
      simp only [SignerQ.started, shownBegun]
      split <;> rfl

theorem model_open (h opening) : q.openOnline X ops run h opening = shownBegun <$> openSigning X ops run q h opening := by
  unfold SignerQ.openOnline openSigning
  rcases q.party.sound with ⟨_ | _, m⟩
  · simp only [map_pure]; rfl
  dsimp only
  split
  · next b rid attempts message e1 e2 =>
    simp only [e1, e2]
    split
    · next rb e3 =>
      simp only [e3]
      by_cases c1 : ops.sid rb = rid
      · by_cases c2 : (q.messages (SignerQ.approval X (ops.keyShare rb) message)).isSome = true
        · rw [if_pos ⟨c1, c2⟩, if_neg (not_not.2 c1), if_neg (not_not.2 c2), map_bind]
          congr 1; funext y
          obtain ⟨_ | s, r, s'⟩ := y
          · simp only [map_pure]; rfl
          · cases s <;> first | (simp only [map_pure]; rfl) | (rw [map_eq_pure_bind]; exact (bind_tc_fail _ _).symm)
        · rw [if_neg fun c => c2 c.2, if_neg (not_not.2 c1), if_pos c2, map_pure]; rfl
      · rw [if_neg fun c => c1 c.1, if_pos c1, map_pure]; rfl
    · next e3 => simp only [e3, map_pure]; rfl
  · next no =>
    split
    · next b rid attempts message e1 e2 => exact (no _ _ _ _ e1 e2).elim
    · simp only [map_pure]; rfl

theorem model_step (h common own round) : q.step run h common own round = shownKind <$> step run q h common own round := by
  unfold SignerQ.step step
  cases q.own h with
  | none => simp only [map_pure]; rfl
  | some r =>
    simp only [Functor.map_map]
    congr 1; funext y
    obtain ⟨_ | s, m⟩ := y
    · rfl
    · cases s <;> first | rfl | (simp only [SignerQ.marking]; split <;> rfl)

theorem model_disclose (h) : q.showRun run h = shownBytes <$> disclose run q h := by
  unfold SignerQ.showRun disclose
  cases q.own h with
  | none => simp only [map_pure]; rfl
  | some r =>
    simp only [Functor.map_map]
    congr 1; funext y
    obtain ⟨_ | s, m⟩ := y <;> rfl

theorem model : Model X ops run rd q where
  keyGeneration := model_key
  message _ _ _ _ _ _ _ := model_message
  certificate _ _ := model_certificate
  resharing _ _ _ _ _ _ _ := model_resharing
  joining _ _ _ _ _ _ _ := model_joining
  start := model_start
  openSigning := model_open
  step := model_step
  disclose := model_disclose
end Refine.MoulinMajorityFull.Calls
