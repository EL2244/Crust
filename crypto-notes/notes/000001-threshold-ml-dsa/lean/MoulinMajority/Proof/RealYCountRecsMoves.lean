import MoulinMajority.Proof.RealYCountRecsActs
noncomputable section
namespace MoulinMajority.ByteMove.YCount
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Common
variable {G : Setup} (k : Kit G) (N : ℕ)

theorem rn_keyHash (key : KeyInfo) : RN N (keyHash key : W G Bytes) 0 := by
  unfold keyHash
  refine rn_then (rn_down _) fun A => ?_
  refine rn_then (rn_down _) fun img => ?_
  exact rn_down _
theorem rn_opening (j : Party G) (data : Bytes) : RN N (startRun k j data) 0 := by
  unfold startRun
  refine rn_get fun s hs => ?_
  split
  · extract_lets home jp1
    split
    · try dsimp (config := { zeta := false }) only
      extract_lets S numbers held
      have h1 : ∀ z, RN N (jp1 z) 0 := by
        intro z
        unfold jp1
        rcases z with ⟨t, keys⟩
        try dsimp (config := { zeta := false }) only
        refine rn_then (rn_need _) fun _ => rn_then (rn_down _) fun c => rn_then (rn_down _) fun sd => ?_
        cases sd
        all_goals try exact rn_fail _ _
        try dsimp (config := { zeta := false }) only
        extract_lets l
        refine rn_then (rn_down _) fun _ => rn_then (rn_mapM (fun i => ?_) _) fun sent => ?_
        · try dsimp (config := { zeta := false }) only
          extract_lets key
          refine rn_then (rn_need _) fun _ => rn_then (rn_down _) fun y => ?_
          cases y
          · exact rn_fail _ _
          · exact rn_pure _ _ _
        · extract_lets jp2
          have h2 : ∀ u, RN N (jp2 u) 0 := by
            intro u
            unfold jp2
            refine rn_then (rn_down _) fun nonce => rn_then (rn_mapM (fun _ => rn_down _) _) fun seeds => ?_
            extract_lets l'
            exact rn_modify0 N (fun _ => rfl) (rn_put _ N _ _)
          clear_value jp2
          split_ifs
          · exact rn_then (rn_down _) h2
          · exact h2 ()
      clear_value jp1
      split
      · exact rn_then (rn_need _) fun _ => rn_then (rn_pure _ _ _) h1
      · exact rn_then (rn_keyHash N _) fun _ => rn_then (rn_need _) fun _ => rn_then (rn_pure _ _ _) h1
      · exact rn_then (rn_keyHash N _) fun _ => rn_then (rn_need _) fun _ => rn_then (rn_pure _ _ _) h1
      · split
        · exact rn_then (rn_keyHash N _) fun _ => rn_then (rn_need _) fun _ => rn_then (rn_pure _ _ _) h1
        · exact rn_then (rn_fail _ _) h1
      · exact rn_then (rn_fail _ _) h1
    · exact rn_fail _ _
  · exact rn_fail _ _
theorem rn_act (x : ByteMove G) : RN N (act k x) 1 := by
  cases x with
  | ora z => exact rn_fail _ _
  | fn f => exact rn_fail _ _
  | committee ρ data =>
    unfold act
    refine rn_get fun s hs => rn_then (rn_down _) fun y => ?_
    exact rn_then (rn_need _) fun _ => rn_set hs (rn_pure _ _ _)
  | outside h ct y i j low high =>
    unfold act
    refine rn_get fun s hs => rn_then ?_ fun x => ?_
    · cases y <;> exact rn_down _
    · exact rn_then (rn_need _) fun _ => rn_set hs (rn_down _)
  | start j data =>
    unfold act
    exact rn_mono (rn_opening k N j data) (by omega)
  | reply c common private' =>
    unfold act
    refine rn_get fun s hs => ?_
    split
    · exact rn_reply k _ N c common private'
    · exact rn_fail _ _
  | abort c =>
    unfold act
    refine rn_get fun s hs => ?_
    split
    · refine rn_then (rn_need _) fun _ => rn_modify0 N (fun _ => rfl) (rn_then (rn_down _) fun y => ?_)
      cases y
      · exact rn_fail _ _
      · exact rn_pure _ _ _
    · exact rn_fail _ _
  | sign c data =>
    unfold act
    refine rn_get fun s hs => ?_
    split
    · split
      · refine rn_then (rn_need _) fun _ => rn_then (rn_down _) fun at' => rn_then (rn_down _) fun sd => ?_
        cases sd
        all_goals try exact rn_fail _ _
        try dsimp (config := { zeta := false }) only
        refine rn_then (rn_down _) fun dg => ?_
        try extract_lets
        exact rn_set (by simpa using hs) (rn_mono (rn_put _ N _ _) (by omega))
      · exact rn_fail _ _
    · exact rn_fail _ _
  | hedge y n =>
    unfold act
    exact rn_then (rn_down _) fun _ => rn_pure _ _ _
  | refused c o =>
    unfold act
    refine rn_get fun s hs => ?_
    split
    · refine rn_then (rn_need _) fun _ => rn_map (rn_mono (rn_mapM (fun _ => ?_) _) (Nat.zero_le _))
      exact rn_down _
    · exact rn_fail _ _
theorem answer_recs (x : ByteMove G) (hx : isOra x = false) (s : Wires G) :
    Ends (fun r => r.2.stored.length ≤ s.stored.length + 1) (Wires.answer k x s) := by
  cases x <;> simp only [isOra, Bool.true_eq_false] at hx <;> (dsimp only [Wires.answer]; exact rn_act k _ _ s le_rfl)
end MoulinMajority.ByteMove.YCount
