import MoulinHelped.Proof.RealYCountRecsBase
noncomputable section
namespace MoulinHelped.ByteMove.YCount
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Common
variable {G : Setup} {β : Type} (k : Kit G) (l : Link G) (N : ℕ)

theorem rn_modify0 {d : ℕ} {u : Wires G → Wires G} {f : Unit → W G β} (i : ∀ s : Wires G, (u s).stored = s.stored)
    (h : RN N (f ()) d) : RN N (modify u >>= f) d := by
  have := rn_modify (N := N) (e := 0) (d := d) (u := u) (f := f) (fun s hs => by rw [i]; omega) (by simpa using h)
  simpa using this
theorem rn_filterM {ι : Type} {f : ι → W G Bool} (h : ∀ i, RN N (f i) 0) (L : List ι) : RN N (L.filterM f) 0 := by
  suffices u : ∀ (L acc : List ι), RN N (List.filterAuxM f L acc) 0 by
    unfold List.filterM; exact rn_then (u L []) fun _ => rn_pure _ _ _
  intro L; induction L with
  | nil => exact fun _ => rn_pure _ _ _
  | cons i L ih => exact fun acc => rn_then (h i) fun _ => ih _
theorem rn_entry (b : Message G) (f : Field G) : RN N (l.entry b f) 0 := by
  unfold Link.entry
  split
  all_goals try exact rn_pure _ _ _
  split
  · refine rn_map (rn_mapM (fun i => ?_) _)
    rcases i with ⟨x, c⟩
    exact rn_down _
  · refine rn_map (rn_mapM (fun i => ?_) _)
    exact rn_down _
  · exact rn_down _
theorem rn_message (b : Message G) : RN N (l.message b) 0 := by
  unfold Link.message
  refine rn_map (rn_mapM (fun f => rn_then (rn_entry l N b f) fun x => ?_) _)
  split
  all_goals try exact rn_pure _ _ _
  all_goals
    refine rn_map (rn_mapM (fun j => ?_) _)
    exact rn_down _
theorem rn_put (c : ℕ) (y : Response G) : RN N (l.put c y) 0 := by
  unfold Link.put
  split
  · exact rn_modify0 N (fun _ => rfl) (rn_message l N _)
  · exact rn_modify0 N (fun _ => rfl) (rn_pure _ _ _)
theorem rn_spoiled (x : Cut G) : RN N (l.spoiled x) 0 := by
  unfold Link.spoiled
  refine rn_map (rn_filterM N (fun i => ?_) _)
  rcases i with ⟨⟨f, j⟩, y⟩
  dsimp only
  split
  all_goals try exact rn_pure _ _ _
  all_goals
    refine rn_map ?_
    exact rn_down _
theorem rn_keyed (x : Cut G) (s : Wires G) : RN N (l.keyed k x s) 0 := by
  unfold Link.keyed
  dsimp only
  have jp : ∀ y, RN N (do
      let got ← x.ps.mapM fun ((_, j), ct) => do
        need' (k.K.ct ct)
        let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
        (j, ·) <$> down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c)
          ([l.task.part j, l.task.part l.party, y] ++ c)))
      let keys (j : Party G) := (got.lookup j).getD (l.keys j)
      let runs ← (l.task.partners l.party).mapM fun j => (j, ·) <$> down (.sec (.run (keys j) (l.sid :: (l.ends j).map l.task.part)))
      let apart := x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent l.party).1 = ct
      pure { l with keys := keys, runs := fun j => (runs.lookup j).getD 0, apart := apart.map (·.1.2) } : W G (Link G)) 0 := by
    intro y
    refine rn_then (rn_mapM (fun i => ?_) _) fun got => rn_then (rn_mapM (fun j => ?_) _) fun runs => rn_pure _ _ _
    · rcases i with ⟨⟨f, j⟩, ct⟩
      refine rn_then (rn_need _) fun _ => rn_map ?_
      exact rn_down _
    · exact rn_map (rn_down _)
  split_ifs
  · exact rn_then (rn_pure _ _ _) jp
  · exact rn_then (rn_down _) jp
theorem rn_owing (r : Broadcast G) : RN N (l.owing r) 0 := by
  unfold Link.owing
  split_ifs
  · exact rn_then (rn_down _) fun _ => rn_map (rn_down _)
  · exact rn_pure _ _ _
  · exact rn_map (rn_down _)
  · exact rn_pure _ _ _
theorem rn_modify1 {u : Wires G → Wires G} {f : Unit → W G β} (i : ∀ s : Wires G, s.stored.length ≤ N → (u s).stored.length ≤ N + 1)
    (h : RN (N + 1) (f ()) 0) : RN N (modify u >>= f) 1 := by
  have := rn_modify (N := N) (e := 1) (d := 0) (u := u) (f := f) i h
  simpa using this
theorem rn_reply (c : ℕ) (common private' : Bytes) : RN N (l.reply k c common private') 1 := by
  unfold Link.reply
  refine rn_get fun s hs => ?_
  refine rn_then (rn_need _) fun _ => ?_
  refine rn_modify0 N (fun _ => rfl) ?_
  rcases hc : l.cut common private' with _ | x
  · exact rn_fail _ _
  dsimp (config := { zeta := false }) only
  extract_lets jp1
  have h1 : ∀ u, RN N (jp1 u) 1 := by
    intro u
    refine rn_then (rn_spoiled l N x) fun bad => ?_
    extract_lets jp2
    have h2 : ∀ rid, RN N (jp2 rid) 1 := by
      intro rid
      refine rn_then (by unfold Link.facts; split_ifs; exacts [rn_map (rn_down _), rn_pure _ _ _, rn_pure _ _ _]) fun m => ?_
      refine rn_then (rn_down _) fun dg => ?_
      extract_lets l1 jp3
      have h3 : ∀ l2, RN N (jp3 l2) 1 := by
        intro l2
        unfold jp3
        extract_lets jp4
        have h4 : ∀ a, RN N (jp4 a) 1 := by
          intro a
          unfold jp4
          extract_lets r l3
          refine rn_then (rn_owing _ N _) fun l₄ => rn_then (rn_down _) fun before => rn_then (rn_down _) fun said₀ => rn_then (rn_down _) fun now => ?_
          extract_lets at' live picks l4 jp5
          have h5 : ∀ u M, RN M (jp5 u) 0 := by
            intro u M
            unfold jp5
            try extract_lets
            exact rn_put _ M _ _
          clear_value jp5
          split_ifs
          · exact rn_modify1 N (fun s' hs' => by simp only [List.length_append, List.length_map, List.length_take]; omega)
              (h5 _ (N + 1))
          · exact rn_mono (h5 () N) (by omega)
        clear_value jp4
        split_ifs
        · exact rn_then (rn_down _) h4
        · exact rn_then (rn_pure _ _ _) h4
      clear_value jp3
      split_ifs
      · exact rn_then (rn_keyed k _ N x s) h3
      · exact rn_then (rn_pure _ _ _) h3
    clear_value jp2
    split_ifs
    · exact rn_then (rn_down _) h2
    · exact rn_then (rn_pure _ _ _) h2
  clear_value jp1
  rcases hl : x.listed l.party with _ | y
  · exact h1 _
  · exact rn_then (rn_entry l N _ _) fun _ => rn_then (rn_need _) fun _ => h1 _
end MoulinHelped.ByteMove.YCount
