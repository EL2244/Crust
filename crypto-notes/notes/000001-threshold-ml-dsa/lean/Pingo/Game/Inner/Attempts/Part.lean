import Pingo.Game.Inner.Attempts.PartAllowed

/-! # Pingo: the call part on both sides -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {s : St Γ} {u : Sim Γ} {c : G.T.Core} {a r : ℕ}
  {L : Layout Γ} {pid : Dig} {b : Serial} {vw : Dig} {x : Scene Γ} {j : Place Γ} {p : Slot Γ}

theorem still_part {y} {s' : St Γ} (h : s'.pick = s.pick) (h' : s'.late = s.late) (pid b k) : Still l (.part vw j p) y s s' pid b k :=
  ⟨nofun, nofun, nofun, fun _ => got_skip nofun, by rw [h], fun _ => by rw [h']⟩
/-- The state of the game after the release of the view. -/
def released (G : Setting Γ) (u : Sim Γ) (c : G.T.Core) (L : Layout Γ) (pid : Dig) (b k : Serial) : G.T.Core :=
  (update c.1 (number u L pid b k) (some { c.slot (number u L pid b k) (G.team L b) with released := True }), c.2.1 + 1, c.2.2)
variable (K : Link G l s u c a r) (ok : l.Allows G.C s.tapes s.pick (.part vw j p))
include K ok
theorem Link.part_open (y) : Link G (⟨.part vw j p, y⟩ :: l) s u c a r :=
  Link.next (x := .part vw j p) K ok nofun ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ K.pick K.key K.lock K.good K.msgs ⟨rfl, rfl⟩ K.fresh
    (fun _ _ _ _ e hb hk => (K.slots _ _ _ _ e hb hk).keep K.legal ok (still_part rfl rfl ..) rfl fun _ => id)
    (fun _ => .inl) K.count (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩) nofun
theorem Link.part_closed (R : Ready G l vw x pid b L) (y) (key lk) {c' : G.T.Core}
    (hc : c' = c ∨ s.locks vw = none ∧ c' = released G u c L pid b x.k) :
    Link G (⟨.part vw j p, y⟩ :: l) { s with key := key, locks := update s.locks vw (some lk) }
      { u with tapes := s.tapes, key := key, lock := update s.locks vw (some lk) } c' a r := by
  have more v (h : s.locks v ≠ none) : update s.locks vw (some lk) v ≠ none := by
    by_cases e : v = vw
    · rw [e, update_self]; nofun
    · rwa [update_of_ne e]
  have here : update s.locks vw (some lk) vw ≠ none := by rw [update_self]; nofun
  have kept pid L b k (e : l.layout pid = some L) (hb : b < L.blocks) (hk : k < L.size) :=
    (K.slots _ _ _ _ e hb hk).keep (y := y) (s' := { s with key := key, locks := update s.locks vw (some lk) }) K.legal ok
      (still_part (by rfl) (by rfl) ..) rfl more
  have grow (V V' : Finset Dig) (h : ∀ v, v ∈ V ↔ s.locks v ≠ none) (h' : ∀ v, v ∈ V' ↔ update s.locks vw (some lk) v ≠ none) :
      #V ≤ #V' ∧ (s.locks vw = none → #V < #V') :=
    have sub : V ⊆ V' := fun v m => (h' v).2 (more v ((h v).1 m))
    ⟨card_le_card sub, fun n => card_lt_card ((ssubset_iff_of_subset sub).2 ⟨vw, (h' _).2 here, fun m => (h _).1 m n⟩)⟩
  have g := grow _ _ (fun v => mem_filter_univ v) fun v => mem_filter_univ v
  refine Link.next (x := .part vw j p) K ok nofun ⟨rfl, K.tapes.symm⟩ ⟨rfl, rfl⟩ K.pick rfl rfl K.good ?_ ⟨rfl, rfl⟩ ?_ ?_ (fun v h => ?_) ?_
    (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩) nofun
  · rcases hc with rfl | ⟨-, rfl⟩ <;> exact K.msgs
  · rcases hc with rfl | ⟨-, rfl⟩
    · exact K.fresh
    · exact fun n h => (update_of_ne ((K.number_lt R.layout R.block R.view.1).1.trans_le h).ne' ..).trans (K.fresh n h)
  · rcases hc with rfl | ⟨-, rfl⟩
    · exact kept
    intro pid' L' b' k' e hb hk
    rw [released, slot_update]
    split_ifs with q
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := K.number_inj e hb hk R.layout R.block R.view.1 q
      have M := kept _ _ _ _ e hb hk
      exact ⟨M.team, M.tossed, M.images, M.closed, M.scored, M.late, M.shown, fun _ => ⟨vw, x, ok.scene R.scene, ok.place R.place, here⟩⟩
    · exact kept _ _ _ _ e hb hk
  · by_cases e : v = vw
    · exact .inr ⟨x, _, e ▸ R.scene, R.place, e ▸ R.all⟩
    · exact .inl fun n => h ((update_of_ne e ..).trans n)
  · rcases hc with rfl | ⟨n, rfl⟩
    · exact K.count.trans g.1
    · exact K.count.trans_lt (g.2 n)
omit ok in
/-- The simulator's locks have the distribution of stage 14. -/
theorem Link.release_law (R : Ready G l vw x pid b L) (rel : l.Releasable G.C s.tapes s.pick pid b L x) (no : s.locks vw = none)
    (t : Fips) : lawWith G.below (release (C := G.C) (h := G.h) (some' := G.pos) (G.h.seen G.d) u l L pid b vw x) (c, t) =
      (setLocks G.C l s.tapes L b vw (∑ q ∈ Γ.actives b with L.S q ∉ G.C, s.value vw q)).map (·, released G u c L pid b x.k, t) := by
  have run := run_onAttempt (K.number_lt R.layout R.block R.view.1).2 (.release (proofOf u.tapes L x)) t
    (K.tapes ▸ K.release_allowed R rel no) fun _ => K.release_count R no
  rw [← K.release_sum R rel, ← K.tapes, ← K.pick]
  simp only [release, lawWith_seq, dif_pos (card_team G.facts.row L b)]
  unfold proofOf at run
  rw [run]
  simp only [Test.cleanAct, lawWith_pure, PMF.pure_map, PMF.pure_bind, lawWith_sample, PMF.bind_map, setLocks, PMF.monad_map_eq_map,
    PMF.map_comp]
  rfl
omit K ok

theorem joined_part (G : Setting Γ) (vw : Dig) (j : Place Γ) (p : Slot Γ) : Joined G (.part vw j p) := by
  intro l s u c a r t K ok
  replace K : Link G l s u c a r := K
  obtain ⟨-, -, x, e, -, ⟨pid, b, L⟩, f, resp, rel⟩ := id ok
  simp only [Setting.left, Setting.right, stage, fake, parts, Option.mem_def.1 e, Option.mem_def.1 f, Option.bind_some, Option.map_some,
    Option.elim_some, Nat.reduceLT, if_false, K.tapes, K.lock, K.key]
  by_cases h : l.Closes G.C L vw j p ∧ x.Clears s.tapes L G.C
  · have R : Ready G l vw x pid b L := ⟨K.legal, e, f, fun q ac hq => by
      by_cases d : q = j
      · exact d ▸ resp (d ▸ ac)
      · obtain ⟨-, x', e', -, y, f', v⟩ := K.legal.backed (h.1 q hq d)
        cases e'.symm.trans e; cases f'.symm.trans f; exact v ac⟩
    simp only [if_pos h]
    rcases no : s.locks vw with _ | lk
    · have law := K.release_law R (rel h.1 h.2) no t
      split_ifs with i <;> simp only [pure_bind, Option.elim_none, lawWith_seq, lawWith_sample, lawWith_pure, PMF.bind_map, law]
      · refine (Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) (fun _ _ e => ?_) |>.mono (fun _ _ => id) (by simp) (by simp)
        exact e ▸ .pure ⟨rfl, rfl, K.part_closed ok R _ _ _ (.inr ⟨no, rfl⟩)⟩
      · refine (Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) (fun _ _ e => ?_) |>.mono (fun _ _ => id) (by simp) (by simp)
        subst e
        simp only [comp, law, PMF.bind_map]
        refine (Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) (fun _ _ e => ?_) |>.mono (fun _ _ => id) (by simp) (by simp)
        exact e ▸ .pure ⟨rfl, rfl, K.part_closed ok R _ _ _ (.inr ⟨no, rfl⟩)⟩
    · split_ifs with i <;> simp only [pure_bind, Option.elim_some, lawWith_seq, lawWith_sample, lawWith_pure, PMF.bind_map]
      · exact .pure ⟨rfl, rfl, K.part_closed ok R _ _ _ (.inl rfl)⟩
      · refine (Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) (fun _ _ e => ?_) |>.mono (fun _ _ => id) (by simp) (by simp)
        exact e ▸ .pure ⟨rfl, rfl, K.part_closed ok R _ _ _ (.inl rfl)⟩
  · simp only [if_neg h, lawWith_map, lawWith_sample, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, K.part_open ok _⟩) le_rfl le_rfl)
end Pingo.Game.Attempts
