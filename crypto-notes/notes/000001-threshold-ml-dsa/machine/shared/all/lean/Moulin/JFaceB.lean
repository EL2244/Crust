import Moulin.JFaceA
/-! Each call changes nothing, ends the process, or gives the public successor. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
open MM.Share (groups)
variable {o : Ops} {U : Setup} {P : SP}

/-- What a living process holds after round 1. -/
structure Up (U : Setup) (P : SP) : Prop where
  dead : P.dead = false
  live : P.cs = none → P.t.dead P.i = false
  join : (P.t.join P.i).isSome
  seeds : P.seeds.length = if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then nPairs (U.par P.hd) else 0
  sums : P.psk.length = P.phases.length
theorem alive (hS : ¬ Stuck P) : P.dead = false ∧ (P.cs = none → P.t.dead P.i = false) :=
  ⟨Bool.eq_false_iff.2 fun h => hS (.inl h), fun c => Bool.eq_false_iff.2 fun h => hS (.inr ⟨c, h⟩)⟩
theorem up (hI : SInv U P) (hS : ¬ Stuck P) (hr : P.rid.isSome) : Up U P := ⟨(alive hS).1, (alive hS).2, (hI.run hr).1, hI.seeds hr, hI.sums⟩
theorem rid_of_cs (hI : SInv U P) {cs} (h : P.cs = some cs) : P.rid.isSome := by
  cases e : P.rid with
  | none => rw [(hI.fresh e).2.1] at h; cases h
  | some _ => rfl
theorem goes_emit (u : Up U P) (Q : SP) (m : Inner) (keys : List Bytes) (file : Option File) {π : Pub} {k : Option Key}
    (hp : pub { Q with round := Q.round + 1 } = π) (hf : file.map (·.key) = k) (h : Q.dead = P.dead ∧ Q.seeds = P.seeds ∧ Q.psk = P.psk ∧ Q.phases = P.phases)
    (ht : (Q.cs = none → Q.t.dead P.i = false) ∧ Q.t.join = P.t.join) : Goes U P .step (Spec.emit o U Q m keys file) (π, .sealed, k) :=
  ⟨hp, ⟨_, _, _, rfl, text_ne _ _ _⟩, hf, h.1.trans u.dead, ht.1, ht.2 ▸ u.join, h.2.1 ▸ u.seeds,
    by show Q.psk.length = Q.phases.length; rw [h.2.2.1, h.2.2.2]; exact u.sums⟩
theorem last_cases (u : Up U P) (hc : P.cs.isSome) (hk : P.key.isSome) (x : RReply) (sum : Bytes) (rc : List Y) :
    Dies P (last o U P x sum rc) ∨ Goes U P .step (last o U P x sum rc) (pub P, .report, none) := by
  unfold last
  rcases receive_cases (o := o) (U := U) (P := P) x sum rc _ with e | e <;> rw [e]
  · exact .inl (dies_refuse ..)
  rcases echo_cases (o := o) (U := U) (P := P) P.th .stored P.sent (0, 0) x _ with ⟨j, e⟩ | e <;> rw [e]
  · exact .inl (dies_refuse ..)
  split
  · next k e => exact .inr ⟨rfl, ⟨k, e, rfl⟩, rfl, rfl, fun c => (by rw [show P.cs = none from c] at hc; cases hc), u.join, u.seeds, u.sums⟩
  · next e => rw [e] at hk; cases hk

attribute [local irreducible] Spec.emit Par.step Par.emit form Spec.newOm Spec.runChecks in
theorem run_cases (hI : SInv U P) (u : Up U P) {rid : Y} (hr : P.rid = some rid) (hc : P.cs = none)
    (hn : ¬ (P.t.dead P.i = true ∨ (U.par P.hd).stop P.i ≤ (P.t.tr P.i).length)) (y : Got) :
    Dies P (run o U P rid y.1 y.2.1 y.2.2) ∨ Goes U P .step (run o U P rid y.1 y.2.1 y.2.2) (runNext o U (pub P) rid y) := by
  unfold run
  dsimp only
  rw [if_neg hn]
  rcases receive_cases (o := o) (U := U) (P := P) y.1 y.2.1 y.2.2 _ with e | e <;> rw [e]
  · exact .inl (dies_refuse ..)
  dsimp only
  split
  · exact .inl (dies_refuse ..)
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 u.join
  have hl : (pub P).tr.length = (P.t.tr P.i).length := List.length_map ..
  unfold runNext
  dsimp only
  rw [hl]
  rcases reply_cases (alone (U.par P.hd) P.i) _ _ hJ hn with ⟨a, ha, e⟩ | e <;> rw [e]
  · have d : ∀ b, (b = .quiet ∨ ∃ j, b = .complaint j) →
        Dies P (b, { P with t := { P.t with dead := E2E.upd P.t.dead P.i true } }, none) := fun b hb =>
      ⟨hb, rfl, .inr ⟨_, rfl, hc, by rw [hr]; rfl, upd_at .., rfl, rfl⟩⟩
    rcases ha with rfl | ⟨j, rfl⟩
    · exact .inl (d _ (.inl rfl))
    · exact .inl (d _ (.inr ⟨j, rfl⟩))
  refine .inr ?_
  rcases emit_cases (alone (U.par P.hd) P.i) _ P.t J P.i _ with ⟨c, z, v, e⟩ | ⟨c, m, g, e⟩ <;> rw [e] <;> dsimp only <;>
    rw [List.length_append] at c
  · refine Eq.mpr (congrArg (Goes U P .step _) (if_pos c)) ?_
    unfold Spec.passed
    dsimp only
    cases hk : P.hd.kind with
    | reshare =>
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (hI.task.1 (by rw [hk]; decide)).1
      refine Eq.mpr (congrArg (Goes U P .step _) (if_pos hk)) ?_
      dsimp only
      rw [e, show (pub P).hd.kh = some k from e]
      exact goes_emit u _ _ _ _ (by simp only [pub, upd_at, List.map_append, List.map_cons, List.map_nil]; rfl) rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩
    | keygen | batch =>
      refine Eq.mpr (congrArg (Goes U P .step _) (if_neg (show ¬ P.hd.kind = .reshare by rw [hk]; decide))) ?_
      exact goes_emit u _ _ _ _ (by simp only [pub, upd_at, List.map_append, List.map_cons, List.map_nil]; rfl) rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩
  · refine Eq.mpr (congrArg (Goes U P .step _) (if_neg c)) ?_
    exact goes_emit u _ _ _ _ (by simp only [pub, upd_at, List.map_append, List.map_cons, List.map_nil]; rfl) rfl ⟨rfl, rfl, rfl, rfl⟩
      ⟨fun _ => u.live hc, rfl⟩

attribute [local irreducible] Spec.emit form valV readLong in
theorem keygen_cases (hI : SInv U P) (u : Up U P) (rid : Y) {cs} (hc : P.cs = some cs) (hk : P.hd.kind = .keygen)
    (y : Got) : Dies P (Spec.keygen o U P rid cs y.1 y.2.1 y.2.2) ∨
      Goes U P .step (Spec.keygen o U P rid cs y.1 y.2.1 y.2.2) (keyNext o U (pub P) rid cs y) := by
  unfold Spec.keygen keyNext
  dsimp only
  by_cases c : 26 ≤ cs.length
  · have := hI.post cs hc
    rw [if_pos c, if_pos c]
    exact last_cases u (by rw [hc]; rfl) (this.2.2.2.2.2 (.inr ⟨hk, by have := this.2.2.2.2.1 hk; omega⟩)) ..
  rw [if_neg c, if_neg c]
  rcases receive_cases (o := o) (U := U) (P := P) y.1 y.2.1 y.2.2 _ with e | e <;> rw [e]
  · exact .inl (dies_refuse ..)
  dsimp only
  split
  · split
    · exact .inl (dies_refuse ..)
    · exact .inr (goes_emit u _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩)
  split
  · rcases echo_cases (o := o) (U := U) (P := P) P.th .omega P.sent (12, 0) y.1 _ with ⟨j, e⟩ | e <;> rw [e]
    · exact .inl (dies_refuse ..)
    · exact .inr (goes_emit u _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩)
  split
  · rcases spread_cases (o := o) (U := U) (P := P) P.th .Tz P.sent y.1 _ with ⟨j, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact .inl (dies_refuse ..)
    · exact .inr (goes_emit u _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩)
  · rcases echo_cases (o := o) (U := U) (P := P) P.th .T P.sent _ y.1 _ with ⟨j, e⟩ | e <;> rw [e]
    · exact .inl (dies_refuse ..)
    · split
      · exact .inl (dies_refuse ..)
      · exact .inr (goes_emit u _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩)

attribute [local irreducible] Spec.emit form valV readLong Par.cand Par.codes in
theorem batch_cases (u : Up U P) {cs} (hl : ¬ (U.par P.hd).k + 9 ≤ cs.length) (h0 : P.phases = []) (y : Got) :
    Dies P (Spec.batch o U P cs y.1 y.2.1 y.2.2) ∨ Goes U P .step (Spec.batch o U P cs y.1 y.2.1 y.2.2) (batchNext o U (pub P) cs y) := by
  unfold Spec.batch batchNext
  dsimp only
  rw [if_neg hl]
  rcases receive_cases (o := o) (U := U) (P := P) y.1 y.2.1 y.2.2 _ with e | e <;> rw [e]
  · exact .inl (dies_refuse ..)
  dsimp only
  by_cases c : cs.length = (U.par P.hd).k + 7
  · rw [if_pos c, if_pos (show cs.length = (U.par (pub P).hd).k + 7 from c)]
    rcases spread_cases (o := o) (U := U) (P := P) P.th .load P.sent y.1 _ with ⟨j, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact .inl (dies_refuse ..)
    · exact .inr (goes_emit u _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨nofun, rfl⟩)
  · rw [if_neg c, if_neg (show ¬ cs.length = (U.par (pub P).hd).k + 7 from c)]
    rcases echo_cases (o := o) (U := U) (P := P) P.th .loaded P.sent _ y.1 _ with ⟨j, e⟩ | e <;> rw [e]
    · exact .inl (dies_refuse ..)
    · exact .inr ⟨rfl, rfl, rfl, u.dead, nofun, u.join, u.seeds, (congrArg List.length h0).symm⟩

theorem step_cases (hI : SInv U P) (hS : ¬ Stuck P) {pl : Plan} (hp : stepPlan U P = some pl) (y : Got) :
    Dies P (reply o U P y.1 y.2.1 y.2.2) ∨ Goes U P .step (reply o U P y.1 y.2.1 y.2.2) (stepNext o U (pub P) y) := by
  unfold stepPlan at hp
  unfold reply stepNext
  cases hr : P.rid with
  | none => rw [hr] at hp; cases hp
  | some rid =>
    have u := up hI hS (by rw [hr]; rfl)
    rw [show (pub P).rid = some rid from hr]
    cases hc : P.cs with
    | none =>
      simp only [hr, hc] at hp
      rw [show (pub P).cs = none from hc]
      exact run_cases hI u hr hc (fun h => by rw [if_pos h] at hp; cases hp) y
    | some cs =>
      simp only [hr, hc] at hp
      rw [show (pub P).cs = some cs from hc, show (pub P).hd = P.hd from rfl]
      dsimp only
      cases hk : P.hd.kind with
      | keygen => exact keygen_cases hI u rid hc hk y
      | batch =>
        have hl : ¬ (U.par P.hd).k + 9 ≤ cs.length := fun h => by
          simp only [hk] at hp
          rw [if_neg (by omega), if_neg (by omega)] at hp
          cases hp
        exact batch_cases u hl (hI.idle fun ⟨_, a, _, b⟩ => by rw [hc] at a; cases a; omega).2 y
      | reshare => exact last_cases u (by rw [hc]; rfl) ((hI.post cs hc).2.2.2.2.2 (.inl hk)) ..
end Threshold.Moulin
