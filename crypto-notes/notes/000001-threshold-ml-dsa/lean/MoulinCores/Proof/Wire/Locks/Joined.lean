import MoulinCores.Proof.Wire.Locks.Drawn

/-! # The board with locks, with the secrets of the keeper apart in cells -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-- Two boards that differ in the opened values alone. -/
structure Twins (B B' : Board R) : Prop where
  (who : B.who = B'.who) (sent : B.sent = B'.sent) (set : B.set = B'.set) (fixed : B.fixed = B'.fixed) (jobs : B.jobs = B'.jobs)
namespace Twins
variable {B B' : Board R} (e : Twins B B')
include e
theorem allows (x : Post R) : B.Allows C x ↔ B'.Allows C x := by
  cases x with
  | fix a y => simp only [Board.Allows, e.fixed]
  | hash z => cases z <;> simp only [Board.Allows, e.fixed]
  | send j l J => simp only [Board.Allows, e.fixed, e.who, e.jobs]
theorem noted (j : p.Party) (l : Label) (J : Job R) (m : l.Msg R) : Twins (noted B j l J m) (noted (learnt B' J l) j l J m) := by
  have w : (learnt B' J l).who = B'.who := by cases l <;> rfl
  have s : (learnt B' J l).sent = B'.sent := by cases l <;> rfl
  have t : (learnt B' J l).set = B'.set := by cases l <;> rfl
  exact ⟨by simp only [Locks.noted, w, e.who], by simp only [Locks.noted, s, e.sent], e.set.trans t.symm, e.fixed,
    by simp only [Locks.noted, learnt, e.jobs]⟩
theorem unlock (σ : Setting R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) (z : Option (Vec 5 Fq)) :
    Twins { B with toNotes := B.toNotes.unlock C C' σ sχ a v z } { B' with toNotes := B'.toNotes.unlock C C' σ sχ a v z } :=
  ⟨e.who, e.sent, by simp only [Notes.unlock, e.sent, e.set], e.fixed, e.jobs⟩
theorem plain (j : p.Party) (l : Label) (J : Job R) : plainSend C C' B j l J = plainSend C C' B' j l J := by
  simp only [plainSend, e.who, e.sent]
end Twins

/-- The tables agree on `Hash`, and their secrets are those of `T₀` and `T₀'`. -/
def Moved (T₀ T₀' T T' : Tbl R) : Prop := (∀ z, T (.hash z) = T' (.hash z)) ∧
  ∀ a v, T (.secrets a v) = T₀ (.secrets a v) ∧ T' (.secrets a v) = T₀' (.secrets a v)
theorem hash_read {T₀ T₀' T T' : Tbl R} (e : Moved T₀ T₀' T T') (z : Hash R) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved T₀ T₀' r.2 r'.2) 1 0 (ro Table.law (.hash z) T) (ro Table.law (.hash z) T') := by
  rcases h : T (.hash z) with _ | y
  · rw [ro_none _ h, ro_none _ ((e.1 z).symm.trans h)]
    refine coupled_maps _ fun y _ => ⟨rfl, fun z' => ?_, fun a v =>
      ⟨(update_of_ne (a := Table.secrets a v) (by intro c; cases c) ..).trans (e.2 a v).1, (update_of_ne (a := Table.secrets a v) (by intro c; cases c) ..).trans (e.2 a v).2⟩⟩
    by_cases n : z' = z
    · subst n; simp only [update_self]
    · have : Table.hash z' ≠ .hash z := fun c => n (by cases c; rfl)
      simp only [update_of_ne this, e.1 z']
  · rw [ro_some _ h, ro_some _ ((e.1 z).symm.trans h)]
    exact Coupled.pure ⟨rfl, e⟩
theorem look_read {T₀ T₀' T T' : Tbl R} (e : Moved T₀ T₀' T T') (z : Hash R) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved T₀ T₀' r.2 r'.2) 1 0 (lawWith tab (look (.hash z)) T) (lawWith tab (look (.hash z)) T') := by
  rw [tab_look, tab_look]; exact hash_read e z
theorem cover_read {T₀ T₀' T T' : Tbl R} (e : Moved T₀ T₀' T T') (J : Job R) (s : R.Secrets) (k β : Four R) (j : p.Party) (a : Name)
    (v : View) (m : Last R) : Coupled (fun r r' => r.1 = r'.1 ∧ Moved T₀ T₀' r.2 r'.2) 1 0 (covP C' J s j a v m T)
      (covP C' J (merge (apart (R := R) C' J.setting.crew) s k β) j a v m T') := by
  unfold covP
  split_ifs with h
  · exact Coupled.pure ⟨rfl, e⟩
  rw [cover_merge J s k β h]
  simp only [cover]
  split_ifs
  · generalize R.keys C' J.setting.crew s J.setting.marks _ = y
    erw [lawWith_seq, lawWith_seq]
    refine coupled_seq (look_read e (wrapAt a v j y)) ?_
    rintro ⟨w, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, e₁⟩
    erw [lawWith_seq, lawWith_seq]
    refine coupled_seq (look_read e₁ (.lock a v j y)) ?_
    rintro ⟨y', T₂⟩ ⟨_, T₂'⟩ ⟨rfl, e₂⟩
    exact Coupled.pure ⟨rfl, e₂⟩
  · exact Coupled.pure ⟨rfl, e⟩

/-- The secrets of a label on both sides. -/
def Split (C' : Finset p.Party) (job : Option (Job R)) (T T' : Tbl R) (K : Cells R) (a : Name) (v : View) : Prop :=
  match job with
  | none => T (.secrets a v) = none ∧ T' (.secrets a v) = none ∧ K (.keys (a, v)) = none ∧ K (.blinds (a, v)) = none
  | some J => ∃ s k β, T (.secrets a v) = some s ∧ K (.keys (a, v)) = some k ∧ K (.blinds (a, v)) = some β ∧
      T' (.secrets a v) = some (merge (apart (R := R) C' J.setting.crew) s k β)
theorem Split.congr {job : Option (Job R)} {T T' U U' : Tbl R} {K K' : Cells R} {a : Name} {v : View} (h : Split C' job T T' K a v)
    (e : U (.secrets a v) = T (.secrets a v)) (e' : U' (.secrets a v) = T' (.secrets a v)) (k : K' (.keys (a, v)) = K (.keys (a, v)))
    (b : K' (.blinds (a, v)) = K (.blinds (a, v))) : Split C' job U U' K' a v := by
  cases job <;> simpa only [Split, e, e', k, b] using h
def JoinRel (C' : Finset p.Party) (s : St R × Cells R) (t : Board R × Tbl R) : Prop := Twins s.1.B t.1 ∧
  (∀ z, s.1.T (.hash z) = t.2 (.hash z)) ∧ ∀ a v, Split C' (s.1.B.jobs (.release a v)) s.1.T t.2 s.2 a v

section Release
variable {S : St R} {K : Cells R} {B : Board R} {T : Tbl R} {j : p.Party} {a : Name} {v : View} {J : Job R}
/-- The draws in front of a Release: keys, blinds, and the secrets and weights of the table. -/
def front (S : St R) (K : Cells R) (a : Name) (v : View) : PMF (Four R × Four R × Cells R × (R.Secrets × R.Weights) × Tbl R) :=
  (ro (Cell.law R) (.keys (a, v)) K).bind fun r => (ro (Cell.law R) (.blinds (a, v)) r.2).bind fun r' =>
    (secP (.release a v) S.T).map fun s => (r.1, r'.1, r'.2, s)
/-- The rest of a Release. -/
def back (C C' : Finset p.Party) (S : St R) (j : p.Party) (a : Name) (v : View) (J : Job R)
    (x : Four R × Four R × Cells R × (R.Secrets × R.Weights) × Tbl R) : PMF (Last R × St R × Cells R) := (unif (Last R)).bind fun u =>
  let r := x.2.2.2; let s := merge (apart (R := R) C' J.setting.crew) r.1.1 x.1 x.2.1
  if (crowd C J).erase j ⊆ S.B.who (.release a v) then
    let m := put (ours C C' J s r.1 a v - ∑ i ∈ (crowd C J).erase j, S.B.sent (.release a v) i) (hid u)
    (covP C' J r.1.1 j a v m r.2).map fun o => (o.1, closing C C' S j a v J (s, r.1.2) m o.2, x.2.2.1)
  else (covP C' J r.1.1 j a v u r.2).map fun o => (o.1, { S with B := noted S.B j (.release a v) J u, T := o.2 }, x.2.2.1)
theorem host_front (h : S.B.Allows C (.send j (.release a v) J)) :
    host C C' [.secrets] .mid (.send j (.release a v) J) (S, K) = (front S K a v).bind (back C C' S j a v J) := by
  rw [host_secrets h, front, PMF.bind_bind]
  refine bind_congr_support _ fun r hr => ?_
  rw [PMF.bind_bind]
  refine bind_congr_support _ fun r' hr' => ?_
  have b := read_cell hr'
  have k : r'.2 (.keys (a, v)) = some r.1 := (b.2.1 (.keys (a, v)) nofun).trans (read_cell hr).1
  rw [PMF.bind_map]
  by_cases hc : (crowd C J).erase j ⊆ S.B.who (.release a v)
  · have nm : ¬ (Mode.mid = .early ∧ j ≠ lone C' J) := fun c => nomatch c.1
    rw [release_full (mode := .mid) nofun k b.1 hc]
    simp only [if_neg nm, lawWith_pure, PMF.pure_bind, PMF.map_bind, PMF.map_comp, back, if_pos hc, comp_def]
  · rw [release_open hc]
    simp only [PMF.map_bind, PMF.map_comp, back, if_neg hc, comp_def]

/-- What the draws in front give on both sides. -/
def Met (C' : Finset p.Party) (S : St R) (K : Cells R) (T : Tbl R) (a : Name) (v : View) (J : Job R)
    (x : Four R × Four R × Cells R × (R.Secrets × R.Weights) × Tbl R) (r : (R.Secrets × R.Weights) × Tbl R) : Prop :=
  r.1 = (merge (apart (R := R) C' J.setting.crew) x.2.2.2.1.1 x.1 x.2.1, x.2.2.2.1.2) ∧ (∀ z, x.2.2.2.2 (.hash z) = r.2 (.hash z)) ∧
  x.2.2.2.2 (.secrets a v) = some x.2.2.2.1.1 ∧ r.2 (.secrets a v) = some r.1.1 ∧
  x.2.2.1 (.keys (a, v)) = some x.1 ∧ x.2.2.1 (.blinds (a, v)) = some x.2.1 ∧
  ∀ a' v', (a', v') ≠ (a, v) → x.2.2.2.2 (.secrets a' v') = S.T (.secrets a' v') ∧ r.2 (.secrets a' v') = T (.secrets a' v') ∧
    x.2.2.1 (.keys (a', v')) = K (.keys (a', v')) ∧ x.2.2.1 (.blinds (a', v')) = K (.blinds (a', v'))
theorem front_met (hz : ∀ z, S.T (.hash z) = T (.hash z)) (sp : Split C' (S.B.jobs (.release a v)) S.T T K a v)
    (hJ : S.B.jobs (.release a v) = none ∨ S.B.jobs (.release a v) = some J) :
    Coupled (Met C' S K T a v J) 1 0 (front S K a v) (secP (.release a v) T) := by
  rw [front, secP_release, secP_release]
  rcases hJ with e | e <;> rw [e] at sp
  · obtain ⟨t, t', k, b⟩ := sp
    have b' (y) : update K (.keys (a, v)) (some y) (.blinds (a, v)) = none := (update_of_ne (a := Cell.blinds (a, v)) (by intro c; cases c) ..).trans b
    rw [ro_none _ k, ro_none _ t, ro_none _ t', PMF.bind_map, PMF.bind_map, PMF.bind_map]
    simp only [comp_def, ro_none _ (b' _), PMF.bind_map, PMF.map_bind, PMF.map_comp]
    have : Table.law (R := R) (.secrets a v) = _ := (unif_merge (R := R) (apart (R := R) C' J.setting.crew)).symm
    conv => arg 5; rw [this]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    refine coupled_binds _ fun k _ => coupled_binds _ fun β _ => coupled_binds _ fun s _ => Coupled.map ?_
    have mv : Moved (update S.T (.secrets a v) (some s)) (update T (.secrets a v) (some (merge (apart (R := R) C' J.setting.crew) s k β)))
        (update S.T (.secrets a v) (some s)) (update T (.secrets a v) (some (merge (apart (R := R) C' J.setting.crew) s k β))) :=
      ⟨fun z => by
        have : Table.hash z ≠ .secrets a v := nofun
        rw [update_of_ne this, update_of_ne this, hz], fun _ _ => ⟨rfl, rfl⟩⟩
    refine (hash_read mv _).mono ?_ le_rfl le_rfl
    rintro ⟨χ, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, m⟩
    refine ⟨rfl, m.1, (m.2 a v).1.trans (update_self ..), (m.2 a v).2.trans (update_self ..),
      (update_of_ne (a := Cell.keys (a, v)) (by intro c; cases c) ..).trans (update_self ..), update_self (Cell.blinds (a, v)) _ _, fun a' v' n => ?_⟩
    have n₁ : Table.secrets (R := R) a' v' ≠ .secrets a v := fun c => n (by cases c; rfl)
    have n₂ : Cell.keys (a', v') ≠ .keys (a, v) := fun c => n (by cases c; rfl)
    have n₃ : Cell.blinds (a', v') ≠ .blinds (a, v) := fun c => n (by cases c; rfl)
    exact ⟨(m.2 a' v').1.trans (update_of_ne n₁ ..), (m.2 a' v').2.trans (update_of_ne n₁ ..),
      (update_of_ne (a := Cell.keys (a', v')) (by intro c; cases c) ..).trans (update_of_ne n₂ ..),
      (update_of_ne n₃ ..).trans (update_of_ne (a := Cell.blinds (a', v')) (by intro c; cases c) ..)⟩
  · obtain ⟨s, k, β, t, hk, hb, t'⟩ := sp
    rw [ro_some _ hk, PMF.pure_bind, ro_some _ hb, PMF.pure_bind, ro_some _ t, ro_some _ t', PMF.pure_bind, PMF.pure_bind, PMF.map_comp]
    refine Coupled.map ((hash_read (T₀ := S.T) (T₀' := T) ⟨hz, fun _ _ => ⟨rfl, rfl⟩⟩ _).mono ?_ le_rfl le_rfl)
    rintro ⟨χ, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, m⟩
    exact ⟨rfl, m.1, (m.2 a v).1.trans t, (m.2 a v).2.trans t', hk, hb, fun a' v' _ => ⟨(m.2 a' v').1, (m.2 a' v').2, rfl, rfl⟩⟩
end Release

theorem join_sim (F : Fine (R := R) C C' ε) : Sim (JoinRel C') (host (R := R) C C' [.secrets] .mid) (onTable (lockBoard C C')) := by
  rintro x ⟨S, K⟩ ⟨B, T⟩ ⟨tw, hz, sp⟩
  dsimp only at tw hz sp
  by_cases h : S.B.Allows C x
  swap
  · rw [mid_refuse h, lockBoard, board_refuse fun c => h ((tw.allows x).2 c)]; exact Coupled.pure ⟨rfl, tw, hz, sp⟩
  have h' := (tw.allows x).1 h
  cases x with
  | fix a y =>
    rw [mid_fix h, lockBoard, board_fix h']
    exact Coupled.pure ⟨rfl, ⟨tw.who, tw.sent, tw.set, by simp only [tw.fixed], tw.jobs⟩, hz, sp⟩
  | hash z =>
    rcases e : S.B.set z with _ | y
    · rw [mid_hash h e, lockBoard, board_hash h' (tw.set ▸ e)]
      refine Coupled.map ((hash_read (T₀ := S.T) (T₀' := T) ⟨hz, fun _ _ => ⟨rfl, rfl⟩⟩ z).mono ?_ le_rfl le_rfl)
      rintro ⟨y, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, m⟩
      exact ⟨rfl, tw, m.1, fun a v => (sp a v).congr (m.2 a v).1 (m.2 a v).2 rfl rfl⟩
    · rw [mid_set h e, lockBoard, board_set h' (tw.set ▸ e)]; exact Coupled.pure ⟨rfl, tw, hz, sp⟩
  | send j l J =>
    by_cases hl : ∀ a v, l ≠ .release a v
    · rw [mid_plain hl h, lock_plain hl h', tw.plain]
      refine coupled_maps _ fun m _ => ⟨rfl, tw.noted j l J m, hz, fun a v => ?_⟩
      show Split C' ((noted S.B j l J m).jobs _) S.T T K a v
      rw [noted_jobs (hl a v).symm]; exact sp a v
    push Not at hl
    obtain ⟨a, v, rfl⟩ := hl
    rw [host_front h, lock_release h']
    refine coupled_seq (front_met hz (sp a v) h.2.2.2.2) ?_
    rintro ⟨k, β, K₂, ⟨s, χ⟩, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, z₁, s₁, s₁', k₂, b₂, oth⟩
    dsimp only at z₁ s₁ s₁' k₂ b₂ oth
    have ends {job : Label → Option (Job R)} (e : job = update S.B.jobs (.release a v) (some J)) {U U' : Tbl R} (m : Moved T₁ T₁' U U')
        (a' v') : Split C' (job (.release a' v')) U U' K₂ a' v' := by
      subst e
      by_cases n : (a', v') = (a, v)
      · cases n; rw [update_self]; exact ⟨s, k, β, (m.2 a v).1.trans s₁, k₂, b₂, (m.2 a v).2.trans s₁'⟩
      · rw [update_of_ne fun c => n (by cases c; rfl)]
        obtain ⟨o₁, o₂, o₃, o₄⟩ := oth a' v' n
        exact (sp a' v').congr ((m.2 a' v').1.trans o₁) ((m.2 a' v').2.trans o₂) o₃ o₄
    have mv : Moved T₁ T₁' T₁ T₁' := ⟨z₁, fun _ _ => ⟨rfl, rfl⟩⟩
    refine coupled_binds _ fun u _ => ?_
    rw [← tw.who, ← tw.sent]
    by_cases hc : (crowd C J).erase j ⊆ S.B.who (.release a v)
    · simp only [if_pos hc, hc, true_and, ours, theirs_congr F J (merge (apart (R := R) C' J.setting.crew) s k β) s]
      refine Coupled.map ((cover_read mv J s k β j a v _).mono ?_ le_rfl le_rfl)
      rintro ⟨o, U⟩ ⟨_, U'⟩ ⟨rfl, m⟩
      refine ⟨rfl, ?_, m.1, ends (closing_jobs ..) m⟩
      unfold closing
      dsimp only
      split_ifs
      · exact (tw.noted ..).unlock ..
      · exact tw.noted ..
    · simp only [if_neg hc, hc, false_and, if_false, put_hid]
      refine Coupled.map ((cover_read mv J s k β j a v _).mono ?_ le_rfl le_rfl)
      rintro ⟨o, U⟩ ⟨_, U'⟩ ⟨rfl, m⟩
      exact ⟨rfl, tw.noted .., m.1, ends rfl m⟩

theorem joined (F : Fine (R := R) C C' ε) : Joined (R := R) C C' := fun D =>
  (join_sim F).under (s := (({} : St R), fun _ => none)) (t := ({}, fun _ => none))
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩ Prop D ind ind_le_one

end MoulinCores.Wire.Locks
