import MoulinTables.Proof.Wire.Locks.Moves.Send

/-! # On cells, the completing role moves to the keeper apart, and the locks are set late -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds coupled_left coupled_right)
open MoulinCores.Wire.Locks (blur_test lazy_congr)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B B' : Board R} {K K' : Cells R}
  {I : View p → Option (Inner R)} {S : Side R} {j : p.Party} {J : Job R}

/-- Commit and List. -/
theorem Tied.plain_send (h : Tied C C' B B' S.opened K K' I) {l : Label p} (a : B.Allows C (.send j l J)) (hl : ∀ v, l ≠ .step v) :
    Coupled (Sent C C' B B' j l J) 1 0 (lawWith (host C') (padSend C C' j l J B.toNotes) (S, K))
      (lawWith (ro innerLaw) (earlySend C C' true j l J B'.toNotes (S, K')) I) := by
  have next (m) := h.next (m := m) (m' := m) (z := 0) (I₂ := I) a (.refl ..) h.plain (fun _ _ e => e) (fun _ _ e => e) (fun _ => .inl ⟨rfl, rfl⟩)
    (fun _ => rfl) (fun _ _ => rfl) fun v e => absurd e (hl v)
  have es : B'.sent l = B.sent l := funext fun i => h.sent l i fun v e => absurd e (hl v)
  have em (u) : plainM C C' J.setting (J.notes C B'.toNotes l) 0 j l u = padM C C' J B.toNotes 0 j l u := by
    cases l with
    | step v => exact absurd rfl (hl v)
    | _ => simp only [plainM, padM, who_notes, notes_sent, h.who, es, Label.hide, Job.total, Notes.total, Job.notes, update_self]
  rw [padSend_eq, earlySend]
  cases l with
  | step v => exact absurd rfl (hl v)
  | _ =>
    simp only [secretsO, pure_bind, lawWith_pure, lawWith_sample_seq, PMF.pure_bind, adjust, em]
    refine coupled_binds _ fun u _ => lift_ends ?_
    simp only [padTail, tail_eq, lockedO, lockedOr, streamsO, padEnd, lockEnd, opening, closing, pure_bind, lawWith_sample_seq, lawWith_pure,
      PMF.bind_const, reduceCtorEq, false_and, exists_false, if_false]
    exact Coupled.pure ⟨rfl, rfl, next _⟩
theorem Tied.send (F : Fine (R := R) C C' ε) (h : Tied C C' B B' S.opened K K' I) {l : Label p} (a : B.Allows C (.send j l J)) :
    Coupled (Sent C C' B B' j l J) 1 0 (lawWith (host C') (padSend C C' j l J B.toNotes) (S, K))
      (lawWith (ro innerLaw) (earlySend C C' true j l J B'.toNotes (S, K')) I) := by
  cases l with
  | commit _ | list _ => exact h.plain_send a nofun
  | step v =>
    rw [padSend_eq, earlySend, lawWith_seq, lawWith_sample_seq]
    erw [lawWith_call, lawWith_call, host_secrets, host_secrets]
    rw [PMF.bind_map, PMF.bind_map]
    refine coupled_seq (reads_agree (reads_secrets v) h.plain) fun r r' ⟨e, pl, off, m, m'⟩ => ?_
    have := (h.grow pl (grows _ _ _ m) (grows _ _ _ m') fun y => .inl (off _ id)).terms_step F a (secrets_has v K r m)
    simp only [comp_def, lawWith_sample_seq, ← e]
    exact this

theorem pad_early (F : Fine (R := R) C C' ε) : MoulinCores.Sim (Paired C C') (under (host C') (padO C C')) (earlyHost (R := R) C C' true) := by
  rintro x ⟨B, S, K⟩ ⟨⟨B', _, K'⟩, I⟩ ⟨rfl, h⟩
  dsimp only at h
  have lift {μ μ' : PMF (x.Reply × Board R × St R)} (e : early C C' true x (B', S, K') = sample μ')
      (c : Coupled (fun r r' => r.1 = r'.1 ∧ Paired C C' r.2 (r'.2, I)) 1 0 μ μ') :
      Coupled (fun r r' => r.1 = r'.1 ∧ Paired C C' r.2 r'.2) 1 0 μ (earlyHost C C' true x ((B', S, K'), I)) := by
    rw [earlyHost, under, e, lawWith_sample, PMF.map_comp]
    exact fun φ φ' h1 hφ => by simpa only [mean_map, comp_def] using c φ (fun r => φ' (r.1, r.2, I)) h1 fun r r' e => hφ r (r'.1, r'.2, I) e
  by_cases a : B.Allows C x
  swap
  · have a' := mt (h.allows x).1 a
    cases x with
    | send j l J =>
      simp only [earlyHost, under, early, padO, boardO, if_neg a, if_neg a', lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, h⟩
    | _ =>
      refine lift rfl ?_
      simp only [under, padO, lockO, boardO, if_neg a, if_neg a', lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, h⟩
  have a' := (h.allows x).2 a
  cases x with
  | send j l J =>
    simp only [earlyHost, under, early, padO, boardO, if_pos a, if_pos a', lawWith_map, PMF.map_comp]
    exact Coupled.map ((h.send F a).mono (fun r r' e => ⟨e.1, e.2.1, e.2.2⟩) le_rfl le_rfl)
  | hash z =>
    refine lift rfl ?_
    simp only [under, padO, lockO, boardO, if_pos a, if_pos a', h.unset, Option.elim, lawWith_map, PMF.map_comp]
    rcases e : B'.set z with _ | y
    · erw [lawWith_call, lawWith_call]
      exact Coupled.map ((h.hash e).mono (fun r r' e => ⟨e.1, e.2.1, e.2.2⟩) le_rfl le_rfl)
    · erw [lawWith_call, host_good (h.good z y e)]
      simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, h⟩
  | «show» j v i k =>
    refine lift rfl ?_
    simp only [under, padO, lockO, boardO, if_pos a, if_pos a', h.jobs]
    by_cases hj : j ∈ C'
    · simp only [lawWith_map, PMF.map_comp, hj, true_or, if_true]
      erw [lawWith_call, lawWith_call]
      simp only [host_eq, onCells, rd, lawWith_map, PMF.map_comp]
      exact Coupled.map ((reads_agree (reads_kit _) h.plain).mono (fun r r' ⟨e, pl, off, m, m'⟩ => ⟨by simp only [comp_def, e], rfl,
        h.grow pl (grows _ _ r m) (grows _ _ r' m') fun y => .inl (off _ id)⟩) le_rfl le_rfl)
    simp only [if_neg hj, lawWith_map, PMF.map_comp]
    erw [lawWith_call, lawWith_call]
    simp only [host_eq, onCells, rd, Bool.false_eq_true, if_false, pure_bind]
    by_cases o : Key.acc (position v i).kit j ∈ S.opened
    swap
    · simp only [if_neg o, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨by simp, rfl, h⟩
    obtain ⟨J, at', -⟩ := h.inv.at a.1
    obtain ⟨c, lv, ps⟩ := h.inv.of_acc at' a.2 o
    obtain ⟨_, -, -, d⟩ := h.done v J i c a.2 lv
    simp only [if_pos o, lawWith_map, PMF.map_comp]
    exact Coupled.map ((reads_agree (p := cell (.key (.acc (position v i).kit j))) (B := Cell.Plain) ⟨trivial, fun _ => trivial⟩ h.plain).mono
      (fun r r' ⟨e, pl, off, m, m'⟩ => ⟨by simp only [comp_def, e, (d ps).1, or_true], rfl,
        h.grow pl (grows _ _ r m) (grows _ _ r' m') fun y => .inl (off _ id)⟩) le_rfl le_rfl)

theorem start_rel : Tied C C' ({} : Board R) {} ∅ (fun _ => none) (fun _ => none) fun _ => none :=
  ⟨.start, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ n => absurd rfl n, fun _ _ _ => rfl, fun _ _ => ⟨_, rfl⟩,
    fun _ _ _ _ c => absurd c.2.1 (notMem_empty _), fun _ _ _ c => absurd c.2.1 (notMem_empty _),
    fun _ _ _ => ⟨fun _ => rfl, fun c => absurd c (notMem_empty _)⟩, nofun, fun _ _ _ c => nomatch c.1⟩
/-- For each test that reads the result, the log and the cells that are no spots. -/
theorem moves_test (F : Fine (R := R) C C' ε) (D : Env R) (test : Prop → St R → PMF Prop)
    (ht : ∀ a S K K', (∀ c : Cell p, c.Plain → K c = K' c) → test a (S, K) = test a (S, K')) :
    mean (lawWith (host C') (around (padO C C') D) ({}, fun _ => none)) (fun r => test r.1 r.2 True) ≤
      mean (lawWith (host C') (around (lockO C C') D) ({}, fun _ => none)) fun r => test r.1 r.2 True := by
  have s₁ := (pad_early F).run D (s := ({}, {}, fun _ => none)) (t := (({}, {}, fun _ => none), fun _ => none)) ⟨rfl, start_rel⟩
    (fun r => test r.1 r.2.2 True) (fun r => test r.1 r.2.1.2 True) (fun _ => PMF.coe_le_one _ _) fun r r' e => by
      obtain ⟨a, B, S, K⟩ := r; obtain ⟨_, ⟨B', _, K'⟩, I⟩ := r'; obtain ⟨rfl, rfl, h⟩ := e
      exact (congrArg (· True) (ht a S K K' h.plain)).le
  have s₂ := blur_test (ν := innerLaw) (blur_early C C') D ({}, {}, fun _ => none) (fun _ => none) fun r => sample (test r.1 r.2.2)
  have e (μ : PMF Prop) (T) : lazy (innerLaw (R := R)) (sample μ : ICode R Prop) T = μ := PMF.bind_pure _
  have s₃ := (early_lock (C := C) (C' := C')).run D (s := (({}, {}, fun _ => none), fun _ => none)) (t := ({}, {}, fun _ => none))
    ⟨rfl, ⟨_, .start⟩, fun _ n => absurd rfl n⟩ (fun r => test r.1 r.2.1.2 True) (fun r => test r.1 r.2.2 True) (fun _ => PMF.coe_le_one _ _)
    fun r r' e => by rw [e.1, e.2.1]
  simp only [e, one_mul, add_zero] at s₁ s₂ s₃
  simp only [around, mean_lawWith_map, mean_lawWith_serve]
  exact s₁.trans (s₂.le.trans s₃)

theorem moves : Moves := fun p R C C' ε D F => by
  have w := moves_test F D (fun a _ => .pure a) fun _ _ _ _ _ => rfl
  have e (a : Prop) : PMF.pure a True = ind a := by rw [← mean_ind_true]; exact mean_pure _ _
  simp only [e] at w
  exact ⟨w, moves_test F D (fun _ t => lazy (Cell.law R) (anyTrue t.1.log) t.2) fun _ S _ _ h => lazy_congr (reads_any _) h⟩

end MoulinTables.Wire.Locks
