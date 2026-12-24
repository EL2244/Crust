import MoulinCores.Proof.Wire.FirstBoard.Last.Tools
import MoulinCores.Proof.Wire.FirstBoard.Lift
import MoulinCores.Proof.Wire.Pads.Message

/-! # The board with locks, with the keys of the signer apart in cells of their own -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Last
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

/-- `D` and `e` are true, as the board with locks tests it. -/
def opensAt (J : Job R) (M : Notes R) (x : Products R) : Label R → Prop
  | .answer a v e => v.mask = M.mask a ∧ e.1 = (M.opening panel C C' J.crew J.named x a v).1
  | _ => False
/-- A message before wrap and lock. -/
def body (J : Job R) (M : Notes R) (j : p.Party) (l : Label R) (x : Products R) (ξ : p.Party → Twin R) (u : l.Msg) : l.Msg :=
  l.gather J.crew j fun O => if (O \ C).erase j ⊆ M.who l then l.hide C (opensAt panel C C' J M x l)
    (M.total C J.fixed.lead J.named x ξ l - known panel C C' J.crew J.named l O - ∑ i ∈ (O \ C).erase j, M.sent l i) u else u
def covered (J : Job R) (ξ : Twin R) (j : p.Party) (l : Label R) (y : l.Msg) : Run R l.Msg :=
  if j = apart C J.crew j then pure y else cover J.crew ξ j l y
def closed (J : Job R) (M : Notes R) (j : p.Party) (x : Products R) (ξ : p.Party → Twin R) (opens : Prop) : Label R → Run R (Notes R)
  | .answer a v e => if p.signers J.crew \ C ⊆ M.who (.answer a v e) ∧ opens then
      M.ends panel C C' J.crew J.named x ξ a v e (apart C J.crew j) (J.base.verdict C v) <$> sample (unif _) else pure M
  | _ => pure M
/-- A message of the board with locks, once the deposits and keys are read. -/
def after (J : Job R) (M : Notes R) (j : p.Party) (l : Label R) (x : Products R) (ξ : p.Party → Twin R) : Run R (l.Msg × Notes R) := do
  let u ← sample (unif l.Msg)
  let y := body panel C C' J (J.notes M l) j l x ξ u
  let out ← covered C J (ξ j) j l y
  let M' ← closed panel C C' J (noted (J.notes M l) j l y) j x ξ (opensAt panel C C' J (J.notes M l) x l) l
  pure (l.shown j out, M')
abbrev Keys (R : Rings p) := Name → View → Twin R → p.Party → Run R (p.Party → Twin R)
def keysOf (keys : Keys R) (j : p.Party) : Label R → Run R (p.Party → Twin R) | .answer a v e => keys a v e j | _ => pure 0
def lockWith (keys : Keys R) : Side R := side panel C fun
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> (B.2.1.set z).elim (look (.hash z)) pure
  | .give j y _, B => (fun d => (d j, B.2)) <$> deposit y
  | .test a j v reply, (B, M, kept) => pure (∃ v₀ J, B.last a j = some v₀ ∧ B.jobs (.stage a p.last v₀) = some J ∧
      (J.notes M (.stage a p.last v₀)).Checks panel C C' J.crew J.fixed.lead J.named a j v₀ v reply, M, kept)
  | .send j l J, (_, M, kept) => do
    let x ← aid panel C C' J.crew J.named J.nonce l.kit
    let ξ ← keysOf keys (apart C J.crew j) l
    (fun r => (r.1, r.2, kept)) <$> after panel C C' J M j l x ξ
def whole : Keys R := fun a v e _ => look (.keys a v e)
def merged : Keys R := fun a v e j => do
  let ξ : p.Party → Twin R ← look (.keys a v e); let k₁ : R.Λ .mask ← cell (.key₁ a v e); let k₂ : R.Λ .pass ← cell (.key₂ a v e)
  pure (update ξ j (k₁, k₂))

theorem ite_seq {α β : Type} (c : Prop) [Decidable c] (q q' : Run R α) (f : α → Run R β) :
    (if c then q else q') >>= f = if c then q >>= f else q' >>= f := by split_ifs <;> rfl
theorem gives_look {z : Table R} {v : z.Val} {T : Tab (V R)} (h : T (.inr z) = some v) : Gives (ν R) (look z : Run R _) v T := gives_call h
theorem gives_cell {c : Cell R} {v : c.Val} {T : Tab (V R)} (h : T (.inl (.inr c)) = some v) : Gives (ν R) (cell c) v T := gives_call h
theorem fake_eq (J : Job R) (M : Notes R) (j j' : p.Party) (l : Label R) :
    (fake panel C C' J.crew J.fixed.lead J.named J.nonce M j l : Run R _) = (do
      let x ← aid panel C C' J.crew J.named J.nonce l.kit
      let ξ ← keysOf whole j' l
      let u ← sample (unif l.Msg)
      let out ← covered C J (ξ j) j l (body panel C C' J M j l x ξ u)
      pure (l.shown j out, noted M j l (body panel C C' J M j l x ξ u), x, ξ, opensAt panel C C' J M x l)) := by
  simp only [fake, Lift.law_msg]
  refine congrArg _ (funext fun x => ?_)
  cases l <;> simp only [keysOf, whole, pure_bind, covered, ite_seq, body, noted, opensAt]
theorem lock_eq : Lift.liftSide (lockBoard (R := R) panel C C') = lockWith panel C C' whole := by
  rw [lockBoard, Lift.liftSide_board, lockWith]
  refine congrArg _ (funext fun x => funext fun B => ?_)
  obtain ⟨B, M, kept⟩ := B
  rcases x with ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  · rfl
  · dsimp only; rcases M.set z with _ | y <;> rfl
  · simp only [Lift.lift_bind, Lift.lift_fake, fake_eq panel C C' J _ j (apart C J.crew j), bind_assoc, pure_bind, after, map_bind, map_pure]
    refine congrArg _ (funext fun x => congrArg _ (funext fun ξ => congrArg _ (funext fun u => congrArg _ (funext fun out => ?_))))
    generalize noted _ _ _ _ = M'
    cases l with
    | answer a v e =>
      simp only [closed, Lift.lift_ite, Lift.lift_bind, Lift.lift_map, Lift.lift_pure, Lift.lift_sample, ite_seq, pure_bind]
    | _ => rfl
  · rfl
  · rfl

/-- All cells but the keys. -/
def Free (z : Z R) : Prop := ∀ a v e, z ≠ .inr (.keys a v e) ∧ z ≠ .inl (.inr (.key₁ a v e)) ∧ z ≠ .inl (.inr (.key₂ a v e))
theorem free_look {z : Table R} (h : ∀ a v e, z ≠ .keys a v e) : Reads Free (look z : Run R _) :=
  ⟨fun a v e => ⟨fun c => h a v e (Sum.inr.inj c), nofun, nofun⟩, fun _ => trivial⟩
theorem free_aid (c m ν κ) : Reads Free (aid panel C C' c m ν κ : Run R _) :=
  .bind (.map _ (.map _ (free_look nofun))) fun _ => .bind (.map _ (.map _ (free_look nofun))) fun _ =>
    .bind (.map _ (.map _ (free_look nofun))) fun _ => trivial
theorem free_after (J : Job R) (M j l x ξ) : Reads Free (after panel C C' J M j l x ξ) := by
  refine .bind (.sample _) fun u => .bind (.ite trivial ?_) fun _ => .bind ?_ fun _ => trivial
  · cases l
    any_goals trivial
    exact .bind (free_look nofun) fun _ => .bind (free_look nofun) fun _ => trivial
  · cases l
    any_goals trivial
    exact .ite (.map _ (.sample _)) trivial
theorem apart_eq {c : p.Crew} {j : p.Party} (hj : j ∈ p.signers c \ C) (j' : p.Party) : apart C c j' = apart C c j := by
  have h : (p.signers c \ C).Nonempty := ⟨j, hj⟩
  unfold apart; rw [dif_pos h, dif_pos h]

/-- The table of keys on the right holds the keys that the left keeps in cells. -/
def Tied (job : Option (Job R)) (T T' : Tab (V R)) (a : Name) (v : View) (e : Twin R) : Prop := match job with
  | none => T (.inr (.keys a v e)) = none ∧ T (.inl (.inr (.key₁ a v e))) = none ∧ T (.inl (.inr (.key₂ a v e))) = none ∧
      T' (.inr (.keys a v e)) = none
  | some J => ∃ ξ k₁ k₂, T (.inr (.keys a v e)) = some ξ ∧ T (.inl (.inr (.key₁ a v e))) = some k₁ ∧
      T (.inl (.inr (.key₂ a v e))) = some k₂ ∧ ∀ j, T' (.inr (.keys a v e)) = some (update ξ (apart C J.crew j) (k₁, k₂))
def Agree (jobs : Label R → Option (Job R)) (T T' : Tab (V R)) : Prop :=
  (∀ z, Free z → T z = T' z) ∧ ∀ a v e, Tied C (jobs (.answer a v e)) T T' a v e
variable {C} in
theorem Agree.run {α : Type} {jobs : Label R → Option (Job R)} {T T' : Tab (V R)} (h : Agree C jobs T T') {q : Run R α} (hq : Reads Free q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree C jobs r.2 r'.2) 1 0 (lawWith (ro (ν R)) q T) (lawWith (ro (ν R)) q T') := by
  refine (hq.agree h.1).mono (fun r r' k => ⟨k.1, k.2.1, fun a v e => ?_⟩) le_rfl le_rfl
  have t := h.2 a v e
  have k₀ := k.2.2 (.inr (.keys a v e)) fun c => (c a v e).1 rfl
  have k₁ := k.2.2 (.inl (.inr (.key₁ a v e))) fun c => (c a v e).2.1 rfl
  have k₂ := k.2.2 (.inl (.inr (.key₂ a v e))) fun c => (c a v e).2.2 rfl
  unfold Tied at t ⊢
  rw [k₀.1, k₀.2, k₁.1, k₂.1]; exact t
theorem merge_law (j : p.Party) (G : (p.Party → Twin R) → ℝ≥0∞) :
    (mean (unif (p.Party → Twin R)) fun ξ => mean (unif (R.Λ .mask)) fun k₁ => mean (unif (R.Λ .pass)) fun k₂ => G (update ξ j (k₁, k₂))) =
      mean (unif (p.Party → Twin R)) G := by
  rw [← Pads.mean_unif_update j G, mean_comm (unif (Twin R))]
  exact mean_congr _ fun ξ _ => (mean_unif_prod fun k => G (update ξ j k)).symm
variable {C} in
theorem Agree.keys {jobs : Label R → Option (Job R)} {T T' : Tab (V R)} (h : Agree C jobs T T') {j : p.Party} {J : Job R}
    (hj : j ∈ p.signers J.crew \ C) (l : Label R) (hl : jobs l = none ∨ jobs l = some J) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree C (update jobs l (some J)) r.2 r'.2) 1 0
      (lawWith (ro (ν R)) (keysOf merged (apart C J.crew j) l) T) (lawWith (ro (ν R)) (keysOf whole (apart C J.crew j) l) T') := by
  have other (hl : ∀ a v e, l ≠ .answer a v e) : Agree C (update jobs l (some J)) T T' :=
    ⟨h.1, fun a v e => by rw [update_of_ne (hl a v e).symm]; exact h.2 a v e⟩
  cases l with
  | answer a v e =>
    have t := h.2 a v e
    rcases hl with hl | hl <;> rw [hl] at t
    · obtain ⟨t₀, t₁, t₂, t₃⟩ := t
      let U (ξ : p.Party → Twin R) (k₁ : R.Λ .mask) (k₂ : R.Λ .pass) : Tab (V R) :=
        update (update (update T (.inr (.keys a v e)) (some ξ)) (.inl (.inr (.key₁ a v e))) (some k₁)) (.inl (.inr (.key₂ a v e))) (some k₂)
      let μ : PMF ((p.Party → Twin R) × R.Λ .mask × R.Λ .pass) := unif _
      have left : lawWith (ro (ν R)) (keysOf merged (apart C J.crew j) (.answer a v e)) T =
          μ.map fun y => (update y.1 (apart C J.crew j) y.2, U y.1 y.2.1 y.2.2) := by
        refine ext_mean fun φ => ?_
        simp only [keysOf, merged, look, cell, mean_lawWith_call_seq, mean_lawWith_pure, mean_map, μ, mean_unif_prod]
        rw [ro_none _ t₀, mean_map]
        refine mean_congr _ fun ξ _ => ?_
        rw [ro_none _ ((update_of_ne (by simp) _ _).trans t₁), mean_map]
        refine mean_congr _ fun k₁ _ => ?_
        rw [ro_none _ ((update_of_ne (by simp) _ _).trans ((update_of_ne (by simp) _ _).trans t₂)), mean_map]
        rfl
      rw [left, keysOf, whole, look, lawWith_call, ro_none _ t₃]
      refine Coupled.map ((Pads.coupled_of_law (fun y => update y.1 (apart C J.crew j) y.2) id fun G => ?_).mono ?_ le_rfl le_rfl)
      · simp only [μ, mean_unif_prod]; exact merge_law _ G
      · rintro ⟨ξ, k₁, k₂⟩ _ rfl
        refine ⟨rfl, fun z hz => ?_, fun a' v' e' => ?_⟩
        · simp only [U, update_of_ne (hz a v e).1, update_of_ne (hz a v e).2.1, update_of_ne (hz a v e).2.2, h.1 z hz]
        · by_cases c : (a', v', e') = (a, v, e)
          · cases c
            rw [update_self]
            exact ⟨ξ, k₁, k₂, by simp [U], by simp [U], by simp [U], fun j' => by rw [apart_eq C hj j']; simp⟩
          · have t := h.2 a' v' e'
            have n : ¬ (a' = a ∧ v' = v ∧ e' = e) := by simpa using c
            rw [update_of_ne (by simpa using n)]
            unfold Tied at t ⊢
            simpa [U, update_of_ne, n] using t
    · obtain ⟨ξ, k₁, k₂, t₀, t₁, t₂, t₃⟩ := t
      rw [keysOf, keysOf, merged, whole, (gives_look t₀).seq, (gives_cell t₁).seq, (gives_cell t₂).seq, gives_look (t₃ j) _ fun _ _ e => e]
      exact Coupled.pure ⟨rfl, by rwa [← hl, update_eq_self]⟩
  | _ => exact Coupled.pure ⟨rfl, other nofun⟩
theorem jobs_send (B : Record R) (j l J m) : (B.note (.send j l J) m).jobs = update B.jobs l (some J) := by
  cases l <;> simp only [Record.note] <;> (try split_ifs) <;> rfl
theorem keys_sim : Sim (fun u u' : Board R × Tab (V R) => u.1 = u'.1 ∧ Agree C u.1.1.jobs u.2 u'.2)
    (under (ro (ν R)) (lockWith panel C C' merged)) (under (ro (ν R)) (lockWith panel C C' whole)) := by
  rintro x ⟨⟨B, M, kept⟩, T⟩ ⟨_, T'⟩ ⟨rfl, h⟩
  refine Coupled.map ?_
  dsimp only at h ⊢
  have same {α : Type} {q : Run R α} (hq : Reads Free q) {β : Type} (f : α → β × Board R) (e : ∀ a, (f a).2.1.jobs = B.jobs) :
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = r'.1.2 ∧ Agree C r.1.2.1.jobs r.2 r'.2) 1 0
        (lawWith (ro (ν R)) (f <$> q) T) (lawWith (ro (ν R)) (f <$> q) T') := by
    rw [lawWith_map, lawWith_map]
    exact Coupled.map ((h.run hq).mono (fun _ _ k => ⟨by rw [k.1], by rw [k.1], by rw [e]; exact k.2⟩) le_rfl le_rfl)
  rcases x with z | x
  · exact same (.call fun _ _ _ => ⟨by simp, by simp, by simp⟩) _ fun _ => rfl
  simp only [lockWith, side]
  split_ifs with ok
  swap; · exact Coupled.pure ⟨rfl, rfl, h⟩
  rcases x with ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  · exact same (.pure _) _ fun _ => rfl
  · refine same (.map _ ?_) _ fun _ => rfl
    rcases M.set z with _ | y
    exacts [free_look nofun, trivial]
  · simp only [map_bind, Functor.map_map]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (h.run (free_aid panel C C' _ _ _ _)) ?_
    rintro ⟨x, U⟩ ⟨_, U'⟩ ⟨rfl, h⟩
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (h.keys ok.1 l ok.2.2.2.1) ?_
    rintro ⟨ξ, W⟩ ⟨_, W'⟩ ⟨rfl, h⟩
    rw [lawWith_map, lawWith_map]
    exact Coupled.map ((h.run (free_after panel C C' J M j l x ξ)).mono
      (fun _ _ k => ⟨by rw [k.1], by rw [k.1], by rw [jobs_send]; exact k.2⟩) le_rfl le_rfl)
  · exact same (.map _ (.map _ (free_look (z := .hands y) nofun))) _ fun _ => rfl
  · exact same (.pure _) _ fun _ => rfl
theorem keys_exact : Exact R (lockWith panel C C' merged) (lockWith panel C C' whole) := fun D =>
  (keys_sim panel C C').under (s := (({}, {}, 0), fun _ => none)) (t := (({}, {}, 0), fun _ => none))
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩ Prop D ind ind_le_one

end MoulinCores.Wire.First.Mid.Last
