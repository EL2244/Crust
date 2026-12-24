import RimeCapped.Proof.Rejection.Local
import RimeCapped.Proof.Rejection.Signer
import Common.Hops.Proof.Renyi
import Common.Tools.Renyi
/-! # From exact to ideal readings, at the charge that the state holds -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Real Common Row Hop Hop.Moment
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {β γ : Type} {a v : ℝ}

theorem moment_same (ha : 1 < a) (P : PMF β) {w : β → ℝ≥0∞} (h : ∀ b ∈ P.support, w b ≤ 1) : moment a P P w ≤ 1 :=
  (moment_self ha P w).le.trans (mean_le P h)
/-- A step that pays for the divergence of its draw. -/
theorem moment_paid (ha : 1 < a) {P P' : PMF β} (hr : renyi a P P' ≤ ex v) (K : β → PMF γ) {w : γ → ℝ≥0∞}
    (h : ∀ b, ∀ r ∈ (K b).support, w r ≤ ex (-v)) : moment a (P.bind K) (P'.bind K) w ≤ 1 := by
  refine (moment_bind ha ..).trans ((moment_mono a P P' fun b => (moment_self ha _ w).le.trans (mean_le _ (h b))).trans ?_)
  rw [moment_const]
  exact (mul_le_mul_left ((renyi_eq_with a P P').ge.trans hr) _).trans (by rw [← ex_add, add_neg_cancel, ex_zero])
theorem moment_paid_map (ha : 1 < a) {P P' : PMF β} (hr : renyi a P P' ≤ ex v) (f : β → γ) {w : γ → ℝ≥0∞}
    (h : ∀ b, w (f b) ≤ ex (-v)) : moment a (P.map f) (P'.map f) w ≤ 1 :=
  moment_paid ha hr (fun b => .pure (f b)) fun b r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h b
theorem renyi_of_within (ha : 1 < a) {P P' : PMF β} {y : ℝ} (hy : 0 ≤ y) (h : Within (1 + y) P P') : renyi a P P' ≤ ex (a * y) := by
  refine (h.1.renyi_le ha).trans ((ENNReal.rpow_le_rpow (y := ex y) (ENNReal.ofReal_le_ofReal ?_) (by linarith)).trans ?_)
  · linarith [add_one_le_exp y]
  · rw [ex_rpow]; exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith))

/-- No attempt that may still be flagged or released has a shift over ν_Z. -/
def Short (x : Pair) {H : Type} (u : Option (Rec ρ × H)) : Prop := ∀ v ∈ u, match v.1.stage with
  | .aimed I _ _ c => ¬ ρ.Over x (ρ.level ρ.Z) (I, c)
  | .flagged I _ c => nu I c (real x) ≤ ρ.level ρ.Z
  | _ => True
theorem aimAt_short {t : Shared ρ} {v : Rec ρ} {aim e I k r o} {H : Type} (h : H) : Short x ((aimAt A g x t v aim e I k r o).2.map (·, h)) := by
  unfold aimAt
  generalize Option.filter _ aim = b
  rcases b with _ | a
  · exact fun _ e => nomatch e
  · simp only [Option.elim]
    split_ifs with _ c
    · exact fun _ e => nomatch e
    · exact fun _ e => nomatch e
    · exact fun _ e => Option.some.inj e ▸ c
theorem aimAt_spent {t : Shared ρ} {v : Rec ρ} {aim e I k r o} : (aimAt A g x t v aim e I k r o).1.spent = t.spent := by
  unfold aimAt
  generalize Option.filter _ aim = b
  rcases b with _ | a
  · rfl
  · simp only [Option.elim]; split_ifs <;> rfl
theorem step_short (E : Engine ρ) (c : Core.Call ρ) (t : Shared ρ) (u) (hu : Short x u) :
    ∀ r ∈ (step κ A g x E c t u).support, Short x r.2.2 := by
  intro r hr
  have no : Short x (none : Option (Rec ρ × E.H)) := fun _ h => nomatch h
  cases c with
  | hash y => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hu
  | deal rest => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; split_ifs <;> exact hu
  | books => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | slot => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | close => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | draw ℓ base =>
    simp only [step] at hr
    split_ifs at hr
    · obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact fun _ e => Option.some.inj e ▸ trivial
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | refine j e =>
    rcases u with _ | ⟨⟨ℓ, _ | base, keys, l, _ | _ | _ | _ | _⟩, h⟩ <;> simp only [step] at hr <;>
      (try generalize places A (l + base) keys e = P at hr) <;> try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    rcases P with _ | I
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact fun _ e => Option.some.inj e ▸ trivial
    · obtain ⟨⟨b, h'⟩, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases b <;> exact fun _ e => Option.some.inj e ▸ trivial
  | reveal j aim =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | ⟨e, I⟩ | _ | _⟩, h⟩ <;> simp only [step] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    all_goals obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exacts [no, no, aimAt_short _]
  | flag j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | ⟨I, w, y, c⟩ | _⟩, h⟩ <;> simp only [step] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    split_ifs at hr with ad
    · obtain ⟨_ | h', hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exacts [no, fun _ e => Option.some.inj e ▸ not_lt.1 fun l => hu _ rfl ⟨ad, l⟩]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact no
  | release j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | _ | ⟨I, w, c⟩⟩, h⟩ <;> simp only [step] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact no
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu

/-- The divergence of each reading is at most what the host charges for it. -/
structure Paid (κ : Choice) (x : Pair) (L L' : Reads ρ) : Prop where
  index : renyi κ.a L.index L'.index ≤ ex (κ.a * (κ.e1 - 1))
  finer : ∀ k I, renyi κ.a (L.finer k I) (L'.finer k I) ≤ ex (κ.a * (2 ^ 22 * (κ.e1 - 1)))
  flag : ∀ I w c, nu I c (real x) ≤ ρ.level ρ.Z → renyi κ.a (L.flag I w c) (L'.flag I w c) ≤ ex (κ.flagCost ρ.M (nu I c (real x)))
  release : ∀ I w c, nu I c (real x) ≤ ρ.level ρ.Z →
    renyi κ.a (L.release I w c) (L'.release I w c) ≤ ex (κ.releaseCost ρ.M (nu I c (real x)))
/-- The step of an engine of readings, on records of one type. -/
def Reads.step (L : Reads ρ) (κ : Choice) (A : Mat) (g : Seed → Out) (x : Pair) : (c : Core.Call ρ) → Shared ρ →
    Option (Rec ρ × ρ.Index × Vec 6 ℤ) → PMF (c.Reply × Shared ρ × Option (Rec ρ × ρ.Index × Vec 6 ℤ)) := Reject.step κ A g x L.engine
theorem step_paid (ha : 1 < κ.a) {L L' : Reads ρ} (H : Paid κ x L L') (c : Core.Call ρ) (t : Shared ρ) (u) (hu : Short x u) :
    moment κ.a (L.step κ A g x c t u) (L'.step κ A g x c t u) (fun r => ex (t.spent - r.2.1.spent)) ≤ 1 := by
  have one {β : Type} (b : β) {w : β → ℝ≥0∞} (h : w b ≤ 1) : moment κ.a (.pure b) (.pure b) w ≤ 1 :=
    moment_same ha _ fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  have zero : ex (t.spent - t.spent) ≤ 1 := by rw [sub_self, ex_zero]
  have pay (v : ℝ) : ex (t.spent - (t.spent + v)) ≤ ex (-v) := by rw [sub_add_cancel_left]
  cases c with
  | hash y => exact moment_same ha _ fun r hr => by obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact zero
  | deal rest => exact one _ (by split_ifs <;> exact zero)
  | books => exact one _ zero
  | slot => exact one _ (by dsimp only; split_ifs <;> exact zero)
  | close => exact one _ zero
  | draw ℓ base =>
    simp only [Reads.step, step]
    split_ifs
    · exact moment_paid ha ((renyi_map ha ..).trans H.index) _ fun b r hr => by
        obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact pay _
    · exact one _ zero
  | refine j e =>
    rcases u with _ | ⟨⟨ℓ, _ | base, keys, l, _ | _ | _ | _ | _⟩, h⟩ <;> simp only [Reads.step, step] <;>
      (try generalize places A (l + base) keys e = P) <;> try exact one _ zero
    rcases P with _ | I
    · exact one _ zero
    · exact moment_paid_map ha ((renyi_map ha ..).trans (H.finer _ I)) _ fun _ => pay _
  | reveal j aim =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | ⟨e, I⟩ | _ | _⟩, h⟩ <;> simp only [Reads.step, step] <;> try exact one _ zero
    all_goals refine moment_same ha _ fun r hr => ?_
    all_goals obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exacts [zero, zero, by rw [aimAt_spent]; exact zero]
  | flag j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | ⟨I, w, y, c⟩ | _⟩, h⟩ <;> simp only [Reads.step, step] <;> try exact one _ zero
    split_ifs with ad
    · exact moment_paid_map ha ((renyi_map ha ..).trans (H.flag I w c (not_lt.1 fun l => hu _ rfl ⟨ad, l⟩))) _ fun _ => pay _
    · exact one _ zero
  | release j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | _ | ⟨I, w, c⟩⟩, h⟩ <;> simp only [Reads.step, step] <;> try exact one _ zero
    split_ifs
    · exact moment_paid_map ha (H.release I w c (hu _ rfl)) _ fun _ => pay _
    · exact one _ zero
theorem value_paid (F : Fit ρ κ) {L L' : Reads ρ} (H : Paid κ x L L') (B : Core.Player ρ) (φ : Forgery → Shared ρ → ℝ≥0∞)
    (h1 : ∀ o t, φ o t ≤ 1) : value κ A g x L.engine φ B ≤
      value κ A g x L'.engine (fun _ t => .ofReal (exp ((κ.R - 1) * t.spent))) B ^ (1 / ((κ.R - 1) * κ.a)) *
        value κ A g x L'.engine φ B ^ (1 - 1 / κ.a0) := by
  obtain ⟨-, a2, R1, a0, -⟩ := F.orders
  have ha : 1 < κ.a := by linarith
  have e : (1 + 1 / (κ.R - 1)) / κ.a = 1 / κ.a0 := by
    have : κ.R - 1 ≠ 0 := by linarith
    rw [Choice.a0]; field_simp; ring
  have lt : 1 + 1 / (κ.R - 1) < κ.a := by
    rw [← div_lt_one (by linarith), e, div_lt_one (by linarith)]; exact a0
  have := ((Hop.Moment.renyi κ.a ha).2.2.2.2 _ _ _ _ (atOne touch (L.step κ A g x)) (atOne touch (L'.step κ A g x)) (·.1.spent)
    (fun s => ∀ j, Short x (s.2 j)) (atOne_keeps (step_short L'.engine))
    (fun c s hs => (moment_map ha ..).trans (step_paid ha H c s.1 _ (hs _))) (fun o s => φ o s.1) B (start g, fun _ => none)
    (fun o s => h1 o s.1) fun _ _ h => nomatch h).1 (κ.R - 1) (by linarith) lt
  rw [e] at this
  simp only [show (start g : Shared ρ).spent = 0 from rfl, sub_zero] at this
  exact this
end RimeCapped.Reject
