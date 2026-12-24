import MoulinTables.Proof.Plan
import MoulinTables.Proof.Shifts
import Common.Tools.Hybrid

/-! # Large known errors are rare -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal

theorem fit_pickOf {ball : Seed → Out} {o : Fin 16 → Out} {c : Chal} (h : pickOf ball o = some c) : Fit c := by
  have a := List.find?_some h
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact fit_sampleInBall _ (of_decide_eq_true a)

namespace Small
/-- An added term that the state holds passes along a run. -/
theorem run_add {Q α σ : Type} {R : Q → Type} {H G : (x : Q) → σ → PMF (R x × σ)} (P : σ → ℝ≥0∞)
    (step : ∀ x s, 1 ≤ P s ∨ H x s = G x s ∧ mean (G x s) (fun r => P r.2) ≤ P s)
    {φ : α × σ → ℝ≥0∞} (hφ : ∀ r, φ r ≤ 1) (D : Prog Q R α) : ∀ s, mean (lawWith H D s) φ ≤ mean (lawWith G D s) φ + P s := by
  induction D with
  | ret a => exact fun s => le_self_add
  | draw p k ih =>
    intro s
    simp only [lawWith, mean_bind]
    exact (mean_mono p fun b _ => ih b s).trans (mean_add_const ..).le
  | ask x k ih =>
    intro s
    rcases step x s with h | ⟨e, h⟩
    · exact (mean_le_one _ hφ).trans (h.trans le_add_self)
    · simp only [lawWith, mean_bind]
      rw [e]
      exact (mean_mono _ fun r _ => ih r.1 r.2).trans ((mean_add ..).le.trans (add_le_add le_rfl h))

variable {F : Form} {p : Profile} (ball : Seed → Out)
/-- The pick from these values has a large error on this cover. -/
def Hits (r : F.Cover) (o : Fin 16 → Out) : Prop := ∃ c, pickOf ball o = some c ∧ ¬ F.Small₁ r c
def risk (r : F.Cover) : ℝ≥0∞ := mean (unif (Fin 16 → Out)) fun o => ind (Hits ball r o)
def Bad (s : Early F p) : Prop := (∃ κ, s.seen.faces κ ≠ none ∧ ¬ F.Small₂ (s.seen.face κ)) ∨
  ∃ a, s.seen.commits a ≠ none ∧ Hits ball (s.seen.cover a) (s.values a)
def pending (s : Early F p) (a : Name) : ℝ≥0∞ := if s.seen.commits a = none ∧ s.seen.covers a ≠ none then risk ball (s.seen.cover a) else 0
def load (s : Early F p) : ℝ≥0∞ := ind (Bad ball s) + ∑' a, pending ball s a

variable {ball}
theorem hits_le (ok : F.Ok) (v : F.Named₁) (o) : mean (F.coverLaw v) (fun r => ind (Hits ball r o)) ≤ .ofReal (bits 340) := by
  cases e : pickOf ball o with
  | none => exact (mean_le _ fun r _ => (ind_neg fun ⟨c, h, _⟩ => by simp [e] at h).le).trans zero_le
  | some c =>
    refine le_trans (mean_mono _ fun r _ => ind_mono fun ⟨c', h, n⟩ => ?_) ((mean_ind _ fun r => ¬ F.Small₁ r c).trans_le (ok.small₁ v c (fit_pickOf e)))
    rwa [Option.some.inj (e.symm.trans h)]
theorem risk_le (ok : F.Ok) (v : F.Named₁) : mean (F.coverLaw v) (risk ball) ≤ .ofReal (bits 340) := by
  unfold risk
  rw [mean_comm]
  exact mean_le _ fun o _ => hits_le ok v o
/-- Sums that differ at one place. -/
theorem tsum_at {f g : Name → ℝ≥0∞} (a : Name) (h : ∀ b, b ≠ a → f b = g b) : ∑' b, f b + g a = ∑' b, g b + f a := by
  rw [ENNReal.tsum_eq_add_tsum_ite (f := f) a, ENNReal.tsum_eq_add_tsum_ite (f := g) a, add_right_comm, add_right_comm (g a), add_comm (f a)]
  refine congrArg _ (tsum_congr fun b => ?_)
  split_ifs with e; exacts [rfl, h b e]
theorem load_congr {s t : Early F p} (h₁ : t.seen.covers = s.seen.covers) (h₂ : t.seen.faces = s.seen.faces)
    (h₃ : t.seen.commits = s.seen.commits) (h₄ : t.values = s.values) : load ball t = load ball s := by
  simp only [load, Bad, pending, Seen.face, Seen.cover, h₁, h₂, h₃, h₄]

theorem load_nonce {s : Early F p} {a v} (h : s.seen.covers a = none) (r : F.Cover) :
    load ball { s with seen := s.seen.note (.nonce a v) r } ≤
      load ball s + if s.seen.commits a = none then risk ball r else ind (Hits ball r (s.values a)) := by
  set t : Early F p := { s with seen := s.seen.note (.nonce a v) r }
  have c (b) : t.seen.covers b = update s.seen.covers a (some r) b := rfl
  have here : t.seen.cover a = r := by simp [Seen.cover, c]
  have off {b} (e : b ≠ a) : t.seen.cover b = s.seen.cover b := by simp [Seen.cover, c, update_of_ne e]
  have sum : ∑' b, pending ball t b = ∑' b, pending ball s b + pending ball t a := by
    have := tsum_at (f := pending ball t) (g := pending ball s) a fun b e => by
      simp only [pending, off e, c, update_of_ne e]; rfl
    rwa [show pending ball s a = 0 from if_neg fun e => e.2 h, add_zero] at this
  have bad : Bad ball t → Bad ball s ∨ s.seen.commits a ≠ none ∧ Hits ball r (s.values a) := by
    rintro (e | ⟨b, e, e'⟩)
    · exact .inl (.inl e)
    · by_cases z : b = a
      · subst z; exact .inr ⟨e, here ▸ e'⟩
      · exact .inl (.inr ⟨b, e, off z ▸ e'⟩)
  rw [load, sum, load]
  split_ifs with z
  · rw [← add_assoc]
    refine add_le_add (add_le_add (ind_mono fun e => (bad e).resolve_right fun e => e.1 z) le_rfl) ?_
    rw [pending, here]; split_ifs; exacts [le_rfl, zero_le]
  · rw [show pending ball t a = 0 from if_neg fun e => z e.1, add_zero, add_right_comm]
    exact add_le_add ((ind_mono fun e => (bad e).imp_right And.right).trans (ind_or_le ..)) le_rfl
theorem load_kit {s : Early F p} {κ v} (φ : F.Face) :
    load ball { s with seen := s.seen.note (.kit κ v) φ } ≤ load ball s + ind (¬ F.Small₂ φ) := by
  set t : Early F p := { s with seen := s.seen.note (.kit κ v) φ }
  have c (b) : t.seen.faces b = update s.seen.faces κ (some φ) b := rfl
  have bad : Bad ball t → Bad ball s ∨ ¬ F.Small₂ φ := by
    rintro (⟨b, e, e'⟩ | e)
    · by_cases z : b = κ
      · subst z; exact .inr (by simpa [Seen.face, c] using e')
      · exact .inl (.inl ⟨b, by simpa [c, update_of_ne z] using e, by simpa [Seen.face, c, update_of_ne z] using e'⟩)
    · exact .inl (.inr e)
  rw [load, load, add_right_comm]
  exact add_le_add ((ind_mono bad).trans (ind_or_le ..)) le_rfl
theorem load_commit {s : Early F p} {a v} (h : s.seen.covers a ≠ none) (h' : s.seen.commits a = none) (r) (o : Fin 16 → Out) :
    load ball { s with seen := s.seen.note (.commit a v) r, values := update s.values a o } ≤
      ind (Bad ball s) + ∑' b, (if b = a then 0 else pending ball s b) + ind (Hits ball (s.seen.cover a) o) := by
  set t : Early F p := { s with seen := s.seen.note (.commit a v) r, values := update s.values a o }
  have c (b) : t.seen.commits b = update s.seen.commits a (some (v, r)) b := rfl
  have bad : Bad ball t → Bad ball s ∨ Hits ball (s.seen.cover a) o := by
    rintro (e | ⟨b, e, e'⟩)
    · exact .inl (.inl e)
    · by_cases z : b = a
      · subst z; exact .inr (by simpa [t] using (show Hits ball (s.seen.cover b) (t.values b) from e'))
      · exact .inl (.inr ⟨b, by simpa [c, update_of_ne z] using e, by simpa [t, update_of_ne z] using (show Hits ball (s.seen.cover b) (t.values b) from e')⟩)
  rw [load, add_right_comm]
  refine add_le_add ((ind_mono bad).trans (ind_or_le ..)) (le_of_eq (tsum_congr fun b => ?_))
  split_ifs with z
  · subst z; exact if_neg fun e => by simp [c] at e
  · simp only [pending, c, update_of_ne z]; rfl

variable {k : Public} {test : Test F}
theorem walk_eq {s : Early F p} (good : ¬ Bad ball s) (l : Listing p) (xs : List Position)
    (h : ∀ x ∈ xs, s.seen.commits x.attempt ≠ none ∧ s.seen.faces x.kit ≠ none) (live plans) :
    earlyWalk ball k test False s l xs live plans = earlyWalk ball k test True s l xs live plans := by
  induction xs generalizing live plans with
  | nil => rfl
  | cons x rest ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨a, b⟩ := h x List.mem_cons_self
    simp only [earlyWalk, ih]
    refine congrArg _ (funext fun y => ?_)
    cases live
    · rfl
    · simp only [if_true, pure_bind]
      cases e : pickOf ball (s.values x.attempt) with
      | none => rfl
      | some c =>
        have : F.Small₁ (s.seen.cover x.attempt) c ∧ F.Small₂ (s.seen.face x.kit) :=
          ⟨by_contra fun n => good (.inr ⟨_, a, c, e, n⟩), by_contra fun n => good (.inl ⟨_, b, n⟩)⟩
        simp only [Option.elim, this, and_self, not_true, and_false]

/-- After an allowed call the load has grown by at most `2^-340` in the mean, and one more call is counted. -/
theorem answer_le (ok : F.Ok) {Q : ℕ} (x : Use F p) (s : Early F p) (rule : s.seen.Rules Q x) (c : ℕ → ℝ≥0∞) :
    mean (earlyAnswer ball k test True x s) (fun r => r.2.elim 0 fun t => load ball t + c t.seen.calls) ≤
      load ball s + .ofReal (bits 340) + c (s.seen.calls + 1) := by
  have same {t : Early F p} (h : load ball t = load ball s) (e : t.seen.calls = s.seen.calls + 1) :
      load ball t + c t.seen.calls ≤ load ball s + .ofReal (bits 340) + c (s.seen.calls + 1) := by rw [h, e]; gcongr; exact le_self_add
  cases x with
  | nonce a v =>
    simp only [earlyAnswer, lateAnswer, mean_map', Option.map, Option.elim]
    refine (mean_mono _ fun r _ => add_le_add (load_nonce rule r) le_rfl).trans ?_
    simp only [Seen.note]
    rw [mean_add_const, mean_add, mean_const]
    gcongr
    split_ifs; exacts [risk_le ok v, hits_le ok v _]
  | kit κ v =>
    simp only [earlyAnswer, lateAnswer, mean_map', Option.map, Option.elim]
    refine (mean_mono _ fun r _ => add_le_add (load_kit r) le_rfl).trans ?_
    simp only [Seen.note]
    rw [mean_add_const, mean_add, mean_const, mean_ind]
    gcongr
    exact ok.small₂ v
  | commit a v =>
    simp only [earlyAnswer, lateAnswer, mean_bind', mean_map', mean_pure', Option.map, Option.elim]
    refine le_trans (mean_mono _ (g' := fun o => ind (Bad ball s) + ∑' b, (if b = a then 0 else pending ball s b) +
      ind (Hits ball (s.seen.cover a) o) + c (s.seen.calls + 1)) fun o _ => mean_le _ fun e _ => mean_le _ fun Ω _ => ?_) ?_
    · exact add_le_add (load_commit rule.1 rule.2.1 (e, Ω - k.1.2.app e) o) le_rfl
    rw [mean_add_const, mean_add, mean_const]
    refine add_le_add (le_trans (le_of_eq ?_) le_self_add) le_rfl
    rw [load, ENNReal.tsum_eq_add_tsum_ite (f := pending ball s) a, show pending ball s a = risk ball (s.seen.cover a) from if_pos ⟨rule.2.1, rule.1⟩,
      risk, add_assoc, add_comm (mean _ _)]
    congr!
  | complete l =>
    simp only [earlyAnswer, mean_bind']
    refine mean_le _ fun κ _ => ?_
    split_ifs
    · exact (mean_pure' ..).trans_le zero_le
    · rw [mean_map']
      refine mean_le _ fun w _ => ?_
      cases w with
      | none => exact zero_le
      | some w => exact same (load_congr rfl rfl rfl rfl) rfl
  | key | coin | plus | mask | verdict =>
    simp only [earlyAnswer, lateAnswer, mean_map']
    exact mean_le _ fun _ _ => same (load_congr rfl rfl rfl rfl) rfl
end Small
open Small

theorem stepSmall : StepSmall := by
  intro F p N ball k test ok D
  set δ : ℝ≥0∞ := .ofReal (bits 340)
  have b : 0 < bits 340 := Real.rpow_pos_of_pos two_pos _
  have h := run_add (H := early (p := p) N ball k test False) (G := early N ball k test True)
    (fun s => s.elim 0 fun t => load ball t + (N.calls - t.seen.calls : ℕ) * δ) (fun x s => ?_)
    (φ := fun r : Prop × Option (Early F p) => ind (r.1 ∧ r.2 ≠ none)) (fun _ => ind_le_one _) D (some {})
  · have z : load ball ({} : Early F p) = 0 := by simp [load, Bad, pending]
    simp only [Option.elim, z, zero_add, mean_ind] at h
    refine (toReal_le_add_ofReal (e := N.calls * bits 340) (event_ne_top _ _) (by positivity) (h.trans (add_le_add le_rfl (le_of_eq ?_))))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; rfl
  cases s with
  | none => exact .inr ⟨by simp only [early, guarded], by simp only [early, guarded, mean_pure', le_refl]⟩
  | some s =>
    by_cases bad : Bad ball s
    · exact .inl (le_trans (by rw [load, ind_pos bad]; exact le_self_add) le_self_add)
    by_cases al : s.seen.Allows N x
    · refine .inr ⟨?_, ?_⟩
      · simp only [early, guarded, if_pos al]
        cases x with
        | complete l =>
          simp only [earlyAnswer, walk_eq bad l _ fun x hx => ⟨(al.1.2.2.2.2 x hx).1, (al.1.2.2.2.2 x hx).2.1⟩]
        | _ => rfl
      · simp only [early, guarded, if_pos al]
        refine (answer_le ok x s al.1 fun n => (N.calls - n : ℕ) * δ).trans (le_of_eq ?_)
        have : N.calls - s.seen.calls = N.calls - (s.seen.calls + 1) + 1 := by have := al.2; omega
        simp only [Option.elim, this]; push_cast; ring
    · refine .inr ⟨?_, ?_⟩ <;> simp only [early, guarded, if_neg al]
      exact (mean_pure' ..).trans_le zero_le

end MoulinTables
