import Common.Threshold.Proof.Rounds.RejectLower
import Common.Threshold.Proof.Rounds.FormAdaptive
/-! # Honest rejection in the form of a claim -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {bad : Finset F} {ex : Bool}

theorem model_unruled (s : ℕ) : model Φ bad ex s (fun _ _ _ _ => True) = .adaptive fun c => c.T - 1 := by
  simp only [model, or_true]; rfl
theorem attempt_key (pub r run) : Leaves (fun x => ∀ v, x = .inl v → v.key = none) (attempt Φ bad ex pub r run) := by
  refine leaves_bind _ _ (leaves_all _ fun o => ?_)
  dsimp only
  split_ifs
  · rintro v ⟨⟩; rfl
  · refine leaves_bind _ _ (leaves_all _ fun v => leaves_bind _ _ (leaves_all _ fun o' => leaves_map _ _ (leaves_all _ fun x v e => ?_)))
    simp only [outcome] at e
    split_ifs at e <;> cases e <;> rfl
theorem attempts_key (name pub s r) (a k past) : Leaves (·.1.key = none) (attempts Φ bad ex name pub s r a k past) := by
  induction a generalizing k past with
  | zero => exact rfl
  | succ a ih =>
    refine leaves_bind _ _ (leaves_mono _ (attempt_key pub r _) fun x h => ?_)
    cases x with
    | inl v => exact h v rfl
    | inr out => exact ih _ _
theorem lead_key (K name) (pub s t m) : Leaves (·.1.key = none) ((coordinator Φ bad ex K name).lead pub s t m) := by
  cases t with
  | sign h P msg =>
    dsimp only
    split_ifs
    exacts [rfl, rfl, attempts_key ..]
  | _ => exact rfl
theorem form_of {K name keep} {e : ℝ} (h : ∀ B C n,
    let L := coordinator Φ bad ex K name; let M := model Φ bad ex B.name fun _ _ _ _ => True
    FixedAndRandom fun E => L.adv B M E C n (L.framed M 1) ≤ e ∧ L.adv B M E C n (L.unexplained M {} 1) ≤ e) :
    let L := coordinator Φ bad ex K name; let M : Model (scheme Φ bad ex) := .adaptive fun c => c.T - 1
    FixedAndRandom fun E => L.Claims M keep E [.framed 1, .unexplained {} 1] fun _ _ _ => e := by
  intro L M
  simp only [model_unruled] at h
  have one (E) (a : ∀ B C n, L.adv B M E C n (L.refused M) = 0 ∧ L.adv B M E C n (L.misled M keep) = 0)
      (b : ∀ B C n, L.adv B M E C n (L.framed M 1) ≤ e ∧ L.adv B M E C n (L.unexplained M {} 1) ≤ e) :
      L.Claims M keep E [.framed 1, .unexplained {} 1] fun _ _ _ => e :=
    claims_adaptive (fun _ c => ⟨c, rfl⟩) nofun (by simp [Aim.needs]) a fun B C n win hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [(b B C n).1, (b B C n).2]
  exact ⟨fun g => one _ (fun B C n => (void_adaptive keep (lead_key K name) B C n).1 g) fun B C n => (h B C n).1 g,
    fun k ν => one _ (fun B C n => (void_adaptive keep (lead_key K name) B C n).2 k ν) fun B C n => (h B C n).2 k ν⟩
theorem in_form : InForm := by
  intro F G _ _ _ _ N Φ bad K keep
  refine ⟨fun hb => form_of fun B C n => (excuses_blame F G N Φ bad K _ B C n).imp fun E h => ⟨h.1.trans_le ?_, h.2 hb⟩,
    fun m hm hK => form_of fun B C n => (counts_blame F G N Φ bad K m _ B C n hm).imp fun E h => ⟨h.1, h.2 hK⟩⟩
  exact pow_nonneg (rejected_nonneg _) _
end Common.Threshold.Rounds.Reject
