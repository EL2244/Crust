import RobustTables.Proof.Luck.AuditParts

/-! # The audit: the mean number of foul attempts that a batch gives -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
namespace Audit
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {Z : X.Cheats} {g : X.Fixed} {H : Bytes → Out} {ν : Shares → PMF Pair}

/-- The part of a batch after the bytes of (A2). -/
def rest (A : Mat) (b : Name) (K : Finset Name) (slot : Name → X.R.Slot) (roots : p.Party → Dig) (o : Opened X) (s : Salt) : X.Work (List Stock) := do
  testing b K slot o s
  closing A b K roots o
variable (C C' key g) in
/-- The foul attempts that are given, with the price, if no event follows and no call came late. -/
def gain (c : ℝ≥0∞) (r : Except (Event p) (List Stock) × St Z) : ℝ≥0∞ := match r.1 with
  | .ok x => ind (¬ Late C r.2.1.roots r.2.2.2) * (foul C C' key g x r.2 + c) | .error _ => 0
variable (C C' Q key g) in
def value (n : ℕ) (D : Set Name) (c : ℝ≥0∞) (r : Except (Event p) (List Stock) × St Z) : ℝ≥0∞ :=
  if (n : ℕ∞) < filled (BlendCell Set.univ) r.2.2.2 then 0 else min Q (Q * staleCost n D r.2.2.2 + gain C C' key g c r)
theorem value_le_cap {n D c} {r : Except (Event p) (List Stock) × St Z} : value C C' Q key g n D c r ≤ Q := by
  unfold value; split
  exacts [zero_le, min_le_left ..]
theorem value_le {n D D' c} {r : Except (Event p) (List Stock) × St Z} {T : Tabs X} (hD : D ⊆ D') (hT : Grown T r.2.2.2) :
    value C C' Q key g n D' c r ≤ Q * staleCost n D T + gain C C' key g c r := by
  unfold value; split
  · exact zero_le
  · exact (min_le_right ..).trans (add_le_add_left (mul_le_mul_right (stale_le hD hT) _) _)
theorem value_over {n : ℕ} {D c} {r : Except (Event p) (List Stock) × St Z} {T : Tabs X} (hT : Grown T r.2.2.2) (h : (n : ℕ∞) < filled (BlendCell Set.univ) T) :
    value C C' Q key g n D c r = 0 := if_pos (h.trans_le (hT.filled_le _))

section Rest
variable (fine : X.Fine C C' ε) (hT : Testing) (hC : Closing) (hM : Mass) (hF : FramesRun) (hA : Apart)
  {b : Name} {K : Finset Name} {slot : Name → X.R.Slot} {roots : p.Party → Dig} {o : Opened X} {s : Salt} {σ : St Z}
include fine hC hF hA in
/-- What each end of the rest meets. -/
theorem rest_ends (lk : Locked C key b slot roots σ) {r} (hr : r ∈ (lawWith (onOrder C C' Q key Z (ahead H ν g)) (rest key.1.2 b K slot roots o s).run σ).support) :
    Grown σ.2.2 r.2.2.2 ∧ ∀ x, r.1 = .ok x → x.map (·.attempt) = (X.attempts b).filter (· ∉ K) ∧
      (∀ a ∈ X.attempts b, Foul C C' key g r.2 a ↔ Foul C C' key g σ a) ∧
      ∀ a ∈ K, a ∈ X.attempts b → Agrees a (fun j => ((o j).2 a).2) (g.truth C' σ.2.1.1 σ.2.1.2.2 a) → Foul C C' key g σ a → Late C r.2.1.roots r.2.2.2 := by
  have ap := (hA p X ε fine.ok).2 b K
  have f1 := hF p X C C' Q ε key Z g H ν fine _ _ (fun _ _ => False) σ (ap.2.2.2.1 slot o s) lk.toFit
  rcases mem_run_bind hr with ⟨e, he, h1⟩ | ⟨_, t, h1, h2⟩
  · exact ⟨(f1 _ h1).2.grown, fun x hx => by simp [he] at hx⟩
  obtain ⟨fit, bs⟩ := f1 _ h1
  have lt : Locked C key b slot roots t := locked_later lk fit bs.later (bs.roots b id)
  obtain ⟨-, bs'⟩ := hF p X C C' Q ε key Z g H ν fine _ _ (fun a b' => a = .forms ∧ b' = b) t (ap.2.2.2.2 key.1.2 roots o) fit _ h2
  have s1 a (ha : a ∈ X.attempts b) : Foul C C' key g t a ↔ Foul C C' key g σ a := foul_later bs.later lk.sane (Locked.ne lk ha) (bs.roots _ id)
  refine ⟨bs.grown.trans bs'.grown, fun x hx => ?_⟩
  obtain ⟨c1, c2⟩ := hC p X C C' Q ε key Z g H ν fine b K slot roots o t lt r h2 x hx
  refine ⟨c1, fun a ha => (foul_later bs'.later fit.sane (Locked.ne lt ha) (bs'.roots _ (by simp))).trans (s1 a ha), fun a hK ha ag fo => ?_⟩
  exact c2 a hK ha (by rwa [truth_later bs.later lk.sane (Locked.ne lk ha)]) ((s1 a ha).2 fo)
include fine hT hM in
/-- A false claim ends with no event only by luck, if the weights are new. -/
theorem rest_false (lk : Locked C key b slot roots σ) (ch : ∀ K' ∈ σ.2.1.1.chosen b, K' = K) {a : Name} (hK : a ∈ K) (ha : a ∈ X.attempts b)
    (new : σ.2.2 (fore (.blend a K s)) = none) (no : ¬ Agrees a (fun j => ((o j).2 a).2) (g.truth C' σ.2.1.1 σ.2.1.2.2 a)) :
    mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (rest key.1.2 b K slot roots o s).run σ) (fun r => ind (∃ x, r.1 = .ok x)) ≤ .ofReal (X.luck ε) := by
  obtain ⟨N, u, T⟩ := σ
  rw [mean_onOrder, mean_onMove, mixed_early (fore (.blend a K s)) id _ T new (fun _ _ _ => rfl)]
  refine le_trans (mean_mono _ fun w _ => ?_) (hM p X ε C' _ a _ _ (g.keys a) _ fine.ok no)
  have e := mean_onOrder C C' Q key (ahead H ν g) Z (rest key.1.2 b K slot roots o s).run N (u, put T (fore (.blend a K s)) w)
    fun r => ind (∃ x, r.1 = .ok x)
  rw [mean_onMove] at e
  refine e.symm.le.trans (mean_le _ fun r hr => ind_mono fun ⟨x, hx⟩ => ?_)
  rcases mem_run_bind hr with ⟨e, he, -⟩ | ⟨_, t, h1, -⟩
  · simp [he] at hx
  · refine hT p X C C' Q ε key Z g H ν fine b K slot roots o s (N, u, put T (fore (.blend a K s)) w) a w
      (locked_put lk fun z m => put_ne T _ ?_) ch hK ha (put_self ..) _ h1 rfl
    rintro e; injection e with e; injection e with e; subst e; exact m
theorem foul_le {x : List Stock} {σ' : St Z} {U : Finset Name} (ok : X.Ok ε) (hx : x.map (·.attempt) = (X.attempts b).filter (· ∉ K))
    (hU : ∀ a ∈ X.attempts b, Foul C C' key g σ' a → a ∈ U) : foul C C' key g x σ' ≤ #U ∧ foul C C' key g x σ' ≤ (X.attempts b).length := by
  have e : foul C C' key g x σ' = (((X.attempts b).filter (· ∉ K)).filter fun a => decide (Foul C C' key g σ' a)).length := by
    rw [← hx, ← List.countP_eq_length_filter, List.countP_map]; rfl
  rw [e]
  refine ⟨?_, (List.length_filter_le ..).trans (List.length_filter_le ..)⟩
  rw [← List.toFinset_card_of_nodup (((nodup_attempts ok b).filter _).filter _)]
  refine card_le_card fun a h => ?_
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h
  exact hU a h.1.1 h.2
include fine hC hF hA in
/-- In each case at most the foul attempts are given. -/
theorem rest_miss (lk : Locked C key b slot roots σ) {U : Finset Name} (hU : ∀ a ∈ X.attempts b, Foul C C' key g σ a → a ∈ U) {n D c} :
    mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (rest key.1.2 b K slot roots o s).run σ) (value C C' Q key g n (insert b D) c) ≤
      Q * staleCost n D σ.2.2 + (#U + c) := by
  refine mean_le _ fun r hr => ?_
  obtain ⟨gr, h⟩ := rest_ends fine hC hF hA lk hr
  refine (value_le (Set.subset_insert ..) gr).trans (add_le_add_right ?_ _)
  rcases r with ⟨_ | x, t⟩
  · exact zero_le
  · obtain ⟨h1, h2, -⟩ := h x rfl
    refine (mul_le_of_le_one_left' (ind_le_one _)).trans (add_le_add_left ?_ _)
    exact_mod_cast (foul_le fine.ok h1 fun a ha f => hU a ha ((h2 a ha).1 f)).1
include fine hT hC hM hF hA in
/-- If a foul attempt is audited under new weights, an event follows but for luck. -/
theorem rest_hit (lk : Locked C key b slot roots σ) (ch : ∀ K' ∈ σ.2.1.1.chosen b, K' = K) {a : Name} (hK : a ∈ K) (ha : a ∈ X.attempts b)
    (fo : Foul C C' key g σ a) (new : σ.2.2 (fore (.blend a K s)) = none) {β : ℕ} (hβ : (X.attempts b).length ≤ β) {n D c} :
    mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (rest key.1.2 b K slot roots o s).run σ) (value C C' Q key g n D c) ≤
      Q * staleCost n D σ.2.2 + .ofReal (X.luck ε) * (β + c) := by
  by_cases ag : Agrees a (fun j => ((o j).2 a).2) (g.truth C' σ.2.1.1 σ.2.1.2.2 a)
  · refine mean_le _ fun r hr => ?_
    obtain ⟨gr, h⟩ := rest_ends fine hC hF hA lk hr
    refine (value_le subset_rfl gr).trans (add_le_add_right ?_ _)
    rcases r with ⟨_ | x, t⟩
    · exact zero_le
    · have l := (h x rfl).2.2 a hK ha ag fo
      simp only [gain, ind_neg (not_not.2 l), zero_mul, zero_le]
  · refine le_trans (mean_mono _ (g' := fun r => Q * staleCost n D σ.2.2 + ind (∃ x, r.1 = .ok x) * (β + c)) fun r hr => ?_) ?_
    · obtain ⟨gr, h⟩ := rest_ends fine hC hF hA lk hr
      refine (value_le subset_rfl gr).trans (add_le_add_right ?_ _)
      rcases r with ⟨_ | x, t⟩
      · exact zero_le
      · rw [ind_pos ⟨x, rfl⟩, one_mul]
        refine (mul_le_of_le_one_left' (ind_le_one _)).trans (add_le_add_left ?_ _)
        exact_mod_cast (foul_le (U := (X.attempts b).toFinset) fine.ok (h x rfl).1 fun a ha _ => List.mem_toFinset.2 ha).2.trans hβ
    · rw [mean_add, mean_const, mean_mul_const]
      exact add_le_add_right (mul_le_mul_left (rest_false fine hT hM lk ch hK ha new ag) _) _
include fine hT hC hM hF hA in
/-- The same over the draw of the bytes. -/
theorem draw_hit (lk : Locked C key b slot roots σ) (ch : ∀ K' ∈ σ.2.1.1.chosen b, K' = K) {a : Name} (hK : a ∈ K) (ha : a ∈ X.attempts b)
    (fo : Foul C C' key g σ a) {β : ℕ} (hβ : (X.attempts b).length ≤ β) {n D c} (hb : b ∉ D) :
    mean (unif Salt) (fun s => mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (rest key.1.2 b K slot roots o s).run σ)
      (value C C' Q key g n (insert b D) c)) ≤ Q * staleCost n D σ.2.2 + .ofReal (X.luck ε) * (β + c) := by
  by_cases full : (n : ℕ∞) < filled (BlendCell Set.univ) σ.2.2
  · exact mean_le _ fun s _ => mean_le _ fun r hr => (value_over (rest_ends fine hC hF hA lk hr).1 full).le.trans zero_le
  refine le_trans (mean_mono _ (g' := fun s => Q * ind (σ.2.2 (fore (.blend a K s)) ≠ none) +
    (Q * staleCost n (insert b D) σ.2.2 + .ofReal (X.luck ε) * (β + c))) fun s _ => ?_) ?_
  · by_cases new : σ.2.2 (fore (.blend a K s)) = none
    · exact (rest_hit fine hT hC hM hF hA lk ch hK ha fo new hβ).trans le_add_self
    · rw [ind_pos new, mul_one]
      exact mean_le _ fun _ _ => le_trans (value_le_cap) le_self_add
  · rw [mean_add_const, mean_mul, ← add_assoc, ← mul_add]
    exact add_le_add_left (mul_le_mul_right (stale_draw K hb (batch_of_mem fine.ok ha) full) _) _
end Rest
end Audit
open Audit

theorem audit_of (hS : Split) (hB : Before) (hW : Between) (hT : Testing) (hC : Closing) (hM : Mass) (hF : FramesRun) (hA : Apart) : Audit := by
  intro p X C C' Q ε key Z g H ν fine B b size σ n β ρ c kept hb l1 hρ hc hsize hβ h1 hr
  show mean _ (value C C' Q key g n (insert b (begun B)) c) ≤ _
  have l0 : 0 ≤ X.luck ε := by
    have : (0 : ℝ) ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
    unfold Firm.luck bits; positivity
  have ap := (hA p X ε fine.ok).2 b
  have card := List.toFinset_card_of_nodup (nodup_attempts fine.ok b)
  rw [hS, mean_run_bind]
  refine mean_le _ fun r hr₁ => ?_
  have gr := (hF p X C C' Q ε key Z g H ν fine _ _ (fun a b' => (a = .names ∨ a = .locks) ∧ b' = b) σ (ap ∅).2.1 kept.toFit r hr₁).2.grown
  rcases r with ⟨e | x, σ₁⟩
  · exact (value_le (Set.subset_insert ..) gr).trans (add_le_add_right zero_le _)
  obtain ⟨lk, ch⟩ := hB p X C C' Q ε key Z g H ν fine B b σ kept hb _ hr₁ x rfl
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (stale_le subset_rfl gr) _) _)
  refine (mean_run_draw ..).le.trans (over_sets (U := {a ∈ (X.attempts b).toFinset | Foul C C' key g σ₁ a}) (β := β) (filter_subset ..)
    (card ▸ hsize) (card ▸ h1) hρ (card ▸ hr) l0 l1 hc ?_ ?_)
  all_goals
    intro K _
    have tw := hW p X C C' Q ε key Z g H ν fine b K x.1 x.2 σ₁ lk ch
  · rw [mean_run_bind]
    refine mean_le _ fun r hr₂ => ?_
    obtain ⟨lk₂, lt, gr₂, ro, -⟩ := tw r hr₂
    rcases r with ⟨e | o, σ₂⟩
    · exact (value_le (Set.subset_insert ..) gr₂).trans (add_le_add_right zero_le _)
    refine (mean_run_draw ..).le.trans (mean_le _ fun s _ => (rest_miss fine hC hF hA lk₂ fun a ha f => ?_).trans
      (add_le_add_left (mul_le_mul_right (stale_le subset_rfl gr₂) _) _))
    exact mem_filter.2 ⟨List.mem_toFinset.2 ha, (foul_later lt lk.sane (Locked.ne lk ha) (congrFun ro _)).1 f⟩
  · intro d
    obtain ⟨a, hK, ha⟩ := not_disjoint_iff.1 d
    obtain ⟨ha, fo⟩ := mem_filter.1 ha
    rw [List.mem_toFinset] at ha
    rw [mean_run_bind]
    refine mean_le _ fun r hr₂ => ?_
    obtain ⟨lk₂, lt, gr₂, ro, ch₂⟩ := tw r hr₂
    rcases r with ⟨e | o, σ₂⟩
    · exact (value_le (Set.subset_insert ..) gr₂).trans (add_le_add_right zero_le _)
    exact (mean_run_draw ..).le.trans ((draw_hit fine hT hC hM hF hA lk₂ ch₂ hK ha
      ((foul_later lt lk.sane (Locked.ne lk ha) (congrFun ro _)).2 fo) hβ hb).trans (add_le_add_left (mul_le_mul_right (stale_le subset_rfl gr₂) _) _))

end RobustTables.Luck
