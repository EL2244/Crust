import MoulinCores.Proof.Wire.Locks.Steps

/-! # The sums of the keeper apart are drawn first

At a complete Release the keys and blinds are new cells. So key plus blind times wire is uniform beside the blind, and the key follows
from the two. -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

namespace First
theorem keys_none {K : Cells R} {l : Lab} (h : K (.keys l) = none) : lawWith (ro (Cell.law R)) (cell (.keys l)) K =
    (unif (Four R)).map fun k => (k, update K (.keys l) (some k)) := (run_cell _ _).trans (ro_none _ h)
theorem blinds_none {K : Cells R} {l : Lab} (h : K (.blinds l) = none) : lawWith (ro (Cell.law R)) (cell (.blinds l)) K =
    (unif (Four R)).map fun k => (k, update K (.blinds l) (some k)) := (run_cell _ _).trans (ro_none _ h)
theorem keys_some {K : Cells R} {l : Lab} {k : Four R} (h : K (.keys l) = some k) :
    lawWith (ro (Cell.law R)) (cell (.keys l)) K = .pure (k, K) := (run_cell _ _).trans (ro_some _ h)
theorem blinds_some {K : Cells R} {l : Lab} {k : Four R} (h : K (.blinds l) = some k) :
    lawWith (ro (Cell.law R)) (cell (.blinds l)) K = .pure (k, K) := (run_cell _ _).trans (ro_some _ h)

/-! ## The same sums and the same locks -/
theorem total_eq (F : Fine (R := R) C C' ε) (J : Job R) (s : R.Secrets) (χ : R.Weights) (k β : Four R) (a : Name) (v : View) :
    J.total C C' (merge (apart (R := R) C' J.setting.crew) s k β, χ) (.release a v) =
      J.total C C' (merge (apart (R := R) C' J.setting.crew) s (k + β * wiresOf J χ v) 0, χ) (.release a v) := by
  refine Prod.ext (funext fun t => funext fun n => ?_) rfl
  rw [total_fst, total_fst]
  by_cases h : n = apart (R := R) C' J.setting.crew
  · subst h; simp only [keys_merge F, merge_self, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, zero_mul, add_zero]
  · simp only [keys_merge_ne h, merge_ne h]
theorem unlock_eq (F : Fine (R := R) C C' ε) {J : Job R} {v : View} (hv : J.True v) (M : Notes R) (s : R.Secrets) (χ : R.Weights)
    (k β : Four R) (a : Name) :
    M.unlock C C' J.setting (merge (apart (R := R) C' J.setting.crew) s k β, χ) a v (J.verdict C v) =
      M.unlock C C' J.setting (merge (apart (R := R) C' J.setting.crew) s (k + β * wiresOf J χ v) 0, χ) a v (J.verdict C v) := by
  have e₁ := theirs_congr F J (merge (apart (R := R) C' J.setting.crew) s k β)
    (merge (apart (R := R) C' J.setting.crew) s (k + β * wiresOf J χ v) 0) χ a v
  have e₂ : ((k + β * wiresOf J χ v) .top, (k + β * wiresOf J χ v) .low, (k + β * wiresOf J χ v) .mask) = (k .top, k .low, k .mask) := by
    simp only [Pi.add_apply, Pi.mul_apply, wires_true hv χ (t := .top) nofun, wires_true hv χ (t := .low) nofun,
      wires_true hv χ (t := .mask) nofun, mul_zero, add_zero]
  have e₃ := wire_pass (C := C) J χ v
  have e₄ : (fun n => R.keys C' J.setting.crew (merge (apart (R := R) C' J.setting.crew) s k β) J.setting.marks n .pass +
        if (J.verdict C v).isSome then 0 else (merge (apart (R := R) C' J.setting.crew) s k β .pass n).2) =
      fun n => R.keys C' J.setting.crew (merge (apart (R := R) C' J.setting.crew) s (k + β * wiresOf J χ v) 0) J.setting.marks n .pass +
        if (J.verdict C v).isSome then 0 else (merge (apart (R := R) C' J.setting.crew) s (k + β * wiresOf J χ v) 0 .pass n).2 := by
    funext n
    by_cases h : n = apart (R := R) C' J.setting.crew
    · subst h
      simp only [keys_merge F, merge_self, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, e₃]
      split_ifs <;> simp
    · simp only [keys_merge_ne h, merge_ne h]
  unfold theirs at e₁
  simp only [Notes.unlock, e₁, e₄]
  rw [keys_merge F _ s k β, keys_merge F _ s (k + β * wiresOf J χ v) 0]
  unfold wrapAt
  rw [e₂]
  rcases e : J.verdict C v with _ | z
  · rfl
  · have : k + β * wiresOf J χ v = k := funext fun t => by
      by_cases h : t = .pass
      · subst h; simp [e₃, e]
      · simp [wires_true hv χ h]
    simp only [Option.elim]
    rw [this]

/-! ## The test at the end -/
variable (C') in
/-- The cells that the test reads, on both sides. -/
def Reads (S S' : St R) (K K' : Cells R) : Prop := ∀ l : Lab, match S'.shown l with
  | none => K (.keys l) = K' (.keys l)
  | some w => ∃ J β, S.B.jobs (.release l.1 l.2) = some J ∧ w.owner = lone C' J ∧
      K (.keys l) = some (fun t => w.sum t - β t * w.wire t) ∧ K' (.blinds l) = some β
theorem keysAt_coupled {S S' : St R} (hB : S.B = S'.B) (hs : ∀ l, S.shown l = none) {K K' : Cells R} (h : Reads C' S S' K K') (l : Lab) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Reads C' S S' r.2 r'.2) 1 0 (lawWith (ro (Cell.law R)) (keysAt C' S l) K)
      (lawWith (ro (Cell.law R)) (keysAt C' S' l) K') := by
  have hl := h l
  unfold keysAt
  rw [hs l, ← hB]
  rcases e : S'.shown l with _ | w
  · rw [e] at hl
    rcases S.B.jobs (.release l.1 l.2) with _ | J
    · exact Coupled.pure ⟨rfl, h⟩
    · simp only [lawWith_map]
      rcases e' : K (.keys l) with _ | k
      · rw [keys_none e', keys_none (hl ▸ e'), PMF.map_comp, PMF.map_comp]
        refine coupled_maps _ fun k _ => ⟨rfl, fun l' => ?_⟩
        have := h l'
        by_cases c : l' = l
        · subst c; simp only [e, comp_apply, update_self]
        · have c' : Cell.keys l' ≠ Cell.keys l := fun x => c (Cell.keys.inj x)
          rcases e'' : S'.shown l' with _ | w <;> simp only [e'', comp_apply, update_of_ne c', update_of_ne (show Cell.blinds l' ≠ .keys l from nofun)] at this ⊢ <;>
            exact this
      · rw [keys_some e', keys_some (hl ▸ e'), PMF.pure_map, PMF.pure_map]
        exact Coupled.pure ⟨rfl, h⟩
  · rw [e] at hl
    obtain ⟨J, β, hJ, ho, hk, hb⟩ := hl
    rw [hJ]
    simp only [lawWith_map]
    rw [keys_some hk, blinds_some hb, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨by rw [ho], h⟩
theorem anyOf_coupled {S S' : St R} (hB : S.B = S'.B) (hs : ∀ l, S.shown l = none) (L : List (Hash R)) {K K' : Cells R}
    (h : Reads C' S S' K K') : Coupled (fun r r' => r.1 = r'.1 ∧ Reads C' S S' r.2 r'.2) 1 0
      (lawWith (ro (Cell.law R)) (anyOf C' S L) K) (lawWith (ro (Cell.law R)) (anyOf C' S' L) K') := by
  induction L generalizing K K' with
  | nil => exact Coupled.pure ⟨rfl, h⟩
  | cons z L ih =>
    simp only [anyOf, check, lawWith_seq, lawWith_map, PMF.bind_map]
    refine coupled_seq (keysAt_coupled hB hs h (labOf z)) fun r r' e => coupled_seq (ih e.2) fun y y' e' => ?_
    exact Coupled.pure ⟨by simp only [e.1, e'.1], e'.2⟩
theorem risk_le {S S' : St R} (hB : S.B = S'.B) (hl : S.log = S'.log) (hs : ∀ l, S.shown l = none) {K K' : Cells R}
    (h : Reads C' S S' K K') : risk C' (S, K) ≤ risk C' (S', K') := by
  simp only [risk, Blur.lazy_ro, ← mean_ind_true, mean_map, ← hl]
  simpa using anyOf_coupled hB hs S.log h (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]

/-! ## The relation along a run -/
variable (C C') in
/-- The cells under one label. -/
def At (B : Board R) (sh : Lab → Option (Shown R)) (K K' : Cells R) (l : Lab) : Prop := match sh l with
  | none => K (.keys l) = none ∧ K' (.keys l) = none ∧ K (.blinds l) = none ∧ K' (.blinds l) = none
  | some w => ∃ J β, B.jobs (.release l.1 l.2) = some J ∧ crowd C J ⊆ B.who (.release l.1 l.2) ∧ w.owner = lone C' J ∧
      K (.keys l) = some (fun t => w.sum t - β t * w.wire t) ∧ K' (.blinds l) = some β
variable (C C') in
def Rel (s s' : St R × Cells R) : Prop := s.1.B = s'.1.B ∧ s.1.T = s'.1.T ∧ s.1.log = s'.1.log ∧ (∀ l, s.1.shown l = none) ∧
  ∀ l, At C C' s.1.B s'.1.shown s.2 s'.2 l
theorem Rel.risk_le {s s' : St R × Cells R} (h : Rel C C' s s') : risk C' s ≤ risk C' s' :=
  First.risk_le h.1 h.2.2.1 h.2.2.2.1 fun l => by
    have := h.2.2.2.2 l
    unfold At at this
    rcases e : s'.1.shown l with _ | w <;> simp only [e] at this ⊢
    · rw [this.1, this.2.1]
    · obtain ⟨J, β, a, -, b, c, d⟩ := this; exact ⟨J, β, a, b, c, d⟩
/-- A label keeps its cells if its job, its senders, its record and its cells stand. -/
theorem At.keep {B B' : Board R} {sh sh' : Lab → Option (Shown R)} {K K' L L' : Cells R} {l : Lab} (h : At C C' B sh K K' l)
    (e : sh' l = sh l) (eb : sh l ≠ none → B'.jobs (.release l.1 l.2) = B.jobs (.release l.1 l.2) ∧
      B'.who (.release l.1 l.2) = B.who (.release l.1 l.2))
    (e₁ : L (.keys l) = K (.keys l)) (e₂ : L' (.keys l) = K' (.keys l)) (e₃ : L (.blinds l) = K (.blinds l))
    (e₄ : L' (.blinds l) = K' (.blinds l)) : At C C' B' sh' L L' l := by
  unfold At at h ⊢
  rw [e, e₁, e₂, e₃, e₄]
  rcases c : sh l with _ | w <;> simp only [c] at h ⊢
  · exact h
  · rw [(eb (by simp [c])).1, (eb (by simp [c])).2]; exact h
theorem noted_ne (B : Board R) (j : p.Party) {l l' : Label} (h : l' ≠ l) (J : Job R) (m : l.Msg R) :
    (noted B j l J m).jobs l' = B.jobs l' ∧ (noted B j l J m).who l' = B.who l' := ⟨update_of_ne h .., update_of_ne h ..⟩
/-- A label on which a signer may still send has shown nothing. -/
theorem open_none {B : Board R} {sh : Lab → Option (Shown R)} {K K' : Cells R} {j a v J} (h : At C C' B sh K K' (a, v))
    (al : B.Allows C (.send j (.release a v) J)) : sh (a, v) = none := by
  unfold At at h
  rcases c : sh (a, v) with _ | w
  · rfl
  · simp only [c] at h
    obtain ⟨J', _, hJ, hw, -⟩ := h
    rcases al.2.2.2.2 with e | e
    · rw [e] at hJ; cases hJ
    · rw [e] at hJ; cases hJ; exact absurd (hw al.1) al.2.1
theorem label_ne {a : Name} {v : View} {l : Lab} (h : l ≠ (a, v)) : Label.release l.1 l.2 ≠ .release a v := fun e => by
  cases l; cases e; exact h rfl

/-! ## One call -/
theorem release_step (F : Fine (R := R) C C' ε) {S S' : St R} {K K' : Cells R} (h : Rel C C' (S, K) (S', K')) {j a v J}
    (al : S.B.Allows C (.send j (.release a v) J)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel C C' r.2 r'.2) 1 0 (host C C' [] .mid (.send j (.release a v) J) (S, K))
      (host C C' [.blinds] .last (.send j (.release a v) J) (S', K')) := by
  obtain ⟨hB, hT, hl, hs, hc⟩ := h
  obtain ⟨B', T', log', sh⟩ := S'
  dsimp only at hB hT hl hs hc
  subst hB hT hl
  have h0 := open_none (hc (a, v)) al
  have hc0 := hc (a, v)
  simp only [At, h0] at hc0
  obtain ⟨k0, -, b0, b0'⟩ := hc0
  have e' : core C C' .last (.send j (.release a v) J) ⟨S.B, S.T, S.log, sh⟩ = _ := core_release al
  intro Φ Φ' h1 hΦ
  simp only [host, under, mid, List.foldr, core_release al, e', touch, if_pos al, release]
  by_cases cm : (crowd C J).erase j ⊆ S.B.who (.release a v)
  · have kb (k : Four R) := blinds_none (K := update K (.keys (a, v)) (some k)) (l := (a, v))
      ((update_of_ne (show Cell.blinds (a, v) ≠ .keys (a, v) from nofun) ..).trans b0)
    simp only [if_pos cm, secretsAt, reduceCtorEq, false_and, if_false, mean_map, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample,
      mean_lawWith_pure, keys_none k0, kb, blinds_none b0', one_mul, add_zero]
    rw [mean_comm (unif (Four R)) (secP _ _)]
    refine mean_mono _ fun r _ => ?_
    rw [mean_comm (unif (Four R)) (unif (Last R))]
    refine mean_mono _ fun u _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun β _ => ?_
    refine le_trans (mean_mono _ fun k _ => ?_) (mean_unif_equiv (Equiv.addRight (β * wiresOf J r.1.2 v)) _).le
    simp only [Equiv.coe_addRight, ← total_eq F]
    generalize put _ (hid u) = m
    refine mean_mono _ fun o _ => hΦ _ _ ⟨rfl, ?_, rfl, rfl, hs, fun l => ?_⟩
    · dsimp only
      split_ifs with hv
      · rw [unlock_eq F hv]
      · rfl
    have eb : ∀ B₁ : Board R, B₁ = (if J.True v then { noted S.B j (.release a v) J m with
        toNotes := (noted S.B j (.release a v) J m).toNotes.unlock C C' J.setting
          (merge (apart (R := R) C' J.setting.crew) r.1.1 k β, r.1.2) a v (J.verdict C v) } else noted S.B j (.release a v) J m) →
        B₁.jobs = (noted S.B j (.release a v) J m).jobs ∧ B₁.who = (noted S.B j (.release a v) J m).who := by
      rintro _ rfl; split_ifs <;> exact ⟨rfl, rfl⟩
    obtain ⟨ej, ew⟩ := eb _ rfl
    dsimp only
    by_cases c : l = (a, v)
    · subst c
      simp only [At, update_self]
      refine ⟨J, β, ?_, ?_, rfl, ?_, rfl⟩
      · rw [ej]; simp only [noted, update_self]
      · rw [ew]; simp only [noted, update_self]; exact subset_insert_iff.2 cm
      · rw [update_of_ne (show Cell.keys (a, v) ≠ .blinds (a, v) from nofun), update_self]
        exact congrArg some (funext fun t => by simp)
    · have c₁ : Cell.keys l ≠ .keys (a, v) := fun x => c (Cell.keys.inj x)
      have c₂ : Cell.blinds l ≠ .blinds (a, v) := fun x => c (Cell.blinds.inj x)
      refine (hc l).keep (update_of_ne c ..) (fun _ => ?_) ?_ ?_ ?_ ?_
      · rw [ej, ew]; exact noted_ne _ _ (label_ne c) _ _
      · rw [update_of_ne (show Cell.keys l ≠ .blinds (a, v) from nofun), update_of_ne c₁]
      · rw [update_of_ne (show Cell.keys l ≠ .blinds (a, v) from nofun)]
      · rw [update_of_ne c₂, update_of_ne (show Cell.blinds l ≠ .keys (a, v) from nofun)]
      · rw [update_of_ne c₂]
  · simp only [if_neg cm, mean_map, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, one_mul, add_zero]
    refine mean_mono _ fun r _ => mean_mono _ fun u _ => mean_mono _ fun o _ => hΦ _ _ ⟨rfl, rfl, rfl, rfl, hs, fun l => ?_⟩
    exact (hc l).keep rfl (fun c => noted_ne _ _ (label_ne (a := a) (v := v) fun e => c (by rw [e]; exact h0)) _ _) rfl rfl rfl rfl

theorem sim (F : Fine (R := R) C C' ε) : Sim (Rel C C') (host (R := R) C C' [] .mid) (host C C' [.blinds] .last) := by
  rintro x ⟨S, K⟩ ⟨S', K'⟩ h
  have ⟨hB, hT, hl, hs, hc⟩ := h
  dsimp only at hB hT hl hs hc
  by_cases al : S.B.Allows C x
  swap
  · rw [mid_refuse al, mid_refuse (hB ▸ al)]; exact Coupled.pure ⟨rfl, h⟩
  have al' : S'.B.Allows C x := hB ▸ al
  cases x with
  | fix a y =>
    rw [mid_fix al, mid_fix al']
    exact Coupled.pure ⟨rfl, by simp only [hB], hT, hl, hs, fun l => (hc l).keep rfl (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩
  | hash z =>
    rcases e : S.B.set z with _ | y
    · rw [mid_hash al e, mid_hash al' (hB ▸ e), ← hT]
      exact coupled_maps _ fun r _ => ⟨rfl, hB, rfl, by simp only [hl], hs, hc⟩
    · rw [mid_set al e, mid_set al' (hB ▸ e)]; exact Coupled.pure ⟨rfl, h⟩
  | send j l J =>
    by_cases c : ∀ a v, l ≠ .release a v
    · rw [mid_plain c al, mid_plain c al', ← hB]
      exact coupled_maps _ fun m _ => ⟨rfl, rfl, hT, hl, hs,
        fun l' => (hc l').keep rfl (fun _ => noted_ne _ _ (c _ _).symm _ _) rfl rfl rfl rfl⟩
    · push Not at c
      obtain ⟨a, v, rfl⟩ := c
      exact release_step F h al
end First

theorem sumsFirst (F : Fine (R := R) C C' ε) : SumsFirst (R := R) C C' := fun D => by
  have := (First.sim F).run D (s := ({}, fun _ => none)) (t := ({}, fun _ => none))
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  simpa [lose] using this (fun r => risk C' r.2) (fun r => risk C' r.2) (fun _ => PMF.coe_le_one _ _) fun _ _ e => e.2.risk_le

end MoulinCores.Wire.Locks
