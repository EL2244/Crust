import MoulinCores.Proof.Wire.Locks.Steps

/-! # The chance that a call holds hidden keys, and weights that hide a false view -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-! ## One coordinate of four uniform values -/
theorem unif_four (t : Tested) : (unif (Four R)).bind (fun k => (unif (R.Λ t)).map (update k t)) = unif (Four R) :=
  unif_pair (fun k b => update k t b) (fun c b => (update c t b, c t)) (Involutive.bijective fun x => by simp) fun c b => by simp
theorem coord_le (F : Fine (R := R) C C' ε) (t : Tested) {E : Four R → Prop} {w y : R.Λ t} (hw : w ≠ 0) (h : ∀ β, E β → β t * w = y) :
    mean (unif (Four R)) (fun β => ind (E β)) ≤ .ofReal ε := by
  rw [← unif_four t, mean_bind]
  refine mean_le _ fun k _ => ?_
  rw [mean_map]
  exact (mean_ind_mono _ fun b _ e => by simpa using h _ e).trans (F.rings.large t w y hw)

/-! ## Points that hold keys -/
theorem holds_weights {a v l o} : ¬ Holds (R := R) (.weights a v) l o := by rintro (h | h) <;> cases h
theorem holds_wrap {a v j k l o} (h : Holds (R := R) (.wrap a v j k) l o) : j = o.1 ∧ k = (o.2 .top, o.2 .low, o.2 .mask) := by
  rcases h with h | h <;> cases h; exact ⟨rfl, rfl⟩
theorem holds_lock {a v j k l o} (h : Holds (R := R) (.lock a v j k) l o) : j = o.1 ∧ k = o.2 := by
  rcases h with h | h <;> cases h; exact ⟨rfl, rfl⟩
variable (ε) in
/-- The bound for a call whose keys are all hidden. -/
def cap : Hash R → ℝ≥0∞ | .weights .. => 0 | _ => .ofReal ε
theorem cap_le (z : Hash R) : cap ε z ≤ .ofReal ε := by cases z <;> simp [cap]
/-- Keys whose first part is uniform. -/
theorem fresh_le (F : Fine (R := R) C C' ε) (z : Hash R) (l : Lab) (j : p.Party) (d : Four R) :
    mean (unif (Four R)) (fun k => ind (Holds z l (j, fun t => k t - d t))) ≤ cap ε z := by
  cases z with
  | weights a v => simp [ind_neg holds_weights]
  | wrap a v i k =>
    refine coord_le F .top (F.rings.one _) (y := k.1 + d .top) fun β e => ?_
    rw [(holds_wrap e).2]; simp
  | lock a v i k =>
    refine coord_le F .top (F.rings.one _) (y := k .top + d .top) fun β e => ?_
    rw [(holds_lock e).2]; simp
variable (ε) in
/-- The bound for one call in the log. -/
def share (sh : Lab → Option (Shown R)) (z : Hash R) : ℝ≥0∞ := match sh (labOf z) with
  | none => cap ε z
  | some w => if w.lie then 0 else mean (unif (Four R)) fun β => ind (Holds z (labOf z) (w.owner, fun t => w.sum t - β t * w.wire t))
/-- The points whose keys have shown are set. -/
def Opened (set : (z : Hash R) → Option z.Val) (l : Lab) (w : Shown R) : Prop :=
  (w.wire .top = 0 ∧ w.wire .low = 0 ∧ w.wire .mask = 0 → set (wrapAt l.1 l.2 w.owner w.sum) ≠ none) ∧
  ((∀ t, w.wire t = 0) → set (.lock l.1 l.2 w.owner w.sum) ≠ none)
theorem share_new (F : Fine (R := R) C C' ε) {sh : Lab → Option (Shown R)} {set : (z : Hash R) → Option z.Val} {z : Hash R}
    (h : ∀ w, sh (labOf z) = some w → ¬ w.lie → Opened set (labOf z) w) (e : set z = none) : share ε sh z ≤ cap ε z := by
  unfold share
  rcases hw : sh (labOf z) with _ | w
  · exact le_rfl
  dsimp only
  split_ifs with lie
  · exact zero_le
  have o := h w hw lie
  cases z with
  | weights a v => simp [ind_neg holds_weights]
  | wrap a v i k =>
    by_cases c : w.wire .top = 0 ∧ w.wire .low = 0 ∧ w.wire .mask = 0
    · refine (mean_le _ fun β _ => (ind_neg fun b => o.1 c ?_).le).trans zero_le
      have hb := holds_wrap b
      simp only [c.1, c.2.1, c.2.2, mul_zero, sub_zero] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact e
    · by_cases c₁ : w.wire .top = 0
      · by_cases c₂ : w.wire .low = 0
        · refine coord_le F .mask (fun c₃ => c ⟨c₁, c₂, c₃⟩) (y := w.sum .mask - k.2.2) fun β b => ?_
          rw [(holds_wrap b).2]; simp
        · refine coord_le F .low c₂ (y := w.sum .low - k.2.1) fun β b => ?_
          rw [(holds_wrap b).2]; simp
      · refine coord_le F .top c₁ (y := w.sum .top - k.1) fun β b => ?_
        rw [(holds_wrap b).2]; simp
  | lock a v i k =>
    by_cases c : ∀ t, w.wire t = 0
    · refine (mean_le _ fun β _ => (ind_neg fun b => o.2 c ?_).le).trans zero_le
      have hb := holds_lock b
      simp only [c, mul_zero, sub_zero] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact e
    · obtain ⟨t, ht⟩ := not_forall.1 c
      refine coord_le F t ht (y := w.sum t - k t) fun β b => ?_
      rw [(holds_lock b).2]; simp
/-- A complete Release draws the sums afresh. -/
theorem share_drawn (F : Fine (R := R) C C' ε) {sh : Lab → Option (Shown R)} {l : Lab} (h : sh l = none) (j : p.Party) (Δ : Four R)
    (lie : Prop) (z : Hash R) :
    mean (unif (Four R)) (fun σ => share ε (update sh l (some ⟨j, σ, Δ, lie⟩)) z) ≤ share ε sh z := by
  by_cases e : labOf z = l
  · subst e
    simp only [share, update_self, h]
    split_ifs
    · simp
    · rw [mean_comm]; exact mean_le _ fun β _ => fresh_le F z _ j fun t => β t * Δ t
  · simp only [share, update_of_ne e, mean_const, le_refl]
theorem mean_list_sum {α ι : Type} (μ : PMF α) (l : List ι) (g : ι → α → ℝ≥0∞) :
    mean μ (fun a => (l.map fun i => g i a).sum) = (l.map fun i => mean μ (g i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, mean_add, ih]

/-! ## The test at the end -/
theorem lazy_cell {α : Type} (c : Cell) (f : c.Val R → α) :
    lazy (Cell.law R) (f <$> cell c) (fun _ => none) = (Cell.law R c).map f := by
  rw [Blur.lazy_ro, lawWith_map, run_cell, ro_none _ rfl, PMF.map_comp, PMF.map_comp]; rfl
theorem check_le (F : Fine (R := R) C C' ε) (S : St R) (z : Hash R) (h : ∀ w, S.shown (labOf z) = some w → ¬ w.lie) :
    lazy (Cell.law R) (check C' S z) (fun _ => none) True ≤ share ε S.shown z := by
  unfold check keysAt share
  rw [← mean_ind_true]
  rcases hw : S.shown (labOf z) with _ | w
  · rcases S.B.jobs (.release (labOf z).1 (labOf z).2) with _ | J
    · simp [lazy_pure]
    · dsimp only
      rw [Functor.map_map]; erw [lazy_cell (.keys (labOf z))]; rw [mean_map]
      simpa [Cell.law] using fresh_le F z (labOf z) (lone C' J) 0
  · dsimp only
    rw [if_neg (h w hw), Functor.map_map]; erw [lazy_cell (.blinds (labOf z))]; rw [mean_map]
    simp [Cell.law]
theorem anyOf_le (F : Fine (R := R) C C' ε) (S : St R) (h : ∀ l w, S.shown l = some w → ¬ w.lie) (l : List (Hash R)) :
    lazy (Cell.law R) (anyOf C' S l) (fun _ => none) True ≤ (l.map (share ε S.shown)).sum := by
  induction l with
  | nil => simp [anyOf, lazy_pure]
  | cons z l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (lazy_or _ _ _).trans (add_le_add (check_le F S z (h _)) ih)

/-! ## Weights -/
/-- The weights keep the wire of a false top, or of a false low part under a true top, at zero. -/
def Hides (x : Fixed) (v : View) (χ : R.Weights) : Prop :=
  v.top = x.arc ∧ v.low ≠ x.point - 16 * scale v.chal (modq x.key.2) ∧
    ∑ i, R.weighLow χ i * R.upLow ((x.point - 16 * scale v.chal (modq x.key.2) - v.low) i) = 0 ∨
  v.top ≠ x.arc ∧ ∑ e, R.weighTop χ e * (R.upTop (R.digitsOf x.lead x.arc e) - R.upTop (R.digitsOf x.lead v.top e)) = 0
theorem hides_le (F : Fine (R := R) C C' ε) (x : Fixed) (v : View) : mean (unif R.Weights) (fun χ => ind (Hides x v χ)) ≤ .ofReal ε := by
  rcases Classical.em (v.top = x.arc) with c | c
  · rcases Classical.em (v.low = x.point - 16 * scale v.chal (modq x.key.2)) with c' | c'
    · exact (mean_le _ fun χ _ => (ind_neg fun b => b.elim (fun b => b.2.1 c') fun b => b.1 c).le).trans zero_le
    · exact (mean_ind_mono _ fun χ _ b => b.elim (·.2.2) fun b => absurd c b.1).trans (F.rings.low _ fun e => c' (sub_eq_zero.1 e).symm)
  · refine (mean_ind_mono _ fun χ _ b => b.elim (fun b => absurd b.1 c) (·.2)).trans
      (F.rings.top (R.digitsOf x.lead x.arc) (R.digitsOf x.lead v.top) fun e => c (funext fun i => ?_))
    have : R.split (x.arc i - x.lead i) = R.split (v.top i - x.lead i) := funext fun d => congrFun e (i, d)
    exact (sub_left_injective (F.rings.split this)).symm
theorem hides_of_lie (F : Fine (R := R) C C' ε) {J : Job R} {v : View} {χ : R.Weights} (h : ¬ J.True v) (h₁ : wiresOf J χ v .top = 0)
    (h₂ : wiresOf J χ v .low = 0) (h₃ : wiresOf J χ v .mask = 0) : Hides J.fixed v χ := by
  rcases Classical.em (v.top = J.fixed.arc) with c | c
  · rw [wire_low] at h₂
    refine .inl ⟨c, fun c' => h ⟨c, c', ?_⟩, h₂⟩
    rw [wire_mask] at h₃
    have := F.rings.back.2.2 (J.masked v.chal - v.mask)
    rw [h₃, map_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  · rw [wire_top] at h₁; exact .inr ⟨c, h₁⟩
/-- The weights that the table holds. -/
def weightsIn (T : Tbl R) (l : Lab) : Option R.Weights := T (.hash (.weights l.1 l.2))
/-- Some drawn weights hide a false view. -/
def Fooled (W : Lab → Option R.Weights) (fx : Name → Option Fixed) : Prop := ∃ l χ x, W l = some χ ∧ fx l.1 = some x ∧ Hides x l.2 χ
theorem ro_other {z : Table R} (hz : ∀ a v, z ≠ .hash (.weights a v)) {T : Tbl R} {r} (hr : r ∈ (ro Table.law z T).support) :
    weightsIn r.2 = weightsIn T := funext fun l => by
  rw [weightsIn, (mem_ro _ hr).1, update_of_ne (hz _ _).symm]; rfl
theorem ro_weights {a v} {T : Tbl R} {r} (hr : r ∈ (ro Table.law (.hash (.weights a v)) T).support) :
    weightsIn r.2 = update (weightsIn T) (a, v) (some r.1) ∧ ∀ χ, weightsIn T (a, v) = some χ → r.1 = χ := by
  refine ⟨funext fun l => ?_, (mem_ro _ hr).2⟩
  rw [weightsIn, (mem_ro _ hr).1]
  by_cases e : l = (a, v)
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne fun c => e (by cases l; cases c; rfl)]; rfl
theorem fooled_ro (F : Fine (R := R) C C' ε) (a : Name) (v : View) (T : Tbl R) (fx : Name → Option Fixed) :
    mean (ro Table.law (.hash (.weights a v)) T) (fun r => ind (Fooled (weightsIn r.2) fx)) ≤ ind (Fooled (weightsIn T) fx) + .ofReal ε := by
  rcases h : T (.hash (.weights a v)) with _ | χ
  · have hm : mean (ro Table.law (.hash (.weights a v)) T) (fun r => ind (∃ x, fx a = some x ∧ Hides x v r.1)) ≤ .ofReal ε := by
      rw [ro_none _ h, mean_map]
      rcases fx a with _ | x
      · simp
      · simpa [Table.law] using hides_le F x v
    refine le_trans ?_ (add_le_add_right hm _)
    rw [← mean_const (ro Table.law (.hash (.weights a v)) T) (ind (Fooled (weightsIn T) fx)), ← mean_add]
    refine mean_mono _ fun r hr => (ind_mono ?_).trans (ind_or_le _ _)
    rintro ⟨l, χ, x, e₁, e₂, e₃⟩
    rw [(ro_weights hr).1] at e₁
    by_cases e : l = (a, v)
    · subst e; rw [update_self] at e₁; cases e₁; exact .inr ⟨x, e₂, e₃⟩
    · rw [update_of_ne e] at e₁; exact .inl ⟨l, χ, x, e₁, e₂, e₃⟩
  · rw [ro_some _ h, mean_pure]; exact le_self_add
theorem covP_weights {J : Job R} {s j a v m} {T : Tbl R} {o} (ho : o ∈ (covP C' J s j a v m T).support) : weightsIn o.2 = weightsIn T := by
  unfold covP at ho
  by_cases c : j = lone C' J
  · rw [if_pos c] at ho; cases (PMF.mem_support_pure_iff _ _).1 ho; rfl
  · rw [if_neg c] at ho
    simp only [cover] at ho
    by_cases c' : ∃ n, R.keeper J.setting.crew n = j
    · rw [dif_pos c'] at ho
      obtain ⟨x, hx, ho⟩ := mem_lawWith_seq.1 ho
      obtain ⟨y, hy, ho⟩ := mem_lawWith_seq.1 ho
      cases mem_lawWith_pure.1 ho
      erw [tab_look] at hx hy
      exact (ro_other (fun _ _ e => by cases e) hy).trans (ro_other (fun _ _ e => by cases e) hx)
    · rw [dif_neg c'] at ho; cases mem_lawWith_pure.1 ho; rfl
theorem secP_weights {a v} {T : Tbl R} {r} (hr : r ∈ (secP (.release a v) T).support) :
    weightsIn r.2 = update (weightsIn T) (a, v) (some r.1.2) ∧ ∀ χ, weightsIn T (a, v) = some χ → r.1.2 = χ := by
  rw [secP_release] at hr
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := ro_weights hy
  rwa [ro_other (fun _ _ e => by cases e) hx] at this
theorem fooled_secP (F : Fine (R := R) C C' ε) (a : Name) (v : View) (T : Tbl R) (fx : Name → Option Fixed) :
    mean (secP (.release a v) T) (fun r => ind (Fooled (weightsIn r.2) fx)) ≤ ind (Fooled (weightsIn T) fx) + .ofReal ε := by
  rw [secP_release, mean_bind]
  refine mean_le _ fun x hx => ?_
  rw [mean_map, ← ro_other (fun _ _ e => by cases e) hx]
  exact fooled_ro F a v x.2 fx
/-- Weights that stand keep their value. -/
theorem keeps_update {W : Lab → Option R.Weights} {l : Lab} {χ : R.Weights} (h : ∀ χ', W l = some χ' → χ = χ') {fx : Name → Option Fixed}
    (b : Fooled W fx) : Fooled (update W l (some χ)) fx := by
  obtain ⟨l', χ', x, e₁, e₂, e₃⟩ := b
  refine ⟨l', χ', x, ?_, e₂, e₃⟩
  by_cases e : l' = l
  · subst e; rw [update_self, h χ' e₁]
  · rwa [update_of_ne e]

/-! ## What a Release with true values sets -/
section Unlock
variable (M : Notes R) (σ : Setting R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) (z : Option (Vec 5 Fq))
theorem update_ne_none {set : (z : Hash R) → Option z.Val} {y y' : Hash R} (h : set y ≠ none) (w : y'.Val) :
    update set y' (some w) y ≠ none := by
  by_cases e : y = y'
  · subst e; rw [update_self]; exact nofun
  · rwa [update_of_ne e]
theorem unlock_keeps {y : Hash R} (h : M.set y ≠ none) : (M.unlock C C' σ sχ a v z).set y ≠ none := by
  cases z with
  | none => exact update_ne_none h _
  | some z => exact update_ne_none (update_ne_none h _) _
theorem unlock_wrap : (M.unlock C C' σ sχ a v z).set (wrapAt a v (R.keeper σ.crew (apart (R := R) C' σ.crew))
    (R.keys C' σ.crew sχ.1 σ.marks (apart (R := R) C' σ.crew))) ≠ none := by
  have (set : (z : Hash R) → Option z.Val) (y : Hash R) (w : y.Val) : update set y (some w) y ≠ none := by rw [update_self]; exact nofun
  cases z with
  | none => exact this _ _ _
  | some z => exact update_ne_none (this _ _ _) _
theorem unlock_lock (h : z.isSome) : (M.unlock C C' σ sχ a v z).set (.lock a v (R.keeper σ.crew (apart (R := R) C' σ.crew))
    (R.keys C' σ.crew sχ.1 σ.marks (apart (R := R) C' σ.crew))) ≠ none := by
  have (set : (z : Hash R) → Option z.Val) (y : Hash R) (w : y.Val) : update set y (some w) y ≠ none := by rw [update_self]; exact nofun
  cases z with
  | none => cases h
  | some z => exact this _ (.lock ..) _
end Unlock

end MoulinCores.Wire.Locks
